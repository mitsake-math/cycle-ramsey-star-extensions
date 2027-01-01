import A5Cert27
namespace A5.SixCert
variable {p : I → I → Prop} (h : NoHex p)
include h
theorem c5644 (_x23 : ¬ p 4 5) (_x3 : p 0 3) (_x10 : p 1 4) (_x21 : p 3 6) (_x12 : ¬ p 1 6) (_x7 : ¬ p 0 7) (_x18 : p 2 7) (_x4 : p 0 4) (_x11 : ¬ p 1 5) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 2 3 := fun t => c5643 h t _x3 _x12 _x7 _x18 _x4 _x11 _x26 _x27
  have h1 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h2 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h3 : p 1 2 := Classical.byContradiction (fun t => c845 h _x7 h1 t _x11 _x23 h2)
  have h4 : p 3 5 := Classical.byContradiction (fun t => c1637 h _x7 h1 h0 t _x23 h2)
  have h5 : p 0 6 := Classical.byContradiction (fun t => c1503 h _x7 t _x12 _x11 _x23 h2)
  have h6 : ¬ p 3 7 := fun t => c348 h _x4 _x3 t _x18 h3 _x10
  have h7 : ¬ p 2 6 := fun t => c228 h _x4 _x3 _x21 t h3 _x10
  have h8 : ¬ p 4 6 := fun t => c2448 h _x10 h3 _x18 _x27 _x26 t
  have h9 : ¬ p 1 7 := fun t => c1252 h _x4 _x3 h4 _x27 t _x10
  have h10 : ¬ p 2 4 := fun t => c1708 h _x4 _x3 h4 _x27 _x18 t
  exact c5354 h _x11 _x23 h8 h9 h5 h7 h10 _x26 h6 _x27 _x3
theorem c5645 (_x15 : p 2 4) (_x21 : p 3 6) (_x7 : ¬ p 0 7) (_x4 : p 0 4) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 1 6 := fun t => c5640 h t _x7 _x4 _x9 _x26 _x27
  have h1 : p 2 7 := Classical.byContradiction (fun t => c5630 h t _x4 _x9 _x26 _x27)
  have h2 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h3 : ¬ p 0 6 := fun t => c1924 h t _x4 _x15 h1 _x27 _x26
  have h4 : ¬ p 3 4 := fun t => c2594 h h1 _x15 t _x21 _x26 _x27
  exact c1357 h _x7 h3 h0 _x9 h4 h2
theorem c5646 (_x6 : ¬ p 0 6) (_x1 : p 0 1) (_x15 : ¬ p 2 4) (_x12 : ¬ p 1 6) (_x7 : ¬ p 0 7) (_x18 : p 2 7) (_x4 : p 0 4) (_x11 : ¬ p 1 5) (_x25 : ¬ p 4 7) (_x27 : p 5 7) : False := by
  have h0 : p 1 2 := Classical.byContradiction (fun t => c973 h _x7 _x6 _x12 t _x15 _x25)
  have h1 : p 4 5 := Classical.byContradiction (fun t => c1503 h _x7 _x6 _x12 _x11 t _x25)
  exact c804 h _x4 _x1 h0 _x18 _x27 h1
theorem c5647 (_x14 : ¬ p 2 3) (_x21 : p 3 6) (_x7 : ¬ p 0 7) (_x4 : p 0 4) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 2 4 := fun t => c5645 h t _x21 _x7 _x4 _x9 _x26 _x27
  have h1 : p 1 4 := Classical.byContradiction (fun t => c5642 h t _x21 _x7 _x4 _x9 _x26 _x27)
  have h2 : ¬ p 1 6 := fun t => c5640 h t _x7 _x4 _x9 _x26 _x27
  have h3 : p 2 7 := Classical.byContradiction (fun t => c5630 h t _x4 _x9 _x26 _x27)
  have h4 : ¬ p 1 5 := fun t => c3592 h t _x9 _x26 _x27
  have h5 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h6 : p 0 1 := Classical.byContradiction (fun t => c253 h _x7 t _x9 _x14 h0 h5)
  have h7 : p 0 6 := Classical.byContradiction (fun t => c5646 h t h6 h0 h2 _x7 h3 _x4 h4 h5 _x27)
  have h8 : ¬ p 1 7 := fun t => c1468 h h7 _x4 h1 t _x27 _x26
  have h9 : ¬ p 1 2 := fun t => c988 h h7 h6 t h3 _x27 _x26
  have h10 : p 3 5 := Classical.byContradiction (fun t => c2273 h h8 h4 t _x14 h0 h5)
  have h11 : p 0 3 := Classical.byContradiction (fun t => c325 h _x7 t _x9 h9 h0 h5)
  have h12 : ¬ p 4 5 := fun t => c1074 h h7 h6 h1 t h10 _x21
  exact c5644 h h12 h11 h1 _x21 h2 _x7 h3 _x4 h4 _x26 _x27
theorem c5648 (_x21 : p 3 6) (_x7 : ¬ p 0 7) (_x4 : p 0 4) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 1 6 := fun t => c5640 h t _x7 _x4 _x9 _x26 _x27
  have h1 : p 2 7 := Classical.byContradiction (fun t => c5630 h t _x4 _x9 _x26 _x27)
  have h2 : ¬ p 1 5 := fun t => c3592 h t _x9 _x26 _x27
  have h3 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h4 : p 1 4 := Classical.byContradiction (fun t => c5642 h t _x21 _x7 _x4 _x9 _x26 _x27)
  have h5 : ¬ p 2 4 := fun t => c5645 h t _x21 _x7 _x4 _x9 _x26 _x27
  have h6 : p 2 3 := Classical.byContradiction (fun t => c5647 h t _x21 _x7 _x4 _x9 _x26 _x27)
  have h7 : ¬ p 0 3 := fun t => c5643 h h6 t h0 _x7 h1 _x4 h2 _x26 _x27
  have h8 : p 4 5 := Classical.byContradiction (fun t => c1229 h _x7 h7 _x9 h2 t h3)
  have h9 : p 1 2 := Classical.byContradiction (fun t => c325 h _x7 h7 _x9 t h5 h3)
  exact c2052 h h4 h9 h6 _x21 _x26 h8
theorem c5649 (_x14 : p 2 3) (_x7 : ¬ p 0 7) (_x4 : p 0 4) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 3 6 := fun t => c5648 h t _x7 _x4 _x9 _x26 _x27
  have h1 : p 1 4 := Classical.byContradiction (fun t => c5632 h t h0 _x7 _x4 _x9 _x26 _x27)
  have h2 : ¬ p 1 6 := fun t => c5640 h t _x7 _x4 _x9 _x26 _x27
  have h3 : p 2 7 := Classical.byContradiction (fun t => c5630 h t _x4 _x9 _x26 _x27)
  have h4 : ¬ p 1 5 := fun t => c3592 h t _x9 _x26 _x27
  have h5 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h6 : ¬ p 0 3 := fun t => c5643 h _x14 t h2 _x7 h3 _x4 h4 _x26 _x27
  have h7 : p 4 6 := Classical.byContradiction (fun t => c1321 h _x7 h6 _x9 h2 t h5)
  have h8 : ¬ p 0 2 := fun t => c1920 h _x4 t h3 _x27 _x26 h7
  have h9 : ¬ p 1 2 := fun t => c2448 h h1 t h3 _x27 _x26 h7
  have h10 : ¬ p 3 4 := fun t => c2570 h h3 _x14 t h7 _x26 _x27
  exact c289 h _x7 h8 h9 _x9 h10 h5
theorem c5650 (_x3 : ¬ p 0 3) (_x7 : ¬ p 0 7) (_x4 : p 0 4) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 2 3 := fun t => c5649 h t _x7 _x4 _x9 _x26 _x27
  have h1 : ¬ p 3 6 := fun t => c5648 h t _x7 _x4 _x9 _x26 _x27
  have h2 : p 1 4 := Classical.byContradiction (fun t => c5632 h t h1 _x7 _x4 _x9 _x26 _x27)
  have h3 : ¬ p 1 6 := fun t => c5640 h t _x7 _x4 _x9 _x26 _x27
  have h4 : p 2 7 := Classical.byContradiction (fun t => c5630 h t _x4 _x9 _x26 _x27)
  have h5 : ¬ p 1 5 := fun t => c3592 h t _x9 _x26 _x27
  have h6 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h7 : p 4 6 := Classical.byContradiction (fun t => c1321 h _x7 _x3 _x9 h3 t h6)
  have h8 : ¬ p 0 2 := fun t => c1920 h _x4 t h4 _x27 _x26 h7
  have h9 : p 2 5 := Classical.byContradiction (fun t => c431 h _x3 h8 t h5 h3 h1)
  have h10 : p 1 7 := Classical.byContradiction (fun t => c629 h _x7 h8 h0 h1 h3 t)
  exact c2462 h h10 h2 h7 _x26 h9 h4
theorem c5651 (_x8 : ¬ p 1 2) (_x3 : p 0 3) (_x21 : ¬ p 3 6) (_x12 : ¬ p 1 6) (_x7 : ¬ p 0 7) (_x4 : p 0 4) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h1 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h2 : p 4 6 := Classical.byContradiction (fun t => c937 h _x7 h0 _x8 _x12 t h1)
  have h3 : p 3 7 := Classical.byContradiction (fun t => c625 h _x7 h0 _x8 _x12 _x21 t)
  exact c1992 h _x4 _x3 h3 _x27 _x26 h2
theorem c5652 (_x7 : ¬ p 0 7) (_x4 : p 0 4) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 2 7 := Classical.byContradiction (fun t => c5630 h t _x4 _x9 _x26 _x27)
  have h1 : ¬ p 1 5 := fun t => c3592 h t _x9 _x26 _x27
  have h2 : ¬ p 1 6 := fun t => c5640 h t _x7 _x4 _x9 _x26 _x27
  have h3 : ¬ p 3 6 := fun t => c5648 h t _x7 _x4 _x9 _x26 _x27
  have h4 : p 1 4 := Classical.byContradiction (fun t => c5632 h t h3 _x7 _x4 _x9 _x26 _x27)
  have h5 : ¬ p 2 3 := fun t => c5649 h t _x7 _x4 _x9 _x26 _x27
  have h6 : p 0 3 := Classical.byContradiction (fun t => c5650 h t _x7 _x4 _x9 _x26 _x27)
  have h7 : ¬ p 0 2 := fun t => c5541 h h6 t
  have h8 : p 0 5 := Classical.byContradiction (fun t => c427 h t h7 h5 h3 h2 h1)
  have h9 : p 1 2 := Classical.byContradiction (fun t => c5651 h t h6 h3 h2 _x7 _x4 _x26 _x27)
  exact c880 h h8 _x4 h4 h9 h0 _x27
theorem c5653 (_x24 : p 4 6) (_x5 : p 0 5) (_x3 : p 0 3) (_x12 : ¬ p 1 6) (_x4 : p 0 4) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 7 := Classical.byContradiction (fun t => c5652 h t _x4 _x9 _x26 _x27)
  have h1 : p 2 7 := Classical.byContradiction (fun t => c5630 h t _x4 _x9 _x26 _x27)
  have h2 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h3 : ¬ p 3 7 := fun t => c1992 h _x4 _x3 t _x27 _x26 _x24
  have h4 : ¬ p 2 4 := fun t => c1952 h h0 _x5 _x26 _x24 t h1
  have h5 : ¬ p 2 6 := fun t => c1932 h _x5 _x4 _x24 t h1 _x27
  exact c2323 h _x12 _x9 h3 h2 h4 h5
theorem c5654 (_x14 : ¬ p 2 3) (_x8 : p 1 2) (_x21 : ¬ p 3 6) (_x3 : p 0 3) (_x12 : ¬ p 1 6) (_x4 : p 0 4) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h1 : p 2 7 := Classical.byContradiction (fun t => c5630 h t _x4 _x9 _x26 _x27)
  have h2 : ¬ p 1 5 := fun t => c3592 h t _x9 _x26 _x27
  have h3 : p 0 5 := Classical.byContradiction (fun t => c427 h t h0 _x14 _x21 _x12 h2)
  have h4 : ¬ p 1 4 := fun t => c880 h h3 _x4 t _x8 h1 _x27
  have h5 : ¬ p 4 6 := fun t => c5653 h t h3 _x3 _x12 _x4 _x9 _x26 _x27
  have h6 : p 0 1 := Classical.byContradiction (fun t => c155 h h0 t h4 h5 _x21 _x14)
  have h7 : p 0 6 := Classical.byContradiction (fun t => c181 h t h0 _x14 _x9 h4 h5)
  exact c988 h h7 h6 _x8 h1 _x27 _x26
theorem c5655 (_x14 : p 2 3) (_x21 : ¬ p 3 6) (_x3 : p 0 3) (_x12 : ¬ p 1 6) (_x4 : p 0 4) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h1 : p 0 7 := Classical.byContradiction (fun t => c5652 h t _x4 _x9 _x26 _x27)
  have h2 : p 2 7 := Classical.byContradiction (fun t => c5630 h t _x4 _x9 _x26 _x27)
  have h3 : ¬ p 1 5 := fun t => c3592 h t _x9 _x26 _x27
  have h4 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h5 : ¬ p 2 6 := fun t => c1850 h h1 _x3 _x14 t _x26 _x27
  have h6 : ¬ p 4 5 := fun t => c1692 h _x4 _x3 _x14 h2 _x27 t
  have h7 : p 0 5 := Classical.byContradiction (fun t => c441 h t h0 h5 _x21 _x9 h3)
  have h8 : p 2 4 := Classical.byContradiction (fun t => c2117 h h3 _x9 _x21 h5 t h6)
  have h9 : p 3 7 := Classical.byContradiction (fun t => c2547 h _x12 h3 h6 h4 t _x21)
  exact c1720 h h7 _x4 h8 _x14 h9 _x27
theorem c5656 (_x21 : ¬ p 3 6) (_x3 : p 0 3) (_x12 : ¬ p 1 6) (_x4 : p 0 4) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h1 : p 2 7 := Classical.byContradiction (fun t => c5630 h t _x4 _x9 _x26 _x27)
  have h2 : ¬ p 1 5 := fun t => c3592 h t _x9 _x26 _x27
  have h3 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h4 : ¬ p 2 3 := fun t => c5655 h t _x21 _x3 _x12 _x4 _x9 _x26 _x27
  have h5 : p 0 5 := Classical.byContradiction (fun t => c427 h t h0 h4 _x21 _x12 h2)
  have h6 : ¬ p 1 2 := fun t => c5654 h h4 t _x21 _x3 _x12 _x4 _x9 _x26 _x27
  have h7 : ¬ p 4 6 := fun t => c5653 h t h5 _x3 _x12 _x4 _x9 _x26 _x27
  have h8 : p 3 7 := Classical.byContradiction (fun t => c2283 h _x12 h6 h4 t h3 h7)
  have h9 : p 4 5 := Classical.byContradiction (fun t => c2049 h h2 h6 h4 _x21 h7 t)
  have h10 : ¬ p 2 5 := fun t => c1712 h _x4 _x3 h8 h1 t h9
  have h11 : ¬ p 2 4 := fun t => c1710 h h5 _x3 h8 h1 t h9
  exact c2121 h h2 _x9 _x21 h7 h11 h10
theorem c5657 (_x14 : ¬ p 2 3) (_x19 : ¬ p 3 4) (_x16 : ¬ p 2 5) (_x21 : p 3 6) (_x3 : p 0 3) (_x12 : ¬ p 1 6) (_x7 : p 0 7) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h1 : ¬ p 1 5 := fun t => c3592 h t _x9 _x26 _x27
  have h2 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h3 : p 1 7 := Classical.byContradiction (fun t => c2269 h t h1 _x16 _x14 _x19 h2)
  have h4 : p 4 6 := Classical.byContradiction (fun t => c2149 h _x12 h1 _x16 _x14 _x19 t)
  have h5 : ¬ p 0 1 := fun t => c1392 h _x3 t h3 _x27 _x26 _x21
  have h6 : ¬ p 4 5 := fun t => c1978 h _x7 _x3 _x21 h4 t _x27
  exact c19 h h0 h5 _x9 _x19 h6 _x16
theorem c5658 (_x3 : p 0 3) (_x12 : ¬ p 1 6) (_x4 : p 0 4) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 7 := Classical.byContradiction (fun t => c5652 h t _x4 _x9 _x26 _x27)
  have h1 : p 2 7 := Classical.byContradiction (fun t => c5630 h t _x4 _x9 _x26 _x27)
  have h2 : ¬ p 1 5 := fun t => c3592 h t _x9 _x26 _x27
  have h3 : p 3 6 := Classical.byContradiction (fun t => c5656 h t _x3 _x12 _x4 _x9 _x26 _x27)
  have h4 : ¬ p 2 5 := fun t => c1862 h h0 _x3 h3 _x26 t h1
  have h5 : ¬ p 3 4 := fun t => c1994 h h0 _x4 t h3 _x26 _x27
  have h6 : p 2 3 := Classical.byContradiction (fun t => c5657 h t h5 h4 h3 _x3 _x12 h0 _x9 _x26 _x27)
  have h7 : ¬ p 2 6 := fun t => c1850 h h0 _x3 h6 t _x26 _x27
  have h8 : ¬ p 4 6 := fun t => c1808 h h0 _x4 t h3 h6 h1
  exact c2107 h h2 _x9 h5 h8 h7 h4
theorem c5659 (_x14 : p 2 3) (_x19 : ¬ p 3 4) (_x21 : p 3 6) (_x3 : ¬ p 0 3) (_x12 : ¬ p 1 6) (_x7 : p 0 7) (_x18 : p 2 7) (_x4 : p 0 4) (_x11 : ¬ p 1 5) (_x26 : p 5 6) : False := by
  have h0 : ¬ p 0 5 := fun t => c1880 h _x7 t _x26 _x21 _x14 _x18
  have h1 : ¬ p 4 6 := fun t => c1808 h _x7 _x4 t _x21 _x14 _x18
  exact c1123 h h0 _x3 _x19 h1 _x12 _x11
theorem c5660 (_x17 : ¬ p 2 6) (_x24 : ¬ p 4 6) (_x14 : ¬ p 2 3) (_x19 : ¬ p 3 4) (_x21 : p 3 6) (_x12 : ¬ p 1 6) (_x7 : p 0 7) (_x4 : p 0 4) (_x11 : ¬ p 1 5) (_x9 : ¬ p 1 3) (_x25 : ¬ p 4 7) (_x26 : p 5 6) : False := by
  have h0 : p 2 5 := Classical.byContradiction (fun t => c2149 h _x12 _x11 t _x14 _x19 _x24)
  have h1 : p 1 7 := Classical.byContradiction (fun t => c2341 h t _x12 _x17 _x14 _x19 _x25)
  have h2 : p 4 5 := Classical.byContradiction (fun t => c2159 h _x12 _x11 t _x19 _x14 _x17)
  have h3 : ¬ p 1 2 := fun t => c896 h _x7 _x4 h2 h0 t h1
  have h4 : ¬ p 3 7 := fun t => c1998 h _x7 _x4 h2 _x26 _x21 t
  exact c2295 h _x9 h3 _x17 _x24 _x25 h4
theorem c5661 (_x24 : ¬ p 4 6) (_x19 : ¬ p 3 4) (_x21 : p 3 6) (_x3 : ¬ p 0 3) (_x12 : ¬ p 1 6) (_x7 : p 0 7) (_x18 : p 2 7) (_x4 : p 0 4) (_x11 : ¬ p 1 5) (_x9 : ¬ p 1 3) (_x25 : ¬ p 4 7) (_x26 : p 5 6) : False := by
  have h0 : ¬ p 2 3 := fun t => c5659 h t _x19 _x21 _x3 _x12 _x7 _x18 _x4 _x11 _x26
  have h1 : p 2 5 := Classical.byContradiction (fun t => c2149 h _x12 _x11 t h0 _x19 _x24)
  have h2 : p 0 5 := Classical.byContradiction (fun t => c1123 h t _x3 _x19 _x24 _x12 _x11)
  have h3 : p 2 6 := Classical.byContradiction (fun t => c5660 h t _x24 h0 _x19 _x21 _x12 _x7 _x4 _x11 _x9 _x25 _x26)
  have h4 : ¬ p 3 5 := fun t => c1874 h _x7 h2 t _x21 h3 _x18
  have h5 : ¬ p 3 7 := fun t => c1870 h _x7 h2 h1 h3 _x21 t
  exact c2543 h _x12 _x11 h4 h5 _x25 _x24
theorem c5662 (_x21 : p 3 6) (_x12 : ¬ p 1 6) (_x4 : p 0 4) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 3 := fun t => c5658 h t _x12 _x4 _x9 _x26 _x27
  have h1 : p 0 7 := Classical.byContradiction (fun t => c5652 h t _x4 _x9 _x26 _x27)
  have h2 : p 2 7 := Classical.byContradiction (fun t => c5630 h t _x4 _x9 _x26 _x27)
  have h3 : ¬ p 1 5 := fun t => c3592 h t _x9 _x26 _x27
  have h4 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h5 : ¬ p 3 4 := fun t => c1994 h h1 _x4 t _x21 _x26 _x27
  have h6 : ¬ p 2 3 := fun t => c5659 h t h5 _x21 h0 _x12 h1 h2 _x4 h3 _x26
  have h7 : p 4 6 := Classical.byContradiction (fun t => c5661 h t h5 _x21 h0 _x12 h1 h2 _x4 h3 _x9 h4 _x26)
  have h8 : ¬ p 0 2 := fun t => c1920 h _x4 t h2 _x27 _x26 h7
  have h9 : ¬ p 3 5 := fun t => c2002 h h1 _x4 h7 _x21 t _x27
  have h10 : ¬ p 2 5 := fun t => c1934 h h1 _x4 h7 _x26 t h2
  have h11 : p 0 6 := Classical.byContradiction (fun t => c425 h t h8 h6 h9 h3 _x12)
  have h12 : p 1 4 := Classical.byContradiction (fun t => c79 h h0 h8 h10 h3 t h5)
  have h13 : p 1 7 := Classical.byContradiction (fun t => c2269 h t h3 h10 h6 h5 h4)
  exact c1468 h h11 _x4 h12 h13 _x27 _x26
theorem c5663 (_x24 : p 4 6) (_x21 : ¬ p 3 6) (_x3 : ¬ p 0 3) (_x12 : ¬ p 1 6) (_x7 : p 0 7) (_x18 : p 2 7) (_x4 : p 0 4) (_x11 : ¬ p 1 5) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 2 := fun t => c1920 h _x4 t _x18 _x27 _x26 _x24
  have h1 : ¬ p 2 5 := fun t => c1934 h _x7 _x4 _x24 _x26 t _x18
  exact c431 h _x3 h0 h1 _x11 _x12 _x21
theorem c5664 (_x16 : ¬ p 2 5) (_x14 : ¬ p 2 3) (_x12 : ¬ p 1 6) (_x4 : p 0 4) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 1 5 := fun t => c3592 h t _x9 _x26 _x27
  have h1 : p 2 7 := Classical.byContradiction (fun t => c5630 h t _x4 _x9 _x26 _x27)
  have h2 : p 0 7 := Classical.byContradiction (fun t => c5652 h t _x4 _x9 _x26 _x27)
  have h3 : ¬ p 0 3 := fun t => c5658 h t _x12 _x4 _x9 _x26 _x27
  have h4 : ¬ p 3 6 := fun t => c5662 h t _x12 _x4 _x9 _x26 _x27
  have h5 : ¬ p 4 6 := fun t => c5663 h t h4 h3 _x12 h2 h1 _x4 h0 _x26 _x27
  have h6 : p 2 4 := Classical.byContradiction (fun t => c2121 h h0 _x9 h4 h5 t _x16)
  have h7 : p 0 6 := Classical.byContradiction (fun t => c457 h t h3 _x14 _x16 h0 _x12)
  exact c1924 h h7 _x4 h6 h1 _x27 _x26
theorem c5665 (_x15 : ¬ p 2 4) (_x16 : p 2 5) (_x14 : ¬ p 2 3) (_x24 : ¬ p 4 6) (_x21 : ¬ p 3 6) (_x3 : ¬ p 0 3) (_x12 : ¬ p 1 6) (_x18 : p 2 7) (_x4 : p 0 4) (_x11 : ¬ p 1 5) (_x25 : ¬ p 4 7) : False := by
  have h0 : p 4 5 := Classical.byContradiction (fun t => c2157 h _x12 _x11 t _x15 _x14 _x21)
  have h1 : p 1 7 := Classical.byContradiction (fun t => c2345 h t _x12 _x21 _x14 _x15 _x25)
  have h2 : p 0 1 := Classical.byContradiction (fun t => c165 h _x3 t _x12 _x24 _x15 _x14)
  exact c832 h _x4 h2 h1 _x18 _x16 h0
theorem c5666 (_x14 : ¬ p 2 3) (_x12 : ¬ p 1 6) (_x4 : p 0 4) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 1 5 := fun t => c3592 h t _x9 _x26 _x27
  have h1 : p 2 7 := Classical.byContradiction (fun t => c5630 h t _x4 _x9 _x26 _x27)
  have h2 : p 0 7 := Classical.byContradiction (fun t => c5652 h t _x4 _x9 _x26 _x27)
  have h3 : ¬ p 0 3 := fun t => c5658 h t _x12 _x4 _x9 _x26 _x27
  have h4 : ¬ p 3 6 := fun t => c5662 h t _x12 _x4 _x9 _x26 _x27
  have h5 : ¬ p 4 6 := fun t => c5663 h t h4 h3 _x12 h2 h1 _x4 h0 _x26 _x27
  have h6 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h7 : p 2 5 := Classical.byContradiction (fun t => c5664 h t _x14 _x12 _x4 _x9 _x26 _x27)
  have h8 : p 2 4 := Classical.byContradiction (fun t => c5665 h t h7 _x14 h5 h4 h3 _x12 h1 _x4 h0 h6)
  have h9 : ¬ p 2 6 := fun t => c1922 h h2 _x4 h8 t _x26 _x27
  have h10 : p 0 5 := Classical.byContradiction (fun t => c459 h t h3 _x14 h9 _x12 h0)
  have h11 : p 4 5 := Classical.byContradiction (fun t => c2097 h h0 _x9 _x14 h9 h5 t)
  have h12 : p 1 7 := Classical.byContradiction (fun t => c2305 h t _x9 _x14 h9 h5 h6)
  have h13 : ¬ p 0 1 := fun t => c832 h _x4 t h12 h1 h7 h11
  have h14 : ¬ p 1 4 := fun t => c884 h h10 _x4 t h12 h1 h7
  exact c153 h h3 h13 h14 h5 h9 _x14
theorem c5668 (_x20 : ¬ p 3 5) (_x15 : ¬ p 2 4) (_x5 : p 0 5) (_x19 : ¬ p 3 4) (_x14 : p 2 3) (_x24 : ¬ p 4 6) (_x12 : ¬ p 1 6) (_x7 : p 0 7) (_x11 : ¬ p 1 5) (_x25 : ¬ p 4 7) (_x26 : p 5 6) : False := by
  have h0 : p 3 7 := Classical.byContradiction (fun t => c2543 h _x12 _x11 _x20 t _x25 _x24)
  have h1 : p 2 6 := Classical.byContradiction (fun t => c2155 h _x12 _x11 _x20 _x19 _x15 t)
  exact c1878 h _x7 _x5 _x26 h1 _x14 h0
theorem c5669 (_x20 : p 3 5) (_x14 : p 2 3) (_x24 : ¬ p 4 6) (_x3 : ¬ p 0 3) (_x7 : p 0 7) (_x18 : p 2 7) (_x4 : p 0 4) (_x11 : ¬ p 1 5) (_x9 : ¬ p 1 3) (_x26 : p 5 6) : False := by
  have h0 : ¬ p 4 5 := fun t => c1736 h _x7 _x4 t _x20 _x14 _x18
  have h1 : ¬ p 0 6 := fun t => c1896 h _x7 t _x26 _x20 _x14 _x18
  exact c1109 h h1 _x3 _x9 _x11 h0 _x24
theorem c5670 (_x15 : ¬ p 2 4) (_x12 : ¬ p 1 6) (_x4 : p 0 4) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 1 5 := fun t => c3592 h t _x9 _x26 _x27
  have h1 : p 2 7 := Classical.byContradiction (fun t => c5630 h t _x4 _x9 _x26 _x27)
  have h2 : p 0 7 := Classical.byContradiction (fun t => c5652 h t _x4 _x9 _x26 _x27)
  have h3 : ¬ p 0 3 := fun t => c5658 h t _x12 _x4 _x9 _x26 _x27
  have h4 : ¬ p 3 6 := fun t => c5662 h t _x12 _x4 _x9 _x26 _x27
  have h5 : ¬ p 4 6 := fun t => c5663 h t h4 h3 _x12 h2 h1 _x4 h0 _x26 _x27
  have h6 : p 2 3 := Classical.byContradiction (fun t => c5666 h t _x12 _x4 _x9 _x26 _x27)
  have h7 : ¬ p 3 5 := fun t => c5669 h t h6 h5 h3 h2 h1 _x4 h0 _x9 _x26
  have h8 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h9 : p 2 5 := Classical.byContradiction (fun t => c2121 h h0 _x9 h4 h5 _x15 t)
  have h10 : p 0 2 := Classical.byContradiction (fun t => c195 h h3 t _x15 h5 _x12 _x9)
  have h11 : p 1 2 := Classical.byContradiction (fun t => c2061 h h0 t _x15 h5 h4 h7)
  have h12 : ¬ p 3 4 := fun t => c1726 h h2 _x4 t h6 h9 _x27
  have h13 : p 0 5 := Classical.byContradiction (fun t => c3608 h t h11 h5 h12 h3 h10 _x9 _x26 _x27)
  exact c5668 h h7 _x15 h13 h12 h6 h5 _x12 h2 h0 h8 _x26
theorem c5671 (_x12 : ¬ p 1 6) (_x4 : p 0 4) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 7 := Classical.byContradiction (fun t => c5652 h t _x4 _x9 _x26 _x27)
  have h1 : p 2 7 := Classical.byContradiction (fun t => c5630 h t _x4 _x9 _x26 _x27)
  have h2 : ¬ p 1 5 := fun t => c3592 h t _x9 _x26 _x27
  have h3 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h4 : ¬ p 0 3 := fun t => c5658 h t _x12 _x4 _x9 _x26 _x27
  have h5 : ¬ p 3 6 := fun t => c5662 h t _x12 _x4 _x9 _x26 _x27
  have h6 : ¬ p 4 6 := fun t => c5663 h t h5 h4 _x12 h0 h1 _x4 h2 _x26 _x27
  have h7 : p 2 3 := Classical.byContradiction (fun t => c5666 h t _x12 _x4 _x9 _x26 _x27)
  have h8 : ¬ p 3 5 := fun t => c5669 h t h7 h6 h4 h0 h1 _x4 h2 _x9 _x26
  have h9 : p 3 7 := Classical.byContradiction (fun t => c2543 h _x12 h2 h8 t h3 h6)
  have h10 : p 1 7 := Classical.byContradiction (fun t => c2541 h t h2 h8 h5 h6 h3)
  have h11 : p 2 4 := Classical.byContradiction (fun t => c5670 h t _x12 _x4 _x9 _x26 _x27)
  have h12 : ¬ p 2 6 := fun t => c1922 h h0 _x4 h11 t _x26 _x27
  have h13 : ¬ p 0 6 := fun t => c1924 h t _x4 h11 h1 _x27 _x26
  have h14 : ¬ p 0 5 := fun t => c1720 h t _x4 h11 h7 h9 _x27
  have h15 : ¬ p 0 1 := fun t => c282 h _x4 t h10 h9 h7 h11
  have h16 : p 2 5 := Classical.byContradiction (fun t => c377 h h13 h15 _x9 h8 t h12)
  have h17 : p 1 4 := Classical.byContradiction (fun t => c1125 h h13 h4 h8 h2 t h6)
  exact c4653 h h16 h0 h5 h8 h12 _x27 h17 h11 h14 _x4
theorem c5672 (_x24 : ¬ p 4 6) (_x21 : ¬ p 3 6) (_x3 : ¬ p 0 3) (_x10 : ¬ p 1 4) (_x12 : p 1 6) (_x7 : p 0 7) (_x18 : p 2 7) (_x11 : ¬ p 1 5) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h1 : p 0 5 := Classical.byContradiction (fun t => c1137 h t _x3 _x21 _x24 _x10 _x11)
  have h2 : ¬ p 1 2 := fun t => c1038 h _x7 h1 _x26 _x12 t _x18
  have h3 : p 0 2 := Classical.byContradiction (fun t => c175 h _x3 t h2 _x10 _x24 _x21)
  have h4 : ¬ p 0 1 := fun t => c1000 h h3 t _x12 _x26 _x27 _x18
  have h5 : ¬ p 1 7 := fun t => c1026 h h1 h3 _x18 t _x12 _x26
  exact c1319 h _x3 h4 h5 h0 _x24 _x21
theorem c5673 (_x21 : ¬ p 3 6) (_x3 : ¬ p 0 3) (_x4 : p 0 4) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 7 := Classical.byContradiction (fun t => c5652 h t _x4 _x9 _x26 _x27)
  have h1 : p 1 6 := Classical.byContradiction (fun t => c5671 h t _x4 _x9 _x26 _x27)
  have h2 : ¬ p 1 4 := fun t => c1466 h h0 _x4 t h1 _x26 _x27
  have h3 : p 2 7 := Classical.byContradiction (fun t => c5630 h t _x4 _x9 _x26 _x27)
  have h4 : ¬ p 1 5 := fun t => c3592 h t _x9 _x26 _x27
  have h5 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h6 : p 4 6 := Classical.byContradiction (fun t => c5672 h t _x21 _x3 h2 h1 h0 h3 h4 _x26 _x27)
  have h7 : ¬ p 0 2 := fun t => c1920 h _x4 t h3 _x27 _x26 h6
  have h8 : ¬ p 1 2 := fun t => c966 h h0 _x4 h6 h1 t h3
  have h9 : ¬ p 2 5 := fun t => c1934 h h0 _x4 h6 _x26 t h3
  have h10 : p 3 7 := Classical.byContradiction (fun t => c295 h _x3 h7 h8 h2 h5 t)
  have h11 : p 3 4 := Classical.byContradiction (fun t => c79 h _x3 h7 h9 h4 h2 t)
  have h12 : p 0 6 := Classical.byContradiction (fun t => c429 h t h7 h9 h4 _x9 _x21)
  exact c1996 h h12 _x4 h11 h10 _x27 _x26
theorem c5674 (_x24 : p 4 6) (_x19 : ¬ p 3 4) (_x3 : ¬ p 0 3) (_x10 : ¬ p 1 4) (_x7 : p 0 7) (_x18 : p 2 7) (_x4 : p 0 4) (_x11 : ¬ p 1 5) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 2 := fun t => c1920 h _x4 t _x18 _x27 _x26 _x24
  have h1 : ¬ p 2 5 := fun t => c1934 h _x7 _x4 _x24 _x26 t _x18
  exact c79 h _x3 h0 h1 _x11 _x10 _x19
theorem c5675 (_x2 : ¬ p 0 2) (_x3 : ¬ p 0 3) (_x4 : p 0 4) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 1 5 := fun t => c3592 h t _x9 _x26 _x27
  have h1 : p 2 7 := Classical.byContradiction (fun t => c5630 h t _x4 _x9 _x26 _x27)
  have h2 : p 0 7 := Classical.byContradiction (fun t => c5652 h t _x4 _x9 _x26 _x27)
  have h3 : p 1 6 := Classical.byContradiction (fun t => c5671 h t _x4 _x9 _x26 _x27)
  have h4 : ¬ p 1 4 := fun t => c1466 h h2 _x4 t h3 _x26 _x27
  have h5 : p 3 6 := Classical.byContradiction (fun t => c5673 h t _x3 _x4 _x9 _x26 _x27)
  have h6 : ¬ p 3 4 := fun t => c1994 h h2 _x4 t h5 _x26 _x27
  have h7 : ¬ p 4 6 := fun t => c5674 h t h6 _x3 h4 h2 h1 _x4 h0 _x26 _x27
  have h8 : p 2 6 := Classical.byContradiction (fun t => c203 h _x3 _x2 t h7 h4 _x9)
  have h9 : ¬ p 4 5 := fun t => c1926 h h2 _x4 t _x26 h8 h1
  have h10 : ¬ p 2 4 := fun t => c1922 h h2 _x4 t h8 _x26 _x27
  exact c75 h _x3 _x2 h10 h9 h0 _x9
theorem c5676 (_x3 : ¬ p 0 3) (_x4 : p 0 4) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 7 := Classical.byContradiction (fun t => c5652 h t _x4 _x9 _x26 _x27)
  have h1 : p 1 6 := Classical.byContradiction (fun t => c5671 h t _x4 _x9 _x26 _x27)
  have h2 : ¬ p 1 4 := fun t => c1466 h h0 _x4 t h1 _x26 _x27
  have h3 : p 2 7 := Classical.byContradiction (fun t => c5630 h t _x4 _x9 _x26 _x27)
  have h4 : ¬ p 1 5 := fun t => c3592 h t _x9 _x26 _x27
  have h5 : p 3 6 := Classical.byContradiction (fun t => c5673 h t _x3 _x4 _x9 _x26 _x27)
  have h6 : ¬ p 3 4 := fun t => c1994 h h0 _x4 t h5 _x26 _x27
  have h7 : ¬ p 4 6 := fun t => c5674 h t h6 _x3 h2 h0 h3 _x4 h4 _x26 _x27
  have h8 : p 0 2 := Classical.byContradiction (fun t => c5675 h t _x3 _x4 _x9 _x26 _x27)
  have h9 : ¬ p 0 1 := fun t => c1000 h h8 t h1 _x26 _x27 h3
  have h10 : ¬ p 1 2 := fun t => c1010 h h0 h8 t h1 _x26 _x27
  have h11 : ¬ p 2 3 := fun t => c1826 h h0 h8 t h5 _x26 _x27
  have h12 : p 0 6 := Classical.byContradiction (fun t => c121 h t h9 h10 h11 h6 h7)
  have h13 : p 2 6 := Classical.byContradiction (fun t => c131 h _x3 h9 h10 t h7 h6)
  have h14 : ¬ p 2 4 := fun t => c1924 h h12 _x4 t h3 _x27 _x26
  have h15 : ¬ p 4 5 := fun t => c1926 h h0 _x4 t _x26 h13 h3
  exact c45 h _x3 h9 h4 h15 h14 h11
theorem c5677 (_x17 : p 2 6) (_x4 : p 0 4) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 3 := Classical.byContradiction (fun t => c5676 h t _x4 _x9 _x26 _x27)
  have h1 : ¬ p 0 2 := fun t => c5541 h h0 t
  have h2 : p 0 7 := Classical.byContradiction (fun t => c5652 h t _x4 _x9 _x26 _x27)
  have h3 : p 1 6 := Classical.byContradiction (fun t => c5671 h t _x4 _x9 _x26 _x27)
  have h4 : ¬ p 1 4 := fun t => c1466 h h2 _x4 t h3 _x26 _x27
  have h5 : p 2 7 := Classical.byContradiction (fun t => c5630 h t _x4 _x9 _x26 _x27)
  have h6 : ¬ p 4 5 := fun t => c1926 h h2 _x4 t _x26 _x17 h5
  have h7 : ¬ p 2 3 := fun t => c1850 h h2 h0 t _x17 _x26 _x27
  have h8 : ¬ p 3 5 := fun t => c1854 h h2 h0 t _x26 _x17 h5
  have h9 : p 0 1 := Classical.byContradiction (fun t => c35 h h1 t h4 h6 h8 h7)
  have h10 : p 0 5 := Classical.byContradiction (fun t => c61 h t h1 h7 _x9 h4 h6)
  exact c996 h h10 h9 h3 _x17 h5 _x27
theorem c5678 (_x24 : ¬ p 4 6) (_x4 : p 0 4) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 2 6 := fun t => c5677 h t _x4 _x9 _x26 _x27
  have h1 : p 0 3 := Classical.byContradiction (fun t => c5676 h t _x4 _x9 _x26 _x27)
  have h2 : ¬ p 0 2 := fun t => c5541 h h1 t
  have h3 : p 0 7 := Classical.byContradiction (fun t => c5652 h t _x4 _x9 _x26 _x27)
  have h4 : p 1 6 := Classical.byContradiction (fun t => c5671 h t _x4 _x9 _x26 _x27)
  have h5 : ¬ p 1 4 := fun t => c1466 h h3 _x4 t h4 _x26 _x27
  have h6 : p 2 7 := Classical.byContradiction (fun t => c5630 h t _x4 _x9 _x26 _x27)
  have h7 : ¬ p 1 5 := fun t => c3592 h t _x9 _x26 _x27
  have h8 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h9 : p 0 5 := Classical.byContradiction (fun t => c753 h t h2 h0 _x24 h5 h7)
  have h10 : ¬ p 1 2 := fun t => c1038 h h3 h9 _x26 h4 t h6
  have h11 : p 3 7 := Classical.byContradiction (fun t => c2295 h _x9 h10 h0 _x24 h8 t)
  have h12 : ¬ p 0 1 := fun t => c1384 h h1 t h4 _x26 _x27 h11
  have h13 : ¬ p 1 7 := fun t => c1410 h h9 h1 h11 t h4 _x26
  exact c935 h h2 h12 h13 h8 _x24 h0
theorem c5679 (_x4 : p 0 4) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h1 : p 2 7 := Classical.byContradiction (fun t => c5630 h t _x4 _x9 _x26 _x27)
  have h2 : p 0 7 := Classical.byContradiction (fun t => c5652 h t _x4 _x9 _x26 _x27)
  have h3 : p 1 6 := Classical.byContradiction (fun t => c5671 h t _x4 _x9 _x26 _x27)
  have h4 : ¬ p 1 4 := fun t => c1466 h h2 _x4 t h3 _x26 _x27
  have h5 : p 0 3 := Classical.byContradiction (fun t => c5676 h t _x4 _x9 _x26 _x27)
  have h6 : ¬ p 2 6 := fun t => c5677 h t _x4 _x9 _x26 _x27
  have h7 : p 4 6 := Classical.byContradiction (fun t => c5678 h t _x4 _x9 _x26 _x27)
  have h8 : ¬ p 3 7 := fun t => c1992 h _x4 h5 t _x27 _x26 h7
  have h9 : ¬ p 1 2 := fun t => c966 h h2 _x4 h7 h3 t h1
  have h10 : ¬ p 2 5 := fun t => c1934 h h2 _x4 h7 _x26 t h1
  have h11 : p 3 6 := Classical.byContradiction (fun t => c2291 h h4 h9 h6 t h8 h0)
  have h12 : p 4 5 := Classical.byContradiction (fun t => c2191 h _x9 h9 h10 t h0 h8)
  exact c1978 h h2 h5 h11 h7 h12 _x27
theorem c5680 (_x16 : ¬ p 2 5) (_x10 : ¬ p 1 4) (_x7 : p 0 7) (_x3 : p 0 3) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h1 : ¬ p 0 4 := fun t => c5679 h t _x9 _x26 _x27
  have h2 : ¬ p 1 5 := fun t => c3592 h t _x9 _x26 _x27
  have h3 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h4 : p 3 4 := Classical.byContradiction (fun t => c77 h h1 h0 _x16 h2 _x9 t)
  have h5 : p 3 5 := Classical.byContradiction (fun t => c81 h h1 h0 _x16 t _x9 _x10)
  have h6 : p 1 7 := Classical.byContradiction (fun t => c863 h h1 h0 _x16 h2 t h3)
  have h7 : ¬ p 4 6 := fun t => c1970 h _x7 _x3 h4 t _x26 _x27
  have h8 : ¬ p 1 6 := fun t => c1398 h _x7 _x3 h5 _x26 t h6
  exact c743 h h1 h0 _x16 h2 h8 h7
theorem c5681 (_x10 : ¬ p 1 4) (_x18 : p 2 7) (_x7 : p 0 7) (_x3 : p 0 3) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h1 : ¬ p 0 4 := fun t => c5679 h t _x9 _x26 _x27
  have h2 : ¬ p 1 5 := fun t => c3592 h t _x9 _x26 _x27
  have h3 : p 2 5 := Classical.byContradiction (fun t => c5680 h t _x10 _x7 _x3 _x9 _x26 _x27)
  have h4 : ¬ p 3 6 := fun t => c1862 h _x7 _x3 t _x26 h3 _x18
  have h5 : p 2 6 := Classical.byContradiction (fun t => c201 h h1 h0 t h4 _x9 _x10)
  have h6 : ¬ p 2 3 := fun t => c1850 h _x7 _x3 t h5 _x26 _x27
  have h7 : ¬ p 3 5 := fun t => c1854 h _x7 _x3 t _x26 h5 _x18
  exact c67 h h1 h0 h6 h7 h2 _x10
theorem c5682 (_x17 : p 2 6) (_x18 : p 2 7) (_x7 : p 0 7) (_x3 : p 0 3) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 1 4 := Classical.byContradiction (fun t => c5681 h t _x18 _x7 _x3 _x9 _x26 _x27)
  have h1 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h2 : ¬ p 0 4 := fun t => c5679 h t _x9 _x26 _x27
  have h3 : ¬ p 1 5 := fun t => c3592 h t _x9 _x26 _x27
  have h4 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h5 : ¬ p 2 3 := fun t => c1850 h _x7 _x3 t _x17 _x26 _x27
  have h6 : p 4 5 := Classical.byContradiction (fun t => c63 h h2 h1 h5 _x9 h3 t)
  have h7 : p 1 7 := Classical.byContradiction (fun t => c303 h h2 h1 h5 _x9 t h4)
  exact c2454 h h7 h0 h6 _x26 _x17 _x18
theorem c5683 (_x20 : ¬ p 3 5) (_x16 : p 2 5) (_x21 : ¬ p 3 6) (_x17 : ¬ p 2 6) (_x10 : p 1 4) (_x18 : p 2 7) (_x7 : p 0 7) (_x2 : ¬ p 0 2) (_x4 : ¬ p 0 4) (_x11 : ¬ p 1 5) : False := by
  have h0 : p 0 1 := Classical.byContradiction (fun t => c391 h _x2 t _x11 _x20 _x21 _x17)
  have h1 : p 4 5 := Classical.byContradiction (fun t => c1551 h _x4 _x2 _x17 _x21 _x20 t)
  exact c810 h _x7 h0 _x10 h1 _x16 _x18
theorem c5684 (_x16 : p 2 5) (_x21 : ¬ p 3 6) (_x17 : ¬ p 2 6) (_x10 : p 1 4) (_x18 : p 2 7) (_x7 : p 0 7) (_x3 : p 0 3) (_x4 : ¬ p 0 4) (_x11 : ¬ p 1 5) (_x9 : ¬ p 1 3) (_x25 : ¬ p 4 7) (_x26 : p 5 6) : False := by
  have h0 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h1 : p 3 7 := Classical.byContradiction (fun t => c1763 h _x4 h0 _x17 _x21 t _x25)
  have h2 : ¬ p 0 6 := fun t => c1864 h t _x3 h1 _x18 _x16 _x26
  have h3 : p 3 5 := Classical.byContradiction (fun t => c5683 h t _x16 _x21 _x17 _x10 _x18 _x7 h0 _x4 _x11)
  have h4 : p 4 5 := Classical.byContradiction (fun t => c1157 h h2 _x4 t _x11 _x9 _x21)
  have h5 : p 1 7 := Classical.byContradiction (fun t => c1353 h h2 _x4 _x25 t _x9 _x21)
  exact c1250 h _x7 _x3 h3 h4 _x10 h5
theorem c5685 (_x21 : ¬ p 3 6) (_x18 : p 2 7) (_x7 : p 0 7) (_x3 : p 0 3) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 2 6 := fun t => c5682 h t _x18 _x7 _x3 _x9 _x26 _x27
  have h1 : p 1 4 := Classical.byContradiction (fun t => c5681 h t _x18 _x7 _x3 _x9 _x26 _x27)
  have h2 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h3 : ¬ p 0 4 := fun t => c5679 h t _x9 _x26 _x27
  have h4 : ¬ p 1 5 := fun t => c3592 h t _x9 _x26 _x27
  have h5 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h6 : p 0 5 := Classical.byContradiction (fun t => c441 h t h2 h0 _x21 _x9 h4)
  have h7 : ¬ p 2 5 := fun t => c5684 h t _x21 h0 h1 _x18 _x7 _x3 h3 h4 _x9 h5 _x26
  have h8 : p 3 4 := Classical.byContradiction (fun t => c77 h h3 h2 h7 h4 _x9 t)
  have h9 : p 1 7 := Classical.byContradiction (fun t => c863 h h3 h2 h7 h4 t h5)
  exact c1240 h h6 _x3 h8 h1 h9 _x27
theorem c5686 (_x18 : p 2 7) (_x7 : p 0 7) (_x3 : p 0 3) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h1 : ¬ p 0 4 := fun t => c5679 h t _x9 _x26 _x27
  have h2 : ¬ p 1 5 := fun t => c3592 h t _x9 _x26 _x27
  have h3 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h4 : p 1 4 := Classical.byContradiction (fun t => c5681 h t _x18 _x7 _x3 _x9 _x26 _x27)
  have h5 : p 3 6 := Classical.byContradiction (fun t => c5685 h t _x18 _x7 _x3 _x9 _x26 _x27)
  have h6 : ¬ p 2 5 := fun t => c1862 h _x7 _x3 h5 _x26 t _x18
  have h7 : p 3 4 := Classical.byContradiction (fun t => c77 h h1 h0 h6 h2 _x9 t)
  have h8 : p 1 7 := Classical.byContradiction (fun t => c863 h h1 h0 h6 h2 t h3)
  exact c2522 h h8 h4 h7 h5 _x26 _x27
theorem c5687 (_x16 : ¬ p 2 5) (_x21 : p 3 6) (_x10 : p 1 4) (_x2 : ¬ p 0 2) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 4 := fun t => c5679 h t _x9 _x26 _x27
  have h1 : ¬ p 1 5 := fun t => c3592 h t _x9 _x26 _x27
  have h2 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h3 : p 3 4 := Classical.byContradiction (fun t => c77 h h0 _x2 _x16 h1 _x9 t)
  have h4 : p 1 7 := Classical.byContradiction (fun t => c863 h h0 _x2 _x16 h1 t h2)
  exact c2522 h h4 _x10 h3 _x21 _x26 _x27
theorem c5688 (_x13 : p 1 7) (_x21 : p 3 6) (_x10 : p 1 4) (_x18 : ¬ p 2 7) (_x3 : p 0 3) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h1 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h2 : ¬ p 0 1 := fun t => c1392 h _x3 t _x13 _x27 _x26 _x21
  have h3 : ¬ p 3 4 := fun t => c2522 h _x13 _x10 t _x21 _x26 _x27
  exact c259 h h0 h2 _x9 h3 h1 _x18
theorem c5689 (_x21 : p 3 6) (_x10 : p 1 4) (_x7 : p 0 7) (_x3 : p 0 3) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 2 7 := fun t => c5686 h t _x7 _x3 _x9 _x26 _x27
  have h1 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h2 : ¬ p 0 4 := fun t => c5679 h t _x9 _x26 _x27
  have h3 : ¬ p 1 5 := fun t => c3592 h t _x9 _x26 _x27
  have h4 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h5 : p 2 5 := Classical.byContradiction (fun t => c5687 h t _x21 _x10 h1 _x9 _x26 _x27)
  have h6 : ¬ p 2 6 := fun t => c1858 h _x7 _x3 _x21 t h5 _x27
  have h7 : ¬ p 1 7 := fun t => c5688 h t _x21 _x10 h0 _x3 _x9 _x26 _x27
  have h8 : p 4 5 := Classical.byContradiction (fun t => c871 h h2 h1 h0 h7 h3 t)
  have h9 : p 1 6 := Classical.byContradiction (fun t => c947 h h2 h1 h6 t h7 h4)
  have h10 : p 2 3 := Classical.byContradiction (fun t => c303 h h2 h1 t _x9 h7 h4)
  exact c2142 h h9 _x10 h8 h5 h10 _x21
theorem c5690 (_x13 : ¬ p 1 7) (_x10 : p 1 4) (_x7 : p 0 7) (_x3 : p 0 3) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 3 6 := fun t => c5689 h t _x10 _x7 _x3 _x9 _x26 _x27
  have h1 : ¬ p 2 7 := fun t => c5686 h t _x7 _x3 _x9 _x26 _x27
  have h2 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h3 : ¬ p 0 4 := fun t => c5679 h t _x9 _x26 _x27
  have h4 : ¬ p 1 5 := fun t => c3592 h t _x9 _x26 _x27
  have h5 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h6 : p 4 5 := Classical.byContradiction (fun t => c871 h h3 h2 h1 _x13 h4 t)
  have h7 : p 3 4 := Classical.byContradiction (fun t => c317 h h3 h2 h1 _x13 _x9 t)
  have h8 : p 0 6 := Classical.byContradiction (fun t => c639 h t h2 h1 _x13 _x9 h0)
  have h9 : p 2 3 := Classical.byContradiction (fun t => c303 h h3 h2 t _x9 _x13 h5)
  have h10 : p 2 5 := Classical.byContradiction (fun t => c863 h h3 h2 t h4 _x13 h5)
  have h11 : ¬ p 2 4 := fun t => c1682 h _x7 _x3 h9 t h6 _x27
  have h12 : ¬ p 4 6 := fun t => c1970 h _x7 _x3 h7 t _x26 _x27
  have h13 : ¬ p 1 6 := fun t => c2134 h t _x10 h7 h9 h10 _x26
  have h14 : ¬ p 3 7 := fun t => c2040 h _x7 h8 _x26 h6 h7 t
  exact c2319 h h13 _x9 h14 h1 h11 h12
theorem c5691 (_x6 : ¬ p 0 6) (_x16 : p 2 5) (_x13 : p 1 7) (_x21 : ¬ p 3 6) (_x10 : p 1 4) (_x18 : ¬ p 2 7) (_x2 : ¬ p 0 2) (_x4 : ¬ p 0 4) (_x25 : ¬ p 4 7) (_x27 : p 5 7) : False := by
  have h0 : p 3 4 := Classical.byContradiction (fun t => c1773 h _x6 _x2 _x18 _x25 t _x21)
  have h1 : p 2 3 := Classical.byContradiction (fun t => c1809 h _x6 _x4 _x25 _x18 t _x21)
  exact c2254 h _x13 _x10 h0 h1 _x16 _x27
theorem c5692 (_x16 : p 2 5) (_x13 : p 1 7) (_x21 : ¬ p 3 6) (_x10 : p 1 4) (_x18 : ¬ p 2 7) (_x7 : p 0 7) (_x2 : ¬ p 0 2) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 4 := fun t => c5679 h t _x9 _x26 _x27
  have h1 : ¬ p 1 5 := fun t => c3592 h t _x9 _x26 _x27
  have h2 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h3 : p 0 6 := Classical.byContradiction (fun t => c5691 h t _x16 _x13 _x21 _x10 _x18 _x2 h0 h2 _x27)
  have h4 : ¬ p 1 2 := fun t => c1056 h _x7 h3 _x26 _x16 t _x13
  have h5 : ¬ p 4 5 := fun t => c1512 h _x7 h3 _x26 t _x10 _x13
  have h6 : p 3 7 := Classical.byContradiction (fun t => c291 h h0 _x2 h4 _x9 t h2)
  have h7 : p 2 3 := Classical.byContradiction (fun t => c63 h h0 _x2 t _x9 h1 h5)
  exact c1894 h _x7 h3 _x26 _x16 h7 h6
theorem c5693 (_x10 : p 1 4) (_x7 : p 0 7) (_x3 : p 0 3) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 2 7 := fun t => c5686 h t _x7 _x3 _x9 _x26 _x27
  have h1 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h2 : ¬ p 0 4 := fun t => c5679 h t _x9 _x26 _x27
  have h3 : ¬ p 1 5 := fun t => c3592 h t _x9 _x26 _x27
  have h4 : ¬ p 3 6 := fun t => c5689 h t _x10 _x7 _x3 _x9 _x26 _x27
  have h5 : p 1 7 := Classical.byContradiction (fun t => c5690 h t _x10 _x7 _x3 _x9 _x26 _x27)
  have h6 : ¬ p 2 5 := fun t => c5692 h t h5 h4 _x10 h0 _x7 h1 _x9 _x26 _x27
  have h7 : p 3 4 := Classical.byContradiction (fun t => c77 h h2 h1 h6 h3 _x9 t)
  have h8 : ¬ p 4 6 := fun t => c1970 h _x7 _x3 h7 t _x26 _x27
  have h9 : ¬ p 0 5 := fun t => c1240 h t _x3 h7 _x10 h5 _x27
  exact c1163 h h9 h2 h8 h4 _x9 h3
theorem c5694 (_x21 : ¬ p 3 6) (_x7 : p 0 7) (_x3 : p 0 3) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 2 7 := fun t => c5686 h t _x7 _x3 _x9 _x26 _x27
  have h1 : ¬ p 0 4 := fun t => c5679 h t _x9 _x26 _x27
  have h2 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h3 : ¬ p 1 4 := fun t => c5693 h t _x7 _x3 _x9 _x26 _x27
  have h4 : p 3 7 := Classical.byContradiction (fun t => c321 h h1 h2 h0 t _x9 h3)
  have h5 : p 2 5 := Classical.byContradiction (fun t => c5680 h t h3 _x7 _x3 _x9 _x26 _x27)
  have h6 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h7 : p 2 6 := Classical.byContradiction (fun t => c201 h h1 h2 t _x21 _x9 h3)
  have h8 : ¬ p 2 3 := fun t => c1850 h _x7 _x3 t h7 _x26 _x27
  have h9 : ¬ p 0 6 := fun t => c1868 h t _x3 h4 _x27 h5 h7
  exact c1809 h h9 h1 h6 h0 h8 _x21
theorem c5695 (_x14 : ¬ p 2 3) (_x7 : p 0 7) (_x3 : p 0 3) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 3 6 := Classical.byContradiction (fun t => c5694 h t _x7 _x3 _x9 _x26 _x27)
  have h1 : ¬ p 2 7 := fun t => c5686 h t _x7 _x3 _x9 _x26 _x27
  have h2 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h3 : ¬ p 0 4 := fun t => c5679 h t _x9 _x26 _x27
  have h4 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h5 : p 1 7 := Classical.byContradiction (fun t => c303 h h3 h2 _x14 _x9 t h4)
  have h6 : p 0 1 := Classical.byContradiction (fun t => c255 h h3 t _x9 _x14 h1 h4)
  exact c1392 h _x3 h6 h5 _x27 _x26 h0
theorem c5696 (_x7 : p 0 7) (_x3 : p 0 3) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h1 : ¬ p 0 4 := fun t => c5679 h t _x9 _x26 _x27
  have h2 : ¬ p 1 5 := fun t => c3592 h t _x9 _x26 _x27
  have h3 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h4 : ¬ p 2 7 := fun t => c5686 h t _x7 _x3 _x9 _x26 _x27
  have h5 : ¬ p 1 4 := fun t => c5693 h t _x7 _x3 _x9 _x26 _x27
  have h6 : p 2 5 := Classical.byContradiction (fun t => c5680 h t h5 _x7 _x3 _x9 _x26 _x27)
  have h7 : p 0 5 := Classical.byContradiction (fun t => c873 h t h0 h4 h3 h5 h2)
  have h8 : p 3 6 := Classical.byContradiction (fun t => c5694 h t _x7 _x3 _x9 _x26 _x27)
  have h9 : ¬ p 2 6 := fun t => c1858 h _x7 _x3 h8 t h6 _x27
  have h10 : p 2 3 := Classical.byContradiction (fun t => c5695 h t _x7 _x3 _x9 _x26 _x27)
  have h11 : ¬ p 0 6 := fun t => c1890 h _x7 t h8 h10 h6 _x27
  have h12 : p 1 6 := Classical.byContradiction (fun t => c955 h h11 h0 h4 h3 h5 t)
  have h13 : p 1 7 := Classical.byContradiction (fun t => c959 h h11 h1 h5 t h4 h9)
  exact c1404 h h7 _x3 h8 h12 h13 _x27
theorem c5697 (_x13 : p 1 7) (_x14 : p 2 3) (_x18 : ¬ p 2 7) (_x21 : p 3 6) (_x3 : p 0 3) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 7 := fun t => c5696 h t _x3 _x9 _x26 _x27
  have h1 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h2 : ¬ p 0 4 := fun t => c5679 h t _x9 _x26 _x27
  have h3 : ¬ p 1 5 := fun t => c3592 h t _x9 _x26 _x27
  have h4 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h5 : ¬ p 0 1 := fun t => c1392 h _x3 t _x13 _x27 _x26 _x21
  have h6 : ¬ p 1 4 := fun t => c5688 h _x13 _x21 t _x18 _x3 _x9 _x26 _x27
  have h7 : p 4 5 := Classical.byContradiction (fun t => c823 h h1 h5 h3 t h4 _x18)
  have h8 : p 3 4 := Classical.byContradiction (fun t => c259 h h1 h5 _x9 t h4 _x18)
  have h9 : p 0 5 := Classical.byContradiction (fun t => c873 h t h1 _x18 h4 h6 h3)
  have h10 : ¬ p 1 6 := fun t => c2558 h _x13 t _x21 h8 h7 _x27
  have h11 : p 2 6 := Classical.byContradiction (fun t => c957 h h0 h2 h6 h10 t _x18)
  have h12 : p 0 6 := Classical.byContradiction (fun t => c955 h t h1 _x18 h4 h6 h10)
  exact c1632 h h12 h9 h7 h8 _x14 h11
theorem c5698 (_x6 : p 0 6) (_x22 : p 3 7) (_x10 : ¬ p 1 4) (_x16 : p 2 5) (_x23 : p 4 5) (_x13 : ¬ p 1 7) (_x7 : ¬ p 0 7) (_x3 : p 0 3) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h1 : ¬ p 2 6 := fun t => c1868 h _x6 _x3 _x22 _x27 _x16 t
  have h2 : ¬ p 4 6 := fun t => c1990 h _x6 _x3 _x22 _x27 _x23 t
  exact c949 h _x7 h0 h1 h2 _x10 _x13
theorem c5699 (_x10 : ¬ p 1 4) (_x16 : p 2 5) (_x23 : p 4 5) (_x13 : ¬ p 1 7) (_x14 : p 2 3) (_x18 : ¬ p 2 7) (_x7 : ¬ p 0 7) (_x3 : p 0 3) (_x4 : ¬ p 0 4) (_x9 : ¬ p 1 3) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h1 : p 3 7 := Classical.byContradiction (fun t => c321 h _x4 h0 _x18 t _x9 _x10)
  have h2 : ¬ p 0 6 := fun t => c5698 h t h1 _x10 _x16 _x23 _x13 _x7 _x3 _x27
  have h3 : p 2 6 := Classical.byContradiction (fun t => c959 h h2 _x4 _x10 _x13 _x18 t)
  have h4 : p 4 6 := Classical.byContradiction (fun t => c951 h h2 h0 _x18 _x13 _x10 t)
  exact c2590 h h3 _x14 h1 _x27 _x23 h4
theorem c5700 (_x14 : p 2 3) (_x18 : ¬ p 2 7) (_x21 : p 3 6) (_x3 : p 0 3) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 7 := fun t => c5696 h t _x3 _x9 _x26 _x27
  have h1 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h2 : ¬ p 0 4 := fun t => c5679 h t _x9 _x26 _x27
  have h3 : ¬ p 1 5 := fun t => c3592 h t _x9 _x26 _x27
  have h4 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h5 : ¬ p 1 7 := fun t => c5697 h t _x14 _x18 _x21 _x3 _x9 _x26 _x27
  have h6 : p 4 5 := Classical.byContradiction (fun t => c871 h h2 h1 _x18 h5 h3 t)
  have h7 : p 3 4 := Classical.byContradiction (fun t => c317 h h2 h1 _x18 h5 _x9 t)
  have h8 : p 2 5 := Classical.byContradiction (fun t => c863 h h2 h1 t h3 h5 h4)
  have h9 : p 1 4 := Classical.byContradiction (fun t => c5699 h t h8 h6 h5 _x14 _x18 h0 _x3 h2 _x9 _x27)
  have h10 : ¬ p 1 2 := fun t => c2052 h h9 t _x14 _x21 _x26 h6
  have h11 : ¬ p 1 6 := fun t => c2142 h t h9 h6 h8 _x14 _x21
  have h12 : p 0 5 := Classical.byContradiction (fun t => c899 h t h2 h4 _x18 h10 h3)
  have h13 : p 2 6 := Classical.byContradiction (fun t => c947 h h2 h1 t h11 h5 h4)
  have h14 : p 0 6 := Classical.byContradiction (fun t => c971 h t h2 h4 _x18 h10 h11)
  exact c1632 h h14 h12 h6 h7 _x14 h13
theorem c5701 (_x18 : ¬ p 2 7) (_x21 : p 3 6) (_x3 : p 0 3) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h1 : ¬ p 0 4 := fun t => c5679 h t _x9 _x26 _x27
  have h2 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h3 : ¬ p 2 3 := fun t => c5700 h t _x18 _x21 _x3 _x9 _x26 _x27
  have h4 : p 1 7 := Classical.byContradiction (fun t => c303 h h1 h0 h3 _x9 t h2)
  have h5 : p 0 1 := Classical.byContradiction (fun t => c255 h h1 t _x9 h3 _x18 h2)
  exact c1392 h _x3 h5 h4 _x27 _x26 _x21
theorem c5702 (_x14 : ¬ p 2 3) (_x21 : p 3 6) (_x3 : p 0 3) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 2 7 := Classical.byContradiction (fun t => c5701 h t _x21 _x3 _x9 _x26 _x27)
  have h1 : ¬ p 0 7 := fun t => c5696 h t _x3 _x9 _x26 _x27
  have h2 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h3 : ¬ p 0 4 := fun t => c5679 h t _x9 _x26 _x27
  have h4 : ¬ p 1 5 := fun t => c3592 h t _x9 _x26 _x27
  have h5 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h6 : p 4 5 := Classical.byContradiction (fun t => c63 h h3 h2 _x14 _x9 h4 t)
  have h7 : p 1 7 := Classical.byContradiction (fun t => c303 h h3 h2 _x14 _x9 t h5)
  have h8 : p 1 4 := Classical.byContradiction (fun t => c301 h h1 h2 _x14 _x9 t h5)
  have h9 : ¬ p 2 6 := fun t => c2454 h h7 h8 h6 _x26 t h0
  have h10 : p 2 5 := Classical.byContradiction (fun t => c5687 h t _x21 h8 h2 _x9 _x26 _x27)
  have h11 : ¬ p 3 7 := fun t => c2526 h h7 h8 h6 _x26 _x21 t
  have h12 : ¬ p 3 4 := fun t => c2522 h h7 h8 t _x21 _x26 _x27
  have h13 : p 4 6 := Classical.byContradiction (fun t => c1765 h h1 h2 h9 t h12 h11)
  exact c2462 h h7 h8 h13 _x26 h10 h0
theorem c5703 (_x13 : p 1 7) (_x21 : p 3 6) (_x3 : p 0 3) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 2 3 := Classical.byContradiction (fun t => c5702 h t _x21 _x3 _x9 _x26 _x27)
  have h1 : p 2 7 := Classical.byContradiction (fun t => c5701 h t _x21 _x3 _x9 _x26 _x27)
  have h2 : ¬ p 0 7 := fun t => c5696 h t _x3 _x9 _x26 _x27
  have h3 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h4 : ¬ p 0 4 := fun t => c5679 h t _x9 _x26 _x27
  have h5 : ¬ p 1 5 := fun t => c3592 h t _x9 _x26 _x27
  have h6 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h7 : ¬ p 0 1 := fun t => c1392 h _x3 t _x13 _x27 _x26 _x21
  have h8 : ¬ p 1 2 := fun t => c2354 h _x13 t h0 _x21 _x26 _x27
  have h9 : p 3 7 := Classical.byContradiction (fun t => c291 h h4 h3 h8 _x9 t h6)
  have h10 : p 4 5 := Classical.byContradiction (fun t => c845 h h2 h3 h8 h5 t h6)
  have h11 : p 3 4 := Classical.byContradiction (fun t => c289 h h2 h3 h8 _x9 t h6)
  have h12 : ¬ p 1 6 := fun t => c2568 h _x13 t _x26 h10 h11 h9
  have h13 : ¬ p 2 4 := fun t => c2598 h h1 t h10 _x26 _x21 h9
  have h14 : ¬ p 2 6 := fun t => c2640 h h1 t _x26 h10 h11 h9
  exact c921 h h2 h7 h12 h14 h13 h6
theorem c5704 (_x17 : ¬ p 2 6) (_x16 : p 2 5) (_x13 : ¬ p 1 7) (_x6 : ¬ p 0 6) (_x18 : p 2 7) (_x21 : p 3 6) (_x3 : p 0 3) (_x4 : ¬ p 0 4) (_x9 : ¬ p 1 3) (_x25 : ¬ p 4 7) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h1 : p 1 6 := Classical.byContradiction (fun t => c947 h _x4 h0 _x17 t _x13 _x25)
  have h2 : p 1 2 := Classical.byContradiction (fun t => c969 h _x6 _x4 _x25 _x13 t _x17)
  have h3 : ¬ p 3 5 := fun t => c2374 h h1 h2 _x18 _x27 t _x21
  have h4 : ¬ p 0 5 := fun t => c466 h t _x3 _x21 h1 h2 _x16
  exact c1281 h h4 _x4 _x25 _x13 _x9 h3
theorem c5705 (_x21 : p 3 6) (_x3 : p 0 3) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 7 := fun t => c5696 h t _x3 _x9 _x26 _x27
  have h1 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h2 : ¬ p 0 4 := fun t => c5679 h t _x9 _x26 _x27
  have h3 : ¬ p 1 5 := fun t => c3592 h t _x9 _x26 _x27
  have h4 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h5 : p 2 7 := Classical.byContradiction (fun t => c5701 h t _x21 _x3 _x9 _x26 _x27)
  have h6 : p 2 3 := Classical.byContradiction (fun t => c5702 h t _x21 _x3 _x9 _x26 _x27)
  have h7 : ¬ p 0 6 := fun t => c1852 h t _x3 h6 h5 _x27 _x26
  have h8 : ¬ p 1 7 := fun t => c5703 h t _x21 _x3 _x9 _x26 _x27
  have h9 : p 2 5 := Classical.byContradiction (fun t => c863 h h2 h1 t h3 h8 h4)
  have h10 : p 2 6 := Classical.byContradiction (fun t => c5704 h t h9 h8 h7 h5 _x21 _x3 h2 _x9 h4 _x27)
  have h11 : ¬ p 0 5 := fun t => c1860 h t _x3 _x21 h10 h5 _x27
  have h12 : p 3 4 := Classical.byContradiction (fun t => c1285 h h0 h11 h3 _x9 t h4)
  have h13 : p 2 4 := Classical.byContradiction (fun t => c859 h h11 h1 t h4 h8 h3)
  exact c2594 h h5 h13 h12 _x21 _x26 _x27
theorem c5706 (_x14 : p 2 3) (_x18 : p 2 7) (_x3 : p 0 3) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 3 6 := fun t => c5705 h t _x3 _x9 _x26 _x27
  have h1 : ¬ p 0 7 := fun t => c5696 h t _x3 _x9 _x26 _x27
  have h2 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h3 : ¬ p 0 4 := fun t => c5679 h t _x9 _x26 _x27
  have h4 : ¬ p 1 5 := fun t => c3592 h t _x9 _x26 _x27
  have h5 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h6 : ¬ p 0 6 := fun t => c1852 h t _x3 _x14 _x18 _x27 _x26
  have h7 : p 2 5 := Classical.byContradiction (fun t => c429 h h6 h2 t h4 _x9 h0)
  have h8 : p 1 7 := Classical.byContradiction (fun t => c1353 h h6 h3 h5 t _x9 h0)
  have h9 : p 1 4 := Classical.byContradiction (fun t => c1361 h h1 h6 h0 _x9 t h5)
  have h10 : ¬ p 4 6 := fun t => c2462 h h8 h9 t _x26 h7 _x18
  have h11 : ¬ p 0 1 := fun t => c526 h _x3 t h8 _x27 h7 _x14
  exact c1297 h h1 h11 _x9 h0 h10 h5
theorem c5707 (_x18 : p 2 7) (_x3 : p 0 3) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 3 6 := fun t => c5705 h t _x3 _x9 _x26 _x27
  have h1 : ¬ p 0 7 := fun t => c5696 h t _x3 _x9 _x26 _x27
  have h2 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h3 : ¬ p 0 4 := fun t => c5679 h t _x9 _x26 _x27
  have h4 : ¬ p 1 5 := fun t => c3592 h t _x9 _x26 _x27
  have h5 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h6 : ¬ p 2 3 := fun t => c5706 h t _x18 _x3 _x9 _x26 _x27
  have h7 : p 4 5 := Classical.byContradiction (fun t => c63 h h3 h2 h6 _x9 h4 t)
  have h8 : p 1 7 := Classical.byContradiction (fun t => c303 h h3 h2 h6 _x9 t h5)
  have h9 : p 1 4 := Classical.byContradiction (fun t => c301 h h1 h2 h6 _x9 t h5)
  have h10 : ¬ p 2 6 := fun t => c2454 h h8 h9 h7 _x26 t _x18
  have h11 : p 3 4 := Classical.byContradiction (fun t => c1761 h h1 h2 h10 h0 t h5)
  have h12 : p 0 5 := Classical.byContradiction (fun t => c441 h t h2 h10 h0 _x9 h4)
  exact c1240 h h12 _x3 h11 h9 h8 _x27
theorem c5708 (_x14 : ¬ p 2 3) (_x18 : ¬ p 2 7) (_x21 : ¬ p 3 6) (_x7 : ¬ p 0 7) (_x2 : ¬ p 0 2) (_x4 : ¬ p 0 4) (_x11 : ¬ p 1 5) (_x9 : ¬ p 1 3) (_x25 : ¬ p 4 7) (_x27 : p 5 7) : False := by
  have h0 : p 1 7 := Classical.byContradiction (fun t => c303 h _x4 _x2 _x14 _x9 t _x25)
  have h1 : p 1 4 := Classical.byContradiction (fun t => c301 h _x7 _x2 _x14 _x9 t _x25)
  have h2 : p 0 5 := Classical.byContradiction (fun t => c591 h _x7 t _x11 _x9 _x14 _x18)
  have h3 : p 4 6 := Classical.byContradiction (fun t => c1807 h _x7 _x4 t _x21 _x14 _x18)
  have h4 : p 0 6 := Classical.byContradiction (fun t => c1809 h t _x4 _x25 _x18 _x14 _x21)
  exact c1498 h h4 h2 _x27 h0 h1 h3
theorem c5709 (_x5 : p 0 5) (_x10 : p 1 4) (_x13 : p 1 7) (_x14 : p 2 3) (_x7 : ¬ p 0 7) (_x3 : p 0 3) (_x9 : ¬ p 1 3) (_x25 : ¬ p 4 7) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h1 : ¬ p 3 4 := fun t => c1240 h _x5 _x3 t _x10 _x13 _x27
  have h2 : ¬ p 1 2 := fun t => c576 h _x5 _x3 _x14 t _x13 _x27
  exact c289 h _x7 h0 h2 _x9 h1 _x25
theorem c5710 (_x10 : p 1 4) (_x13 : p 1 7) (_x18 : ¬ p 2 7) (_x21 : ¬ p 3 6) (_x7 : ¬ p 0 7) (_x3 : p 0 3) (_x4 : ¬ p 0 4) (_x11 : ¬ p 1 5) (_x9 : ¬ p 1 3) (_x25 : ¬ p 4 7) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h1 : p 2 3 := Classical.byContradiction (fun t => c5708 h t _x18 _x21 _x7 h0 _x4 _x11 _x9 _x25 _x27)
  have h2 : ¬ p 0 5 := fun t => c5709 h t _x10 _x13 h1 _x7 _x3 _x9 _x25 _x27
  have h3 : p 2 6 := Classical.byContradiction (fun t => c441 h h2 h0 t _x21 _x9 _x11)
  have h4 : p 3 7 := Classical.byContradiction (fun t => c561 h h2 h0 _x18 t _x9 _x11)
  have h5 : p 4 6 := Classical.byContradiction (fun t => c1163 h h2 _x4 t _x21 _x9 _x11)
  exact c2334 h _x13 _x10 h5 h3 h1 h4
theorem c5711 (_x10 : ¬ p 1 4) (_x18 : ¬ p 2 7) (_x21 : ¬ p 3 6) (_x7 : ¬ p 0 7) (_x3 : p 0 3) (_x4 : ¬ p 0 4) (_x11 : ¬ p 1 5) (_x9 : ¬ p 1 3) (_x25 : ¬ p 4 7) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h1 : p 0 6 := Classical.byContradiction (fun t => c1361 h _x7 t _x21 _x9 _x10 _x25)
  have h2 : p 2 5 := Classical.byContradiction (fun t => c861 h _x7 h0 t _x11 _x10 _x25)
  have h3 : p 3 7 := Classical.byContradiction (fun t => c321 h _x4 h0 _x18 t _x9 _x10)
  have h4 : p 2 6 := Classical.byContradiction (fun t => c201 h _x4 h0 t _x21 _x9 _x10)
  exact c1868 h h1 _x3 h3 _x27 h2 h4
theorem c5712 (_x3 : p 0 3) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 4 := fun t => c5679 h t _x9 _x26 _x27
  have h1 : ¬ p 1 5 := fun t => c3592 h t _x9 _x26 _x27
  have h2 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h3 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h4 : ¬ p 0 7 := fun t => c5696 h t _x3 _x9 _x26 _x27
  have h5 : ¬ p 3 6 := fun t => c5705 h t _x3 _x9 _x26 _x27
  have h6 : ¬ p 2 7 := fun t => c5707 h t _x3 _x9 _x26 _x27
  have h7 : p 2 3 := Classical.byContradiction (fun t => c5708 h t h6 h5 h4 h3 h0 h1 _x9 h2 _x27)
  have h8 : p 1 4 := Classical.byContradiction (fun t => c5711 h t h6 h5 h4 _x3 h0 h1 _x9 h2 _x27)
  have h9 : ¬ p 1 7 := fun t => c5710 h h8 t h6 h5 h4 _x3 h0 h1 _x9 h2 _x27
  have h10 : p 4 5 := Classical.byContradiction (fun t => c871 h h0 h3 h6 h9 h1 t)
  have h11 : p 0 6 := Classical.byContradiction (fun t => c639 h t h3 h6 h9 _x9 h5)
  have h12 : p 4 6 := Classical.byContradiction (fun t => c1351 h h4 h0 t h5 _x9 h9)
  have h13 : p 2 5 := Classical.byContradiction (fun t => c863 h h0 h3 t h1 h9 h2)
  exact c1566 h h11 _x3 h7 h13 h10 h12
theorem c5713 (_x13 : ¬ p 1 7) (_x10 : p 1 4) (_x24 : p 4 6) (_x8 : p 1 2) (_x2 : ¬ p 0 2) (_x3 : ¬ p 0 3) (_x4 : ¬ p 0 4) (_x11 : ¬ p 1 5) (_x9 : ¬ p 1 3) (_x25 : ¬ p 4 7) (_x26 : p 5 6) : False := by
  have h0 : p 3 5 := Classical.byContradiction (fun t => c1247 h _x4 _x3 t _x11 _x13 _x25)
  have h1 : p 2 3 := Classical.byContradiction (fun t => c303 h _x4 _x2 t _x9 _x13 _x25)
  exact c2048 h _x10 _x8 h1 h0 _x26 _x24
theorem c5714 (_x18 : ¬ p 2 7) (_x21 : ¬ p 3 6) (_x2 : ¬ p 0 2) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 3 := fun t => c5712 h t _x9 _x26 _x27
  have h1 : ¬ p 0 4 := fun t => c5679 h t _x9 _x26 _x27
  have h2 : ¬ p 1 5 := fun t => c3592 h t _x9 _x26 _x27
  have h3 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h4 : p 1 2 := Classical.byContradiction (fun t => c327 h h1 h0 _x9 t _x18 h3)
  have h5 : p 4 6 := Classical.byContradiction (fun t => c1775 h h0 _x2 _x18 h3 t _x21)
  have h6 : p 1 4 := Classical.byContradiction (fun t => c323 h h0 _x2 _x18 h3 t _x9)
  have h7 : p 2 6 := Classical.byContradiction (fun t => c1787 h h1 h0 _x21 t _x18 h3)
  have h8 : p 1 7 := Classical.byContradiction (fun t => c5713 h t h6 h5 h4 _x2 h0 h1 h2 _x9 h3 _x26)
  have h9 : ¬ p 4 5 := fun t => c2434 h h8 h4 h7 h5 t _x27
  have h10 : ¬ p 2 4 := fun t => c2426 h h8 h4 t h5 _x26 _x27
  exact c75 h h0 _x2 h10 h9 h2 _x9
theorem c5715 (_x24 : p 4 6) (_x10 : p 1 4) (_x13 : p 1 7) (_x21 : ¬ p 3 6) (_x2 : ¬ p 0 2) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 2 7 := Classical.byContradiction (fun t => c5714 h t _x21 _x2 _x9 _x26 _x27)
  have h1 : ¬ p 0 3 := fun t => c5712 h t _x9 _x26 _x27
  have h2 : ¬ p 0 4 := fun t => c5679 h t _x9 _x26 _x27
  have h3 : ¬ p 1 5 := fun t => c3592 h t _x9 _x26 _x27
  have h4 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h5 : ¬ p 1 2 := fun t => c2448 h _x10 t h0 _x27 _x26 _x24
  have h6 : ¬ p 2 5 := fun t => c2462 h _x13 _x10 _x24 _x26 t h0
  have h7 : p 3 7 := Classical.byContradiction (fun t => c291 h h2 _x2 h5 _x9 t h4)
  have h8 : p 4 5 := Classical.byContradiction (fun t => c87 h h2 h1 _x9 h5 h6 t)
  have h9 : p 1 6 := Classical.byContradiction (fun t => c431 h h1 _x2 h6 h3 t _x21)
  have h10 : p 3 4 := Classical.byContradiction (fun t => c77 h h2 _x2 h6 h3 _x9 t)
  exact c2568 h _x13 h9 _x26 h8 h10 h7
theorem c5716 (_x23 : p 4 5) (_x5 : p 0 5) (_x8 : p 1 2) (_x24 : ¬ p 4 6) (_x10 : p 1 4) (_x13 : p 1 7) (_x18 : p 2 7) (_x21 : ¬ p 3 6) (_x2 : ¬ p 0 2) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h1 : ¬ p 2 6 := fun t => c2454 h _x13 _x10 _x23 _x26 t _x18
  have h2 : ¬ p 0 7 := fun t => c910 h t _x5 _x23 _x10 _x8 _x18
  have h3 : p 3 4 := Classical.byContradiction (fun t => c1761 h h2 _x2 h1 _x21 t h0)
  have h4 : p 2 3 := Classical.byContradiction (fun t => c1753 h h2 _x2 t _x21 _x24 h0)
  exact c2162 h _x13 _x8 h4 h3 _x23 _x27
theorem c5717 (_x10 : p 1 4) (_x13 : p 1 7) (_x21 : ¬ p 3 6) (_x2 : ¬ p 0 2) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 2 7 := Classical.byContradiction (fun t => c5714 h t _x21 _x2 _x9 _x26 _x27)
  have h1 : ¬ p 0 3 := fun t => c5712 h t _x9 _x26 _x27
  have h2 : ¬ p 0 4 := fun t => c5679 h t _x9 _x26 _x27
  have h3 : ¬ p 1 5 := fun t => c3592 h t _x9 _x26 _x27
  have h4 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h5 : ¬ p 4 6 := fun t => c5715 h t _x10 _x13 _x21 _x2 _x9 _x26 _x27
  have h6 : p 1 2 := Classical.byContradiction (fun t => c171 h h2 _x2 t _x9 _x21 h5)
  have h7 : p 0 5 := Classical.byContradiction (fun t => c1163 h t h2 h5 _x21 _x9 h3)
  have h8 : ¬ p 4 5 := fun t => c5716 h t h7 h6 h5 _x10 _x13 h0 _x21 _x2 _x26 _x27
  have h9 : p 0 7 := Classical.byContradiction (fun t => c1229 h t h1 _x9 h3 h8 h4)
  have h10 : p 1 6 := Classical.byContradiction (fun t => c1135 h h2 h1 _x21 t h3 h8)
  exact c1038 h h9 h7 _x26 h10 h6 h0
theorem c5718 (_x24 : ¬ p 4 6) (_x13 : p 1 7) (_x21 : ¬ p 3 6) (_x2 : ¬ p 0 2) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 4 := fun t => c5679 h t _x9 _x26 _x27
  have h1 : ¬ p 1 4 := fun t => c5717 h t _x13 _x21 _x2 _x9 _x26 _x27
  have h2 : p 2 6 := Classical.byContradiction (fun t => c201 h h0 _x2 t _x21 _x9 h1)
  have h3 : ¬ p 1 5 := fun t => c3592 h t _x9 _x26 _x27
  have h4 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h5 : p 1 2 := Classical.byContradiction (fun t => c171 h h0 _x2 t _x9 _x21 _x24)
  have h6 : p 0 5 := Classical.byContradiction (fun t => c1163 h t h0 _x24 _x21 _x9 h3)
  have h7 : ¬ p 0 6 := fun t => c1042 h t h6 _x27 _x13 h5 h2
  have h8 : ¬ p 0 7 := fun t => c1040 h t h6 _x26 h2 h5 _x13
  exact c1361 h h8 h7 _x21 _x9 h1 h4
theorem c5719 (_x8 : p 1 2) (_x24 : p 4 6) (_x17 : p 2 6) (_x13 : p 1 7) (_x2 : ¬ p 0 2) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 3 := fun t => c5712 h t _x9 _x26 _x27
  have h1 : ¬ p 1 5 := fun t => c3592 h t _x9 _x26 _x27
  have h2 : ¬ p 2 4 := fun t => c2426 h _x13 _x8 t _x24 _x26 _x27
  have h3 : ¬ p 4 5 := fun t => c2434 h _x13 _x8 _x17 _x24 t _x27
  exact c75 h h0 _x2 h2 h3 h1 _x9
theorem c5720 (_x23 : ¬ p 4 5) (_x13 : p 1 7) (_x21 : ¬ p 3 6) (_x2 : ¬ p 0 2) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 4 := fun t => c5679 h t _x9 _x26 _x27
  have h1 : ¬ p 1 4 := fun t => c5717 h t _x13 _x21 _x2 _x9 _x26 _x27
  have h2 : p 2 6 := Classical.byContradiction (fun t => c201 h h0 _x2 t _x21 _x9 h1)
  have h3 : p 4 6 := Classical.byContradiction (fun t => c5718 h t _x13 _x21 _x2 _x9 _x26 _x27)
  have h4 : ¬ p 1 2 := fun t => c5719 h t h3 h2 _x13 _x2 _x9 _x26 _x27
  have h5 : p 2 7 := Classical.byContradiction (fun t => c5714 h t _x21 _x2 _x9 _x26 _x27)
  have h6 : ¬ p 0 3 := fun t => c5712 h t _x9 _x26 _x27
  have h7 : ¬ p 1 5 := fun t => c3592 h t _x9 _x26 _x27
  have h8 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h9 : p 2 3 := Classical.byContradiction (fun t => c63 h h0 _x2 t _x9 h7 _x23)
  have h10 : p 0 7 := Classical.byContradiction (fun t => c1229 h t h6 _x9 h7 _x23 h8)
  have h11 : p 0 6 := Classical.byContradiction (fun t => c1157 h t h0 _x23 h7 _x9 _x21)
  have h12 : p 3 5 := Classical.byContradiction (fun t => c3019 h _x2 t h0 _x13 h7 h4 _x23 h3 _x26 _x27)
  exact c1896 h h10 h11 _x26 h12 h9 h5
theorem c5721 (_x13 : p 1 7) (_x21 : ¬ p 3 6) (_x2 : ¬ p 0 2) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 2 7 := Classical.byContradiction (fun t => c5714 h t _x21 _x2 _x9 _x26 _x27)
  have h1 : ¬ p 0 4 := fun t => c5679 h t _x9 _x26 _x27
  have h2 : ¬ p 1 5 := fun t => c3592 h t _x9 _x26 _x27
  have h3 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h4 : ¬ p 1 4 := fun t => c5717 h t _x13 _x21 _x2 _x9 _x26 _x27
  have h5 : p 2 6 := Classical.byContradiction (fun t => c201 h h1 _x2 t _x21 _x9 h4)
  have h6 : p 4 6 := Classical.byContradiction (fun t => c5718 h t _x13 _x21 _x2 _x9 _x26 _x27)
  have h7 : ¬ p 1 2 := fun t => c5719 h t h6 h5 _x13 _x2 _x9 _x26 _x27
  have h8 : p 3 7 := Classical.byContradiction (fun t => c291 h h1 _x2 h7 _x9 t h3)
  have h9 : p 4 5 := Classical.byContradiction (fun t => c5720 h t _x13 _x21 _x2 _x9 _x26 _x27)
  have h10 : ¬ p 3 5 := fun t => c2636 h h0 h5 h6 h9 t h8
  have h11 : ¬ p 2 3 := fun t => c2590 h h5 t h8 _x27 h9 h6
  exact c67 h h1 _x2 h11 h10 h2 h4
theorem c5722 (_x21 : ¬ p 3 6) (_x2 : ¬ p 0 2) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 3 := fun t => c5712 h t _x9 _x26 _x27
  have h1 : ¬ p 0 4 := fun t => c5679 h t _x9 _x26 _x27
  have h2 : ¬ p 1 5 := fun t => c3592 h t _x9 _x26 _x27
  have h3 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h4 : p 2 7 := Classical.byContradiction (fun t => c5714 h t _x21 _x2 _x9 _x26 _x27)
  have h5 : ¬ p 1 7 := fun t => c5721 h t _x21 _x2 _x9 _x26 _x27
  have h6 : p 3 5 := Classical.byContradiction (fun t => c1247 h h1 h0 t h2 h5 h3)
  have h7 : p 1 6 := Classical.byContradiction (fun t => c1331 h h1 h0 _x21 t h5 h3)
  have h8 : p 0 6 := Classical.byContradiction (fun t => c1353 h t h1 h3 h5 _x9 _x21)
  have h9 : p 2 4 := Classical.byContradiction (fun t => c315 h h0 _x2 t h3 h5 _x9)
  have h10 : p 2 3 := Classical.byContradiction (fun t => c303 h h1 _x2 t _x9 h5 h3)
  have h11 : ¬ p 1 4 := fun t => c2452 h h7 t h9 h4 _x27 _x26
  have h12 : ¬ p 0 7 := fun t => c1896 h t h8 _x26 h6 h10 h4
  have h13 : p 2 6 := Classical.byContradiction (fun t => c201 h h1 _x2 t _x21 _x9 h11)
  have h14 : p 4 5 := Classical.byContradiction (fun t => c1229 h h12 h0 _x9 h2 t h3)
  have h15 : p 4 6 := Classical.byContradiction (fun t => c1333 h h12 h0 _x21 t h11 h5)
  have h16 : ¬ p 1 2 := fun t => c2446 h h7 t h4 _x27 h14 h15
  have h17 : ¬ p 3 7 := fun t => c2590 h h13 h10 t _x27 h14 h15
  exact c291 h h1 _x2 h16 _x9 h17 h3
theorem c5723 (_x24 : p 4 6) (_x13 : ¬ p 1 7) (_x2 : ¬ p 0 2) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 4 := fun t => c5679 h t _x9 _x26 _x27
  have h1 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h2 : p 2 3 := Classical.byContradiction (fun t => c303 h h0 _x2 t _x9 _x13 h1)
  have h3 : ¬ p 0 3 := fun t => c5712 h t _x9 _x26 _x27
  have h4 : p 2 4 := Classical.byContradiction (fun t => c315 h h3 _x2 t h1 _x13 _x9)
  have h5 : ¬ p 1 5 := fun t => c3592 h t _x9 _x26 _x27
  have h6 : p 3 5 := Classical.byContradiction (fun t => c1247 h h0 h3 t h5 _x13 h1)
  have h7 : p 3 6 := Classical.byContradiction (fun t => c5722 h t _x2 _x9 _x26 _x27)
  have h8 : ¬ p 3 7 := fun t => c2592 h h4 h2 t _x27 _x26 _x24
  have h9 : ¬ p 2 7 := fun t => c2602 h t h4 _x24 h7 h6 _x27
  have h10 : p 1 4 := Classical.byContradiction (fun t => c321 h h0 _x2 h9 h8 _x9 t)
  have h11 : p 1 2 := Classical.byContradiction (fun t => c291 h h0 _x2 t _x9 h8 h1)
  have h12 : p 4 5 := Classical.byContradiction (fun t => c1255 h h0 h3 h8 _x13 h5 t)
  exact c2052 h h10 h11 h2 h7 _x26 h12
theorem c5724 (_x13 : ¬ p 1 7) (_x2 : ¬ p 0 2) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 3 6 := Classical.byContradiction (fun t => c5722 h t _x2 _x9 _x26 _x27)
  have h1 : ¬ p 0 3 := fun t => c5712 h t _x9 _x26 _x27
  have h2 : ¬ p 0 4 := fun t => c5679 h t _x9 _x26 _x27
  have h3 : ¬ p 1 5 := fun t => c3592 h t _x9 _x26 _x27
  have h4 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h5 : p 2 4 := Classical.byContradiction (fun t => c315 h h1 _x2 t h4 _x13 _x9)
  have h6 : p 2 3 := Classical.byContradiction (fun t => c303 h h2 _x2 t _x9 _x13 h4)
  have h7 : p 2 5 := Classical.byContradiction (fun t => c863 h h2 _x2 t h3 _x13 h4)
  have h8 : ¬ p 4 6 := fun t => c5723 h t _x13 _x2 _x9 _x26 _x27
  have h9 : p 0 6 := Classical.byContradiction (fun t => c1323 h t h1 _x9 _x13 h4 h8)
  have h10 : ¬ p 0 7 := fun t => c1890 h t h9 h0 h6 h7 _x27
  have h11 : p 4 5 := Classical.byContradiction (fun t => c1229 h h10 h1 _x9 h3 t h4)
  have h12 : p 1 6 := Classical.byContradiction (fun t => c1321 h h10 h1 _x9 t h8 h4)
  have h13 : ¬ p 0 5 := fun t => c1630 h h9 t h11 h5 h6 h0
  have h14 : ¬ p 1 4 := fun t => c2142 h h12 t h11 h7 h6 h0
  have h15 : p 3 7 := Classical.byContradiction (fun t => c1283 h h13 h2 h4 t _x9 h3)
  have h16 : p 3 4 := Classical.byContradiction (fun t => c1285 h h10 h13 h3 _x9 t h4)
  have h17 : p 2 6 := Classical.byContradiction (fun t => c753 h h13 _x2 t h8 h14 h3)
  exact c2596 h h17 h5 h16 h15 _x27 _x26
theorem c5725 (_x14 : p 2 3) (_x23 : p 4 5) (_x24 : ¬ p 4 6) (_x2 : ¬ p 0 2) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 1 7 := Classical.byContradiction (fun t => c5724 h t _x2 _x9 _x26 _x27)
  have h1 : p 3 6 := Classical.byContradiction (fun t => c5722 h t _x2 _x9 _x26 _x27)
  have h2 : ¬ p 0 3 := fun t => c5712 h t _x9 _x26 _x27
  have h3 : ¬ p 0 4 := fun t => c5679 h t _x9 _x26 _x27
  have h4 : ¬ p 1 5 := fun t => c3592 h t _x9 _x26 _x27
  have h5 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h6 : ¬ p 1 2 := fun t => c2354 h h0 t _x14 h1 _x26 _x27
  have h7 : p 2 7 := Classical.byContradiction (fun t => c327 h h3 h2 _x9 h6 t h5)
  have h8 : p 3 7 := Classical.byContradiction (fun t => c291 h h3 _x2 h6 _x9 t h5)
  have h9 : p 2 6 := Classical.byContradiction (fun t => c207 h h3 h2 _x9 h6 t _x24)
  have h10 : ¬ p 3 4 := fun t => c2640 h h7 h9 _x26 _x23 t h8
  have h11 : p 2 5 := Classical.byContradiction (fun t => c77 h h3 _x2 t h4 _x9 h10)
  have h12 : p 1 6 := Classical.byContradiction (fun t => c179 h h2 _x2 h6 t _x24 h10)
  exact c2418 h h0 h12 h1 _x14 h11 _x27
theorem c5726 (_x8 : ¬ p 1 2) (_x19 : ¬ p 3 4) (_x12 : p 1 6) (_x13 : p 1 7) (_x21 : p 3 6) (_x2 : ¬ p 0 2) (_x3 : ¬ p 0 3) (_x4 : ¬ p 0 4) (_x11 : ¬ p 1 5) (_x9 : ¬ p 1 3) (_x25 : ¬ p 4 7) : False := by
  have h0 : p 2 5 := Classical.byContradiction (fun t => c77 h _x4 _x2 t _x11 _x9 _x19)
  have h1 : p 2 7 := Classical.byContradiction (fun t => c327 h _x4 _x3 _x9 _x8 t _x25)
  have h2 : p 3 5 := Classical.byContradiction (fun t => c57 h _x4 _x2 _x8 _x11 t _x19)
  exact c2420 h _x13 _x12 _x21 h2 h0 h1
theorem c5727 (_x23 : p 4 5) (_x24 : ¬ p 4 6) (_x2 : ¬ p 0 2) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 1 7 := Classical.byContradiction (fun t => c5724 h t _x2 _x9 _x26 _x27)
  have h1 : p 3 6 := Classical.byContradiction (fun t => c5722 h t _x2 _x9 _x26 _x27)
  have h2 : ¬ p 0 3 := fun t => c5712 h t _x9 _x26 _x27
  have h3 : ¬ p 0 4 := fun t => c5679 h t _x9 _x26 _x27
  have h4 : ¬ p 1 5 := fun t => c3592 h t _x9 _x26 _x27
  have h5 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h6 : ¬ p 2 3 := fun t => c5725 h t _x23 _x24 _x2 _x9 _x26 _x27
  have h7 : p 1 6 := Classical.byContradiction (fun t => c183 h h3 _x2 h6 _x9 t _x24)
  have h8 : ¬ p 3 4 := fun t => c2558 h h0 h7 h1 t _x23 _x27
  have h9 : p 2 5 := Classical.byContradiction (fun t => c77 h h3 _x2 t h4 _x9 h8)
  have h10 : p 1 2 := Classical.byContradiction (fun t => c5726 h t h8 h7 h0 h1 _x2 h2 h3 h4 _x9 h5)
  have h11 : ¬ p 3 7 := fun t => c2360 h h7 h10 h9 _x27 t h1
  have h12 : p 2 6 := Classical.byContradiction (fun t => c1767 h h2 _x2 t _x24 h5 h11)
  have h13 : p 0 5 := Classical.byContradiction (fun t => c1283 h t h3 h5 h11 _x9 h4)
  have h14 : p 0 6 := Classical.byContradiction (fun t => c1755 h t _x2 h6 h11 h5 _x24)
  exact c1042 h h14 h13 _x27 h0 h10 h12
theorem c5728 (_x24 : ¬ p 4 6) (_x2 : ¬ p 0 2) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 1 7 := Classical.byContradiction (fun t => c5724 h t _x2 _x9 _x26 _x27)
  have h1 : p 3 6 := Classical.byContradiction (fun t => c5722 h t _x2 _x9 _x26 _x27)
  have h2 : ¬ p 0 3 := fun t => c5712 h t _x9 _x26 _x27
  have h3 : ¬ p 0 4 := fun t => c5679 h t _x9 _x26 _x27
  have h4 : ¬ p 1 5 := fun t => c3592 h t _x9 _x26 _x27
  have h5 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h6 : ¬ p 4 5 := fun t => c5727 h t _x24 _x2 _x9 _x26 _x27
  have h7 : p 2 3 := Classical.byContradiction (fun t => c63 h h3 _x2 t _x9 h4 h6)
  have h8 : p 0 7 := Classical.byContradiction (fun t => c1229 h t h2 _x9 h4 h6 h5)
  have h9 : p 0 6 := Classical.byContradiction (fun t => c1109 h t h2 _x9 h4 h6 _x24)
  have h10 : ¬ p 1 2 := fun t => c2354 h h0 t h7 h1 _x26 _x27
  have h11 : ¬ p 2 5 := fun t => c1890 h h8 h9 h1 h7 t _x27
  exact c87 h h3 h2 _x9 h10 h11 h6
theorem c5729 (_x23 : ¬ p 4 5) (_x2 : ¬ p 0 2) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 4 6 := Classical.byContradiction (fun t => c5728 h t _x2 _x9 _x26 _x27)
  have h1 : p 1 7 := Classical.byContradiction (fun t => c5724 h t _x2 _x9 _x26 _x27)
  have h2 : p 3 6 := Classical.byContradiction (fun t => c5722 h t _x2 _x9 _x26 _x27)
  have h3 : ¬ p 0 3 := fun t => c5712 h t _x9 _x26 _x27
  have h4 : ¬ p 0 4 := fun t => c5679 h t _x9 _x26 _x27
  have h5 : ¬ p 1 5 := fun t => c3592 h t _x9 _x26 _x27
  have h6 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h7 : p 2 3 := Classical.byContradiction (fun t => c63 h h4 _x2 t _x9 h5 _x23)
  have h8 : p 2 4 := Classical.byContradiction (fun t => c75 h h3 _x2 t _x23 h5 _x9)
  have h9 : ¬ p 1 2 := fun t => c2354 h h1 t h7 h2 _x26 _x27
  have h10 : ¬ p 3 7 := fun t => c2592 h h8 h7 t _x27 _x26 h0
  exact c291 h h4 _x2 h9 _x9 h10 h6
theorem c5730 (_x14 : p 2 3) (_x2 : ¬ p 0 2) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 4 5 := Classical.byContradiction (fun t => c5729 h t _x2 _x9 _x26 _x27)
  have h1 : p 4 6 := Classical.byContradiction (fun t => c5728 h t _x2 _x9 _x26 _x27)
  have h2 : p 1 7 := Classical.byContradiction (fun t => c5724 h t _x2 _x9 _x26 _x27)
  have h3 : p 3 6 := Classical.byContradiction (fun t => c5722 h t _x2 _x9 _x26 _x27)
  have h4 : ¬ p 0 3 := fun t => c5712 h t _x9 _x26 _x27
  have h5 : ¬ p 0 4 := fun t => c5679 h t _x9 _x26 _x27
  have h6 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h7 : ¬ p 1 2 := fun t => c2354 h h2 t _x14 h3 _x26 _x27
  have h8 : ¬ p 2 7 := fun t => c2578 h t _x14 h3 h1 h0 _x27
  exact c327 h h5 h4 _x9 h7 h8 h6
theorem c5731 (_x8 : ¬ p 1 2) (_x14 : ¬ p 2 3) (_x23 : p 4 5) (_x24 : p 4 6) (_x13 : p 1 7) (_x21 : p 3 6) (_x2 : ¬ p 0 2) (_x3 : ¬ p 0 3) (_x4 : ¬ p 0 4) (_x11 : ¬ p 1 5) (_x9 : ¬ p 1 3) (_x25 : ¬ p 4 7) (_x26 : p 5 6) : False := by
  have h0 : p 2 7 := Classical.byContradiction (fun t => c327 h _x4 _x3 _x9 _x8 t _x25)
  have h1 : p 3 7 := Classical.byContradiction (fun t => c291 h _x4 _x2 _x8 _x9 t _x25)
  have h2 : ¬ p 1 4 := fun t => c2526 h _x13 t _x23 _x26 _x21 h1
  have h3 : ¬ p 2 5 := fun t => c2618 h h0 t _x23 _x24 _x21 h1
  exact c99 h _x4 _x3 _x14 h3 _x11 h2
theorem c5732 (_x2 : ¬ p 0 2) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 3 := fun t => c5712 h t _x9 _x26 _x27
  have h1 : ¬ p 0 4 := fun t => c5679 h t _x9 _x26 _x27
  have h2 : ¬ p 1 5 := fun t => c3592 h t _x9 _x26 _x27
  have h3 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h4 : p 3 6 := Classical.byContradiction (fun t => c5722 h t _x2 _x9 _x26 _x27)
  have h5 : p 1 7 := Classical.byContradiction (fun t => c5724 h t _x2 _x9 _x26 _x27)
  have h6 : p 4 6 := Classical.byContradiction (fun t => c5728 h t _x2 _x9 _x26 _x27)
  have h7 : p 4 5 := Classical.byContradiction (fun t => c5729 h t _x2 _x9 _x26 _x27)
  have h8 : ¬ p 2 3 := fun t => c5730 h t _x2 _x9 _x26 _x27
  have h9 : p 1 2 := Classical.byContradiction (fun t => c5731 h t h8 h7 h6 h5 h4 _x2 h0 h1 h2 _x9 h3 _x26)
  have h10 : ¬ p 2 4 := fun t => c2426 h h5 h9 t h6 _x26 _x27
  have h11 : ¬ p 2 6 := fun t => c2434 h h5 h9 t h6 h7 _x27
  have h12 : p 2 5 := Classical.byContradiction (fun t => c91 h h1 h0 _x9 h2 t h10)
  have h13 : p 1 6 := Classical.byContradiction (fun t => c211 h h1 h0 _x9 t h11 h10)
  have h14 : p 0 5 := Classical.byContradiction (fun t => c115 h t h1 h10 h8 _x9 h2)
  have h15 : ¬ p 3 4 := fun t => c2070 h h13 h9 h12 h7 t h4
  have h16 : ¬ p 2 7 := fun t => c2492 h h5 h13 h6 h7 h12 t
  have h17 : p 0 6 := Classical.byContradiction (fun t => c1783 h t h0 h15 h3 h16 h11)
  have h18 : p 1 4 := Classical.byContradiction (fun t => c323 h h0 _x2 h16 h3 t _x9)
  exact c1498 h h17 h14 _x27 h5 h18 h6
theorem c5733 (_x8 : p 1 2) (_x23 : p 4 5) (_x24 : p 4 6) (_x13 : p 1 7) (_x21 : p 3 6) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 2 := Classical.byContradiction (fun t => c5732 h t _x9 _x26 _x27)
  have h1 : ¬ p 0 3 := fun t => c5712 h t _x9 _x26 _x27
  have h2 : ¬ p 0 4 := fun t => c5679 h t _x9 _x26 _x27
  have h3 : ¬ p 1 5 := fun t => c3592 h t _x9 _x26 _x27
  have h4 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h5 : ¬ p 2 4 := fun t => c2426 h _x13 _x8 t _x24 _x26 _x27
  have h6 : ¬ p 2 6 := fun t => c2434 h _x13 _x8 t _x24 _x23 _x27
  have h7 : ¬ p 0 6 := fun t => c1012 h t h0 _x8 _x13 _x27 _x26
  have h8 : p 2 5 := Classical.byContradiction (fun t => c91 h h2 h1 _x9 h3 t h5)
  have h9 : p 3 7 := Classical.byContradiction (fun t => c1795 h h7 h1 t h4 h5 h6)
  exact c2358 h _x13 _x8 h8 _x26 _x21 h9
theorem c5734 (_x16 : p 2 5) (_x6 : ¬ p 0 6) (_x18 : p 2 7) (_x23 : p 4 5) (_x24 : p 4 6) (_x13 : p 1 7) (_x21 : p 3 6) (_x3 : ¬ p 0 3) (_x25 : ¬ p 4 7) (_x26 : p 5 6) : False := by
  have h0 : ¬ p 1 4 := fun t => c2462 h _x13 t _x24 _x26 _x16 _x18
  have h1 : ¬ p 1 6 := fun t => c2492 h _x13 t _x24 _x23 _x16 _x18
  have h2 : ¬ p 3 7 := fun t => c2618 h _x18 _x16 _x23 _x24 _x21 t
  exact c1339 h _x6 _x3 h2 _x25 h0 h1
theorem c5735 (_x23 : p 4 5) (_x24 : p 4 6) (_x13 : p 1 7) (_x21 : p 3 6) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 2 := Classical.byContradiction (fun t => c5732 h t _x9 _x26 _x27)
  have h1 : ¬ p 0 3 := fun t => c5712 h t _x9 _x26 _x27
  have h2 : ¬ p 0 4 := fun t => c5679 h t _x9 _x26 _x27
  have h3 : ¬ p 1 5 := fun t => c3592 h t _x9 _x26 _x27
  have h4 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h5 : ¬ p 1 2 := fun t => c5733 h t _x23 _x24 _x13 _x21 _x9 _x26 _x27
  have h6 : p 2 7 := Classical.byContradiction (fun t => c327 h h2 h1 _x9 h5 t h4)
  have h7 : ¬ p 0 6 := fun t => c1918 h t h0 h6 _x27 _x23 _x24
  have h8 : ¬ p 2 5 := fun t => c5734 h t h7 h6 _x23 _x24 _x13 _x21 h1 h4 _x26
  have h9 : p 2 4 := Classical.byContradiction (fun t => c91 h h2 h1 _x9 h3 h8 t)
  have h10 : ¬ p 1 6 := fun t => c2496 h _x13 t _x26 _x23 h9 h6
  have h11 : ¬ p 2 3 := fun t => c2578 h h6 t _x21 _x24 _x23 _x27
  exact c457 h h7 h1 h11 h8 h3 h10
theorem c5736 (_x24 : p 4 6) (_x13 : p 1 7) (_x21 : p 3 6) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 2 := Classical.byContradiction (fun t => c5732 h t _x9 _x26 _x27)
  have h1 : ¬ p 0 3 := fun t => c5712 h t _x9 _x26 _x27
  have h2 : ¬ p 0 4 := fun t => c5679 h t _x9 _x26 _x27
  have h3 : ¬ p 1 5 := fun t => c3592 h t _x9 _x26 _x27
  have h4 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h5 : ¬ p 4 5 := fun t => c5735 h t _x24 _x13 _x21 _x9 _x26 _x27
  have h6 : p 0 7 := Classical.byContradiction (fun t => c1229 h t h1 _x9 h3 h5 h4)
  have h7 : ¬ p 2 4 := fun t => c1898 h h6 h0 t _x24 _x26 _x27
  have h8 : ¬ p 2 3 := fun t => c1826 h h6 h0 t _x21 _x26 _x27
  have h9 : p 2 5 := Classical.byContradiction (fun t => c91 h h2 h1 _x9 h3 t h7)
  have h10 : p 0 5 := Classical.byContradiction (fun t => c115 h t h2 h7 h8 _x9 h3)
  have h11 : p 0 1 := Classical.byContradiction (fun t => c45 h h1 t h3 h5 h7 h8)
  have h12 : p 2 7 := Classical.byContradiction (fun t => c2217 h h3 _x9 h8 t h4 h5)
  have h13 : p 1 2 := Classical.byContradiction (fun t => c95 h h2 h1 h8 t h3 h5)
  have h14 : ¬ p 3 7 := fun t => c2358 h _x13 h13 h9 _x26 _x21 t
  have h15 : ¬ p 2 6 := fun t => c1040 h h6 h10 _x26 t h13 _x13
  have h16 : ¬ p 0 6 := fun t => c988 h t h11 h13 h12 _x27 _x26
  exact c1795 h h16 h1 h14 h4 h7 h15
theorem c5737 (_x23 : ¬ p 4 5) (_x13 : p 1 7) (_x21 : p 3 6) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 6 := fun t => c5736 h t _x13 _x21 _x9 _x26 _x27
  have h1 : p 0 2 := Classical.byContradiction (fun t => c5732 h t _x9 _x26 _x27)
  have h2 : ¬ p 0 3 := fun t => c5712 h t _x9 _x26 _x27
  have h3 : ¬ p 0 4 := fun t => c5679 h t _x9 _x26 _x27
  have h4 : ¬ p 1 5 := fun t => c3592 h t _x9 _x26 _x27
  have h5 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h6 : p 0 7 := Classical.byContradiction (fun t => c1229 h t h2 _x9 h4 _x23 h5)
  have h7 : p 0 6 := Classical.byContradiction (fun t => c1109 h t h2 _x9 h4 _x23 h0)
  have h8 : ¬ p 2 3 := fun t => c1826 h h6 h1 t _x21 _x26 _x27
  have h9 : ¬ p 1 2 := fun t => c1012 h h7 h1 t _x13 _x27 _x26
  exact c95 h h3 h2 h8 h9 h4 _x23
theorem c5738 (_x6 : p 0 6) (_x10 : ¬ p 1 4) (_x17 : p 2 6) (_x18 : p 2 7) (_x8 : ¬ p 1 2) (_x23 : p 4 5) (_x21 : p 3 6) (_x2 : p 0 2) (_x3 : ¬ p 0 3) (_x4 : ¬ p 0 4) (_x11 : ¬ p 1 5) (_x25 : ¬ p 4 7) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 3 5 := fun t => c1846 h _x6 _x2 _x18 _x27 t _x21
  have h1 : p 0 7 := Classical.byContradiction (fun t => c1245 h t _x3 h0 _x11 _x10 _x25)
  have h2 : p 2 4 := Classical.byContradiction (fun t => c105 h _x4 _x3 h0 _x11 _x8 t)
  exact c1958 h h1 _x6 _x17 h2 _x23 _x27
theorem c5739 (_x8 : ¬ p 1 2) (_x13 : p 1 7) (_x21 : p 3 6) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 4 5 := Classical.byContradiction (fun t => c5737 h t _x13 _x21 _x9 _x26 _x27)
  have h1 : ¬ p 4 6 := fun t => c5736 h t _x13 _x21 _x9 _x26 _x27
  have h2 : p 0 2 := Classical.byContradiction (fun t => c5732 h t _x9 _x26 _x27)
  have h3 : ¬ p 0 3 := fun t => c5712 h t _x9 _x26 _x27
  have h4 : ¬ p 0 4 := fun t => c5679 h t _x9 _x26 _x27
  have h5 : ¬ p 1 5 := fun t => c3592 h t _x9 _x26 _x27
  have h6 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h7 : p 2 7 := Classical.byContradiction (fun t => c327 h h4 h3 _x9 _x8 t h6)
  have h8 : p 2 6 := Classical.byContradiction (fun t => c207 h h4 h3 _x9 _x8 t h1)
  have h9 : ¬ p 0 1 := fun t => c1008 h h2 t _x13 _x27 _x26 h8
  have h10 : ¬ p 1 4 := fun t => c2454 h _x13 t h0 _x26 h8 h7
  have h11 : ¬ p 0 6 := fun t => c5738 h t h10 h8 h7 _x8 h0 _x21 h2 h3 h4 h5 h6 _x27
  have h12 : p 2 4 := Classical.byContradiction (fun t => c205 h h11 h3 _x9 _x8 t h1)
  have h13 : p 3 7 := Classical.byContradiction (fun t => c1299 h h11 h9 _x9 t h6 h1)
  exact c2598 h h7 h12 h0 _x26 _x21 h13
theorem c5740 (_x15 : p 2 4) (_x18 : p 2 7) (_x6 : ¬ p 0 6) (_x23 : p 4 5) (_x13 : p 1 7) (_x21 : p 3 6) (_x4 : ¬ p 0 4) (_x9 : ¬ p 1 3) (_x25 : ¬ p 4 7) (_x26 : p 5 6) : False := by
  have h0 : ¬ p 1 6 := fun t => c2496 h _x13 t _x26 _x23 _x15 _x18
  have h1 : ¬ p 3 7 := fun t => c2598 h _x18 _x15 _x23 _x26 _x21 t
  exact c1355 h _x6 _x4 _x25 h1 _x9 h0
theorem c5741 (_x13 : p 1 7) (_x21 : p 3 6) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 2 := Classical.byContradiction (fun t => c5732 h t _x9 _x26 _x27)
  have h1 : ¬ p 0 3 := fun t => c5712 h t _x9 _x26 _x27
  have h2 : ¬ p 0 4 := fun t => c5679 h t _x9 _x26 _x27
  have h3 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h4 : ¬ p 4 6 := fun t => c5736 h t _x13 _x21 _x9 _x26 _x27
  have h5 : p 4 5 := Classical.byContradiction (fun t => c5737 h t _x13 _x21 _x9 _x26 _x27)
  have h6 : p 1 2 := Classical.byContradiction (fun t => c5739 h t _x13 _x21 _x9 _x26 _x27)
  have h7 : ¬ p 2 3 := fun t => c2354 h _x13 h6 t _x21 _x26 _x27
  have h8 : ¬ p 0 6 := fun t => c1012 h t h0 h6 _x13 _x27 _x26
  have h9 : p 2 7 := Classical.byContradiction (fun t => c1779 h h8 h1 h7 t h3 h4)
  have h10 : ¬ p 2 4 := fun t => c5740 h t h9 h8 h5 _x13 _x21 h2 _x9 h3 _x26
  have h11 : p 0 1 := Classical.byContradiction (fun t => c133 h h8 t _x9 h7 h10 h4)
  have h12 : p 1 6 := Classical.byContradiction (fun t => c235 h h8 h2 h10 h7 _x9 t)
  exact c1000 h h0 h11 h12 _x26 _x27 h9
theorem c5742 (_x6 : p 0 6) (_x21 : p 3 6) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h1 : ¬ p 0 3 := fun t => c5712 h t _x9 _x26 _x27
  have h2 : ¬ p 0 4 := fun t => c5679 h t _x9 _x26 _x27
  have h3 : ¬ p 1 5 := fun t => c3592 h t _x9 _x26 _x27
  have h4 : ¬ p 1 7 := fun t => c5741 h t _x21 _x9 _x26 _x27
  have h5 : p 3 5 := Classical.byContradiction (fun t => c1247 h h2 h1 t h3 h4 h0)
  have h6 : p 0 2 := Classical.byContradiction (fun t => c5732 h t _x9 _x26 _x27)
  have h7 : ¬ p 2 7 := fun t => c1846 h _x6 h6 t _x27 h5 _x21
  have h8 : p 2 4 := Classical.byContradiction (fun t => c331 h h2 h1 _x9 h4 h7 t)
  have h9 : ¬ p 4 5 := fun t => c1530 h _x6 h6 h8 t h5 _x21
  have h10 : p 0 7 := Classical.byContradiction (fun t => c1229 h t h1 _x9 h3 h9 h0)
  have h11 : p 2 3 := Classical.byContradiction (fun t => c2217 h h3 _x9 t h7 h0 h9)
  exact c1826 h h10 h6 h11 _x21 _x26 _x27
theorem c5743 (_x23 : ¬ p 4 5) (_x21 : p 3 6) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 1 7 := fun t => c5741 h t _x21 _x9 _x26 _x27
  have h1 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h2 : ¬ p 0 3 := fun t => c5712 h t _x9 _x26 _x27
  have h3 : ¬ p 0 6 := fun t => c5742 h t _x21 _x9 _x26 _x27
  have h4 : p 4 6 := Classical.byContradiction (fun t => c1323 h h3 h2 _x9 h0 h1 t)
  have h5 : p 0 2 := Classical.byContradiction (fun t => c5732 h t _x9 _x26 _x27)
  have h6 : ¬ p 0 4 := fun t => c5679 h t _x9 _x26 _x27
  have h7 : ¬ p 1 5 := fun t => c3592 h t _x9 _x26 _x27
  have h8 : p 0 7 := Classical.byContradiction (fun t => c1229 h t h2 _x9 h7 _x23 h1)
  have h9 : p 3 7 := Classical.byContradiction (fun t => c1255 h h6 h2 t h0 h7 _x23)
  have h10 : p 0 5 := Classical.byContradiction (fun t => c1233 h t h2 _x9 h0 h1 _x23)
  have h11 : ¬ p 2 4 := fun t => c1898 h h8 h5 t h4 _x26 _x27
  have h12 : ¬ p 2 7 := fun t => c1844 h h10 h5 t h9 _x21 _x26
  exact c331 h h6 h2 _x9 h0 h12 h11
theorem c5744 (_x18 : ¬ p 2 7) (_x23 : p 4 5) (_x6 : ¬ p 0 6) (_x13 : ¬ p 1 7) (_x21 : p 3 6) (_x2 : p 0 2) (_x3 : ¬ p 0 3) (_x4 : ¬ p 0 4) (_x11 : ¬ p 1 5) (_x9 : ¬ p 1 3) (_x25 : ¬ p 4 7) (_x27 : p 5 7) : False := by
  have h0 : p 4 6 := Classical.byContradiction (fun t => c1323 h _x6 _x3 _x9 _x13 _x25 t)
  have h1 : p 3 5 := Classical.byContradiction (fun t => c1247 h _x4 _x3 t _x11 _x13 _x25)
  have h2 : p 2 4 := Classical.byContradiction (fun t => c331 h _x4 _x3 _x9 _x13 _x18 t)
  have h3 : p 2 6 := Classical.byContradiction (fun t => c647 h _x6 _x3 _x9 _x13 _x18 t)
  have h4 : ¬ p 0 5 := fun t => c1534 h t _x2 h2 h0 _x21 h1
  have h5 : ¬ p 3 7 := fun t => c2600 h h3 h2 _x23 _x27 t _x21
  exact c1283 h h4 _x4 _x25 h5 _x9 _x11
theorem c5745 (_x21 : p 3 6) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 2 := Classical.byContradiction (fun t => c5732 h t _x9 _x26 _x27)
  have h1 : ¬ p 0 3 := fun t => c5712 h t _x9 _x26 _x27
  have h2 : ¬ p 0 4 := fun t => c5679 h t _x9 _x26 _x27
  have h3 : ¬ p 1 5 := fun t => c3592 h t _x9 _x26 _x27
  have h4 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h5 : ¬ p 1 7 := fun t => c5741 h t _x21 _x9 _x26 _x27
  have h6 : p 3 5 := Classical.byContradiction (fun t => c1247 h h2 h1 t h3 h5 h4)
  have h7 : ¬ p 0 6 := fun t => c5742 h t _x21 _x9 _x26 _x27
  have h8 : p 4 6 := Classical.byContradiction (fun t => c1323 h h7 h1 _x9 h5 h4 t)
  have h9 : p 4 5 := Classical.byContradiction (fun t => c5743 h t _x21 _x9 _x26 _x27)
  have h10 : p 2 7 := Classical.byContradiction (fun t => c5744 h t h9 h7 h5 _x21 h0 h1 h2 h3 _x9 h4 _x27)
  have h11 : ¬ p 2 3 := fun t => c2578 h h10 t _x21 h8 h9 _x27
  have h12 : ¬ p 2 4 := fun t => c2602 h h10 t h8 _x21 h6 _x27
  have h13 : p 0 7 := Classical.byContradiction (fun t => c355 h t h2 h12 h11 _x9 h5)
  have h14 : p 1 2 := Classical.byContradiction (fun t => c335 h h2 h1 h11 t h5 h4)
  have h15 : p 1 6 := Classical.byContradiction (fun t => c235 h h7 h2 h12 h11 _x9 t)
  exact c1010 h h13 h0 h14 h15 _x26 _x27
theorem c5746 (_x23 : p 4 5) (_x24 : p 4 6) (_x13 : ¬ p 1 7) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 3 6 := fun t => c5745 h t _x9 _x26 _x27
  have h1 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h2 : ¬ p 0 4 := fun t => c5679 h t _x9 _x26 _x27
  have h3 : p 0 6 := Classical.byContradiction (fun t => c1353 h t h2 h1 _x13 _x9 h0)
  have h4 : ¬ p 0 3 := fun t => c5712 h t _x9 _x26 _x27
  have h5 : ¬ p 1 5 := fun t => c3592 h t _x9 _x26 _x27
  have h6 : p 3 5 := Classical.byContradiction (fun t => c1247 h h2 h4 t h5 _x13 h1)
  have h7 : p 0 2 := Classical.byContradiction (fun t => c5732 h t _x9 _x26 _x27)
  have h8 : ¬ p 2 7 := fun t => c1918 h h3 h7 t _x27 _x23 _x24
  have h9 : ¬ p 2 3 := fun t => c1518 h h3 h7 t h6 _x23 _x24
  have h10 : p 1 2 := Classical.byContradiction (fun t => c327 h h2 h4 _x9 t h8 h1)
  have h11 : p 1 4 := Classical.byContradiction (fun t => c339 h h2 h4 h9 h8 _x13 t)
  exact c722 h h3 h7 h10 h11 _x23 _x26
theorem c5747 (_x24 : p 4 6) (_x13 : ¬ p 1 7) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 3 6 := fun t => c5745 h t _x9 _x26 _x27
  have h1 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h2 : ¬ p 0 4 := fun t => c5679 h t _x9 _x26 _x27
  have h3 : p 0 6 := Classical.byContradiction (fun t => c1353 h t h2 h1 _x13 _x9 h0)
  have h4 : ¬ p 0 3 := fun t => c5712 h t _x9 _x26 _x27
  have h5 : ¬ p 1 5 := fun t => c3592 h t _x9 _x26 _x27
  have h6 : p 3 5 := Classical.byContradiction (fun t => c1247 h h2 h4 t h5 _x13 h1)
  have h7 : p 0 2 := Classical.byContradiction (fun t => c5732 h t _x9 _x26 _x27)
  have h8 : ¬ p 4 5 := fun t => c5746 h t _x24 _x13 _x9 _x26 _x27
  have h9 : p 0 7 := Classical.byContradiction (fun t => c1229 h t h4 _x9 h5 h8 h1)
  have h10 : p 3 7 := Classical.byContradiction (fun t => c1255 h h2 h4 t _x13 h5 h8)
  have h11 : ¬ p 2 4 := fun t => c1898 h h9 h7 t _x24 _x26 _x27
  have h12 : ¬ p 2 7 := fun t => c1842 h h3 h7 t h10 h6 _x26
  exact c331 h h2 h4 _x9 _x13 h12 h11
theorem c5748 (_x13 : ¬ p 1 7) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 3 6 := fun t => c5745 h t _x9 _x26 _x27
  have h1 : p 0 2 := Classical.byContradiction (fun t => c5732 h t _x9 _x26 _x27)
  have h2 : ¬ p 0 3 := fun t => c5712 h t _x9 _x26 _x27
  have h3 : ¬ p 0 4 := fun t => c5679 h t _x9 _x26 _x27
  have h4 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h5 : p 1 6 := Classical.byContradiction (fun t => c1331 h h3 h2 h0 t _x13 h4)
  have h6 : ¬ p 4 6 := fun t => c5747 h t _x13 _x9 _x26 _x27
  have h7 : p 0 7 := Classical.byContradiction (fun t => c1351 h t h3 h6 h0 _x9 _x13)
  have h8 : p 0 1 := Classical.byContradiction (fun t => c1319 h h2 t _x13 h4 h6 h0)
  have h9 : ¬ p 1 2 := fun t => c1010 h h7 h1 t h5 _x26 _x27
  have h10 : ¬ p 2 7 := fun t => c1000 h h1 h8 h5 _x26 _x27 t
  exact c327 h h3 h2 _x9 h9 h10 h4
theorem c5749 (_x18 : ¬ p 2 7) (_x24 : ¬ p 4 6) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 1 5 := fun t => c3592 h t _x9 _x26 _x27
  have h1 : ¬ p 3 6 := fun t => c5745 h t _x9 _x26 _x27
  have h2 : ¬ p 0 4 := fun t => c5679 h t _x9 _x26 _x27
  have h3 : p 0 5 := Classical.byContradiction (fun t => c1163 h t h2 _x24 h1 _x9 h0)
  have h4 : p 1 7 := Classical.byContradiction (fun t => c5748 h t _x9 _x26 _x27)
  have h5 : p 0 2 := Classical.byContradiction (fun t => c5732 h t _x9 _x26 _x27)
  have h6 : ¬ p 0 3 := fun t => c5712 h t _x9 _x26 _x27
  have h7 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h8 : p 1 2 := Classical.byContradiction (fun t => c327 h h2 h6 _x9 t _x18 h7)
  have h9 : p 2 6 := Classical.byContradiction (fun t => c1787 h h2 h6 h1 t _x18 h7)
  have h10 : ¬ p 0 1 := fun t => c1008 h h5 t h4 _x27 _x26 h9
  have h11 : ¬ p 0 7 := fun t => c1040 h t h3 _x26 h9 h8 h4
  exact c1297 h h11 h10 _x9 h1 _x24 h7
theorem c5750 (_x8 : p 1 2) (_x24 : ¬ p 4 6) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h1 : ¬ p 0 3 := fun t => c5712 h t _x9 _x26 _x27
  have h2 : ¬ p 1 5 := fun t => c3592 h t _x9 _x26 _x27
  have h3 : ¬ p 3 6 := fun t => c5745 h t _x9 _x26 _x27
  have h4 : ¬ p 0 4 := fun t => c5679 h t _x9 _x26 _x27
  have h5 : p 0 5 := Classical.byContradiction (fun t => c1163 h t h4 _x24 h3 _x9 h2)
  have h6 : p 1 7 := Classical.byContradiction (fun t => c5748 h t _x9 _x26 _x27)
  have h7 : p 0 2 := Classical.byContradiction (fun t => c5732 h t _x9 _x26 _x27)
  have h8 : p 2 7 := Classical.byContradiction (fun t => c5749 h t _x24 _x9 _x26 _x27)
  have h9 : ¬ p 1 6 := fun t => c1026 h h5 h7 h8 h6 t _x26
  have h10 : p 0 7 := Classical.byContradiction (fun t => c1321 h t h1 _x9 h9 _x24 h0)
  have h11 : p 3 5 := Classical.byContradiction (fun t => c1127 h h4 h1 t h2 h9 _x24)
  have h12 : p 4 5 := Classical.byContradiction (fun t => c1135 h h4 h1 h3 h9 h2 t)
  have h13 : ¬ p 0 6 := fun t => c1012 h t h7 _x8 h6 _x27 _x26
  have h14 : ¬ p 2 4 := fun t => c912 h h10 h5 h12 t _x8 h6
  have h15 : ¬ p 2 3 := fun t => c600 h h10 h5 h11 t _x8 h6
  exact c235 h h13 h4 h14 h15 _x9 h9
theorem c5751 (_x24 : ¬ p 4 6) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 1 7 := Classical.byContradiction (fun t => c5748 h t _x9 _x26 _x27)
  have h1 : ¬ p 3 6 := fun t => c5745 h t _x9 _x26 _x27
  have h2 : p 0 2 := Classical.byContradiction (fun t => c5732 h t _x9 _x26 _x27)
  have h3 : ¬ p 0 3 := fun t => c5712 h t _x9 _x26 _x27
  have h4 : ¬ p 0 4 := fun t => c5679 h t _x9 _x26 _x27
  have h5 : ¬ p 1 5 := fun t => c3592 h t _x9 _x26 _x27
  have h6 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h7 : p 0 5 := Classical.byContradiction (fun t => c1163 h t h4 _x24 h1 _x9 h5)
  have h8 : p 2 7 := Classical.byContradiction (fun t => c5749 h t _x24 _x9 _x26 _x27)
  have h9 : ¬ p 1 6 := fun t => c1026 h h7 h2 h8 h0 t _x26
  have h10 : p 4 5 := Classical.byContradiction (fun t => c1135 h h4 h3 h1 h9 h5 t)
  have h11 : p 3 5 := Classical.byContradiction (fun t => c1127 h h4 h3 t h5 h9 _x24)
  have h12 : p 0 7 := Classical.byContradiction (fun t => c1321 h t h3 _x9 h9 _x24 h6)
  have h13 : ¬ p 1 2 := fun t => c5750 h t _x24 _x9 _x26 _x27
  have h14 : p 2 6 := Classical.byContradiction (fun t => c207 h h4 h3 _x9 h13 t _x24)
  have h15 : p 2 4 := Classical.byContradiction (fun t => c225 h h4 h3 h1 h9 h13 t)
  have h16 : ¬ p 0 1 := fun t => c1008 h h2 t h0 _x27 _x26 h14
  have h17 : ¬ p 3 7 := fun t => c1838 h h12 h2 h14 _x26 h11 t
  have h18 : ¬ p 0 6 := fun t => c1968 h h12 t _x26 h10 h15 h8
  exact c1299 h h18 h16 _x9 h17 h6 _x24
theorem c5752 (_x7 : p 0 7) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 4 6 := Classical.byContradiction (fun t => c5751 h t _x9 _x26 _x27)
  have h1 : p 1 7 := Classical.byContradiction (fun t => c5748 h t _x9 _x26 _x27)
  have h2 : ¬ p 3 6 := fun t => c5745 h t _x9 _x26 _x27
  have h3 : p 0 2 := Classical.byContradiction (fun t => c5732 h t _x9 _x26 _x27)
  have h4 : ¬ p 0 3 := fun t => c5712 h t _x9 _x26 _x27
  have h5 : ¬ p 0 4 := fun t => c5679 h t _x9 _x26 _x27
  have h6 : ¬ p 1 5 := fun t => c3592 h t _x9 _x26 _x27
  have h7 : ¬ p 2 4 := fun t => c1898 h _x7 h3 t h0 _x26 _x27
  have h8 : p 2 5 := Classical.byContradiction (fun t => c91 h h5 h4 _x9 h6 t h7)
  have h9 : ¬ p 1 6 := fun t => c1014 h _x7 h3 h8 _x26 t h1
  have h10 : p 4 5 := Classical.byContradiction (fun t => c1135 h h5 h4 h2 h9 h6 t)
  have h11 : p 2 6 := Classical.byContradiction (fun t => c211 h h5 h4 _x9 h9 t h7)
  exact c1906 h _x7 h3 h11 h0 h10 _x27
theorem c5753 (_x15 : ¬ p 2 4) (_x23 : p 4 5) (_x7 : ¬ p 0 7) (_x24 : p 4 6) (_x13 : p 1 7) (_x21 : ¬ p 3 6) (_x3 : ¬ p 0 3) (_x9 : ¬ p 1 3) (_x25 : ¬ p 4 7) (_x27 : p 5 7) : False := by
  have h0 : p 2 6 := Classical.byContradiction (fun t => c1785 h _x7 _x3 _x21 t _x15 _x25)
  have h1 : p 1 2 := Classical.byContradiction (fun t => c325 h _x7 _x3 _x9 t _x15 _x25)
  exact c2434 h _x13 h1 h0 _x24 _x23 _x27
theorem c5754 (_x10 : p 1 4) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 1 7 := Classical.byContradiction (fun t => c5748 h t _x9 _x26 _x27)
  have h1 : p 4 6 := Classical.byContradiction (fun t => c5751 h t _x9 _x26 _x27)
  have h2 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h3 : ¬ p 0 3 := fun t => c5712 h t _x9 _x26 _x27
  have h4 : ¬ p 3 6 := fun t => c5745 h t _x9 _x26 _x27
  have h5 : ¬ p 0 7 := fun t => c5752 h t _x9 _x26 _x27
  have h6 : ¬ p 1 5 := fun t => c3592 h t _x9 _x26 _x27
  have h7 : p 4 5 := Classical.byContradiction (fun t => c1229 h h5 h3 _x9 h6 t h2)
  have h8 : p 2 4 := Classical.byContradiction (fun t => c5753 h t h7 h5 h1 h0 h4 h3 _x9 h2 _x27)
  have h9 : ¬ p 1 2 := fun t => c2426 h h0 t h8 h1 _x26 _x27
  have h10 : p 0 2 := Classical.byContradiction (fun t => c5732 h t _x9 _x26 _x27)
  have h11 : ¬ p 0 5 := fun t => c856 h t h10 h8 _x10 h0 _x27
  have h12 : ¬ p 2 6 := fun t => c2450 h h0 _x10 h8 t _x26 _x27
  exact c467 h h11 h3 h4 h12 h9 h6
theorem c5755 (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h1 : ¬ p 1 5 := fun t => c3592 h t _x9 _x26 _x27
  have h2 : ¬ p 0 4 := fun t => c5679 h t _x9 _x26 _x27
  have h3 : ¬ p 0 3 := fun t => c5712 h t _x9 _x26 _x27
  have h4 : p 0 2 := Classical.byContradiction (fun t => c5732 h t _x9 _x26 _x27)
  have h5 : ¬ p 3 6 := fun t => c5745 h t _x9 _x26 _x27
  have h6 : p 1 7 := Classical.byContradiction (fun t => c5748 h t _x9 _x26 _x27)
  have h7 : p 4 6 := Classical.byContradiction (fun t => c5751 h t _x9 _x26 _x27)
  have h8 : ¬ p 0 7 := fun t => c5752 h t _x9 _x26 _x27
  have h9 : p 4 5 := Classical.byContradiction (fun t => c1229 h h8 h3 _x9 h1 t h0)
  have h10 : p 2 4 := Classical.byContradiction (fun t => c5753 h t h9 h8 h7 h6 h5 h3 _x9 h0 _x27)
  have h11 : ¬ p 1 2 := fun t => c2426 h h6 t h10 h7 _x26 _x27
  have h12 : p 2 7 := Classical.byContradiction (fun t => c327 h h2 h3 _x9 h11 t h0)
  have h13 : ¬ p 1 4 := fun t => c5754 h t _x9 _x26 _x27
  have h14 : ¬ p 0 6 := fun t => c1918 h t h4 h12 _x27 h9 h7
  exact c1361 h h8 h14 h5 _x9 h13 h0
theorem c5756 (_x10 : ¬ p 1 4) (_x2 : p 0 2) (_x8 : ¬ p 1 2) (_x11 : ¬ p 1 5) (_x21 : ¬ p 3 6) (_x3 : ¬ p 0 3) (_x15 : p 2 4) (_x7 : ¬ p 0 7) (_x13 : p 1 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h1 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h2 : p 2 3 := Classical.byContradiction (fun t => c333 h _x7 _x3 t _x8 _x10 h1)
  have h3 : p 1 6 := Classical.byContradiction (fun t => c1329 h _x7 _x3 _x21 t _x10 h1)
  have h4 : p 3 5 := Classical.byContradiction (fun t => c1245 h _x7 _x3 t _x11 _x10 h1)
  have h5 : ¬ p 4 5 := fun t => c2090 h h3 h0 h2 _x15 t _x26
  have h6 : ¬ p 0 1 := fun t => c528 h _x2 t _x13 _x27 h4 h2
  have h7 : ¬ p 0 5 := fun t => c544 h t _x2 h2 h0 _x13 _x27
  have h8 : ¬ p 2 7 := fun t => c2380 h h3 h0 h2 t _x27 _x26
  exact c801 h h7 h6 _x8 h8 h1 h5
theorem c5757 (_x2 : p 0 2) (_x8 : ¬ p 1 2) (_x27 : p 5 7) (_x11 : ¬ p 1 5) (_x21 : ¬ p 3 6) (_x3 : ¬ p 0 3) (_x15 : p 2 4) (_x7 : ¬ p 0 7) (_x13 : p 1 7) (_x26 : p 5 6) : False := by
  have h0 : p 1 4 := Classical.byContradiction (fun t => c5756 h t _x2 _x8 _x11 _x21 _x3 _x15 _x7 _x13 _x26 _x27)
  have h1 : ¬ p 0 5 := fun t => c856 h t _x2 _x15 h0 _x13 _x27
  have h2 : ¬ p 2 6 := fun t => c2450 h _x13 h0 _x15 t _x26 _x27
  exact c467 h h1 _x3 _x21 h2 _x8 _x11
theorem c5758 (_x8 : ¬ p 1 2) (_x11 : ¬ p 1 5) (_x21 : ¬ p 3 6) (_x3 : ¬ p 0 3) (_x15 : p 2 4) (_x7 : ¬ p 0 7) (_x13 : p 1 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h1 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h2 : ¬ p 0 2 := fun t => c5757 h t _x8 _x27 _x11 _x21 _x3 _x15 _x7 _x13 _x26
  have h3 : p 4 5 := Classical.byContradiction (fun t => c845 h _x7 h2 _x8 _x11 t h1)
  have h4 : ¬ p 2 3 := fun t => c2210 h _x13 h0 t _x15 h3 _x27
  have h5 : p 4 6 := Classical.byContradiction (fun t => c1753 h _x7 h2 h4 _x21 t h1)
  have h6 : p 1 4 := Classical.byContradiction (fun t => c333 h _x7 _x3 h4 _x8 t h1)
  have h7 : ¬ p 3 4 := fun t => c2498 h _x13 h0 t h5 _x26 _x27
  have h8 : ¬ p 2 6 := fun t => c2450 h _x13 h6 _x15 t _x26 _x27
  exact c1761 h _x7 h2 h8 _x21 h7 h1
theorem c5759 (_x2 : ¬ p 0 2) (_x11 : ¬ p 1 5) (_x21 : ¬ p 3 6) (_x3 : ¬ p 0 3) (_x15 : p 2 4) (_x7 : ¬ p 0 7) (_x13 : p 1 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 1 2 := Classical.byContradiction (fun t => c5758 h t _x11 _x21 _x3 _x15 _x7 _x13 _x26 _x27)
  have h1 : ¬ p 4 6 := fun t => c2426 h _x13 h0 _x15 t _x26 _x27
  have h2 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h3 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h4 : p 2 7 := Classical.byContradiction (fun t => c1775 h _x3 _x2 t h3 h1 _x21)
  have h5 : p 2 3 := Classical.byContradiction (fun t => c1753 h _x7 _x2 t _x21 h1 h3)
  have h6 : ¬ p 1 6 := fun t => c2380 h t h2 h5 h4 _x27 _x26
  have h7 : ¬ p 2 6 := fun t => c2378 h _x13 h2 h5 t _x26 _x27
  have h8 : ¬ p 4 5 := fun t => c2210 h _x13 h2 h5 _x15 t _x27
  have h9 : p 2 5 := Classical.byContradiction (fun t => c431 h _x3 _x2 t _x11 h6 _x21)
  have h10 : p 0 5 := Classical.byContradiction (fun t => c1485 h _x7 t _x11 h6 h1 h3)
  have h11 : p 1 4 := Classical.byContradiction (fun t => c1329 h _x7 _x3 _x21 h6 t h3)
  have h12 : p 0 4 := Classical.byContradiction (fun t => c751 h t _x2 h7 h6 _x11 h8)
  exact c112 h h10 h12 h11 h2 h5 h9
theorem c5760 (_x10 : p 1 4) (_x11 : ¬ p 1 5) (_x21 : ¬ p 3 6) (_x3 : ¬ p 0 3) (_x15 : p 2 4) (_x7 : ¬ p 0 7) (_x13 : p 1 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 2 := Classical.byContradiction (fun t => c5759 h t _x11 _x21 _x3 _x15 _x7 _x13 _x26 _x27)
  have h1 : p 1 2 := Classical.byContradiction (fun t => c5758 h t _x11 _x21 _x3 _x15 _x7 _x13 _x26 _x27)
  have h2 : ¬ p 4 6 := fun t => c2426 h _x13 h1 _x15 t _x26 _x27
  have h3 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h4 : ¬ p 0 5 := fun t => c856 h t h0 _x15 _x10 _x13 _x27
  have h5 : ¬ p 2 6 := fun t => c2450 h _x13 _x10 _x15 t _x26 _x27
  have h6 : p 1 6 := Classical.byContradiction (fun t => c1485 h _x7 h4 _x11 t h2 h3)
  have h7 : p 3 5 := Classical.byContradiction (fun t => c2013 h _x7 h4 t _x21 h2 h3)
  have h8 : p 2 3 := Classical.byContradiction (fun t => c1777 h _x7 _x3 t h5 h2 h3)
  exact c2126 h h6 _x10 _x15 h8 h7 _x26
theorem c5761 (_x11 : ¬ p 1 5) (_x21 : ¬ p 3 6) (_x3 : ¬ p 0 3) (_x15 : p 2 4) (_x7 : ¬ p 0 7) (_x13 : p 1 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h1 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h2 : p 1 2 := Classical.byContradiction (fun t => c5758 h t _x11 _x21 _x3 _x15 _x7 _x13 _x26 _x27)
  have h3 : ¬ p 4 6 := fun t => c2426 h _x13 h2 _x15 t _x26 _x27
  have h4 : p 0 2 := Classical.byContradiction (fun t => c5759 h t _x11 _x21 _x3 _x15 _x7 _x13 _x26 _x27)
  have h5 : ¬ p 1 4 := fun t => c5760 h t _x11 _x21 _x3 _x15 _x7 _x13 _x26 _x27
  have h6 : p 1 6 := Classical.byContradiction (fun t => c1329 h _x7 _x3 _x21 t h5 h1)
  have h7 : p 0 5 := Classical.byContradiction (fun t => c1137 h t _x3 _x21 h3 h5 _x11)
  have h8 : ¬ p 2 6 := fun t => c1020 h h7 h4 t h6 _x13 _x27
  have h9 : ¬ p 2 3 := fun t => c544 h h7 h4 t h0 _x13 _x27
  exact c1777 h _x7 _x3 h9 h8 h3 h1
theorem c5762 (_x14 : ¬ p 2 3) (_x17 : ¬ p 2 6) (_x10 : ¬ p 1 4) (_x3 : ¬ p 0 3) (_x15 : p 2 4) (_x7 : ¬ p 0 7) (_x13 : p 1 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h1 : p 1 2 := Classical.byContradiction (fun t => c333 h _x7 _x3 _x14 t _x10 h0)
  have h2 : p 4 6 := Classical.byContradiction (fun t => c1777 h _x7 _x3 _x14 _x17 t h0)
  exact c2426 h _x13 h1 _x15 h2 _x26 _x27
theorem c5763 (_x17 : ¬ p 2 6) (_x12 : p 1 6) (_x10 : ¬ p 1 4) (_x2 : p 0 2) (_x11 : p 1 5) (_x3 : ¬ p 0 3) (_x15 : p 2 4) (_x7 : ¬ p 0 7) (_x13 : p 1 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h1 : p 2 3 := Classical.byContradiction (fun t => c5762 h t _x17 _x10 _x3 _x15 _x7 _x13 _x26 _x27)
  have h2 : ¬ p 4 6 := fun t => c2092 h _x11 h0 h1 _x15 t _x26
  have h3 : ¬ p 4 5 := fun t => c2090 h _x12 h0 h1 _x15 t _x26
  have h4 : ¬ p 0 5 := fun t => c544 h t _x2 h1 h0 _x13 _x27
  have h5 : ¬ p 2 7 := fun t => c2380 h _x12 h0 h1 t _x27 _x26
  exact c1945 h _x7 h4 h3 h2 _x17 h5
theorem c5764 (_x10 : ¬ p 1 4) (_x2 : p 0 2) (_x21 : ¬ p 3 6) (_x3 : ¬ p 0 3) (_x15 : p 2 4) (_x7 : ¬ p 0 7) (_x13 : p 1 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 1 5 := Classical.byContradiction (fun t => c5761 h t _x21 _x3 _x15 _x7 _x13 _x26 _x27)
  have h1 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h2 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h3 : p 1 6 := Classical.byContradiction (fun t => c1329 h _x7 _x3 _x21 t _x10 h2)
  have h4 : p 2 6 := Classical.byContradiction (fun t => c5763 h t h3 _x10 _x2 h0 _x3 _x15 _x7 _x13 _x26 _x27)
  have h5 : ¬ p 2 3 := fun t => c2378 h _x13 h1 t h4 _x26 _x27
  have h6 : ¬ p 0 1 := fun t => c1008 h _x2 t _x13 _x27 _x26 h4
  have h7 : p 1 2 := Classical.byContradiction (fun t => c333 h _x7 _x3 h5 t _x10 h2)
  have h8 : ¬ p 4 6 := fun t => c2426 h _x13 h7 _x15 t _x26 _x27
  have h9 : ¬ p 3 7 := fun t => c2368 h h1 h7 h4 _x26 _x27 t
  exact c1301 h _x7 h6 _x10 h8 _x21 h9
theorem c5765 (_x14 : ¬ p 2 3) (_x6 : ¬ p 0 6) (_x17 : ¬ p 2 6) (_x3 : ¬ p 0 3) (_x7 : ¬ p 0 7) (_x13 : p 1 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h1 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h2 : p 4 6 := Classical.byContradiction (fun t => c1777 h _x7 _x3 _x14 _x17 t h1)
  have h3 : p 3 4 := Classical.byContradiction (fun t => c1813 h _x7 _x6 _x17 _x14 t h1)
  exact c2498 h _x13 h0 h3 h2 _x26 _x27
theorem c5766 (_x2 : p 0 2) (_x21 : ¬ p 3 6) (_x3 : ¬ p 0 3) (_x15 : p 2 4) (_x7 : ¬ p 0 7) (_x13 : p 1 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 1 5 := Classical.byContradiction (fun t => c5761 h t _x21 _x3 _x15 _x7 _x13 _x26 _x27)
  have h1 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h2 : p 1 4 := Classical.byContradiction (fun t => c5764 h t _x2 _x21 _x3 _x15 _x7 _x13 _x26 _x27)
  have h3 : ¬ p 0 5 := fun t => c856 h t _x2 _x15 h2 _x13 _x27
  have h4 : ¬ p 2 6 := fun t => c2450 h _x13 h2 _x15 t _x26 _x27
  have h5 : ¬ p 0 6 := fun t => c734 h t _x2 _x15 h2 h0 _x26
  have h6 : p 2 3 := Classical.byContradiction (fun t => c5765 h t h5 h4 _x3 _x7 _x13 _x26 _x27)
  have h7 : ¬ p 3 7 := fun t => c2248 h h0 h2 _x15 h6 t _x27
  have h8 : ¬ p 4 6 := fun t => c2092 h h0 h1 h6 _x15 t _x26
  have h9 : ¬ p 4 5 := fun t => c2210 h _x13 h1 h6 _x15 t _x27
  exact c2017 h _x7 h3 h9 h8 _x21 h7
theorem c5767 (_x19 : p 3 4) (_x2 : ¬ p 0 2) (_x11 : p 1 5) (_x21 : ¬ p 3 6) (_x3 : ¬ p 0 3) (_x15 : p 2 4) (_x13 : p 1 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h1 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h2 : ¬ p 4 6 := fun t => c2498 h _x13 h0 _x19 t _x26 _x27
  have h3 : ¬ p 2 7 := fun t => c2224 h _x11 h0 _x19 _x15 t _x27
  exact c1775 h _x3 _x2 h3 h1 h2 _x21
theorem c5768 (_x21 : ¬ p 3 6) (_x3 : ¬ p 0 3) (_x15 : p 2 4) (_x7 : ¬ p 0 7) (_x13 : p 1 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h1 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h2 : p 1 5 := Classical.byContradiction (fun t => c5761 h t _x21 _x3 _x15 _x7 _x13 _x26 _x27)
  have h3 : ¬ p 0 2 := fun t => c5766 h t _x21 _x3 _x15 _x7 _x13 _x26 _x27
  have h4 : ¬ p 3 4 := fun t => c5767 h t h3 h2 _x21 _x3 _x15 _x13 _x26 _x27
  have h5 : p 2 6 := Classical.byContradiction (fun t => c1761 h _x7 h3 t _x21 h4 h1)
  have h6 : ¬ p 2 3 := fun t => c2378 h _x13 h0 t h5 _x26 _x27
  have h7 : ¬ p 1 4 := fun t => c2450 h _x13 t _x15 h5 _x26 _x27
  have h8 : p 4 6 := Classical.byContradiction (fun t => c1753 h _x7 h3 h6 _x21 t h1)
  have h9 : p 1 2 := Classical.byContradiction (fun t => c333 h _x7 _x3 h6 t h7 h1)
  exact c2426 h _x13 h9 _x15 h8 _x26 _x27
theorem c5769 (_x17 : p 2 6) (_x3 : ¬ p 0 3) (_x15 : p 2 4) (_x7 : ¬ p 0 7) (_x13 : p 1 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 3 6 := Classical.byContradiction (fun t => c5768 h t _x3 _x15 _x7 _x13 _x26 _x27)
  have h1 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h2 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h3 : ¬ p 2 5 := fun t => c2386 h _x13 h1 h0 _x17 t _x27
  have h4 : ¬ p 2 3 := fun t => c2378 h _x13 h1 t _x17 _x26 _x27
  have h5 : ¬ p 1 4 := fun t => c2450 h _x13 t _x15 _x17 _x26 _x27
  have h6 : p 4 5 := Classical.byContradiction (fun t => c1685 h _x7 _x3 h4 h3 t h2)
  have h7 : p 1 2 := Classical.byContradiction (fun t => c333 h _x7 _x3 h4 t h5 h2)
  exact c2060 h h1 h7 _x15 h6 _x26 h0
theorem c5770 (_x10 : ¬ p 1 4) (_x3 : ¬ p 0 3) (_x15 : p 2 4) (_x7 : ¬ p 0 7) (_x13 : p 1 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 2 6 := fun t => c5769 h t _x3 _x15 _x7 _x13 _x26 _x27
  have h1 : p 3 6 := Classical.byContradiction (fun t => c5768 h t _x3 _x15 _x7 _x13 _x26 _x27)
  have h2 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h3 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h4 : p 2 3 := Classical.byContradiction (fun t => c5762 h t h0 _x10 _x3 _x15 _x7 _x13 _x26 _x27)
  have h5 : ¬ p 1 2 := fun t => c2354 h _x13 t h4 h1 _x26 _x27
  have h6 : ¬ p 4 5 := fun t => c2210 h _x13 h2 h4 _x15 t _x27
  have h7 : p 0 6 := Classical.byContradiction (fun t => c977 h _x7 t h0 h5 _x10 h3)
  have h8 : ¬ p 0 5 := fun t => c1426 h h7 t _x27 _x13 h2 h1
  have h9 : p 2 5 := Classical.byContradiction (fun t => c905 h _x7 h8 t h5 _x10 h3)
  have h10 : p 2 7 := Classical.byContradiction (fun t => c909 h _x7 h8 h6 _x10 h5 t)
  exact c2390 h _x13 h2 h1 _x26 h9 h10
theorem c5771 (_x14 : p 2 3) (_x3 : ¬ p 0 3) (_x15 : p 2 4) (_x7 : ¬ p 0 7) (_x13 : p 1 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h1 : p 3 6 := Classical.byContradiction (fun t => c5768 h t _x3 _x15 _x7 _x13 _x26 _x27)
  have h2 : p 1 4 := Classical.byContradiction (fun t => c5770 h t _x3 _x15 _x7 _x13 _x26 _x27)
  have h3 : ¬ p 2 5 := fun t => c2124 h h2 h0 h1 _x26 t _x15
  have h4 : ¬ p 2 6 := fun t => c5769 h t _x3 _x15 _x7 _x13 _x26 _x27
  have h5 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h6 : ¬ p 1 5 := fun t => c2128 h t h2 _x15 _x14 h1 _x26
  have h7 : ¬ p 1 2 := fun t => c2354 h _x13 t _x14 h1 _x26 _x27
  have h8 : ¬ p 4 5 := fun t => c2210 h _x13 h0 _x14 _x15 t _x27
  have h9 : p 0 2 := Classical.byContradiction (fun t => c845 h _x7 t h7 h6 h8 h5)
  have h10 : p 0 6 := Classical.byContradiction (fun t => c1959 h _x7 t h4 h3 h8 h5)
  exact c190 h h10 h9 _x15 h2 h0 h1
theorem c5772 (_x3 : ¬ p 0 3) (_x15 : p 2 4) (_x7 : ¬ p 0 7) (_x13 : p 1 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h1 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h2 : p 3 6 := Classical.byContradiction (fun t => c5768 h t _x3 _x15 _x7 _x13 _x26 _x27)
  have h3 : ¬ p 2 6 := fun t => c5769 h t _x3 _x15 _x7 _x13 _x26 _x27
  have h4 : p 1 4 := Classical.byContradiction (fun t => c5770 h t _x3 _x15 _x7 _x13 _x26 _x27)
  have h5 : ¬ p 2 5 := fun t => c2124 h h4 h0 h2 _x26 t _x15
  have h6 : ¬ p 2 3 := fun t => c5771 h t _x3 _x15 _x7 _x13 _x26 _x27
  have h7 : p 4 6 := Classical.byContradiction (fun t => c1777 h _x7 _x3 h6 h3 t h1)
  have h8 : p 4 5 := Classical.byContradiction (fun t => c1685 h _x7 _x3 h6 h5 t h1)
  exact c2506 h _x13 h0 h2 h7 h8 _x27
theorem c5773 (_x10 : p 1 4) (_x21 : p 3 6) (_x17 : ¬ p 2 6) (_x15 : p 2 4) (_x7 : ¬ p 0 7) (_x13 : p 1 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h1 : p 0 3 := Classical.byContradiction (fun t => c5772 h t _x15 _x7 _x13 _x26 _x27)
  have h2 : ¬ p 0 6 := fun t => c1396 h t h1 h0 _x13 _x27 _x26
  have h3 : ¬ p 0 2 := fun t => c5541 h h1 t
  have h4 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h5 : ¬ p 3 4 := fun t => c2522 h _x13 _x10 t _x21 _x26 _x27
  have h6 : ¬ p 2 5 := fun t => c2124 h _x10 h0 _x21 _x26 t _x15
  have h7 : p 3 5 := Classical.byContradiction (fun t => c1657 h _x7 h3 h6 t h5 h4)
  have h8 : p 2 3 := Classical.byContradiction (fun t => c1813 h _x7 h2 _x17 t h5 h4)
  exact c2246 h _x13 _x10 _x15 h8 h7 _x27
theorem c5774 (_x21 : p 3 6) (_x17 : ¬ p 2 6) (_x15 : p 2 4) (_x7 : ¬ p 0 7) (_x13 : p 1 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h1 : p 0 3 := Classical.byContradiction (fun t => c5772 h t _x15 _x7 _x13 _x26 _x27)
  have h2 : ¬ p 0 6 := fun t => c1396 h t h1 h0 _x13 _x27 _x26
  have h3 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h4 : ¬ p 0 1 := fun t => c1392 h h1 t _x13 _x27 _x26 _x21
  have h5 : ¬ p 1 4 := fun t => c5773 h t _x21 _x17 _x15 _x7 _x13 _x26 _x27
  have h6 : p 1 2 := Classical.byContradiction (fun t => c977 h _x7 h2 _x17 t h5 h3)
  have h7 : p 2 7 := Classical.byContradiction (fun t => c919 h h2 h4 h5 h3 t _x17)
  exact c2376 h h0 h6 h7 _x27 _x26 _x21
theorem c5775 (_x17 : ¬ p 2 6) (_x15 : p 2 4) (_x7 : ¬ p 0 7) (_x13 : p 1 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h1 : p 0 3 := Classical.byContradiction (fun t => c5772 h t _x15 _x7 _x13 _x26 _x27)
  have h2 : ¬ p 0 6 := fun t => c1396 h t h1 h0 _x13 _x27 _x26
  have h3 : ¬ p 0 2 := fun t => c5541 h h1 t
  have h4 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h5 : ¬ p 3 6 := fun t => c5774 h t _x17 _x15 _x7 _x13 _x26 _x27
  have h6 : p 3 4 := Classical.byContradiction (fun t => c1761 h _x7 h3 _x17 h5 t h4)
  have h7 : ¬ p 2 5 := fun t => c2222 h _x13 h0 h6 _x15 t _x27
  have h8 : ¬ p 4 6 := fun t => c2498 h _x13 h0 h6 t _x26 _x27
  have h9 : p 4 5 := Classical.byContradiction (fun t => c1959 h _x7 h2 _x17 h7 t h4)
  have h10 : p 2 3 := Classical.byContradiction (fun t => c1753 h _x7 h3 t h5 h8 h4)
  exact c2210 h _x13 h0 h10 _x15 h9 _x27
theorem c5776 (_x21 : ¬ p 3 6) (_x15 : p 2 4) (_x7 : ¬ p 0 7) (_x13 : p 1 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 2 6 := Classical.byContradiction (fun t => c5775 h t _x15 _x7 _x13 _x26 _x27)
  have h1 : ¬ p 1 4 := fun t => c2450 h _x13 t _x15 h0 _x26 _x27
  have h2 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h3 : ¬ p 2 3 := fun t => c2378 h _x13 h2 t h0 _x26 _x27
  have h4 : p 0 3 := Classical.byContradiction (fun t => c5772 h t _x15 _x7 _x13 _x26 _x27)
  have h5 : ¬ p 0 6 := fun t => c1396 h t h4 h2 _x13 _x27 _x26
  have h6 : ¬ p 0 2 := fun t => c5541 h h4 t
  have h7 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h8 : p 4 6 := Classical.byContradiction (fun t => c1753 h _x7 h6 h3 _x21 t h7)
  have h9 : ¬ p 3 4 := fun t => c2498 h _x13 h2 t h8 _x26 _x27
  have h10 : ¬ p 1 2 := fun t => c2426 h _x13 t _x15 h8 _x26 _x27
  exact c173 h h5 h6 h10 h1 h9 _x21
theorem c5777 (_x15 : p 2 4) (_x7 : ¬ p 0 7) (_x13 : p 1 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h1 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h2 : p 0 3 := Classical.byContradiction (fun t => c5772 h t _x15 _x7 _x13 _x26 _x27)
  have h3 : ¬ p 0 2 := fun t => c5541 h h2 t
  have h4 : p 2 6 := Classical.byContradiction (fun t => c5775 h t _x15 _x7 _x13 _x26 _x27)
  have h5 : ¬ p 2 3 := fun t => c2378 h _x13 h0 t h4 _x26 _x27
  have h6 : ¬ p 1 4 := fun t => c2450 h _x13 t _x15 h4 _x26 _x27
  have h7 : p 3 6 := Classical.byContradiction (fun t => c5776 h t _x15 _x7 _x13 _x26 _x27)
  have h8 : ¬ p 0 1 := fun t => c1392 h h2 t _x13 _x27 _x26 h7
  have h9 : p 3 7 := Classical.byContradiction (fun t => c275 h h3 h8 h6 h1 t h5)
  have h10 : ¬ p 1 2 := fun t => c2368 h h0 t h4 _x26 _x27 h9
  have h11 : ¬ p 3 4 := fun t => c2596 h h4 _x15 t h9 _x27 _x26
  exact c241 h _x7 h8 h10 h5 h11 h1
theorem c5778 (_x8 : ¬ p 1 2) (_x10 : ¬ p 1 4) (_x19 : ¬ p 3 4) (_x14 : ¬ p 2 3) (_x21 : p 3 6) (_x7 : ¬ p 0 7) (_x13 : p 1 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h1 : p 0 3 := Classical.byContradiction (fun t => c333 h _x7 t _x14 _x8 _x10 h0)
  have h2 : p 0 1 := Classical.byContradiction (fun t => c241 h _x7 t _x8 _x14 _x19 h0)
  exact c1392 h h1 h2 _x13 _x27 _x26 _x21
theorem c5779 (_x17 : p 2 6) (_x3 : ¬ p 0 3) (_x8 : p 1 2) (_x21 : p 3 6) (_x7 : ¬ p 0 7) (_x13 : p 1 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 2 4 := fun t => c5777 h t _x7 _x13 _x26 _x27
  have h1 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h2 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h3 : ¬ p 2 5 := fun t => c2386 h _x13 h1 _x21 _x17 t _x27
  have h4 : ¬ p 3 5 := fun t => c2362 h _x13 _x8 _x17 _x21 t _x27
  exact c1701 h _x7 _x3 h4 h3 h0 h2
theorem c5780 (_x10 : ¬ p 1 4) (_x19 : ¬ p 3 4) (_x14 : ¬ p 2 3) (_x21 : p 3 6) (_x7 : ¬ p 0 7) (_x13 : p 1 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 2 4 := fun t => c5777 h t _x7 _x13 _x26 _x27
  have h1 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h2 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h3 : p 1 2 := Classical.byContradiction (fun t => c5778 h t _x10 _x19 _x14 _x21 _x7 _x13 _x26 _x27)
  have h4 : ¬ p 2 7 := fun t => c2376 h h1 h3 t _x27 _x26 _x21
  have h5 : p 0 1 := Classical.byContradiction (fun t => c269 h _x7 t _x10 _x19 _x14 h4)
  have h6 : ¬ p 0 3 := fun t => c1392 h t h5 _x13 _x27 _x26 _x21
  have h7 : ¬ p 2 6 := fun t => c5779 h t h6 h3 _x21 _x7 _x13 _x26 _x27
  have h8 : p 0 6 := Classical.byContradiction (fun t => c5765 h _x14 t h7 h6 _x7 _x13 _x26 _x27)
  have h9 : ¬ p 0 5 := fun t => c1426 h h8 t _x27 _x13 h1 _x21
  have h10 : ¬ p 3 5 := fun t => c1390 h h8 h5 _x13 _x27 t _x21
  exact c1745 h _x7 h9 h10 _x14 h0 h2
theorem c5781 (_x3 : ¬ p 0 3) (_x8 : p 1 2) (_x19 : ¬ p 3 4) (_x14 : ¬ p 2 3) (_x21 : p 3 6) (_x7 : ¬ p 0 7) (_x13 : p 1 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h1 : ¬ p 2 7 := fun t => c2376 h h0 _x8 t _x27 _x26 _x21
  have h2 : p 1 4 := Classical.byContradiction (fun t => c5780 h t _x19 _x14 _x21 _x7 _x13 _x26 _x27)
  have h3 : ¬ p 2 4 := fun t => c5777 h t _x7 _x13 _x26 _x27
  have h4 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h5 : ¬ p 2 6 := fun t => c5779 h t _x3 _x8 _x21 _x7 _x13 _x26 _x27
  have h6 : p 0 6 := Classical.byContradiction (fun t => c5765 h _x14 t h5 _x3 _x7 _x13 _x26 _x27)
  have h7 : p 4 6 := Classical.byContradiction (fun t => c1781 h _x7 _x3 _x19 t h5 h1)
  have h8 : ¬ p 0 5 := fun t => c1426 h h6 t _x27 _x13 h0 _x21
  have h9 : ¬ p 3 5 := fun t => c2530 h _x13 h2 h7 _x21 t _x27
  exact c1745 h _x7 h8 h9 _x14 h3 h4
theorem c5782 (_x8 : p 1 2) (_x19 : ¬ p 3 4) (_x14 : ¬ p 2 3) (_x21 : p 3 6) (_x7 : ¬ p 0 7) (_x13 : p 1 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h1 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h2 : p 0 3 := Classical.byContradiction (fun t => c5781 h t _x8 _x19 _x14 _x21 _x7 _x13 _x26 _x27)
  have h3 : ¬ p 0 6 := fun t => c1396 h t h2 h0 _x13 _x27 _x26
  have h4 : p 2 6 := Classical.byContradiction (fun t => c1813 h _x7 h3 t _x14 _x19 h1)
  have h5 : ¬ p 2 5 := fun t => c2386 h _x13 h0 _x21 h4 t _x27
  have h6 : ¬ p 0 5 := fun t => c448 h t h2 h0 _x8 h4 _x26
  exact c1741 h _x7 h6 h5 _x14 _x19 h1
theorem c5783 (_x17 : p 2 6) (_x19 : ¬ p 3 4) (_x14 : ¬ p 2 3) (_x21 : p 3 6) (_x7 : ¬ p 0 7) (_x13 : p 1 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h1 : ¬ p 1 2 := fun t => c5782 h t _x19 _x14 _x21 _x7 _x13 _x26 _x27
  have h2 : p 0 1 := Classical.byContradiction (fun t => c241 h _x7 t h1 _x14 _x19 h0)
  have h3 : ¬ p 0 3 := fun t => c1392 h t h2 _x13 _x27 _x26 _x21
  have h4 : p 1 4 := Classical.byContradiction (fun t => c5780 h t _x19 _x14 _x21 _x7 _x13 _x26 _x27)
  have h5 : ¬ p 2 4 := fun t => c5777 h t _x7 _x13 _x26 _x27
  have h6 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h7 : ¬ p 2 5 := fun t => c2386 h _x13 h6 _x21 _x17 t _x27
  have h8 : p 3 5 := Classical.byContradiction (fun t => c1701 h _x7 h3 t h7 h5 h0)
  have h9 : ¬ p 2 7 := fun t => c2382 h _x13 h6 h8 _x26 _x17 t
  have h10 : ¬ p 0 6 := fun t => c1390 h t h2 _x13 _x27 h8 _x21
  have h11 : ¬ p 4 6 := fun t => c2530 h _x13 h4 t _x21 h8 _x27
  exact c1823 h _x7 h10 h11 _x19 _x14 h9
theorem c5784 (_x19 : ¬ p 3 4) (_x14 : ¬ p 2 3) (_x21 : p 3 6) (_x7 : ¬ p 0 7) (_x13 : p 1 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 2 4 := fun t => c5777 h t _x7 _x13 _x26 _x27
  have h1 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h2 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h3 : ¬ p 1 2 := fun t => c5782 h t _x19 _x14 _x21 _x7 _x13 _x26 _x27
  have h4 : p 0 1 := Classical.byContradiction (fun t => c241 h _x7 t h3 _x14 _x19 h2)
  have h5 : ¬ p 0 3 := fun t => c1392 h t h4 _x13 _x27 _x26 _x21
  have h6 : ¬ p 2 6 := fun t => c5783 h t _x19 _x14 _x21 _x7 _x13 _x26 _x27
  have h7 : p 0 6 := Classical.byContradiction (fun t => c5765 h _x14 t h6 h5 _x7 _x13 _x26 _x27)
  have h8 : ¬ p 0 5 := fun t => c1426 h h7 t _x27 _x13 h1 _x21
  have h9 : ¬ p 3 5 := fun t => c1390 h h7 h4 _x13 _x27 t _x21
  exact c1745 h _x7 h8 h9 _x14 h0 h2
theorem c5785 (_x3 : ¬ p 0 3) (_x14 : ¬ p 2 3) (_x21 : p 3 6) (_x7 : ¬ p 0 7) (_x13 : p 1 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h1 : p 3 4 := Classical.byContradiction (fun t => c5784 h t _x14 _x21 _x7 _x13 _x26 _x27)
  have h2 : ¬ p 4 6 := fun t => c2498 h _x13 h0 h1 t _x26 _x27
  have h3 : ¬ p 1 4 := fun t => c2522 h _x13 t h1 _x21 _x26 _x27
  have h4 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h5 : p 1 2 := Classical.byContradiction (fun t => c333 h _x7 _x3 _x14 t h3 h4)
  have h6 : ¬ p 2 6 := fun t => c5779 h t _x3 h5 _x21 _x7 _x13 _x26 _x27
  exact c1777 h _x7 _x3 _x14 h6 h2 h4
theorem c5786 (_x22 : p 3 7) (_x1 : ¬ p 0 1) (_x6 : ¬ p 0 6) (_x24 : ¬ p 4 6) (_x10 : ¬ p 1 4) (_x19 : p 3 4) (_x21 : p 3 6) (_x15 : ¬ p 2 4) (_x7 : ¬ p 0 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h1 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h2 : ¬ p 1 2 := fun t => c3340 h t _x22 _x1 _x7 _x10 h0 _x21 _x24 _x26 _x27
  have h3 : p 2 6 := Classical.byContradiction (fun t => c913 h _x7 _x1 h2 t _x24 h1)
  have h4 : p 2 7 := Classical.byContradiction (fun t => c981 h _x7 _x6 _x24 _x10 h2 t)
  have h5 : p 4 5 := Classical.byContradiction (fun t => c3341 h h2 _x6 t _x1 _x7 _x10 h0 _x21 _x15 _x24 _x26)
  exact c2640 h h4 h3 _x26 h5 _x19 _x22
theorem c5787 (_x14 : ¬ p 2 3) (_x21 : p 3 6) (_x7 : ¬ p 0 7) (_x13 : p 1 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 2 4 := fun t => c5777 h t _x7 _x13 _x26 _x27
  have h1 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h2 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h3 : p 3 4 := Classical.byContradiction (fun t => c5784 h t _x14 _x21 _x7 _x13 _x26 _x27)
  have h4 : ¬ p 1 4 := fun t => c2522 h _x13 t h3 _x21 _x26 _x27
  have h5 : ¬ p 4 6 := fun t => c2498 h _x13 h1 h3 t _x26 _x27
  have h6 : p 0 3 := Classical.byContradiction (fun t => c5785 h t _x14 _x21 _x7 _x13 _x26 _x27)
  have h7 : ¬ p 0 6 := fun t => c1396 h t h6 h1 _x13 _x27 _x26
  have h8 : ¬ p 0 1 := fun t => c1392 h h6 t _x13 _x27 _x26 _x21
  have h9 : ¬ p 3 7 := fun t => c5786 h t h8 h7 h5 h4 h3 _x21 h0 _x7 _x26 _x27
  have h10 : ¬ p 0 2 := fun t => c5541 h h6 t
  exact c1755 h h7 h10 _x14 h9 h2 h5
theorem c5788 (_x3 : p 0 3) (_x21 : p 3 6) (_x7 : ¬ p 0 7) (_x13 : p 1 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h1 : p 2 3 := Classical.byContradiction (fun t => c5787 h t _x21 _x7 _x13 _x26 _x27)
  have h2 : ¬ p 2 6 := fun t => c2378 h _x13 h0 h1 t _x26 _x27
  have h3 : ¬ p 1 2 := fun t => c2354 h _x13 t h1 _x21 _x26 _x27
  have h4 : ¬ p 2 4 := fun t => c5777 h t _x7 _x13 _x26 _x27
  have h5 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h6 : ¬ p 0 6 := fun t => c1396 h t _x3 h0 _x13 _x27 _x26
  have h7 : ¬ p 0 1 := fun t => c1392 h _x3 t _x13 _x27 _x26 _x21
  have h8 : p 1 6 := Classical.byContradiction (fun t => c973 h _x7 h6 t h3 h4 h5)
  have h9 : p 1 4 := Classical.byContradiction (fun t => c977 h _x7 h6 h2 h3 t h5)
  have h10 : p 4 6 := Classical.byContradiction (fun t => c913 h _x7 h7 h3 h2 t h5)
  have h11 : ¬ p 0 5 := fun t => c1404 h t _x3 _x21 h8 _x13 _x27
  have h12 : ¬ p 3 4 := fun t => c2522 h _x13 h9 t _x21 _x26 _x27
  have h13 : ¬ p 3 5 := fun t => c2530 h _x13 h9 h10 _x21 t _x27
  exact c1627 h h6 h11 h13 h12 h4 h2
theorem c5789 (_x24 : p 4 6) (_x10 : p 1 4) (_x21 : p 3 6) (_x7 : ¬ p 0 7) (_x13 : p 1 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 3 4 := fun t => c2522 h _x13 _x10 t _x21 _x26 _x27
  have h1 : ¬ p 0 3 := fun t => c5788 h t _x21 _x7 _x13 _x26 _x27
  have h2 : p 2 3 := Classical.byContradiction (fun t => c5787 h t _x21 _x7 _x13 _x26 _x27)
  have h3 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h4 : ¬ p 4 5 := fun t => c2506 h _x13 h3 _x21 _x24 t _x27
  have h5 : ¬ p 2 5 := fun t => c2096 h _x10 h3 h2 t _x26 _x24
  have h6 : ¬ p 2 7 := fun t => c2336 h _x13 _x10 _x24 _x21 h2 t
  exact c1697 h _x7 h1 h0 h4 h5 h6
theorem c5790 (_x10 : p 1 4) (_x21 : p 3 6) (_x7 : ¬ p 0 7) (_x13 : p 1 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 3 := fun t => c5788 h t _x21 _x7 _x13 _x26 _x27
  have h1 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h2 : p 2 3 := Classical.byContradiction (fun t => c5787 h t _x21 _x7 _x13 _x26 _x27)
  have h3 : ¬ p 2 6 := fun t => c2378 h _x13 h1 h2 t _x26 _x27
  have h4 : ¬ p 1 2 := fun t => c2354 h _x13 t h2 _x21 _x26 _x27
  have h5 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h6 : ¬ p 3 4 := fun t => c2522 h _x13 _x10 t _x21 _x26 _x27
  have h7 : ¬ p 4 6 := fun t => c5789 h t _x10 _x21 _x7 _x13 _x26 _x27
  have h8 : p 2 7 := Classical.byContradiction (fun t => c1781 h _x7 h0 h6 h7 h3 t)
  have h9 : p 0 1 := Classical.byContradiction (fun t => c131 h h0 t h4 h3 h7 h6)
  have h10 : ¬ p 1 6 := fun t => c2380 h t h1 h2 h8 _x27 _x26
  have h11 : ¬ p 1 5 := fun t => c2408 h _x13 t _x26 _x21 h2 h8
  have h12 : ¬ p 0 5 := fun t => c496 h t h9 h1 h2 h8 _x27
  exact c1485 h _x7 h12 h11 h10 h7 h5
theorem c5791 (_x21 : p 3 6) (_x7 : ¬ p 0 7) (_x13 : p 1 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 2 4 := fun t => c5777 h t _x7 _x13 _x26 _x27
  have h1 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h2 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h3 : p 2 3 := Classical.byContradiction (fun t => c5787 h t _x21 _x7 _x13 _x26 _x27)
  have h4 : ¬ p 1 2 := fun t => c2354 h _x13 t h3 _x21 _x26 _x27
  have h5 : ¬ p 2 6 := fun t => c2378 h _x13 h1 h3 t _x26 _x27
  have h6 : ¬ p 1 4 := fun t => c5790 h t _x21 _x7 _x13 _x26 _x27
  have h7 : p 0 6 := Classical.byContradiction (fun t => c977 h _x7 t h5 h4 h6 h2)
  have h8 : ¬ p 0 5 := fun t => c1426 h h7 t _x27 _x13 h1 _x21
  have h9 : p 2 5 := Classical.byContradiction (fun t => c905 h _x7 h8 t h4 h6 h2)
  have h10 : ¬ p 0 1 := fun t => c374 h h7 t h1 h3 h9 _x26
  have h11 : ¬ p 1 6 := fun t => c2418 h _x13 t _x21 h3 h9 _x27
  exact c921 h _x7 h10 h11 h5 h0 h2
theorem c5792 (_x14 : p 2 3) (_x10 : ¬ p 1 4) (_x7 : ¬ p 0 7) (_x13 : p 1 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 3 6 := fun t => c5791 h t _x7 _x13 _x26 _x27
  have h1 : ¬ p 2 4 := fun t => c5777 h t _x7 _x13 _x26 _x27
  have h2 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h3 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h4 : ¬ p 2 6 := fun t => c2378 h _x13 h2 _x14 t _x26 _x27
  have h5 : p 0 3 := Classical.byContradiction (fun t => c1785 h _x7 t h0 h4 h1 h3)
  have h6 : ¬ p 0 2 := fun t => c5541 h h5 t
  have h7 : ¬ p 0 6 := fun t => c1396 h t h5 h2 _x13 _x27 _x26
  have h8 : p 1 6 := Classical.byContradiction (fun t => c945 h _x7 h6 h4 t _x10 h3)
  have h9 : p 3 7 := Classical.byContradiction (fun t => c1759 h h7 h6 h1 h3 t h0)
  have h10 : p 1 2 := Classical.byContradiction (fun t => c977 h _x7 h7 h4 t _x10 h3)
  exact c2356 h h8 h10 _x14 h9 _x27 _x26
theorem c5793 (_x10 : ¬ p 1 4) (_x7 : ¬ p 0 7) (_x13 : p 1 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 3 6 := fun t => c5791 h t _x7 _x13 _x26 _x27
  have h1 : ¬ p 2 4 := fun t => c5777 h t _x7 _x13 _x26 _x27
  have h2 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h3 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h4 : ¬ p 2 3 := fun t => c5792 h t _x10 _x7 _x13 _x26 _x27
  have h5 : p 0 6 := Classical.byContradiction (fun t => c1817 h _x7 t h0 h4 h1 h3)
  have h6 : ¬ p 0 3 := fun t => c1396 h h5 t h2 _x13 _x27 _x26
  have h7 : p 2 6 := Classical.byContradiction (fun t => c1785 h _x7 h6 h0 t h1 h3)
  have h8 : p 1 2 := Classical.byContradiction (fun t => c333 h _x7 h6 h4 t _x10 h3)
  have h9 : ¬ p 0 5 := fun t => c1042 h h5 t _x27 _x13 h8 h7
  have h10 : ¬ p 3 7 := fun t => c2368 h h2 h8 h7 _x26 _x27 t
  have h11 : p 3 5 := Classical.byContradiction (fun t => c1745 h _x7 h9 t h4 h1 h3)
  have h12 : p 0 1 := Classical.byContradiction (fun t => c265 h _x7 t _x10 h1 h4 h10)
  have h13 : p 2 5 := Classical.byContradiction (fun t => c1713 h h9 h6 h10 h3 h1 t)
  exact c378 h h5 h12 h2 h11 h13 h7
theorem c5794 (_x8 : p 1 2) (_x14 : ¬ p 2 3) (_x7 : ¬ p 0 7) (_x13 : p 1 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 3 6 := fun t => c5791 h t _x7 _x13 _x26 _x27
  have h1 : ¬ p 2 4 := fun t => c5777 h t _x7 _x13 _x26 _x27
  have h2 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h3 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h4 : p 0 6 := Classical.byContradiction (fun t => c1817 h _x7 t h0 _x14 h1 h2)
  have h5 : ¬ p 0 3 := fun t => c1396 h h4 t h3 _x13 _x27 _x26
  have h6 : p 2 6 := Classical.byContradiction (fun t => c1785 h _x7 h5 h0 t h1 h2)
  have h7 : ¬ p 0 2 := fun t => c1012 h h4 t _x8 _x13 _x27 _x26
  have h8 : ¬ p 3 7 := fun t => c2368 h h3 _x8 h6 _x26 _x27 t
  have h9 : ¬ p 0 5 := fun t => c1042 h h4 t _x27 _x13 _x8 h6
  have h10 : p 4 6 := Classical.byContradiction (fun t => c1753 h _x7 h7 _x14 h0 t h2)
  have h11 : p 4 5 := Classical.byContradiction (fun t => c1749 h _x7 h9 t h1 _x14 h8)
  exact c2434 h _x13 _x8 h6 h10 h11 _x27
theorem c5795 (_x22 : ¬ p 3 7) (_x14 : ¬ p 2 3) (_x7 : ¬ p 0 7) (_x13 : p 1 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 1 2 := fun t => c5794 h t _x14 _x7 _x13 _x26 _x27
  have h1 : ¬ p 3 6 := fun t => c5791 h t _x7 _x13 _x26 _x27
  have h2 : ¬ p 2 4 := fun t => c5777 h t _x7 _x13 _x26 _x27
  have h3 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h4 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h5 : p 0 6 := Classical.byContradiction (fun t => c1817 h _x7 t h1 _x14 h2 h3)
  have h6 : ¬ p 0 3 := fun t => c1396 h h5 t h4 _x13 _x27 _x26
  have h7 : p 2 6 := Classical.byContradiction (fun t => c1785 h _x7 h6 h1 t h2 h3)
  have h8 : p 1 4 := Classical.byContradiction (fun t => c5793 h t _x7 _x13 _x26 _x27)
  have h9 : ¬ p 0 4 := fun t => c1468 h h5 t h8 _x13 _x27 _x26
  have h10 : p 0 1 := Classical.byContradiction (fun t => c247 h h6 t h0 h2 h3 _x22)
  have h11 : ¬ p 0 2 := fun t => c1008 h t h10 _x13 _x27 _x26 h7
  have h12 : ¬ p 2 5 := fun t => c1006 h h5 h10 _x13 _x27 t h7
  have h13 : p 4 6 := Classical.byContradiction (fun t => c1753 h _x7 h11 _x14 h1 t h3)
  have h14 : p 3 5 := Classical.byContradiction (fun t => c1659 h h9 h11 h12 t _x22 h3)
  have h15 : p 4 5 := Classical.byContradiction (fun t => c1663 h h6 h11 h12 t h3 _x22)
  exact c1062 h h5 h10 h4 h14 h15 h13
theorem c5796 (_x14 : ¬ p 2 3) (_x7 : ¬ p 0 7) (_x13 : p 1 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 1 4 := Classical.byContradiction (fun t => c5793 h t _x7 _x13 _x26 _x27)
  have h1 : ¬ p 3 6 := fun t => c5791 h t _x7 _x13 _x26 _x27
  have h2 : ¬ p 2 4 := fun t => c5777 h t _x7 _x13 _x26 _x27
  have h3 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h4 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h5 : p 0 6 := Classical.byContradiction (fun t => c1817 h _x7 t h1 _x14 h2 h4)
  have h6 : ¬ p 0 4 := fun t => c1468 h h5 t h0 _x13 _x27 _x26
  have h7 : ¬ p 0 3 := fun t => c1396 h h5 t h3 _x13 _x27 _x26
  have h8 : p 2 6 := Classical.byContradiction (fun t => c1785 h _x7 h7 h1 t h2 h4)
  have h9 : ¬ p 1 2 := fun t => c5794 h t _x14 _x7 _x13 _x26 _x27
  have h10 : p 1 6 := Classical.byContradiction (fun t => c225 h h6 h7 h1 t h9 h2)
  have h11 : p 3 7 := Classical.byContradiction (fun t => c5795 h t _x14 _x7 _x13 _x26 _x27)
  have h12 : ¬ p 4 6 := fun t => c2520 h h0 h3 h11 _x27 _x26 t
  have h13 : ¬ p 0 5 := fun t => c1428 h h5 t _x27 h11 h3 h10
  have h14 : ¬ p 2 5 := fun t => c2396 h h10 h3 h11 _x27 t h8
  exact c1619 h h13 h6 h12 h1 _x14 h14
theorem c5797 (_x7 : ¬ p 0 7) (_x13 : p 1 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h1 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h2 : ¬ p 2 4 := fun t => c5777 h t _x7 _x13 _x26 _x27
  have h3 : ¬ p 3 6 := fun t => c5791 h t _x7 _x13 _x26 _x27
  have h4 : p 1 4 := Classical.byContradiction (fun t => c5793 h t _x7 _x13 _x26 _x27)
  have h5 : p 2 3 := Classical.byContradiction (fun t => c5796 h t _x7 _x13 _x26 _x27)
  have h6 : ¬ p 2 6 := fun t => c2378 h _x13 h0 h5 t _x26 _x27
  have h7 : p 0 3 := Classical.byContradiction (fun t => c1785 h _x7 t h3 h6 h2 h1)
  have h8 : ¬ p 0 2 := fun t => c5541 h h7 t
  have h9 : p 3 4 := Classical.byContradiction (fun t => c1761 h _x7 h8 h6 h3 t h1)
  have h10 : ¬ p 4 6 := fun t => c2498 h _x13 h0 h9 t _x26 _x27
  have h11 : ¬ p 2 5 := fun t => c2254 h _x13 h4 h9 h5 t _x27
  have h12 : ¬ p 0 5 := fun t => c1240 h t h7 h9 h4 _x13 _x27
  exact c1941 h _x7 h12 h11 h6 h10 h1
theorem c5798 (_x5 : ¬ p 0 5) (_x16 : ¬ p 2 5) (_x12 : ¬ p 1 6) (_x6 : ¬ p 0 6) (_x3 : p 0 3) (_x24 : ¬ p 4 6) (_x15 : ¬ p 2 4) (_x21 : ¬ p 3 6) (_x7 : p 0 7) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h1 : p 3 4 := Classical.byContradiction (fun t => c1623 h _x6 _x5 _x16 _x15 t _x21)
  have h2 : p 1 4 := Classical.byContradiction (fun t => c787 h _x6 _x5 _x16 _x15 t _x12)
  have h3 : p 1 5 := Classical.byContradiction (fun t => c739 h _x5 h0 _x15 _x24 _x12 t)
  exact c1238 h _x7 _x3 h1 h2 h3 _x27
theorem c5799 (_x10 : p 1 4) (_x8 : ¬ p 1 2) (_x5 : p 0 5) (_x16 : ¬ p 2 5) (_x12 : ¬ p 1 6) (_x3 : p 0 3) (_x21 : ¬ p 3 6) (_x7 : p 0 7) (_x13 : p 1 7) (_x9 : p 1 3) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 5 := fun t => c1226 h _x7 _x3 _x9 _x10 t _x27
  have h1 : ¬ p 3 4 := fun t => c1240 h _x5 _x3 t _x10 _x13 _x27
  exact c2069 h _x12 _x8 _x16 h0 h1 _x21
theorem c5800 (_x16 : ¬ p 2 5) (_x12 : ¬ p 1 6) (_x6 : ¬ p 0 6) (_x3 : p 0 3) (_x24 : ¬ p 4 6) (_x15 : ¬ p 2 4) (_x14 : p 2 3) (_x21 : ¬ p 3 6) (_x7 : p 0 7) (_x13 : p 1 7) (_x9 : p 1 3) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h1 : p 0 5 := Classical.byContradiction (fun t => c5798 h t _x16 _x12 _x6 _x3 _x24 _x15 _x21 _x7 _x27)
  have h2 : ¬ p 1 2 := fun t => c576 h h1 _x3 _x14 t _x13 _x27
  have h3 : ¬ p 1 4 := fun t => c5799 h t h2 h1 _x16 _x12 _x3 _x21 _x7 _x13 _x9 _x27
  have h4 : p 4 5 := Classical.byContradiction (fun t => c745 h _x6 h0 _x16 t h3 _x12)
  have h5 : p 3 4 := Classical.byContradiction (fun t => c173 h _x6 h0 h2 h3 t _x21)
  exact c1296 h _x7 h1 h4 h5 _x9 _x13
theorem c5801 (_x12 : ¬ p 1 6) (_x6 : ¬ p 0 6) (_x27 : p 5 7) (_x3 : p 0 3) (_x24 : ¬ p 4 6) (_x15 : ¬ p 2 4) (_x14 : p 2 3) (_x21 : ¬ p 3 6) (_x7 : p 0 7) (_x13 : p 1 7) (_x9 : p 1 3) : False := by
  have h0 : p 2 5 := Classical.byContradiction (fun t => c5800 h t _x12 _x6 _x3 _x24 _x15 _x14 _x21 _x7 _x13 _x9 _x27)
  have h1 : ¬ p 1 5 := fun t => c578 h _x7 _x3 _x14 h0 t _x13
  have h2 : ¬ p 1 2 := fun t => c566 h _x7 _x3 _x9 t h0 _x27
  have h3 : ¬ p 0 5 := fun t => c596 h _x7 t h0 _x14 _x9 _x13
  exact c781 h _x6 h3 h1 h2 _x15 _x24
theorem c5802 (_x3 : p 0 3) (_x24 : ¬ p 4 6) (_x15 : ¬ p 2 4) (_x14 : p 2 3) (_x21 : ¬ p 3 6) (_x13 : p 1 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 7 := Classical.byContradiction (fun t => c5797 h t _x13 _x26 _x27)
  have h1 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h2 : ¬ p 0 6 := fun t => c1396 h t _x3 h1 _x13 _x27 _x26
  have h3 : ¬ p 1 6 := fun t => c1394 h h0 _x3 h1 t _x26 _x27
  exact c5801 h h3 h2 _x27 _x3 _x24 _x15 _x14 _x21 h0 _x13 h1
theorem c5803 (_x16 : p 2 5) (_x12 : ¬ p 1 6) (_x3 : ¬ p 0 3) (_x24 : ¬ p 4 6) (_x15 : ¬ p 2 4) (_x17 : ¬ p 2 6) (_x14 : p 2 3) (_x21 : ¬ p 3 6) (_x7 : p 0 7) (_x13 : p 1 7) (_x9 : p 1 3) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 1 := fun t => c494 h _x7 t _x9 _x14 _x16 _x27
  have h1 : ¬ p 0 5 := fun t => c596 h _x7 t _x16 _x14 _x9 _x13
  have h2 : p 1 2 := Classical.byContradiction (fun t => c127 h _x3 h0 t _x15 _x24 _x21)
  have h3 : p 3 4 := Classical.byContradiction (fun t => c159 h _x3 h0 _x12 _x17 _x15 t)
  have h4 : p 4 5 := Classical.byContradiction (fun t => c1589 h h1 _x3 _x21 _x17 _x15 t)
  exact c2162 h _x13 h2 _x14 h3 h4 _x27
theorem c5804 (_x12 : ¬ p 1 6) (_x24 : ¬ p 4 6) (_x15 : ¬ p 2 4) (_x14 : p 2 3) (_x21 : ¬ p 3 6) (_x13 : p 1 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 3 := fun t => c5802 h t _x24 _x15 _x14 _x21 _x13 _x26 _x27
  have h1 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h2 : ¬ p 2 6 := fun t => c2378 h _x13 h1 _x14 t _x26 _x27
  have h3 : p 0 7 := Classical.byContradiction (fun t => c5797 h t _x13 _x26 _x27)
  have h4 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h5 : ¬ p 2 5 := fun t => c5803 h t _x12 h0 _x24 _x15 h2 _x14 _x21 h3 _x13 h1 _x27
  have h6 : p 0 5 := Classical.byContradiction (fun t => c1593 h t h0 _x21 _x24 _x15 h5)
  have h7 : ¬ p 0 2 := fun t => c544 h h6 t _x14 h1 _x13 _x27
  have h8 : p 2 7 := Classical.byContradiction (fun t => c1775 h h0 h7 t h4 _x24 _x21)
  have h9 : p 1 5 := Classical.byContradiction (fun t => c431 h h0 h7 h5 t _x12 _x21)
  exact c592 h h3 h6 h9 h1 _x14 h8
theorem c5805 (_x6 : ¬ p 0 6) (_x18 : ¬ p 2 7) (_x12 : p 1 6) (_x3 : ¬ p 0 3) (_x24 : ¬ p 4 6) (_x15 : ¬ p 2 4) (_x17 : ¬ p 2 6) (_x14 : p 2 3) (_x7 : p 0 7) (_x13 : p 1 7) (_x9 : p 1 3) (_x25 : ¬ p 4 7) (_x26 : p 5 6) : False := by
  have h0 : p 3 7 := Classical.byContradiction (fun t => c1795 h _x6 _x3 t _x25 _x15 _x17)
  have h1 : ¬ p 0 5 := fun t => c1422 h _x7 t _x26 _x12 _x9 h0
  have h2 : ¬ p 2 5 := fun t => c2422 h _x13 _x12 _x26 t _x14 h0
  exact c1943 h _x6 h1 h2 _x18 _x25 _x24
theorem c5806 (_x24 : ¬ p 4 6) (_x15 : ¬ p 2 4) (_x14 : p 2 3) (_x21 : ¬ p 3 6) (_x13 : p 1 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h1 : ¬ p 2 6 := fun t => c2378 h _x13 h0 _x14 t _x26 _x27
  have h2 : p 0 7 := Classical.byContradiction (fun t => c5797 h t _x13 _x26 _x27)
  have h3 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h4 : ¬ p 0 3 := fun t => c5802 h t _x24 _x15 _x14 _x21 _x13 _x26 _x27
  have h5 : p 1 6 := Classical.byContradiction (fun t => c5804 h t _x24 _x15 _x14 _x21 _x13 _x26 _x27)
  have h6 : ¬ p 2 7 := fun t => c2380 h h5 h0 _x14 t _x27 _x26
  have h7 : p 0 4 := Classical.byContradiction (fun t => c1787 h t h4 _x21 h1 h6 h3)
  have h8 : p 0 6 := Classical.byContradiction (fun t => c5805 h t h6 h5 h4 _x24 _x15 h1 _x14 h2 _x13 h0 h3 _x26)
  have h9 : p 0 2 := Classical.byContradiction (fun t => c1775 h h4 t h6 h3 _x24 _x21)
  have h10 : ¬ p 4 5 := fun t => c1472 h h8 h7 t _x27 _x13 h5
  have h11 : ¬ p 1 4 := fun t => c1466 h h2 h7 t h5 _x26 _x27
  have h12 : ¬ p 3 5 := fun t => c1440 h h2 h8 _x26 t h0 _x13
  have h13 : ¬ p 1 2 := fun t => c1012 h h8 h9 t _x13 _x27 _x26
  exact c2079 h h11 h13 h1 _x21 h12 h10
theorem c5807 (_x12 : p 1 6) (_x3 : ¬ p 0 3) (_x24 : p 4 6) (_x14 : p 2 3) (_x21 : ¬ p 3 6) (_x13 : p 1 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h1 : ¬ p 3 4 := fun t => c2498 h _x13 h0 t _x24 _x26 _x27
  have h2 : ¬ p 2 6 := fun t => c2378 h _x13 h0 _x14 t _x26 _x27
  have h3 : p 0 7 := Classical.byContradiction (fun t => c5797 h t _x13 _x26 _x27)
  have h4 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h5 : ¬ p 2 7 := fun t => c2380 h _x12 h0 _x14 t _x27 _x26
  have h6 : p 0 4 := Classical.byContradiction (fun t => c1787 h t _x3 _x21 h2 h5 h4)
  have h7 : ¬ p 0 2 := fun t => c184 h h6 t _x14 h0 _x12 _x24
  have h8 : ¬ p 1 4 := fun t => c1466 h h3 h6 t _x12 _x26 _x27
  have h9 : ¬ p 0 1 := fun t => c1464 h h6 t _x13 _x27 _x26 _x24
  exact c151 h h7 h9 h8 h1 _x21 h2
theorem c5808 (_x3 : ¬ p 0 3) (_x15 : ¬ p 2 4) (_x14 : p 2 3) (_x21 : ¬ p 3 6) (_x13 : p 1 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h1 : p 4 6 := Classical.byContradiction (fun t => c5806 h t _x15 _x14 _x21 _x13 _x26 _x27)
  have h2 : ¬ p 3 4 := fun t => c2498 h _x13 h0 t h1 _x26 _x27
  have h3 : ¬ p 2 6 := fun t => c2378 h _x13 h0 _x14 t _x26 _x27
  have h4 : p 0 7 := Classical.byContradiction (fun t => c5797 h t _x13 _x26 _x27)
  have h5 : ¬ p 1 6 := fun t => c5807 h t _x3 h1 _x14 _x21 _x13 _x26 _x27
  have h6 : p 0 1 := Classical.byContradiction (fun t => c159 h _x3 t h5 h3 _x15 h2)
  have h7 : ¬ p 2 5 := fun t => c494 h h4 h6 h0 _x14 t _x27
  have h8 : ¬ p 1 4 := fun t => c1442 h h4 h6 t h1 _x26 _x27
  have h9 : p 1 5 := Classical.byContradiction (fun t => c2151 h h5 t h7 _x15 h2 _x21)
  have h10 : p 0 2 := Classical.byContradiction (fun t => c191 h _x3 t _x15 h8 h5 _x21)
  exact c542 h h4 h10 _x14 h0 h9 _x27
theorem c5809 (_x15 : ¬ p 2 4) (_x14 : p 2 3) (_x21 : ¬ p 3 6) (_x13 : p 1 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 7 := Classical.byContradiction (fun t => c5797 h t _x13 _x26 _x27)
  have h1 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h2 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h3 : p 4 6 := Classical.byContradiction (fun t => c5806 h t _x15 _x14 _x21 _x13 _x26 _x27)
  have h4 : ¬ p 3 4 := fun t => c2498 h _x13 h1 t h3 _x26 _x27
  have h5 : p 0 3 := Classical.byContradiction (fun t => c5808 h t _x15 _x14 _x21 _x13 _x26 _x27)
  have h6 : ¬ p 0 2 := fun t => c5541 h h5 t
  have h7 : ¬ p 0 6 := fun t => c1396 h t h5 h1 _x13 _x27 _x26
  have h8 : ¬ p 1 6 := fun t => c1394 h h0 h5 h1 t _x26 _x27
  have h9 : p 3 7 := Classical.byContradiction (fun t => c1759 h h7 h6 _x15 h2 t _x21)
  have h10 : p 2 7 := Classical.byContradiction (fun t => c1773 h h7 h6 t h2 h4 _x21)
  have h11 : p 0 1 := Classical.byContradiction (fun t => c163 h h6 t h8 _x21 h4 _x15)
  have h12 : ¬ p 1 4 := fun t => c2520 h t h1 h9 _x27 _x26 h3
  have h13 : ¬ p 0 5 := fun t => c496 h t h11 h1 _x14 h10 _x27
  have h14 : ¬ p 2 5 := fun t => c526 h h5 h11 _x13 _x27 t _x14
  exact c787 h h7 h13 h14 _x15 h12 h8
theorem c5810 (_x24 : p 4 6) (_x14 : p 2 3) (_x21 : ¬ p 3 6) (_x13 : p 1 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h1 : p 2 4 := Classical.byContradiction (fun t => c5809 h t _x14 _x21 _x13 _x26 _x27)
  have h2 : ¬ p 4 5 := fun t => c2210 h _x13 h0 _x14 h1 t _x27
  have h3 : ¬ p 2 6 := fun t => c2378 h _x13 h0 _x14 t _x26 _x27
  have h4 : ¬ p 1 5 := fun t => c2092 h t h0 _x14 h1 _x24 _x26
  have h5 : ¬ p 3 4 := fun t => c2498 h _x13 h0 t _x24 _x26 _x27
  have h6 : ¬ p 1 2 := fun t => c2426 h _x13 t h1 _x24 _x26 _x27
  exact c2077 h h4 h6 h3 _x21 h5 h2
theorem c5811 (_x3 : p 0 3) (_x8 : p 1 2) (_x19 : ¬ p 3 4) (_x23 : ¬ p 4 5) (_x21 : ¬ p 3 6) (_x13 : p 1 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 7 := Classical.byContradiction (fun t => c5797 h t _x13 _x26 _x27)
  have h1 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h2 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h3 : ¬ p 0 6 := fun t => c1396 h t _x3 h1 _x13 _x27 _x26
  have h4 : ¬ p 2 5 := fun t => c566 h h0 _x3 h1 _x8 t _x27
  exact c1541 h h3 h2 h4 _x23 _x19 _x21
theorem c5812 (_x11 : ¬ p 1 5) (_x19 : ¬ p 3 4) (_x14 : p 2 3) (_x21 : ¬ p 3 6) (_x13 : p 1 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h1 : p 2 4 := Classical.byContradiction (fun t => c5809 h t _x14 _x21 _x13 _x26 _x27)
  have h2 : ¬ p 4 5 := fun t => c2210 h _x13 h0 _x14 h1 t _x27
  have h3 : p 0 7 := Classical.byContradiction (fun t => c5797 h t _x13 _x26 _x27)
  have h4 : ¬ p 0 4 := fun t => c356 h h3 t h1 _x14 h0 _x13
  have h5 : ¬ p 2 6 := fun t => c2378 h _x13 h0 _x14 t _x26 _x27
  have h6 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h7 : p 1 2 := Classical.byContradiction (fun t => c2077 h _x11 t h5 _x21 _x19 h2)
  have h8 : ¬ p 0 3 := fun t => c5811 h t h7 _x19 h2 _x21 _x13 _x26 _x27
  have h9 : p 2 7 := Classical.byContradiction (fun t => c1787 h h4 h8 _x21 h5 t h6)
  have h10 : p 1 6 := Classical.byContradiction (fun t => c1135 h h4 h8 _x21 t _x11 h2)
  exact c2380 h h10 h0 _x14 h9 _x27 _x26
theorem c5813 (_x19 : ¬ p 3 4) (_x14 : p 2 3) (_x21 : ¬ p 3 6) (_x13 : p 1 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h1 : p 2 4 := Classical.byContradiction (fun t => c5809 h t _x14 _x21 _x13 _x26 _x27)
  have h2 : ¬ p 4 5 := fun t => c2210 h _x13 h0 _x14 h1 t _x27
  have h3 : p 0 7 := Classical.byContradiction (fun t => c5797 h t _x13 _x26 _x27)
  have h4 : ¬ p 0 4 := fun t => c356 h h3 t h1 _x14 h0 _x13
  have h5 : ¬ p 2 6 := fun t => c2378 h _x13 h0 _x14 t _x26 _x27
  have h6 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h7 : p 1 5 := Classical.byContradiction (fun t => c5812 h t _x19 _x14 _x21 _x13 _x26 _x27)
  have h8 : ¬ p 0 2 := fun t => c542 h h3 t _x14 h0 h7 _x27
  have h9 : p 3 7 := Classical.byContradiction (fun t => c1763 h h4 h8 h5 _x21 t h6)
  have h10 : p 0 5 := Classical.byContradiction (fun t => c1549 h t h8 h5 _x21 _x19 h2)
  have h11 : ¬ p 1 4 := fun t => c2248 h h7 t h1 _x14 h9 _x27
  have h12 : ¬ p 0 6 := fun t => c1438 h h3 t _x26 h7 h0 h9
  have h13 : ¬ p 2 5 := fun t => c596 h h3 h10 t _x14 h0 _x13
  have h14 : ¬ p 1 6 := fun t => c1422 h h3 h10 _x26 t h0 h9
  exact c745 h h12 h8 h13 h2 h11 h14
theorem c5814 (_x14 : p 2 3) (_x21 : ¬ p 3 6) (_x13 : p 1 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 7 := Classical.byContradiction (fun t => c5797 h t _x13 _x26 _x27)
  have h1 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h2 : ¬ p 2 6 := fun t => c2378 h _x13 h1 _x14 t _x26 _x27
  have h3 : p 2 4 := Classical.byContradiction (fun t => c5809 h t _x14 _x21 _x13 _x26 _x27)
  have h4 : ¬ p 0 4 := fun t => c356 h h0 t h3 _x14 h1 _x13
  have h5 : ¬ p 4 5 := fun t => c2210 h _x13 h1 _x14 h3 t _x27
  have h6 : ¬ p 4 6 := fun t => c5810 h t _x14 _x21 _x13 _x26 _x27
  have h7 : p 3 4 := Classical.byContradiction (fun t => c5813 h t _x14 _x21 _x13 _x26 _x27)
  have h8 : ¬ p 0 2 := fun t => c314 h h0 t h3 h7 h1 _x13
  have h9 : ¬ p 2 5 := fun t => c2222 h _x13 h1 h7 h3 t _x27
  have h10 : p 3 5 := Classical.byContradiction (fun t => c1551 h h4 h8 h2 _x21 t h5)
  have h11 : p 0 3 := Classical.byContradiction (fun t => c1543 h t h8 h9 h5 h6 _x21)
  have h12 : ¬ p 1 4 := fun t => c2246 h _x13 t h3 _x14 h10 _x27
  have h13 : ¬ p 0 6 := fun t => c1440 h h0 t _x26 h10 h1 _x13
  have h14 : ¬ p 1 6 := fun t => c1394 h h0 h11 h1 t _x26 _x27
  exact c745 h h13 h8 h9 h5 h12 h14
theorem c5815 (_x15 : p 2 4) (_x4 : ¬ p 0 4) (_x12 : ¬ p 1 6) (_x23 : ¬ p 4 5) (_x24 : ¬ p 4 6) (_x19 : p 3 4) (_x14 : ¬ p 2 3) (_x21 : ¬ p 3 6) (_x7 : p 0 7) (_x13 : p 1 7) (_x9 : p 1 3) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 2 := fun t => c314 h _x7 t _x15 _x19 _x9 _x13
  have h1 : ¬ p 2 5 := fun t => c2222 h _x13 _x9 _x19 _x15 t _x27
  have h2 : p 1 4 := Classical.byContradiction (fun t => c187 h _x4 h0 _x14 _x21 _x12 t)
  have h3 : p 0 5 := Classical.byContradiction (fun t => c1521 h t h0 _x14 _x21 _x24 _x23)
  have h4 : p 0 3 := Classical.byContradiction (fun t => c1543 h t h0 h1 _x23 _x24 _x21)
  exact c1240 h h3 h4 _x19 h2 _x13 _x27
theorem c5816 (_x2 : ¬ p 0 2) (_x4 : ¬ p 0 4) (_x12 : ¬ p 1 6) (_x23 : ¬ p 4 5) (_x17 : ¬ p 2 6) (_x24 : ¬ p 4 6) (_x19 : p 3 4) (_x14 : ¬ p 2 3) (_x21 : ¬ p 3 6) (_x7 : p 0 7) (_x13 : p 1 7) : False := by
  have h0 : p 1 4 := Classical.byContradiction (fun t => c187 h _x4 _x2 _x14 _x21 _x12 t)
  have h1 : p 3 5 := Classical.byContradiction (fun t => c1551 h _x4 _x2 _x17 _x21 t _x23)
  have h2 : p 0 5 := Classical.byContradiction (fun t => c1521 h t _x2 _x14 _x21 _x24 _x23)
  exact c1292 h _x7 h2 h1 _x19 h0 _x13
theorem c5817 (_x4 : ¬ p 0 4) (_x12 : ¬ p 1 6) (_x23 : ¬ p 4 5) (_x17 : ¬ p 2 6) (_x19 : p 3 4) (_x21 : ¬ p 3 6) (_x13 : p 1 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h1 : ¬ p 4 6 := fun t => c2498 h _x13 h0 _x19 t _x26 _x27
  have h2 : ¬ p 2 3 := fun t => c5814 h t _x21 _x13 _x26 _x27
  have h3 : p 0 7 := Classical.byContradiction (fun t => c5797 h t _x13 _x26 _x27)
  have h4 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h5 : ¬ p 2 4 := fun t => c5815 h t _x4 _x12 _x23 h1 _x19 h2 _x21 h3 _x13 h0 _x27
  have h6 : p 1 5 := Classical.byContradiction (fun t => c2157 h _x12 t _x23 h5 h2 _x21)
  have h7 : p 0 2 := Classical.byContradiction (fun t => c5816 h t _x4 _x12 _x23 _x17 h1 _x19 h2 _x21 h3 _x13)
  have h8 : ¬ p 0 3 := fun t => c5541 h t h7
  have h9 : p 2 7 := Classical.byContradiction (fun t => c1787 h _x4 h8 _x21 _x17 t h4)
  have h10 : p 1 2 := Classical.byContradiction (fun t => c225 h _x4 h8 _x21 _x12 t h5)
  have h11 : p 0 6 := Classical.byContradiction (fun t => c3272 h _x23 h10 h9 _x21 t h3 h0 h8 _x17 h5)
  exact c1024 h h11 h7 h9 _x13 h6 _x26
theorem c5818 (_x12 : ¬ p 1 6) (_x23 : ¬ p 4 5) (_x17 : ¬ p 2 6) (_x19 : p 3 4) (_x21 : ¬ p 3 6) (_x13 : p 1 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h1 : ¬ p 4 6 := fun t => c2498 h _x13 h0 _x19 t _x26 _x27
  have h2 : ¬ p 2 3 := fun t => c5814 h t _x21 _x13 _x26 _x27
  have h3 : p 0 7 := Classical.byContradiction (fun t => c5797 h t _x13 _x26 _x27)
  have h4 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h5 : p 0 4 := Classical.byContradiction (fun t => c5817 h t _x12 _x23 _x17 _x19 _x21 _x13 _x26 _x27)
  have h6 : ¬ p 1 5 := fun t => c1270 h h3 h5 _x19 h0 t _x27
  have h7 : p 1 2 := Classical.byContradiction (fun t => c2049 h h6 t h2 _x21 h1 _x23)
  have h8 : p 2 4 := Classical.byContradiction (fun t => c2157 h _x12 h6 _x23 t h2 _x21)
  have h9 : p 3 7 := Classical.byContradiction (fun t => c2547 h _x12 h6 _x23 h4 t _x21)
  exact c354 h h3 h5 h8 h7 h0 h9
theorem c5819 (_x23 : ¬ p 4 5) (_x17 : ¬ p 2 6) (_x19 : p 3 4) (_x21 : ¬ p 3 6) (_x13 : p 1 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h1 : ¬ p 4 6 := fun t => c2498 h _x13 h0 _x19 t _x26 _x27
  have h2 : ¬ p 2 3 := fun t => c5814 h t _x21 _x13 _x26 _x27
  have h3 : p 0 7 := Classical.byContradiction (fun t => c5797 h t _x13 _x26 _x27)
  have h4 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h5 : p 1 6 := Classical.byContradiction (fun t => c5818 h t _x23 _x17 _x19 _x21 _x13 _x26 _x27)
  have h6 : ¬ p 0 3 := fun t => c1394 h h3 t h0 h5 _x26 _x27
  have h7 : p 0 5 := Classical.byContradiction (fun t => c1569 h t h6 h2 _x17 h1 _x23)
  have h8 : ¬ p 3 7 := fun t => c1422 h h3 h7 _x26 h5 h0 t
  have h9 : ¬ p 0 4 := fun t => c1152 h h7 t _x19 h0 h5 _x26
  have h10 : p 2 7 := Classical.byContradiction (fun t => c1793 h h9 h6 h8 t _x17 h1)
  have h11 : p 0 2 := Classical.byContradiction (fun t => c1763 h h9 t _x17 _x21 h8 h4)
  exact c1026 h h7 h11 h10 _x13 h5 _x26
theorem c5820 (_x12 : p 1 6) (_x17 : ¬ p 2 6) (_x19 : p 3 4) (_x21 : ¬ p 3 6) (_x13 : p 1 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 7 := Classical.byContradiction (fun t => c5797 h t _x13 _x26 _x27)
  have h1 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h2 : p 4 5 := Classical.byContradiction (fun t => c5819 h t _x17 _x19 _x21 _x13 _x26 _x27)
  have h3 : ¬ p 0 1 := fun t => c1178 h h0 t h1 _x19 h2 _x27
  have h4 : ¬ p 0 5 := fun t => c1296 h h0 t h2 _x19 h1 _x13
  have h5 : ¬ p 4 6 := fun t => c2498 h _x13 h1 _x19 t _x26 _x27
  have h6 : ¬ p 2 3 := fun t => c5814 h t _x21 _x13 _x26 _x27
  have h7 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h8 : ¬ p 0 3 := fun t => c1394 h h0 t h1 _x12 _x26 _x27
  have h9 : ¬ p 3 7 := fun t => c2568 h _x13 _x12 _x26 h2 _x19 t
  have h10 : ¬ p 0 4 := fun t => c1470 h h0 t h2 _x26 _x12 _x13
  have h11 : p 1 4 := Classical.byContradiction (fun t => c153 h h8 h3 t h5 _x17 h6)
  have h12 : p 0 2 := Classical.byContradiction (fun t => c1763 h h10 t _x17 _x21 h9 h7)
  have h13 : p 2 5 := Classical.byContradiction (fun t => c1739 h h4 h10 h7 h9 h6 t)
  exact c866 h h0 h12 h13 h2 h11 _x13
theorem c5821 (_x17 : ¬ p 2 6) (_x19 : p 3 4) (_x21 : ¬ p 3 6) (_x13 : p 1 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 2 3 := fun t => c5814 h t _x21 _x13 _x26 _x27
  have h1 : p 0 7 := Classical.byContradiction (fun t => c5797 h t _x13 _x26 _x27)
  have h2 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h3 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h4 : p 4 5 := Classical.byContradiction (fun t => c5819 h t _x17 _x19 _x21 _x13 _x26 _x27)
  have h5 : ¬ p 0 5 := fun t => c1296 h h1 t h4 _x19 h2 _x13
  have h6 : ¬ p 0 1 := fun t => c1178 h h1 t h2 _x19 h4 _x27
  have h7 : ¬ p 1 6 := fun t => c5820 h t _x17 _x19 _x21 _x13 _x26 _x27
  have h8 : p 3 5 := Classical.byContradiction (fun t => c397 h h5 h6 h7 _x17 h0 t)
  have h9 : p 2 5 := Classical.byContradiction (fun t => c401 h h5 h6 h7 _x21 h0 t)
  have h10 : ¬ p 0 6 := fun t => c1440 h h1 t _x26 h8 h2 _x13
  have h11 : ¬ p 0 4 := fun t => c1280 h h1 t h4 h8 h2 _x13
  have h12 : ¬ p 2 7 := fun t => c2226 h _x13 h2 _x19 h4 h9 t
  exact c1809 h h10 h11 h3 h12 h0 _x21
theorem c5822 (_x23 : p 4 5) (_x19 : p 3 4) (_x21 : ¬ p 3 6) (_x13 : p 1 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 2 6 := Classical.byContradiction (fun t => c5821 h t _x19 _x21 _x13 _x26 _x27)
  have h1 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h2 : ¬ p 4 6 := fun t => c2498 h _x13 h1 _x19 t _x26 _x27
  have h3 : ¬ p 2 3 := fun t => c5814 h t _x21 _x13 _x26 _x27
  have h4 : p 0 7 := Classical.byContradiction (fun t => c5797 h t _x13 _x26 _x27)
  have h5 : ¬ p 1 2 := fun t => c2088 h h1 t h0 _x26 _x23 _x19
  have h6 : ¬ p 0 1 := fun t => c1178 h h4 t h1 _x19 _x23 _x27
  have h7 : p 0 4 := Classical.byContradiction (fun t => c123 h t h6 h5 h3 _x21 h2)
  have h8 : ¬ p 0 3 := fun t => c1236 h h7 t h1 _x13 _x27 _x23
  have h9 : ¬ p 2 4 := fun t => c1922 h h4 h7 t h0 _x26 _x27
  have h10 : ¬ p 1 6 := fun t => c1470 h h4 h7 _x23 _x26 t _x13
  exact c165 h h8 h6 h10 h2 h9 h3
theorem c5823 (_x4 : p 0 4) (_x12 : ¬ p 1 6) (_x23 : ¬ p 4 5) (_x17 : p 2 6) (_x19 : p 3 4) (_x14 : ¬ p 2 3) (_x21 : ¬ p 3 6) (_x7 : p 0 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h1 : ¬ p 2 4 := fun t => c1922 h _x7 _x4 t _x17 _x26 _x27
  have h2 : ¬ p 1 5 := fun t => c1270 h _x7 _x4 _x19 h0 t _x27
  exact c2157 h _x12 h2 _x23 h1 _x14 _x21
theorem c5824 (_x12 : ¬ p 1 6) (_x19 : p 3 4) (_x21 : ¬ p 3 6) (_x13 : p 1 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 5 := fun t => c5822 h t _x19 _x21 _x13 _x26 _x27
  have h1 : p 2 6 := Classical.byContradiction (fun t => c5821 h t _x19 _x21 _x13 _x26 _x27)
  have h2 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h3 : ¬ p 4 6 := fun t => c2498 h _x13 h2 _x19 t _x26 _x27
  have h4 : ¬ p 2 3 := fun t => c5814 h t _x21 _x13 _x26 _x27
  have h5 : p 0 7 := Classical.byContradiction (fun t => c5797 h t _x13 _x26 _x27)
  have h6 : ¬ p 0 4 := fun t => c5823 h t _x12 h0 h1 _x19 h4 _x21 h5 _x26 _x27
  have h7 : ¬ p 2 4 := fun t => c5815 h t h6 _x12 h0 h3 _x19 h4 _x21 h5 _x13 h2 _x27
  have h8 : p 1 5 := Classical.byContradiction (fun t => c2157 h _x12 t h0 h7 h4 _x21)
  have h9 : p 0 1 := Classical.byContradiction (fun t => c161 h h6 t _x12 _x21 h4 h7)
  have h10 : ¬ p 0 2 := fun t => c1022 h h5 t h1 _x26 h8 _x13
  have h11 : ¬ p 1 2 := fun t => c986 h h5 h9 t h1 _x26 _x27
  have h12 : p 1 4 := Classical.byContradiction (fun t => c187 h h6 h10 h4 _x21 _x12 t)
  have h13 : p 0 5 := Classical.byContradiction (fun t => c1521 h t h10 h4 _x21 h3 h0)
  have h14 : p 3 5 := Classical.byContradiction (fun t => c2057 h _x12 h11 h7 h0 t _x21)
  exact c1292 h h5 h13 h14 _x19 h12 _x13
theorem c5825 (_x11 : p 1 5) (_x3 : ¬ p 0 3) (_x12 : p 1 6) (_x23 : ¬ p 4 5) (_x17 : p 2 6) (_x24 : ¬ p 4 6) (_x14 : ¬ p 2 3) (_x21 : ¬ p 3 6) (_x7 : p 0 7) (_x25 : ¬ p 4 7) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 2 := fun t => c1018 h _x7 t _x17 _x12 _x11 _x27
  have h1 : p 0 5 := Classical.byContradiction (fun t => c1521 h t h0 _x14 _x21 _x24 _x23)
  have h2 : p 2 7 := Classical.byContradiction (fun t => c1775 h _x3 h0 t _x25 _x24 _x21)
  exact c1030 h _x7 h1 _x11 _x12 _x17 h2
theorem c5826 (_x19 : p 3 4) (_x21 : ¬ p 3 6) (_x13 : p 1 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 2 3 := fun t => c5814 h t _x21 _x13 _x26 _x27
  have h1 : p 0 7 := Classical.byContradiction (fun t => c5797 h t _x13 _x26 _x27)
  have h2 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h3 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h4 : ¬ p 4 6 := fun t => c2498 h _x13 h2 _x19 t _x26 _x27
  have h5 : p 2 6 := Classical.byContradiction (fun t => c5821 h t _x19 _x21 _x13 _x26 _x27)
  have h6 : ¬ p 4 5 := fun t => c5822 h t _x19 _x21 _x13 _x26 _x27
  have h7 : p 1 6 := Classical.byContradiction (fun t => c5824 h t _x19 _x21 _x13 _x26 _x27)
  have h8 : ¬ p 0 3 := fun t => c1394 h h1 t h2 h7 _x26 _x27
  have h9 : ¬ p 1 5 := fun t => c5825 h t h8 h7 h6 h5 h4 h0 _x21 h1 h3 _x27
  have h10 : p 1 2 := Classical.byContradiction (fun t => c2049 h h9 t h0 _x21 h4 h6)
  have h11 : p 0 1 := Classical.byContradiction (fun t => c1087 h h8 t h9 h6 h4 _x21)
  exact c986 h h1 h11 h10 h5 _x26 _x27
theorem c5827 (_x24 : ¬ p 4 6) (_x11 : ¬ p 1 5) (_x17 : p 2 6) (_x3 : ¬ p 0 3) (_x23 : ¬ p 4 5) (_x14 : ¬ p 2 3) (_x21 : ¬ p 3 6) (_x7 : p 0 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 1 2 := Classical.byContradiction (fun t => c2049 h _x11 t _x14 _x21 _x24 _x23)
  have h1 : p 0 1 := Classical.byContradiction (fun t => c1087 h _x3 t _x11 _x23 _x24 _x21)
  exact c986 h _x7 h1 h0 _x17 _x26 _x27
theorem c5828 (_x1 : p 0 1) (_x11 : ¬ p 1 5) (_x17 : p 2 6) (_x3 : ¬ p 0 3) (_x23 : ¬ p 4 5) (_x19 : ¬ p 3 4) (_x13 : p 1 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 7 := Classical.byContradiction (fun t => c5797 h t _x13 _x26 _x27)
  have h1 : ¬ p 0 2 := fun t => c1008 h t _x1 _x13 _x27 _x26 _x17
  have h2 : ¬ p 1 2 := fun t => c986 h h0 _x1 t _x17 _x26 _x27
  exact c59 h _x3 h1 h2 _x11 _x23 _x19
theorem c5829 (_x11 : ¬ p 1 5) (_x17 : p 2 6) (_x3 : ¬ p 0 3) (_x23 : ¬ p 4 5) (_x21 : ¬ p 3 6) (_x13 : p 1 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 3 4 := fun t => c5826 h t _x21 _x13 _x26 _x27
  have h1 : ¬ p 2 3 := fun t => c5814 h t _x21 _x13 _x26 _x27
  have h2 : p 0 7 := Classical.byContradiction (fun t => c5797 h t _x13 _x26 _x27)
  have h3 : p 4 6 := Classical.byContradiction (fun t => c5827 h t _x11 _x17 _x3 _x23 h1 _x21 h2 _x26 _x27)
  have h4 : ¬ p 0 1 := fun t => c5828 h t _x11 _x17 _x3 _x23 h0 _x13 _x26 _x27
  have h5 : p 2 4 := Classical.byContradiction (fun t => c45 h _x3 h4 _x11 _x23 t h1)
  have h6 : p 0 2 := Classical.byContradiction (fun t => c47 h t h4 _x11 _x23 h0 h1)
  exact c1898 h h2 h6 h5 h3 _x26 _x27
theorem c5830 (_x15 : p 2 4) (_x1 : ¬ p 0 1) (_x24 : p 4 6) (_x17 : p 2 6) (_x12 : p 1 6) (_x23 : ¬ p 4 5) (_x14 : ¬ p 2 3) (_x13 : p 1 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 7 := Classical.byContradiction (fun t => c5797 h t _x13 _x26 _x27)
  have h1 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h2 : ¬ p 0 3 := fun t => c1394 h h0 t h1 _x12 _x26 _x27
  have h3 : ¬ p 2 5 := fun t => c2490 h _x13 _x12 _x24 _x15 t _x27
  have h4 : ¬ p 1 4 := fun t => c2450 h _x13 t _x15 _x17 _x26 _x27
  exact c33 h h2 _x1 h4 _x23 h3 _x14
theorem c5831 (_x10 : ¬ p 1 4) (_x15 : ¬ p 2 4) (_x1 : ¬ p 0 1) (_x11 : p 1 5) (_x17 : p 2 6) (_x3 : ¬ p 0 3) (_x23 : ¬ p 4 5) (_x14 : ¬ p 2 3) (_x21 : ¬ p 3 6) (_x7 : p 0 7) (_x13 : p 1 7) : False := by
  have h0 : p 2 5 := Classical.byContradiction (fun t => c33 h _x3 _x1 _x10 _x23 t _x14)
  have h1 : p 0 6 := Classical.byContradiction (fun t => c145 h t _x1 _x10 _x15 _x14 _x21)
  exact c1052 h _x7 h1 _x17 h0 _x11 _x13
theorem c5832 (_x1 : ¬ p 0 1) (_x17 : p 2 6) (_x12 : p 1 6) (_x23 : ¬ p 4 5) (_x21 : ¬ p 3 6) (_x13 : p 1 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 7 := Classical.byContradiction (fun t => c5797 h t _x13 _x26 _x27)
  have h1 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h2 : ¬ p 0 3 := fun t => c1394 h h0 t h1 _x12 _x26 _x27
  have h3 : p 1 5 := Classical.byContradiction (fun t => c5829 h t _x17 h2 _x23 _x21 _x13 _x26 _x27)
  have h4 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h5 : ¬ p 2 3 := fun t => c5814 h t _x21 _x13 _x26 _x27
  have h6 : p 4 6 := Classical.byContradiction (fun t => c5825 h h3 h2 _x12 _x23 _x17 t h5 _x21 h0 h4 _x27)
  have h7 : ¬ p 0 4 := fun t => c1478 h h0 t h6 _x26 h3 _x13
  have h8 : ¬ p 0 2 := fun t => c1018 h h0 t _x17 _x12 h3 _x27
  have h9 : ¬ p 3 4 := fun t => c5826 h t _x21 _x13 _x26 _x27
  have h10 : ¬ p 2 4 := fun t => c5830 h t _x1 h6 _x17 _x12 _x23 h5 _x13 _x26 _x27
  have h11 : p 1 4 := Classical.byContradiction (fun t => c5831 h t h10 _x1 h3 _x17 h2 _x23 h5 _x21 h0 _x13)
  have h12 : ¬ p 0 5 := fun t => c1496 h h0 t _x26 h6 h11 _x13
  have h13 : ¬ p 0 6 := fun t => c1506 h h0 t h6 h11 h3 _x27
  have h14 : ¬ p 2 7 := fun t => c2460 h h3 h11 h6 _x17 t _x27
  have h15 : ¬ p 2 5 := fun t => c5691 h h13 t _x13 _x21 h11 h14 h8 h7 h4 _x27
  exact c1623 h h13 h12 h15 h10 h9 _x21
theorem c5833 (_x17 : p 2 6) (_x12 : p 1 6) (_x23 : ¬ p 4 5) (_x21 : ¬ p 3 6) (_x13 : p 1 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 7 := Classical.byContradiction (fun t => c5797 h t _x13 _x26 _x27)
  have h1 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h2 : ¬ p 0 3 := fun t => c1394 h h0 t h1 _x12 _x26 _x27
  have h3 : ¬ p 2 3 := fun t => c5814 h t _x21 _x13 _x26 _x27
  have h4 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h5 : p 1 5 := Classical.byContradiction (fun t => c5829 h t _x17 h2 _x23 _x21 _x13 _x26 _x27)
  have h6 : ¬ p 0 2 := fun t => c1018 h h0 t _x17 _x12 h5 _x27
  have h7 : p 4 6 := Classical.byContradiction (fun t => c5825 h h5 h2 _x12 _x23 _x17 t h3 _x21 h0 h4 _x27)
  have h8 : p 0 1 := Classical.byContradiction (fun t => c5832 h t _x17 _x12 _x23 _x21 _x13 _x26 _x27)
  have h9 : ¬ p 1 2 := fun t => c986 h h0 h8 t _x17 _x26 _x27
  have h10 : ¬ p 1 4 := fun t => c1442 h h0 h8 t h7 _x26 _x27
  have h11 : p 0 5 := Classical.byContradiction (fun t => c93 h t h2 h3 h9 h10 _x23)
  have h12 : p 3 7 := Classical.byContradiction (fun t => c295 h h2 h6 h9 h10 h4 t)
  exact c1422 h h0 h11 _x26 _x12 h1 h12
theorem c5834 (_x4 : ¬ p 0 4) (_x1 : p 0 1) (_x17 : ¬ p 2 6) (_x3 : ¬ p 0 3) (_x12 : p 1 6) (_x23 : ¬ p 4 5) (_x21 : ¬ p 3 6) (_x7 : p 0 7) (_x25 : ¬ p 4 7) (_x26 : p 5 6) : False := by
  have h0 : p 2 5 := Classical.byContradiction (fun t => c1591 h _x4 _x3 _x21 _x17 t _x23)
  have h1 : p 2 7 := Classical.byContradiction (fun t => c1787 h _x4 _x3 _x21 _x17 t _x25)
  exact c998 h _x7 _x1 _x12 _x26 h0 h1
theorem c5835 (_x1 : p 0 1) (_x12 : p 1 6) (_x23 : ¬ p 4 5) (_x21 : ¬ p 3 6) (_x13 : p 1 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 2 6 := fun t => c5833 h t _x12 _x23 _x21 _x13 _x26 _x27
  have h1 : p 0 7 := Classical.byContradiction (fun t => c5797 h t _x13 _x26 _x27)
  have h2 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h3 : ¬ p 0 3 := fun t => c1394 h h1 t h2 _x12 _x26 _x27
  have h4 : ¬ p 2 3 := fun t => c5814 h t _x21 _x13 _x26 _x27
  have h5 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h6 : p 0 4 := Classical.byContradiction (fun t => c5834 h t _x1 h0 h3 _x12 _x23 _x21 h1 h5 _x26)
  have h7 : ¬ p 4 6 := fun t => c1464 h h6 _x1 _x13 _x27 _x26 t
  have h8 : ¬ p 1 4 := fun t => c1466 h h1 h6 t _x12 _x26 _x27
  have h9 : p 0 5 := Classical.byContradiction (fun t => c1569 h t h3 h4 h0 h7 _x23)
  have h10 : ¬ p 3 7 := fun t => c1422 h h1 h9 _x26 _x12 h2 t
  have h11 : p 0 2 := Classical.byContradiction (fun t => c1767 h h3 t h0 h7 h5 h10)
  have h12 : p 1 2 := Classical.byContradiction (fun t => c2291 h h8 t h0 _x21 h10 h5)
  exact c1010 h h1 h11 h12 _x12 _x26 _x27
theorem c5836 (_x24 : ¬ p 4 6) (_x1 : ¬ p 0 1) (_x17 : ¬ p 2 6) (_x12 : p 1 6) (_x23 : ¬ p 4 5) (_x19 : ¬ p 3 4) (_x14 : ¬ p 2 3) (_x7 : p 0 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h1 : ¬ p 0 3 := fun t => c1394 h _x7 t h0 _x12 _x26 _x27
  have h2 : p 0 5 := Classical.byContradiction (fun t => c1569 h t h1 _x14 _x17 _x24 _x23)
  have h3 : p 1 2 := Classical.byContradiction (fun t => c131 h h1 _x1 t _x17 _x24 _x19)
  have h4 : p 1 4 := Classical.byContradiction (fun t => c153 h h1 _x1 t _x24 _x17 _x14)
  have h5 : ¬ p 3 7 := fun t => c1422 h _x7 h2 _x26 _x12 h0 t
  have h6 : ¬ p 2 7 := fun t => c1038 h _x7 h2 _x26 _x12 h3 t
  have h7 : ¬ p 0 4 := fun t => c1466 h _x7 t h4 _x12 _x26 _x27
  exact c1793 h h7 h1 h5 h6 _x17 _x24
theorem c5837 (_x4 : ¬ p 0 4) (_x12 : p 1 6) (_x23 : ¬ p 4 5) (_x21 : ¬ p 3 6) (_x13 : p 1 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 7 := Classical.byContradiction (fun t => c5797 h t _x13 _x26 _x27)
  have h1 : ¬ p 2 3 := fun t => c5814 h t _x21 _x13 _x26 _x27
  have h2 : ¬ p 3 4 := fun t => c5826 h t _x21 _x13 _x26 _x27
  have h3 : ¬ p 2 6 := fun t => c5833 h t _x12 _x23 _x21 _x13 _x26 _x27
  have h4 : ¬ p 0 1 := fun t => c5835 h t _x12 _x23 _x21 _x13 _x26 _x27
  have h5 : p 4 6 := Classical.byContradiction (fun t => c5836 h t h4 h3 _x12 _x23 h2 h1 h0 _x26 _x27)
  have h6 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h7 : ¬ p 0 3 := fun t => c1394 h h0 t h6 _x12 _x26 _x27
  have h8 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h9 : p 2 5 := Classical.byContradiction (fun t => c1591 h _x4 h7 _x21 h3 t _x23)
  have h10 : p 2 7 := Classical.byContradiction (fun t => c1787 h _x4 h7 _x21 h3 t h8)
  have h11 : p 1 2 := Classical.byContradiction (fun t => c129 h _x4 h4 t h3 _x21 h2)
  have h12 : ¬ p 0 6 := fun t => c1046 h h0 t _x12 h11 h9 _x27
  have h13 : ¬ p 2 4 := fun t => c2490 h _x13 _x12 h5 t h9 _x27
  exact c3272 h _x23 h11 h10 _x21 h12 h0 h6 h7 h3 h13
theorem c5838 (_x12 : p 1 6) (_x23 : ¬ p 4 5) (_x21 : ¬ p 3 6) (_x13 : p 1 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 3 4 := fun t => c5826 h t _x21 _x13 _x26 _x27
  have h1 : ¬ p 2 3 := fun t => c5814 h t _x21 _x13 _x26 _x27
  have h2 : p 0 7 := Classical.byContradiction (fun t => c5797 h t _x13 _x26 _x27)
  have h3 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h4 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h5 : ¬ p 0 3 := fun t => c1394 h h2 t h3 _x12 _x26 _x27
  have h6 : ¬ p 2 6 := fun t => c5833 h t _x12 _x23 _x21 _x13 _x26 _x27
  have h7 : ¬ p 0 1 := fun t => c5835 h t _x12 _x23 _x21 _x13 _x26 _x27
  have h8 : p 4 6 := Classical.byContradiction (fun t => c5836 h t h7 h6 _x12 _x23 h0 h1 h2 _x26 _x27)
  have h9 : p 0 4 := Classical.byContradiction (fun t => c5837 h t _x12 _x23 _x21 _x13 _x26 _x27)
  have h10 : ¬ p 0 5 := fun t => c1476 h t h9 h8 _x12 _x13 _x27
  have h11 : ¬ p 1 5 := fun t => c1474 h h2 h9 h8 _x12 t _x27
  have h12 : ¬ p 3 7 := fun t => c1350 h h2 h9 h8 _x12 h3 t
  have h13 : ¬ p 1 4 := fun t => c1466 h h2 h9 t _x12 _x26 _x27
  exact c1257 h h10 h5 h12 h4 h13 h11
theorem c5839 (_x1 : ¬ p 0 1) (_x3 : ¬ p 0 3) (_x17 : ¬ p 2 6) (_x12 : ¬ p 1 6) (_x23 : ¬ p 4 5) (_x19 : ¬ p 3 4) (_x14 : ¬ p 2 3) (_x21 : ¬ p 3 6) (_x7 : p 0 7) (_x13 : p 1 7) (_x27 : p 5 7) : False := by
  have h0 : p 1 5 := Classical.byContradiction (fun t => c2159 h _x12 t _x23 _x19 _x14 _x17)
  have h1 : p 2 4 := Classical.byContradiction (fun t => c159 h _x3 _x1 _x12 _x17 t _x19)
  have h2 : p 0 4 := Classical.byContradiction (fun t => c157 h t _x1 _x12 _x17 _x14 _x19)
  have h3 : p 0 5 := Classical.byContradiction (fun t => c1093 h t _x1 _x12 _x21 _x19 _x23)
  have h4 : ¬ p 1 2 := fun t => c888 h h3 h2 h1 t _x13 _x27
  have h5 : ¬ p 2 5 := fun t => c890 h _x7 h2 h1 t h0 _x13
  exact c11 h _x3 _x1 h4 h5 _x23 _x19
theorem c5840 (_x8 : ¬ p 1 2) (_x24 : ¬ p 4 6) (_x1 : p 0 1) (_x3 : ¬ p 0 3) (_x12 : ¬ p 1 6) (_x23 : ¬ p 4 5) (_x19 : ¬ p 3 4) (_x14 : ¬ p 2 3) (_x21 : ¬ p 3 6) (_x13 : p 1 7) (_x25 : ¬ p 4 7) : False := by
  have h0 : p 2 5 := Classical.byContradiction (fun t => c2069 h _x12 _x8 t _x23 _x19 _x21)
  have h1 : p 3 5 := Classical.byContradiction (fun t => c2045 h _x12 _x8 _x14 t _x23 _x24)
  have h2 : p 3 7 := Classical.byContradiction (fun t => c2283 h _x12 _x8 _x14 t _x25 _x24)
  have h3 : p 0 2 := Classical.byContradiction (fun t => c179 h _x3 t _x8 _x12 _x24 _x19)
  exact c524 h h3 _x1 _x13 h2 h1 h0
theorem c5841 (_x16 : p 2 5) (_x15 : ¬ p 2 4) (_x8 : p 1 2) (_x5 : p 0 5) (_x3 : ¬ p 0 3) (_x17 : ¬ p 2 6) (_x7 : p 0 7) (_x13 : p 1 7) (_x9 : p 1 3) (_x25 : ¬ p 4 7) (_x26 : p 5 6) : False := by
  have h0 : ¬ p 0 6 := fun t => c1056 h _x7 t _x26 _x16 _x8 _x13
  have h1 : ¬ p 3 7 := fun t => c594 h _x7 _x5 _x16 _x8 _x9 t
  exact c1795 h h0 _x3 h1 _x25 _x15 _x17
theorem c5842 (_x4 : p 0 4) (_x3 : ¬ p 0 3) (_x17 : ¬ p 2 6) (_x23 : ¬ p 4 5) (_x21 : ¬ p 3 6) (_x13 : p 1 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 7 := Classical.byContradiction (fun t => c5797 h t _x13 _x26 _x27)
  have h1 : ¬ p 2 3 := fun t => c5814 h t _x21 _x13 _x26 _x27
  have h2 : ¬ p 3 4 := fun t => c5826 h t _x21 _x13 _x26 _x27
  have h3 : ¬ p 1 6 := fun t => c5838 h t _x23 _x21 _x13 _x26 _x27
  have h4 : p 0 1 := Classical.byContradiction (fun t => c5839 h t _x3 _x17 h3 _x23 h2 h1 _x21 h0 _x13 _x27)
  have h5 : p 1 5 := Classical.byContradiction (fun t => c2159 h h3 t _x23 h2 h1 _x17)
  have h6 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h7 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h8 : ¬ p 4 6 := fun t => c1464 h _x4 h4 _x13 _x27 _x26 t
  have h9 : p 0 5 := Classical.byContradiction (fun t => c1569 h t _x3 h1 _x17 h8 _x23)
  have h10 : p 1 2 := Classical.byContradiction (fun t => c5840 h t h8 h4 _x3 h3 _x23 h2 h1 _x21 _x13 h7)
  have h11 : ¬ p 2 4 := fun t => c886 h h0 _x4 t h10 h5 _x27
  have h12 : ¬ p 2 5 := fun t => c5841 h t h11 h10 h9 _x3 _x17 h0 _x13 h6 h7 _x26
  have h13 : p 0 2 := Classical.byContradiction (fun t => c1543 h _x3 t h12 _x23 h8 _x21)
  have h14 : p 0 6 := Classical.byContradiction (fun t => c1577 h t _x3 h2 _x23 h12 _x17)
  exact c1012 h h14 h13 h10 _x13 _x27 _x26
theorem c5843 (_x3 : ¬ p 0 3) (_x17 : ¬ p 2 6) (_x23 : ¬ p 4 5) (_x21 : ¬ p 3 6) (_x13 : p 1 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 1 6 := fun t => c5838 h t _x23 _x21 _x13 _x26 _x27
  have h1 : ¬ p 3 4 := fun t => c5826 h t _x21 _x13 _x26 _x27
  have h2 : ¬ p 2 3 := fun t => c5814 h t _x21 _x13 _x26 _x27
  have h3 : p 0 7 := Classical.byContradiction (fun t => c5797 h t _x13 _x26 _x27)
  have h4 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h5 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h6 : p 0 1 := Classical.byContradiction (fun t => c5839 h t _x3 _x17 h0 _x23 h1 h2 _x21 h3 _x13 _x27)
  have h7 : ¬ p 0 4 := fun t => c5842 h t _x3 _x17 _x23 _x21 _x13 _x26 _x27
  have h8 : p 2 5 := Classical.byContradiction (fun t => c1591 h h7 _x3 _x21 _x17 t _x23)
  have h9 : p 2 7 := Classical.byContradiction (fun t => c1787 h h7 _x3 _x21 _x17 t h5)
  have h10 : ¬ p 0 6 := fun t => c1002 h t h6 _x13 h9 h8 _x26
  have h11 : ¬ p 3 5 := fun t => c498 h h3 h6 h4 t h8 h9
  exact c1615 h h10 h7 _x23 h11 h2 _x17
theorem c5844 (_x17 : ¬ p 2 6) (_x23 : ¬ p 4 5) (_x21 : ¬ p 3 6) (_x13 : p 1 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 3 4 := fun t => c5826 h t _x21 _x13 _x26 _x27
  have h1 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h2 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h3 : p 0 3 := Classical.byContradiction (fun t => c5843 h t _x17 _x23 _x21 _x13 _x26 _x27)
  have h4 : ¬ p 0 2 := fun t => c5541 h h3 t
  have h5 : ¬ p 0 6 := fun t => c1396 h t h3 h1 _x13 _x27 _x26
  have h6 : p 0 5 := Classical.byContradiction (fun t => c1549 h t h4 _x17 _x21 h0 _x23)
  have h7 : p 2 7 := Classical.byContradiction (fun t => c1773 h h5 h4 t h2 h0 _x21)
  have h8 : p 2 5 := Classical.byContradiction (fun t => c1541 h h5 h4 t _x23 h0 _x21)
  exact c572 h h6 h3 h1 _x13 h7 h8
end A5.SixCert
