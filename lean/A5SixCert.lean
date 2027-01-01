import A5Cert50
namespace A5.SixCert
variable {p : I → I → Prop} (h : NoHex p)
include h
theorem c10569 (_x17 : p 2 6) (_x2 : p 0 2) (_x26 : ¬ p 5 6) (_x10 : p 1 4) (_x16 : p 2 5) (_x4 : p 0 4) (_x3 : ¬ p 0 3) : False := by
  have h0 : p 1 3 := Classical.byContradiction (fun t => c10566 h t)
  have h1 : p 4 6 := Classical.byContradiction (fun t => c10444 h t)
  have h2 : ¬ p 3 5 := fun t => c82 h _x4 _x2 _x16 t h0 _x10
  have h3 : p 4 7 := Classical.byContradiction (fun t => c10567 h t h2 _x2 _x26 _x10 _x4 _x3)
  have h4 : ¬ p 3 6 := fun t => c202 h _x4 _x2 _x17 t h0 _x10
  have h5 : p 0 1 := Classical.byContradiction (fun t => c10568 h t h4 _x17 h3 _x2 _x26 _x4 _x3)
  have h6 : ¬ p 3 4 := fun t => c140 h _x2 h5 h0 t h1 _x17
  have h7 : ¬ p 1 5 := fun t => c700 h _x4 h5 t _x16 _x17 h1
  have h8 : ¬ p 0 5 := fun t => c694 h t h5 _x10 h1 _x17 _x16
  have h9 : p 2 7 := Classical.byContradiction (fun t => c8982 h h6 t _x26 h4)
  have h10 : p 1 2 := Classical.byContradiction (fun t => c9324 h h8 h7 _x3 t h6)
  exact c10146 h h1 h4 h5 h3 h9 _x2 _x17 _x3 h10 h7
theorem c10570 (_x1 : ¬ p 0 1) (_x11 : ¬ p 1 5) (_x17 : ¬ p 2 6) (_x2 : p 0 2) (_x26 : ¬ p 5 6) (_x4 : p 0 4) (_x3 : ¬ p 0 3) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : p 1 3 := Classical.byContradiction (fun t => c10566 h t)
  have h2 : p 4 6 := Classical.byContradiction (fun t => c10444 h t)
  have h3 : p 1 6 := Classical.byContradiction (fun t => c9340 h _x1 _x26 _x3 h0 t)
  have h4 : p 2 3 := Classical.byContradiction (fun t => c393 h _x3 _x1 _x11 _x26 _x17 t)
  exact c184 h _x4 _x2 h4 h1 h3 h2
theorem c10571 (_x2 : p 0 2) (_x26 : ¬ p 5 6) (_x10 : p 1 4) (_x16 : p 2 5) (_x4 : p 0 4) (_x3 : ¬ p 0 3) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : p 1 3 := Classical.byContradiction (fun t => c10566 h t)
  have h2 : p 4 6 := Classical.byContradiction (fun t => c10444 h t)
  have h3 : ¬ p 3 5 := fun t => c82 h _x4 _x2 _x16 t h1 _x10
  have h4 : p 4 7 := Classical.byContradiction (fun t => c10567 h t h3 _x2 _x26 _x10 _x4 _x3)
  have h5 : ¬ p 2 6 := fun t => c10569 h t _x2 _x26 _x10 _x16 _x4 _x3
  have h6 : p 3 4 := Classical.byContradiction (fun t => c8934 h h0 t h5 _x26)
  have h7 : ¬ p 1 5 := fun t => c78 h _x4 _x2 _x16 t h1 h6
  have h8 : p 0 1 := Classical.byContradiction (fun t => c10570 h t h7 h5 _x2 _x26 _x4 _x3)
  have h9 : ¬ p 4 5 := fun t => c20 h _x2 h8 h1 h6 t _x16
  have h10 : ¬ p 2 7 := fun t => c260 h _x2 h8 h1 h6 h4 t
  have h11 : p 3 6 := Classical.byContradiction (fun t => c8935 h t h5 h0 h9)
  have h12 : p 0 7 := Classical.byContradiction (fun t => c9249 h h9 h3 _x3 h10 t)
  exact c1298 h h12 h8 h1 h11 h2 h4
theorem c10572 (_x1 : ¬ p 0 1) (_x25 : p 4 7) (_x21 : ¬ p 3 6) (_x23 : p 4 5) (_x17 : p 2 6) (_x26 : ¬ p 5 6) (_x16 : p 2 5) (_x3 : ¬ p 0 3) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : p 1 6 := Classical.byContradiction (fun t => c9340 h _x1 _x26 _x3 h0 t)
  have h2 : p 1 7 := Classical.byContradiction (fun t => c9331 h t _x1 _x21 _x26 _x3)
  exact c2488 h h2 h1 _x17 _x16 _x23 _x25
theorem c10573 (_x26 : ¬ p 5 6) (_x10 : p 1 4) (_x3 : ¬ p 0 3) (_x16 : p 2 5) (_x4 : p 0 4) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : p 4 6 := Classical.byContradiction (fun t => c10444 h t)
  have h2 : p 1 3 := Classical.byContradiction (fun t => c10566 h t)
  have h3 : ¬ p 0 2 := fun t => c10571 h t _x26 _x10 _x16 _x4 _x3
  have h4 : p 2 6 := Classical.byContradiction (fun t => c8942 h h0 t h3 _x3 _x26)
  have h5 : p 4 5 := Classical.byContradiction (fun t => c9051 h h0 h3 t _x3)
  have h6 : ¬ p 3 5 := fun t => c2112 h _x10 h2 t _x16 h4 h1
  have h7 : ¬ p 3 6 := fun t => c2120 h _x10 h2 t h4 _x16 h5
  have h8 : p 4 7 := Classical.byContradiction (fun t => c9052 h h3 _x3 h6 t)
  have h9 : p 0 1 := Classical.byContradiction (fun t => c10572 h t h8 h7 h5 h4 _x26 _x16 _x3)
  have h10 : ¬ p 2 3 := fun t => c136 h _x4 h9 h2 t h4 h1
  have h11 : ¬ p 0 6 := fun t => c690 h t h9 _x10 h5 _x16 h4
  exact c9270 h h10 _x26 h11 h3 h0
theorem c10574 (_x17 : p 2 6) (_x2 : p 0 2) (_x26 : p 5 6) (_x10 : p 1 4) (_x16 : p 2 5) (_x4 : p 0 4) : False := by
  have h0 : p 1 3 := Classical.byContradiction (fun t => c10566 h t)
  have h1 : p 4 6 := Classical.byContradiction (fun t => c10444 h t)
  have h2 : ¬ p 0 1 := fun t => c696 h _x2 t _x10 h1 _x26 _x16
  have h3 : ¬ p 3 5 := fun t => c82 h _x4 _x2 _x16 t h0 _x10
  have h4 : ¬ p 1 6 := fun t => c748 h _x4 _x2 _x16 _x26 t _x10
  have h5 : ¬ p 2 3 := fun t => c2096 h _x10 h0 t _x16 _x26 h1
  have h6 : ¬ p 3 6 := fun t => c202 h _x4 _x2 _x17 t h0 _x10
  have h7 : ¬ p 1 5 := fun t => c756 h _x4 _x2 _x17 _x26 t _x10
  have h8 : p 2 7 := Classical.byContradiction (fun t => c9344 h h5 h6 h7 t h4)
  have h9 : p 0 7 := Classical.byContradiction (fun t => c9394 h h4 h6 h2 t h3)
  exact c1934 h h9 _x4 h1 _x26 _x16 h8
theorem c10575 (_x2 : p 0 2) (_x10 : p 1 4) (_x16 : p 2 5) (_x4 : p 0 4) (_x3 : ¬ p 0 3) : False := by
  have h0 : p 4 6 := Classical.byContradiction (fun t => c10444 h t)
  have h1 : ¬ p 3 7 := fun t => c10225 h t
  have h2 : p 1 3 := Classical.byContradiction (fun t => c10566 h t)
  have h3 : p 5 6 := Classical.byContradiction (fun t => c10573 h t _x10 _x3 _x16 _x4)
  have h4 : ¬ p 2 3 := fun t => c2096 h _x10 h2 t _x16 h3 h0
  have h5 : ¬ p 1 6 := fun t => c748 h _x4 _x2 _x16 h3 t _x10
  have h6 : ¬ p 0 1 := fun t => c696 h _x2 t _x10 h0 h3 _x16
  have h7 : ¬ p 2 6 := fun t => c10574 h t _x2 h3 _x10 _x16 _x4
  have h8 : p 3 4 := Classical.byContradiction (fun t => c9342 h t h5 _x3 h7 h6)
  have h9 : p 1 5 := Classical.byContradiction (fun t => c9317 h h7 h5 h1 h4 t)
  exact c78 h _x4 _x2 _x16 h9 h2 h8
theorem c10576 (_x1 : ¬ p 0 1) (_x25 : p 4 7) (_x20 : ¬ p 3 5) (_x17 : p 2 6) (_x2 : ¬ p 0 2) (_x14 : ¬ p 2 3) (_x16 : p 2 5) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : p 4 6 := Classical.byContradiction (fun t => c10444 h t)
  have h2 : p 1 5 := Classical.byContradiction (fun t => c9301 h _x1 _x14 t h0 _x2)
  have h3 : p 1 7 := Classical.byContradiction (fun t => c9015 h t _x14 _x2 _x1 _x20)
  exact c2470 h h3 h2 _x16 _x17 h1 _x25
theorem c10577 (_x17 : p 2 6) (_x10 : p 1 4) (_x16 : p 2 5) (_x4 : p 0 4) (_x3 : ¬ p 0 3) : False := by
  have h0 : p 1 3 := Classical.byContradiction (fun t => c10566 h t)
  have h1 : p 4 6 := Classical.byContradiction (fun t => c10444 h t)
  have h2 : ¬ p 3 7 := fun t => c10225 h t
  have h3 : ¬ p 0 2 := fun t => c10575 h t _x10 _x16 _x4 _x3
  have h4 : p 4 5 := Classical.byContradiction (fun t => c9051 h h2 h3 t _x3)
  have h5 : p 5 6 := Classical.byContradiction (fun t => c10573 h t _x10 _x3 _x16 _x4)
  have h6 : ¬ p 2 3 := fun t => c2096 h _x10 h0 t _x16 h5 h1
  have h7 : ¬ p 3 5 := fun t => c2112 h _x10 h0 t _x16 _x17 h1
  have h8 : p 4 7 := Classical.byContradiction (fun t => c9052 h h3 _x3 h7 t)
  have h9 : p 0 1 := Classical.byContradiction (fun t => c10576 h t h8 h7 _x17 h3 h6 _x16)
  have h10 : ¬ p 1 5 := fun t => c700 h _x4 h9 t _x16 _x17 h1
  have h11 : ¬ p 1 2 := fun t => c684 h _x4 h9 t _x17 h5 h4
  exact c9005 h h2 h11 h3 h10 _x3
theorem c10578 (_x25 : ¬ p 4 7) (_x17 : ¬ p 2 6) (_x2 : ¬ p 0 2) (_x14 : ¬ p 2 3) (_x10 : p 1 4) (_x3 : ¬ p 0 3) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : p 1 3 := Classical.byContradiction (fun t => c10566 h t)
  have h2 : p 4 6 := Classical.byContradiction (fun t => c10444 h t)
  have h3 : p 3 5 := Classical.byContradiction (fun t => c9052 h _x2 _x3 t _x25)
  have h4 : p 0 5 := Classical.byContradiction (fun t => c9069 h t _x14 _x3 _x25)
  have h5 : p 0 6 := Classical.byContradiction (fun t => c9035 h h0 _x25 _x17 _x3 t)
  exact c1170 h h5 h4 h3 h1 _x10 h2
theorem c10579 (_x20 : ¬ p 3 5) (_x1 : ¬ p 0 1) (_x25 : p 4 7) (_x17 : ¬ p 2 6) (_x23 : p 4 5) (_x2 : ¬ p 0 2) (_x14 : ¬ p 2 3) (_x26 : p 5 6) (_x4 : p 0 4) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : p 1 3 := Classical.byContradiction (fun t => c10566 h t)
  have h2 : p 4 6 := Classical.byContradiction (fun t => c10444 h t)
  have h3 : p 1 5 := Classical.byContradiction (fun t => c9301 h _x1 _x14 t h0 _x2)
  have h4 : p 1 7 := Classical.byContradiction (fun t => c9015 h t _x14 _x2 _x1 _x20)
  have h5 : ¬ p 3 6 := fun t => c2510 h h4 h1 t _x26 _x23 _x25
  have h6 : ¬ p 0 7 := fun t => c1478 h t _x4 h2 _x26 h3 h4
  exact c9392 h h5 _x2 _x17 _x20 h6
theorem c10580 (_x1 : ¬ p 0 1) (_x25 : p 4 7) (_x17 : ¬ p 2 6) (_x23 : p 4 5) (_x2 : ¬ p 0 2) (_x14 : ¬ p 2 3) (_x26 : p 5 6) (_x10 : p 1 4) (_x4 : p 0 4) : False := by
  have h0 : p 1 3 := Classical.byContradiction (fun t => c10566 h t)
  have h1 : p 4 6 := Classical.byContradiction (fun t => c10444 h t)
  have h2 : ¬ p 3 7 := fun t => c10225 h t
  have h3 : p 3 5 := Classical.byContradiction (fun t => c10579 h t _x1 _x25 _x17 _x23 _x2 _x14 _x26 _x4)
  have h4 : ¬ p 0 6 := fun t => c1142 h t _x4 _x10 h0 h3 _x26
  have h5 : ¬ p 1 7 := fun t => c2502 h t h0 h3 _x26 h1 _x25
  exact c621 h h4 _x1 h5 h2 _x14 _x17
theorem c10581 (_x10 : p 1 4) (_x16 : p 2 5) (_x3 : ¬ p 0 3) (_x4 : p 0 4) : False := by
  have h0 : p 4 6 := Classical.byContradiction (fun t => c10444 h t)
  have h1 : ¬ p 3 7 := fun t => c10225 h t
  have h2 : p 1 3 := Classical.byContradiction (fun t => c10566 h t)
  have h3 : p 5 6 := Classical.byContradiction (fun t => c10573 h t _x10 _x3 _x16 _x4)
  have h4 : ¬ p 2 3 := fun t => c2096 h _x10 h2 t _x16 h3 h0
  have h5 : ¬ p 0 2 := fun t => c10575 h t _x10 _x16 _x4 _x3
  have h6 : p 4 5 := Classical.byContradiction (fun t => c9051 h h1 h5 t _x3)
  have h7 : ¬ p 2 6 := fun t => c10577 h t _x10 _x16 _x4 _x3
  have h8 : p 4 7 := Classical.byContradiction (fun t => c10578 h t h7 h5 h4 _x10 _x3)
  have h9 : p 0 1 := Classical.byContradiction (fun t => c10580 h t h8 h7 h6 h5 h4 h3 _x10 _x4)
  have h10 : ¬ p 3 5 := fun t => c1064 h _x4 h9 h2 t h3 h0
  have h11 : ¬ p 1 2 := fun t => c680 h _x4 h9 t _x16 h3 h0
  have h12 : ¬ p 3 6 := fun t => c1068 h _x4 h9 h2 t h3 h6
  have h13 : p 1 5 := Classical.byContradiction (fun t => c9005 h h1 h11 h5 t _x3)
  have h14 : p 0 7 := Classical.byContradiction (fun t => c9392 h h12 h5 h7 h10 t)
  exact c1446 h h14 h9 h13 h3 h0 h8
theorem c10583 (_x1 : p 0 1) (_x17 : p 2 6) (_x10 : ¬ p 1 4) (_x16 : p 2 5) (_x4 : p 0 4) : False := by
  have h0 : p 1 3 := Classical.byContradiction (fun t => c10566 h t)
  have h1 : p 4 6 := Classical.byContradiction (fun t => c10444 h t)
  have h2 : ¬ p 3 7 := fun t => c10225 h t
  have h3 : ¬ p 2 3 := fun t => c136 h _x4 _x1 h0 t _x17 h1
  have h4 : ¬ p 1 5 := fun t => c700 h _x4 _x1 t _x16 _x17 h1
  exact c9085 h h3 h2 _x10 h4
theorem c10584 (_x12 : p 1 6) (_x2 : p 0 2) (_x10 : ¬ p 1 4) (_x16 : p 2 5) (_x4 : p 0 4) : False := by
  have h0 : p 1 3 := Classical.byContradiction (fun t => c10566 h t)
  have h1 : p 4 6 := Classical.byContradiction (fun t => c10444 h t)
  have h2 : ¬ p 3 7 := fun t => c10225 h t
  have h3 : ¬ p 2 3 := fun t => c184 h _x4 _x2 t h0 _x12 h1
  have h4 : ¬ p 1 5 := fun t => c744 h _x4 _x2 _x16 t _x12 h1
  exact c9085 h h3 h2 _x10 h4
theorem c10585 (_x2 : p 0 2) (_x26 : ¬ p 5 6) (_x16 : p 2 5) (_x4 : p 0 4) (_x3 : ¬ p 0 3) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : p 1 3 := Classical.byContradiction (fun t => c10566 h t)
  have h2 : ¬ p 1 4 := fun t => c10581 h t _x16 _x3 _x4
  have h3 : ¬ p 1 6 := fun t => c10584 h t _x2 h2 _x16 _x4
  have h4 : p 0 1 := Classical.byContradiction (fun t => c9340 h t _x26 _x3 h0 h3)
  have h5 : p 3 4 := Classical.byContradiction (fun t => c9354 h h3 t h2 h0 _x26)
  have h6 : p 2 7 := Classical.byContradiction (fun t => c9086 h _x26 t h3 h2)
  have h7 : ¬ p 2 6 := fun t => c10583 h h4 t h2 _x16 _x4
  have h8 : ¬ p 4 7 := fun t => c260 h _x2 h4 h1 h5 t h6
  exact c10525 h h8 _x26 _x16 _x3 h7
theorem c10586 (_x26 : ¬ p 5 6) (_x16 : p 2 5) (_x4 : p 0 4) (_x3 : ¬ p 0 3) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : p 4 6 := Classical.byContradiction (fun t => c10444 h t)
  have h2 : ¬ p 1 4 := fun t => c10581 h t _x16 _x3 _x4
  have h3 : ¬ p 0 2 := fun t => c10585 h t _x26 _x16 _x4 _x3
  have h4 : p 2 6 := Classical.byContradiction (fun t => c8942 h h0 t h3 _x3 _x26)
  have h5 : p 4 5 := Classical.byContradiction (fun t => c9051 h h0 h3 t _x3)
  have h6 : p 1 7 := Classical.byContradiction (fun t => c9106 h h0 t _x3 h2 h3)
  have h7 : ¬ p 0 1 := fun t => c10583 h t h4 h2 _x16 _x4
  have h8 : p 1 6 := Classical.byContradiction (fun t => c9340 h h7 _x26 _x3 h0 t)
  have h9 : p 2 7 := Classical.byContradiction (fun t => c9119 h h0 t _x3 h2 h7)
  exact c2492 h h6 h8 h1 h5 _x16 h9
theorem c10587 (_x1 : ¬ p 0 1) (_x2 : p 0 2) (_x16 : p 2 5) (_x4 : p 0 4) (_x3 : ¬ p 0 3) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : p 4 6 := Classical.byContradiction (fun t => c10444 h t)
  have h2 : ¬ p 1 4 := fun t => c10581 h t _x16 _x3 _x4
  have h3 : ¬ p 1 6 := fun t => c10584 h t _x2 h2 _x16 _x4
  have h4 : p 5 6 := Classical.byContradiction (fun t => c10586 h t _x16 _x4 _x3)
  have h5 : p 4 5 := Classical.byContradiction (fun t => c9339 h t _x1 _x3 h0 h2)
  have h6 : p 2 7 := Classical.byContradiction (fun t => c9119 h h0 t _x3 h2 _x1)
  have h7 : ¬ p 0 7 := fun t => c1934 h t _x4 h1 h4 _x16 h6
  have h8 : p 2 3 := Classical.byContradiction (fun t => c9123 h t _x1 h7 h2 h0)
  have h9 : ¬ p 3 5 := fun t => c1520 h _x4 _x2 h8 t h4 h1
  have h10 : ¬ p 3 6 := fun t => c1524 h _x4 _x2 h8 t h4 h5
  exact c9394 h h3 h10 _x1 h7 h9
theorem c10588 (_x2 : p 0 2) (_x16 : p 2 5) (_x4 : p 0 4) (_x3 : ¬ p 0 3) : False := by
  have h0 : p 1 3 := Classical.byContradiction (fun t => c10566 h t)
  have h1 : ¬ p 3 7 := fun t => c10225 h t
  have h2 : p 5 6 := Classical.byContradiction (fun t => c10586 h t _x16 _x4 _x3)
  have h3 : ¬ p 1 4 := fun t => c10581 h t _x16 _x3 _x4
  have h4 : ¬ p 1 6 := fun t => c10584 h t _x2 h3 _x16 _x4
  have h5 : p 0 1 := Classical.byContradiction (fun t => c10587 h t _x2 _x16 _x4 _x3)
  have h6 : ¬ p 3 6 := fun t => c384 h _x2 h5 h0 t h2 _x16
  have h7 : ¬ p 2 6 := fun t => c10583 h h5 t h3 _x16 _x4
  have h8 : p 1 7 := Classical.byContradiction (fun t => c9219 h h6 h1 h3 t h7)
  have h9 : p 4 5 := Classical.byContradiction (fun t => c8935 h h6 h7 h1 t)
  have h10 : p 2 7 := Classical.byContradiction (fun t => c9223 h h4 h6 t h1 h3)
  exact c832 h _x4 h5 h8 h10 _x16 h9
theorem c10589 (_x17 : p 2 6) (_x16 : p 2 5) (_x4 : p 0 4) (_x3 : ¬ p 0 3) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : p 4 6 := Classical.byContradiction (fun t => c10444 h t)
  have h2 : ¬ p 1 4 := fun t => c10581 h t _x16 _x3 _x4
  have h3 : ¬ p 0 2 := fun t => c10588 h t _x16 _x4 _x3
  have h4 : p 1 7 := Classical.byContradiction (fun t => c9106 h h0 t _x3 h2 h3)
  have h5 : p 4 5 := Classical.byContradiction (fun t => c9051 h h0 h3 t _x3)
  have h6 : p 5 6 := Classical.byContradiction (fun t => c10586 h t _x16 _x4 _x3)
  have h7 : ¬ p 0 1 := fun t => c10583 h t _x17 h2 _x16 _x4
  have h8 : p 2 7 := Classical.byContradiction (fun t => c9119 h h0 t _x3 h2 h7)
  have h9 : ¬ p 0 7 := fun t => c1934 h t _x4 h1 h6 _x16 h8
  have h10 : ¬ p 1 5 := fun t => c2474 h h4 t h5 h1 _x17 h8
  exact c9043 h h3 h9 h10 h2
theorem c10590 (_x1 : ¬ p 0 1) (_x17 : ¬ p 2 6) (_x13 : p 1 7) (_x26 : p 5 6) (_x10 : ¬ p 1 4) (_x16 : p 2 5) (_x3 : ¬ p 0 3) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : p 1 3 := Classical.byContradiction (fun t => c10566 h t)
  have h2 : p 2 7 := Classical.byContradiction (fun t => c9119 h h0 t _x3 _x10 _x1)
  have h3 : p 3 6 := Classical.byContradiction (fun t => c9343 h _x1 _x3 t _x10 _x17)
  exact c2390 h _x13 h1 h3 _x26 _x16 h2
theorem c10591 (_x16 : p 2 5) (_x4 : p 0 4) (_x3 : ¬ p 0 3) : False := by
  have h0 : p 4 6 := Classical.byContradiction (fun t => c10444 h t)
  have h1 : ¬ p 3 7 := fun t => c10225 h t
  have h2 : p 1 3 := Classical.byContradiction (fun t => c10566 h t)
  have h3 : ¬ p 1 4 := fun t => c10581 h t _x16 _x3 _x4
  have h4 : p 5 6 := Classical.byContradiction (fun t => c10586 h t _x16 _x4 _x3)
  have h5 : ¬ p 0 2 := fun t => c10588 h t _x16 _x4 _x3
  have h6 : p 4 5 := Classical.byContradiction (fun t => c9051 h h1 h5 t _x3)
  have h7 : p 1 7 := Classical.byContradiction (fun t => c9106 h h1 t _x3 h3 h5)
  have h8 : ¬ p 2 6 := fun t => c10589 h t _x16 _x4 _x3
  have h9 : p 0 1 := Classical.byContradiction (fun t => c10590 h t h8 h7 h4 h3 _x16 _x3)
  have h10 : ¬ p 3 5 := fun t => c1064 h _x4 h9 h2 t h4 h0
  have h11 : ¬ p 3 6 := fun t => c1068 h _x4 h9 h2 t h4 h6
  have h12 : ¬ p 2 7 := fun t => c832 h _x4 h9 h7 t _x16 h6
  have h13 : p 4 7 := Classical.byContradiction (fun t => c9052 h h5 _x3 h10 t)
  have h14 : p 1 5 := Classical.byContradiction (fun t => c9396 h h10 h5 h3 t _x3)
  have h15 : p 0 5 := Classical.byContradiction (fun t => c8941 h t h8 h5 h1 h11)
  have h16 : p 0 6 := Classical.byContradiction (fun t => c9265 h h12 _x3 h8 t h10)
  exact c1488 h h16 h15 h14 h7 h13 h0
theorem c10592 (_x17 : p 2 6) (_x2 : p 0 2) (_x26 : ¬ p 5 6) (_x10 : p 1 4) (_x4 : p 0 4) (_x3 : ¬ p 0 3) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : p 1 3 := Classical.byContradiction (fun t => c10566 h t)
  have h2 : p 4 6 := Classical.byContradiction (fun t => c10444 h t)
  have h3 : ¬ p 2 5 := fun t => c10591 h t _x4 _x3
  have h4 : ¬ p 3 6 := fun t => c202 h _x4 _x2 _x17 t h1 _x10
  have h5 : p 4 7 := Classical.byContradiction (fun t => c9033 h h0 h3 t h4 _x26)
  have h6 : p 0 1 := Classical.byContradiction (fun t => c10568 h t h4 _x17 h5 _x2 _x26 _x4 _x3)
  have h7 : ¬ p 2 3 := fun t => c136 h _x4 h6 h1 t _x17 h2
  have h8 : ¬ p 3 4 := fun t => c140 h _x2 h6 h1 t h2 _x17
  have h9 : ¬ p 1 7 := fun t => c936 h _x2 h6 t h5 h2 _x17
  have h10 : p 0 7 := Classical.byContradiction (fun t => c9187 h h8 t _x3 h3)
  exact c8665 h h9 h2 h7 _x17 h5 h4 h10 _x26 _x3
theorem c10593 (_x2 : p 0 2) (_x26 : ¬ p 5 6) (_x10 : p 1 4) (_x4 : p 0 4) (_x3 : ¬ p 0 3) : False := by
  have h0 : p 4 6 := Classical.byContradiction (fun t => c10444 h t)
  have h1 : p 1 3 := Classical.byContradiction (fun t => c10566 h t)
  have h2 : ¬ p 3 7 := fun t => c10225 h t
  have h3 : ¬ p 2 5 := fun t => c10591 h t _x4 _x3
  have h4 : ¬ p 2 6 := fun t => c10592 h t _x2 _x26 _x10 _x4 _x3
  have h5 : p 3 4 := Classical.byContradiction (fun t => c8934 h h2 t h4 _x26)
  have h6 : p 0 6 := Classical.byContradiction (fun t => c9266 h h3 h2 _x3 h4 t)
  have h7 : ¬ p 2 3 := fun t => c182 h h6 _x2 t h1 _x10 h0
  have h8 : ¬ p 1 2 := fun t => c170 h h6 _x2 t h1 h5 h0
  have h9 : p 0 7 := Classical.byContradiction (fun t => c8952 h h7 _x26 t _x3 h4)
  have h10 : p 1 6 := Classical.byContradiction (fun t => c9353 h t _x26 h7 h2 h8)
  have h11 : p 0 1 := Classical.byContradiction (fun t => c9165 h h3 t _x3 h2 h8)
  have h12 : ¬ p 4 7 := fun t => c1358 h h9 h6 h10 h1 h5 t
  have h13 : p 3 6 := Classical.byContradiction (fun t => c9033 h h2 h3 h12 t _x26)
  have h14 : p 0 5 := Classical.byContradiction (fun t => c9122 h h3 t h2 h12 _x3)
  have h15 : p 4 5 := Classical.byContradiction (fun t => c2585 h h4 h7 h2 h12 t _x26)
  exact c1094 h h14 h11 h10 h13 h5 h15
theorem c10594 (_x1 : ¬ p 0 1) (_x2 : ¬ p 0 2) (_x26 : ¬ p 5 6) (_x4 : p 0 4) (_x3 : ¬ p 0 3) : False := by
  have h0 : p 4 6 := Classical.byContradiction (fun t => c10444 h t)
  have h1 : p 1 3 := Classical.byContradiction (fun t => c10566 h t)
  have h2 : ¬ p 3 7 := fun t => c10225 h t
  have h3 : p 4 5 := Classical.byContradiction (fun t => c9051 h h2 _x2 t _x3)
  have h4 : p 2 6 := Classical.byContradiction (fun t => c8942 h h2 t _x2 _x3 _x26)
  have h5 : ¬ p 2 5 := fun t => c10591 h t _x4 _x3
  have h6 : p 1 2 := Classical.byContradiction (fun t => c9165 h h5 _x1 _x3 h2 t)
  have h7 : ¬ p 3 5 := fun t => c2084 h h1 h6 h4 h0 h3 t
  have h8 : p 4 7 := Classical.byContradiction (fun t => c9052 h _x2 _x3 h7 t)
  have h9 : p 1 7 := Classical.byContradiction (fun t => c523 h _x2 _x1 t h2 h7 h5)
  have h10 : ¬ p 2 3 := fun t => c2306 h h9 h1 t h4 h0 h8
  have h11 : ¬ p 0 6 := fun t => c970 h t _x4 h8 h9 h6 h4
  exact c9270 h h10 _x26 h11 _x2 h2
theorem c10595 (_x26 : ¬ p 5 6) (_x10 : p 1 4) (_x3 : ¬ p 0 3) (_x4 : p 0 4) : False := by
  have h0 : p 1 3 := Classical.byContradiction (fun t => c10566 h t)
  have h1 : p 4 6 := Classical.byContradiction (fun t => c10444 h t)
  have h2 : ¬ p 3 7 := fun t => c10225 h t
  have h3 : ¬ p 0 2 := fun t => c10593 h t _x26 _x10 _x4 _x3
  have h4 : p 2 6 := Classical.byContradiction (fun t => c8942 h h2 t h3 _x3 _x26)
  have h5 : p 4 5 := Classical.byContradiction (fun t => c9051 h h2 h3 t _x3)
  have h6 : p 0 1 := Classical.byContradiction (fun t => c10594 h t h3 _x26 _x4 _x3)
  have h7 : ¬ p 2 3 := fun t => c136 h _x4 h6 h0 t h4 h1
  have h8 : p 0 6 := Classical.byContradiction (fun t => c9270 h h7 _x26 t h3 h2)
  have h9 : ¬ p 3 5 := fun t => c1062 h h8 h6 h0 t h5 h1
  have h10 : p 4 7 := Classical.byContradiction (fun t => c9052 h h3 _x3 h9 t)
  have h11 : ¬ p 2 7 := fun t => c920 h h8 h6 _x10 h10 t h4
  have h12 : p 3 6 := Classical.byContradiction (fun t => c9010 h _x26 h11 h3 t _x3)
  have h13 : ¬ p 0 7 := fun t => c1298 h t h6 h0 h12 h1 h10
  have h14 : ¬ p 1 7 := fun t => c1354 h h8 _x4 h10 t h0 h12
  have h15 : ¬ p 1 5 := fun t => c1158 h h8 _x4 h5 t h0 h12
  exact c545 h h13 h3 h7 h9 h15 h14
theorem c10596 (_x1 : ¬ p 0 1) (_x11 : ¬ p 1 5) (_x21 : ¬ p 3 6) (_x2 : p 0 2) (_x16 : ¬ p 2 5) (_x3 : ¬ p 0 3) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : p 1 3 := Classical.byContradiction (fun t => c10566 h t)
  have h2 : p 4 6 := Classical.byContradiction (fun t => c10444 h t)
  have h3 : p 1 2 := Classical.byContradiction (fun t => c9165 h _x16 _x1 _x3 h0 t)
  have h4 : p 3 4 := Classical.byContradiction (fun t => c9191 h _x16 t _x11 _x3 _x1)
  have h5 : p 0 6 := Classical.byContradiction (fun t => c9305 h _x21 h0 _x11 t _x1)
  exact c170 h h5 _x2 h3 h1 h4 h2
theorem c10597 (_x17 : p 2 6) (_x2 : p 0 2) (_x10 : p 1 4) (_x4 : p 0 4) (_x3 : ¬ p 0 3) : False := by
  have h0 : p 1 3 := Classical.byContradiction (fun t => c10566 h t)
  have h1 : ¬ p 3 7 := fun t => c10225 h t
  have h2 : p 4 6 := Classical.byContradiction (fun t => c10444 h t)
  have h3 : p 5 6 := Classical.byContradiction (fun t => c10595 h t _x10 _x3 _x4)
  have h4 : ¬ p 2 5 := fun t => c10591 h t _x4 _x3
  have h5 : ¬ p 3 6 := fun t => c202 h _x4 _x2 _x17 t h0 _x10
  have h6 : ¬ p 1 5 := fun t => c756 h _x4 _x2 _x17 h3 t _x10
  have h7 : p 0 1 := Classical.byContradiction (fun t => c10596 h t h6 h5 _x2 h4 _x3)
  have h8 : ¬ p 4 5 := fun t => c692 h _x2 h7 _x10 t h3 _x17
  have h9 : ¬ p 2 3 := fun t => c136 h _x4 h7 h0 t _x17 h2
  have h10 : p 0 7 := Classical.byContradiction (fun t => c9073 h h9 t _x3 h8)
  have h11 : p 1 7 := Classical.byContradiction (fun t => c9326 h t h9 h6 h1 h8)
  exact c950 h h10 _x2 _x17 h2 _x10 h11
theorem c10598 (_x1 : ¬ p 0 1) (_x6 : p 0 6) (_x2 : p 0 2) (_x26 : p 5 6) (_x10 : p 1 4) (_x16 : ¬ p 2 5) (_x3 : ¬ p 0 3) : False := by
  have h0 : p 1 3 := Classical.byContradiction (fun t => c10566 h t)
  have h1 : p 4 6 := Classical.byContradiction (fun t => c10444 h t)
  have h2 : ¬ p 3 7 := fun t => c10225 h t
  have h3 : ¬ p 2 3 := fun t => c182 h _x6 _x2 t h0 _x10 h1
  have h4 : p 1 2 := Classical.byContradiction (fun t => c9165 h _x16 _x1 _x3 h2 t)
  have h5 : p 1 7 := Classical.byContradiction (fun t => c9179 h t _x1 _x3 _x16 h3)
  have h6 : ¬ p 0 5 := fun t => c724 h t _x2 h4 _x10 h1 _x26
  have h7 : ¬ p 4 7 := fun t => c940 h _x6 _x2 h4 h5 t h1
  exact c9122 h _x16 h6 h2 h7 _x3
theorem c10599 (_x25 : ¬ p 4 7) (_x17 : ¬ p 2 6) (_x10 : p 1 4) (_x4 : p 0 4) (_x3 : ¬ p 0 3) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : p 1 3 := Classical.byContradiction (fun t => c10566 h t)
  have h2 : ¬ p 2 5 := fun t => c10591 h t _x4 _x3
  have h3 : p 0 6 := Classical.byContradiction (fun t => c9266 h h2 h0 _x3 _x17 t)
  have h4 : p 5 6 := Classical.byContradiction (fun t => c10595 h t _x10 _x3 _x4)
  have h5 : p 0 5 := Classical.byContradiction (fun t => c9122 h h2 t h0 _x25 _x3)
  exact c10400 h _x4 h4 h1 h5 h3 _x25 _x17 _x10
theorem c10600 (_x21 : p 3 6) (_x25 : p 4 7) (_x1 : p 0 1) (_x14 : ¬ p 2 3) (_x26 : p 5 6) (_x4 : p 0 4) (_x3 : ¬ p 0 3) : False := by
  have h0 : p 4 6 := Classical.byContradiction (fun t => c10444 h t)
  have h1 : p 1 3 := Classical.byContradiction (fun t => c10566 h t)
  have h2 : ¬ p 0 7 := fun t => c1298 h t _x1 h1 _x21 h0 _x25
  have h3 : ¬ p 4 5 := fun t => c1068 h _x4 _x1 h1 _x21 _x26 t
  exact c9073 h _x14 h2 _x3 h3
theorem c10601 (_x2 : p 0 2) (_x10 : p 1 4) (_x4 : p 0 4) (_x3 : ¬ p 0 3) : False := by
  have h0 : p 4 6 := Classical.byContradiction (fun t => c10444 h t)
  have h1 : p 1 3 := Classical.byContradiction (fun t => c10566 h t)
  have h2 : ¬ p 3 7 := fun t => c10225 h t
  have h3 : p 5 6 := Classical.byContradiction (fun t => c10595 h t _x10 _x3 _x4)
  have h4 : ¬ p 2 5 := fun t => c10591 h t _x4 _x3
  have h5 : ¬ p 2 6 := fun t => c10597 h t _x2 _x10 _x4 _x3
  have h6 : p 0 6 := Classical.byContradiction (fun t => c9266 h h4 h2 _x3 h5 t)
  have h7 : ¬ p 2 3 := fun t => c182 h h6 _x2 t h1 _x10 h0
  have h8 : p 0 1 := Classical.byContradiction (fun t => c10598 h t h6 _x2 h3 _x10 h4 _x3)
  have h9 : p 4 7 := Classical.byContradiction (fun t => c10599 h t h5 _x10 _x4 _x3)
  have h10 : ¬ p 3 6 := fun t => c10600 h t h9 h8 h7 h3 _x4 _x3
  have h11 : p 4 5 := Classical.byContradiction (fun t => c8935 h h10 h5 h2 t)
  have h12 : p 0 7 := Classical.byContradiction (fun t => c8953 h h4 h10 h5 _x3 t)
  have h13 : ¬ p 3 4 := fun t => c1058 h h6 h8 h1 t h11 h3
  have h14 : ¬ p 1 7 := fun t => c1458 h h6 h8 t h9 h11 h3
  have h15 : ¬ p 1 6 := fun t => c1454 h h12 h8 t h3 h11 h9
  exact c9036 h h13 h14 h5 h2 h15
theorem c10602 (_x1 : ¬ p 0 1) (_x17 : p 2 6) (_x10 : p 1 4) (_x4 : p 0 4) (_x3 : ¬ p 0 3) : False := by
  have h0 : p 1 3 := Classical.byContradiction (fun t => c10566 h t)
  have h1 : ¬ p 3 7 := fun t => c10225 h t
  have h2 : ¬ p 0 2 := fun t => c10601 h t _x10 _x4 _x3
  have h3 : p 4 5 := Classical.byContradiction (fun t => c9051 h h1 h2 t _x3)
  have h4 : p 5 6 := Classical.byContradiction (fun t => c10595 h t _x10 _x3 _x4)
  have h5 : ¬ p 2 3 := fun t => c2100 h _x10 h0 t _x17 h4 h3
  have h6 : ¬ p 2 5 := fun t => c10591 h t _x4 _x3
  have h7 : p 1 2 := Classical.byContradiction (fun t => c9165 h h6 _x1 _x3 h1 t)
  have h8 : p 1 7 := Classical.byContradiction (fun t => c9179 h t _x1 _x3 h6 h5)
  have h9 : ¬ p 0 5 := fun t => c760 h t _x4 _x10 h7 _x17 h4
  have h10 : ¬ p 4 7 := fun t => c2438 h h8 h7 _x17 h4 h3 t
  exact c9122 h h6 h9 h1 h10 _x3
theorem c10603 (_x17 : p 2 6) (_x10 : p 1 4) (_x4 : p 0 4) (_x3 : ¬ p 0 3) : False := by
  have h0 : p 4 6 := Classical.byContradiction (fun t => c10444 h t)
  have h1 : p 1 3 := Classical.byContradiction (fun t => c10566 h t)
  have h2 : ¬ p 3 7 := fun t => c10225 h t
  have h3 : ¬ p 0 2 := fun t => c10601 h t _x10 _x4 _x3
  have h4 : p 4 5 := Classical.byContradiction (fun t => c9051 h h2 h3 t _x3)
  have h5 : p 5 6 := Classical.byContradiction (fun t => c10595 h t _x10 _x3 _x4)
  have h6 : ¬ p 2 5 := fun t => c10591 h t _x4 _x3
  have h7 : p 0 1 := Classical.byContradiction (fun t => c10602 h t _x17 _x10 _x4 _x3)
  have h8 : ¬ p 3 5 := fun t => c1064 h _x4 h7 h1 t h5 h0
  have h9 : ¬ p 3 6 := fun t => c1068 h _x4 h7 h1 t h5 h4
  have h10 : ¬ p 1 2 := fun t => c684 h _x4 h7 t _x17 h5 h4
  have h11 : p 4 7 := Classical.byContradiction (fun t => c9052 h h3 _x3 h8 t)
  have h12 : p 0 6 := Classical.byContradiction (fun t => c9163 h h9 h6 t h2 h3)
  have h13 : p 1 7 := Classical.byContradiction (fun t => c9006 h t h10 h8 h3 _x3)
  exact c1458 h h12 h7 h13 h11 h4 h5
theorem c10604 (_x1 : ¬ p 0 1) (_x10 : p 1 4) (_x4 : p 0 4) (_x3 : ¬ p 0 3) : False := by
  have h0 : p 1 3 := Classical.byContradiction (fun t => c10566 h t)
  have h1 : ¬ p 3 7 := fun t => c10225 h t
  have h2 : p 5 6 := Classical.byContradiction (fun t => c10595 h t _x10 _x3 _x4)
  have h3 : ¬ p 2 5 := fun t => c10591 h t _x4 _x3
  have h4 : ¬ p 2 6 := fun t => c10603 h t _x10 _x4 _x3
  have h5 : p 0 6 := Classical.byContradiction (fun t => c9266 h h3 h1 _x3 h4 t)
  have h6 : ¬ p 3 5 := fun t => c1142 h h5 _x4 _x10 h0 t h2
  have h7 : p 4 7 := Classical.byContradiction (fun t => c10599 h t h4 _x10 _x4 _x3)
  have h8 : ¬ p 0 2 := fun t => c10601 h t _x10 _x4 _x3
  have h9 : p 4 5 := Classical.byContradiction (fun t => c9051 h h1 h8 t _x3)
  have h10 : p 1 2 := Classical.byContradiction (fun t => c9165 h h3 _x1 _x3 h1 t)
  have h11 : p 1 7 := Classical.byContradiction (fun t => c523 h h8 _x1 t h1 h6 h3)
  have h12 : p 1 6 := Classical.byContradiction (fun t => c399 h _x3 _x1 t h4 h3 h6)
  have h13 : ¬ p 2 7 := fun t => c2442 h h12 h10 t h7 h9 h2
  have h14 : ¬ p 1 5 := fun t => c1480 h h5 _x4 h7 h11 t h2
  exact c507 h _x3 _x1 h14 h3 h13 h1
theorem c10605 (_x10 : p 1 4) (_x4 : p 0 4) (_x3 : ¬ p 0 3) : False := by
  have h0 : p 1 3 := Classical.byContradiction (fun t => c10566 h t)
  have h1 : ¬ p 3 7 := fun t => c10225 h t
  have h2 : ¬ p 2 5 := fun t => c10591 h t _x4 _x3
  have h3 : p 5 6 := Classical.byContradiction (fun t => c10595 h t _x10 _x3 _x4)
  have h4 : ¬ p 0 2 := fun t => c10601 h t _x10 _x4 _x3
  have h5 : p 4 5 := Classical.byContradiction (fun t => c9051 h h1 h4 t _x3)
  have h6 : ¬ p 2 6 := fun t => c10603 h t _x10 _x4 _x3
  have h7 : p 0 6 := Classical.byContradiction (fun t => c9266 h h2 h1 _x3 h6 t)
  have h8 : p 4 7 := Classical.byContradiction (fun t => c10599 h t h6 _x10 _x4 _x3)
  have h9 : p 0 1 := Classical.byContradiction (fun t => c10604 h t _x10 _x4 _x3)
  have h10 : ¬ p 3 6 := fun t => c1068 h _x4 h9 h0 t h3 h5
  have h11 : ¬ p 1 7 := fun t => c1458 h h7 h9 t h8 h5 h3
  have h12 : p 0 5 := Classical.byContradiction (fun t => c8941 h t h6 h4 h1 h10)
  have h13 : p 0 7 := Classical.byContradiction (fun t => c8953 h h2 h10 h6 _x3 t)
  have h14 : p 1 6 := Classical.byContradiction (fun t => c635 h _x3 h4 h6 t h11 h1)
  exact c1494 h h13 h12 h3 h14 _x10 h8
theorem c10606 (_x1 : ¬ p 0 1) (_x26 : ¬ p 5 6) (_x4 : p 0 4) (_x3 : ¬ p 0 3) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : p 1 3 := Classical.byContradiction (fun t => c10566 h t)
  have h2 : ¬ p 1 4 := fun t => c10605 h t _x4 _x3
  have h3 : ¬ p 2 5 := fun t => c10591 h t _x4 _x3
  have h4 : p 1 6 := Classical.byContradiction (fun t => c9340 h _x1 _x26 _x3 h0 t)
  have h5 : p 3 5 := Classical.byContradiction (fun t => c9202 h h3 _x1 _x3 t h2)
  have h6 : p 4 5 := Classical.byContradiction (fun t => c9339 h t _x1 _x3 h0 h2)
  have h7 : p 0 6 := Classical.byContradiction (fun t => c9175 h h3 _x26 t h2 _x1)
  exact c1160 h h7 _x4 h6 h5 h1 h4
theorem c10607 (_x19 : ¬ p 3 4) (_x14 : ¬ p 2 3) (_x17 : p 2 6) (_x4 : p 0 4) (_x3 : ¬ p 0 3) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : p 4 6 := Classical.byContradiction (fun t => c10444 h t)
  have h2 : ¬ p 1 4 := fun t => c10605 h t _x4 _x3
  have h3 : ¬ p 2 5 := fun t => c10591 h t _x4 _x3
  have h4 : p 1 2 := Classical.byContradiction (fun t => c9169 h h3 _x19 h2 h0 t)
  have h5 : p 1 7 := Classical.byContradiction (fun t => c9185 h t _x14 h3 h2 _x19)
  have h6 : p 0 7 := Classical.byContradiction (fun t => c9187 h _x19 t _x3 h3)
  exact c968 h h6 _x4 h1 _x17 h4 h5
theorem c10608 (_x17 : p 2 6) (_x26 : ¬ p 5 6) (_x4 : p 0 4) (_x3 : ¬ p 0 3) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : p 1 3 := Classical.byContradiction (fun t => c10566 h t)
  have h2 : p 4 6 := Classical.byContradiction (fun t => c10444 h t)
  have h3 : p 0 1 := Classical.byContradiction (fun t => c10606 h t _x26 _x4 _x3)
  have h4 : ¬ p 1 4 := fun t => c10605 h t _x4 _x3
  have h5 : ¬ p 2 3 := fun t => c136 h _x4 h3 h1 t _x17 h2
  have h6 : p 1 5 := Classical.byContradiction (fun t => c9085 h h5 h0 h4 t)
  have h7 : p 3 4 := Classical.byContradiction (fun t => c10607 h t h5 _x17 _x4 _x3)
  have h8 : ¬ p 0 2 := fun t => c140 h t h3 h1 h7 h2 _x17
  have h9 : p 4 5 := Classical.byContradiction (fun t => c9051 h h0 h8 t _x3)
  have h10 : p 1 7 := Classical.byContradiction (fun t => c9106 h h0 t _x3 h4 h8)
  have h11 : p 0 6 := Classical.byContradiction (fun t => c9270 h h5 _x26 t h8 h0)
  have h12 : ¬ p 3 6 := fun t => c1158 h h11 _x4 h9 h6 h1 t
  have h13 : ¬ p 2 7 := fun t => c932 h _x4 h3 h10 t _x17 h2
  exact c9010 h _x26 h13 h8 h12 _x3
theorem c10609 (_x26 : ¬ p 5 6) (_x4 : p 0 4) (_x3 : ¬ p 0 3) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : p 1 3 := Classical.byContradiction (fun t => c10566 h t)
  have h2 : p 4 6 := Classical.byContradiction (fun t => c10444 h t)
  have h3 : ¬ p 1 4 := fun t => c10605 h t _x4 _x3
  have h4 : ¬ p 2 5 := fun t => c10591 h t _x4 _x3
  have h5 : p 0 1 := Classical.byContradiction (fun t => c10606 h t _x26 _x4 _x3)
  have h6 : ¬ p 2 6 := fun t => c10608 h t _x26 _x4 _x3
  have h7 : p 0 2 := Classical.byContradiction (fun t => c8942 h h0 h6 t _x3 _x26)
  have h8 : p 3 4 := Classical.byContradiction (fun t => c8934 h h0 t h6 _x26)
  have h9 : p 1 7 := Classical.byContradiction (fun t => c8967 h _x26 t h6 h3)
  have h10 : p 0 6 := Classical.byContradiction (fun t => c9266 h h4 h0 _x3 h6 t)
  have h11 : ¬ p 1 2 := fun t => c170 h h10 h7 t h1 h8 h2
  have h12 : ¬ p 2 7 := fun t => c318 h _x4 h7 t h9 h1 h8
  have h13 : ¬ p 0 7 := fun t => c1368 h t h10 h2 h8 h1 h9
  have h14 : p 4 7 := Classical.byContradiction (fun t => c8959 h _x26 h11 t h3 h6)
  have h15 : p 3 6 := Classical.byContradiction (fun t => c1861 h h13 _x3 t _x26 h4 h12)
  exact c1318 h h10 h5 h9 h14 h8 h15
theorem c10610 (_x1 : ¬ p 0 1) (_x17 : p 2 6) (_x4 : p 0 4) (_x3 : ¬ p 0 3) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : p 4 6 := Classical.byContradiction (fun t => c10444 h t)
  have h2 : p 1 3 := Classical.byContradiction (fun t => c10566 h t)
  have h3 : ¬ p 1 4 := fun t => c10605 h t _x4 _x3
  have h4 : ¬ p 2 5 := fun t => c10591 h t _x4 _x3
  have h5 : p 3 5 := Classical.byContradiction (fun t => c9202 h h4 _x1 _x3 t h3)
  have h6 : p 4 5 := Classical.byContradiction (fun t => c9339 h t _x1 _x3 h0 h3)
  have h7 : p 1 2 := Classical.byContradiction (fun t => c9165 h h4 _x1 _x3 h0 t)
  exact c2084 h h2 h7 _x17 h1 h6 h5
theorem c10611 (_x17 : p 2 6) (_x4 : p 0 4) (_x3 : ¬ p 0 3) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : p 4 6 := Classical.byContradiction (fun t => c10444 h t)
  have h2 : p 1 3 := Classical.byContradiction (fun t => c10566 h t)
  have h3 : p 5 6 := Classical.byContradiction (fun t => c10609 h t _x4 _x3)
  have h4 : ¬ p 1 4 := fun t => c10605 h t _x4 _x3
  have h5 : p 0 1 := Classical.byContradiction (fun t => c10610 h t _x17 _x4 _x3)
  have h6 : ¬ p 3 5 := fun t => c1064 h _x4 h5 h2 t h3 h1
  have h7 : ¬ p 2 3 := fun t => c136 h _x4 h5 h2 t _x17 h1
  have h8 : p 1 7 := Classical.byContradiction (fun t => c9084 h t h7 h6 h4)
  have h9 : p 1 5 := Classical.byContradiction (fun t => c9085 h h7 h0 h4 t)
  have h10 : p 3 4 := Classical.byContradiction (fun t => c10607 h t h7 _x17 _x4 _x3)
  have h11 : ¬ p 2 7 := fun t => c932 h _x4 h5 h8 t _x17 h1
  have h12 : ¬ p 0 2 := fun t => c140 h t h5 h2 h10 h1 _x17
  have h13 : ¬ p 3 6 := fun t => c1090 h _x4 h5 h9 h3 t h10
  have h14 : ¬ p 0 6 := fun t => c1150 h t _x4 h10 h2 h9 h3
  exact c9009 h h11 h13 h6 h14 h12
theorem c10612 (_x1 : ¬ p 0 1) (_x4 : p 0 4) (_x3 : ¬ p 0 3) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : p 1 3 := Classical.byContradiction (fun t => c10566 h t)
  have h2 : ¬ p 2 5 := fun t => c10591 h t _x4 _x3
  have h3 : ¬ p 2 6 := fun t => c10611 h t _x4 _x3
  have h4 : p 0 6 := Classical.byContradiction (fun t => c9266 h h2 h0 _x3 h3 t)
  have h5 : ¬ p 1 4 := fun t => c10605 h t _x4 _x3
  have h6 : p 2 7 := Classical.byContradiction (fun t => c9119 h h0 t _x3 h5 _x1)
  have h7 : p 3 6 := Classical.byContradiction (fun t => c9343 h _x1 _x3 t h5 h3)
  have h8 : p 0 7 := Classical.byContradiction (fun t => c9176 h h2 _x1 t h5)
  have h9 : p 1 2 := Classical.byContradiction (fun t => c9165 h h2 _x1 _x3 h0 t)
  exact c670 h h8 h4 h7 h1 h9 h6
theorem c10613 (_x25 : ¬ p 4 7) (_x4 : p 0 4) (_x3 : ¬ p 0 3) : False := by
  have h0 : p 4 6 := Classical.byContradiction (fun t => c10444 h t)
  have h1 : ¬ p 3 7 := fun t => c10225 h t
  have h2 : p 1 3 := Classical.byContradiction (fun t => c10566 h t)
  have h3 : ¬ p 1 4 := fun t => c10605 h t _x4 _x3
  have h4 : ¬ p 2 5 := fun t => c10591 h t _x4 _x3
  have h5 : p 5 6 := Classical.byContradiction (fun t => c10609 h t _x4 _x3)
  have h6 : p 0 1 := Classical.byContradiction (fun t => c10612 h t _x4 _x3)
  have h7 : ¬ p 3 5 := fun t => c1064 h _x4 h6 h2 t h5 h0
  have h8 : p 1 7 := Classical.byContradiction (fun t => c9208 h t h7 h3 h1 h4)
  have h9 : ¬ p 2 6 := fun t => c10611 h t _x4 _x3
  have h10 : p 0 5 := Classical.byContradiction (fun t => c9122 h h4 t h1 _x25 _x3)
  have h11 : p 0 7 := Classical.byContradiction (fun t => c9209 h h4 _x3 h7 _x25 t)
  have h12 : p 3 6 := Classical.byContradiction (fun t => c8936 h t h7 _x25 h9)
  exact c1424 h h11 h10 h5 h12 h2 h8
theorem c10614 (_x2 : p 0 2) (_x4 : p 0 4) (_x3 : ¬ p 0 3) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : p 4 6 := Classical.byContradiction (fun t => c10444 h t)
  have h2 : p 1 3 := Classical.byContradiction (fun t => c10566 h t)
  have h3 : ¬ p 1 4 := fun t => c10605 h t _x4 _x3
  have h4 : ¬ p 2 5 := fun t => c10591 h t _x4 _x3
  have h5 : p 5 6 := Classical.byContradiction (fun t => c10609 h t _x4 _x3)
  have h6 : p 0 1 := Classical.byContradiction (fun t => c10612 h t _x4 _x3)
  have h7 : ¬ p 3 5 := fun t => c1064 h _x4 h6 h2 t h5 h1
  have h8 : p 1 7 := Classical.byContradiction (fun t => c9208 h t h7 h3 h0 h4)
  have h9 : p 4 7 := Classical.byContradiction (fun t => c10613 h t _x4 _x3)
  have h10 : ¬ p 0 5 := fun t => c1460 h t h6 h8 h9 h1 h5
  have h11 : ¬ p 2 6 := fun t => c10611 h t _x4 _x3
  have h12 : p 0 6 := Classical.byContradiction (fun t => c9266 h h4 h0 _x3 h11 t)
  have h13 : ¬ p 4 5 := fun t => c1458 h h12 h6 h8 h9 t h5
  have h14 : ¬ p 1 2 := fun t => c940 h h12 _x2 t h8 h9 h1
  have h15 : ¬ p 2 3 := fun t => c304 h _x4 _x2 t h2 h8 h9
  exact c93 h h10 _x3 h15 h14 h3 h13
theorem c10615 (_x4 : p 0 4) (_x3 : ¬ p 0 3) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : p 4 6 := Classical.byContradiction (fun t => c10444 h t)
  have h2 : p 1 3 := Classical.byContradiction (fun t => c10566 h t)
  have h3 : ¬ p 2 5 := fun t => c10591 h t _x4 _x3
  have h4 : ¬ p 1 4 := fun t => c10605 h t _x4 _x3
  have h5 : p 5 6 := Classical.byContradiction (fun t => c10609 h t _x4 _x3)
  have h6 : ¬ p 2 6 := fun t => c10611 h t _x4 _x3
  have h7 : p 0 6 := Classical.byContradiction (fun t => c9266 h h3 h0 _x3 h6 t)
  have h8 : p 0 1 := Classical.byContradiction (fun t => c10612 h t _x4 _x3)
  have h9 : ¬ p 3 5 := fun t => c1064 h _x4 h8 h2 t h5 h1
  have h10 : p 1 7 := Classical.byContradiction (fun t => c9208 h t h9 h4 h0 h3)
  have h11 : p 4 7 := Classical.byContradiction (fun t => c10613 h t _x4 _x3)
  have h12 : ¬ p 4 5 := fun t => c1458 h h7 h8 h10 h11 t h5
  have h13 : ¬ p 0 2 := fun t => c10614 h t _x4 _x3
  exact c9051 h h0 h13 h12 _x3
theorem c10616 (_x13 : ¬ p 1 7) (_x1 : ¬ p 0 1) (_x26 : ¬ p 5 6) (_x20 : ¬ p 3 5) (_x3 : ¬ p 0 3) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : p 4 6 := Classical.byContradiction (fun t => c10444 h t)
  have h2 : p 1 3 := Classical.byContradiction (fun t => c10566 h t)
  have h3 : ¬ p 0 4 := fun t => c10615 h t _x3
  have h4 : p 2 5 := Classical.byContradiction (fun t => c9133 h h0 t _x3 h3)
  have h5 : p 1 2 := Classical.byContradiction (fun t => c9034 h h0 h3 t _x13 _x3)
  have h6 : p 3 6 := Classical.byContradiction (fun t => c9331 h _x13 _x1 t _x26 _x3)
  have h7 : p 4 5 := Classical.byContradiction (fun t => c1215 h h3 _x1 _x13 h0 _x20 t)
  exact c2072 h h2 h5 h4 h7 h1 h6
theorem c10617 (_x1 : ¬ p 0 1) (_x26 : ¬ p 5 6) (_x17 : p 2 6) (_x10 : p 1 4) (_x3 : ¬ p 0 3) : False := by
  have h0 : p 1 3 := Classical.byContradiction (fun t => c10566 h t)
  have h1 : ¬ p 3 7 := fun t => c10225 h t
  have h2 : p 4 6 := Classical.byContradiction (fun t => c10444 h t)
  have h3 : ¬ p 0 4 := fun t => c10615 h t _x3
  have h4 : p 2 5 := Classical.byContradiction (fun t => c9133 h h1 t _x3 h3)
  have h5 : ¬ p 3 5 := fun t => c2112 h _x10 h0 t h4 _x17 h2
  have h6 : p 2 7 := Classical.byContradiction (fun t => c9132 h h3 t h5 _x3)
  have h7 : p 1 6 := Classical.byContradiction (fun t => c9340 h _x1 _x26 _x3 h1 t)
  have h8 : p 1 7 := Classical.byContradiction (fun t => c10616 h t _x1 _x26 h5 _x3)
  have h9 : ¬ p 4 5 := fun t => c2492 h h8 h7 h2 t h4 h6
  have h10 : ¬ p 3 4 := fun t => c2310 h h8 h0 t h2 _x17 h6
  have h11 : p 0 6 := Classical.byContradiction (fun t => c9148 h _x26 h10 t h3 h1)
  have h12 : p 0 2 := Classical.byContradiction (fun t => c9051 h h1 t h9 _x3)
  have h13 : p 1 5 := Classical.byContradiction (fun t => c9152 h h3 _x1 h10 h1 t)
  exact c742 h h11 h12 h4 h13 _x10 h2
theorem c10618 (_x2 : p 0 2) (_x14 : p 2 3) (_x1 : p 0 1) (_x26 : ¬ p 5 6) (_x17 : p 2 6) (_x10 : p 1 4) (_x4 : ¬ p 0 4) : False := by
  have h0 : p 1 3 := Classical.byContradiction (fun t => c10566 h t)
  have h1 : p 4 6 := Classical.byContradiction (fun t => c10444 h t)
  have h2 : ¬ p 3 7 := fun t => c10225 h t
  have h3 : ¬ p 3 4 := fun t => c140 h _x2 _x1 h0 t h1 _x17
  have h4 : ¬ p 0 6 := fun t => c182 h t _x2 _x14 h0 _x10 h1
  exact c9148 h _x26 h3 h4 _x4 h2
theorem c10619 (_x26 : ¬ p 5 6) (_x17 : p 2 6) (_x10 : p 1 4) (_x3 : ¬ p 0 3) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : p 4 6 := Classical.byContradiction (fun t => c10444 h t)
  have h2 : p 1 3 := Classical.byContradiction (fun t => c10566 h t)
  have h3 : ¬ p 0 4 := fun t => c10615 h t _x3
  have h4 : p 2 5 := Classical.byContradiction (fun t => c9133 h h0 t _x3 h3)
  have h5 : ¬ p 3 5 := fun t => c2112 h _x10 h2 t h4 _x17 h1
  have h6 : p 0 1 := Classical.byContradiction (fun t => c10617 h t _x26 _x17 _x10 _x3)
  have h7 : ¬ p 0 5 := fun t => c694 h t h6 _x10 h1 _x17 h4
  have h8 : p 2 3 := Classical.byContradiction (fun t => c9062 h t h3 h0 h7)
  have h9 : ¬ p 0 2 := fun t => c10618 h t h8 h6 _x26 _x17 _x10 h3
  have h10 : p 4 5 := Classical.byContradiction (fun t => c9051 h h0 h9 t _x3)
  have h11 : p 4 7 := Classical.byContradiction (fun t => c9052 h h9 _x3 h5 t)
  have h12 : ¬ p 3 6 := fun t => c2120 h _x10 h2 t _x17 h4 h10
  have h13 : ¬ p 1 6 := fun t => c2094 h t h2 h8 h4 h10 h1
  have h14 : ¬ p 1 7 := fun t => c2214 h t h2 h8 h4 h10 h11
  exact c9362 h h14 h12 h13 h7 _x3
theorem c10620 (_x17 : p 2 6) (_x10 : p 1 4) (_x3 : ¬ p 0 3) : False := by
  have h0 : p 1 3 := Classical.byContradiction (fun t => c10566 h t)
  have h1 : ¬ p 3 7 := fun t => c10225 h t
  have h2 : p 4 6 := Classical.byContradiction (fun t => c10444 h t)
  have h3 : ¬ p 0 4 := fun t => c10615 h t _x3
  have h4 : p 2 5 := Classical.byContradiction (fun t => c9133 h h1 t _x3 h3)
  have h5 : ¬ p 3 5 := fun t => c2112 h _x10 h0 t h4 _x17 h2
  have h6 : p 2 7 := Classical.byContradiction (fun t => c9132 h h3 t h5 _x3)
  have h7 : p 5 6 := Classical.byContradiction (fun t => c10619 h t _x17 _x10 _x3)
  have h8 : ¬ p 2 3 := fun t => c2096 h _x10 h0 t h4 h7 h2
  have h9 : ¬ p 1 7 := fun t => c2462 h t _x10 h2 h7 h4 h6
  have h10 : p 0 5 := Classical.byContradiction (fun t => c9062 h h8 h3 h1 t)
  have h11 : p 0 1 := Classical.byContradiction (fun t => c9125 h h3 h9 t h1 h8)
  exact c694 h h10 h11 _x10 h2 _x17 h4
theorem c10621 (_x26 : ¬ p 5 6) (_x17 : ¬ p 2 6) (_x3 : ¬ p 0 3) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : ¬ p 0 4 := fun t => c10615 h t _x3
  have h2 : p 2 5 := Classical.byContradiction (fun t => c9133 h h0 t _x3 h1)
  have h3 : p 0 7 := Classical.byContradiction (fun t => c8954 h h1 _x26 _x17 t)
  have h4 : p 0 2 := Classical.byContradiction (fun t => c8942 h h0 _x17 t _x3 _x26)
  have h5 : p 3 4 := Classical.byContradiction (fun t => c8934 h h0 t _x17 _x26)
  have h6 : p 3 5 := Classical.byContradiction (fun t => c9135 h h1 _x26 _x17 t _x3)
  have h7 : p 4 7 := Classical.byContradiction (fun t => c10525 h t _x26 h2 _x3 _x17)
  exact c1658 h h3 h4 h2 h6 h5 h7
theorem c10622 (_x13 : p 1 7) (_x10 : p 1 4) (_x3 : ¬ p 0 3) : False := by
  have h0 : p 1 3 := Classical.byContradiction (fun t => c10566 h t)
  have h1 : p 4 6 := Classical.byContradiction (fun t => c10444 h t)
  have h2 : ¬ p 3 7 := fun t => c10225 h t
  have h3 : ¬ p 0 4 := fun t => c10615 h t _x3
  have h4 : p 2 5 := Classical.byContradiction (fun t => c9133 h h2 t _x3 h3)
  have h5 : ¬ p 2 6 := fun t => c10620 h t _x10 _x3
  have h6 : p 5 6 := Classical.byContradiction (fun t => c10621 h t h5 _x3)
  have h7 : ¬ p 2 3 := fun t => c2096 h _x10 h0 t h4 h6 h1
  have h8 : p 0 5 := Classical.byContradiction (fun t => c9062 h h7 h3 h2 t)
  have h9 : ¬ p 2 7 := fun t => c2462 h _x13 _x10 h1 h6 h4 t
  have h10 : p 3 5 := Classical.byContradiction (fun t => c9132 h h3 h9 t _x3)
  have h11 : ¬ p 0 6 := fun t => c1170 h t h8 h10 h0 _x10 h1
  have h12 : ¬ p 4 7 := fun t => c2502 h _x13 h0 h10 h6 h1 t
  exact c9035 h h2 h12 h5 _x3 h11
theorem c10623 (_x10 : p 1 4) (_x3 : ¬ p 0 3) : False := by
  have h0 : p 1 3 := Classical.byContradiction (fun t => c10566 h t)
  have h1 : p 4 6 := Classical.byContradiction (fun t => c10444 h t)
  have h2 : ¬ p 3 7 := fun t => c10225 h t
  have h3 : ¬ p 0 4 := fun t => c10615 h t _x3
  have h4 : p 2 5 := Classical.byContradiction (fun t => c9133 h h2 t _x3 h3)
  have h5 : ¬ p 2 6 := fun t => c10620 h t _x10 _x3
  have h6 : p 5 6 := Classical.byContradiction (fun t => c10621 h t h5 _x3)
  have h7 : ¬ p 2 3 := fun t => c2096 h _x10 h0 t h4 h6 h1
  have h8 : p 0 5 := Classical.byContradiction (fun t => c9062 h h7 h3 h2 t)
  have h9 : ¬ p 1 7 := fun t => c10622 h t _x10 _x3
  have h10 : p 1 2 := Classical.byContradiction (fun t => c9034 h h2 h3 t h9 _x3)
  have h11 : p 0 1 := Classical.byContradiction (fun t => c9125 h h3 h9 t h2 h7)
  have h12 : ¬ p 0 2 := fun t => c724 h h8 t h10 _x10 h1 h6
  have h13 : ¬ p 3 4 := fun t => c2076 h h0 h10 h4 h6 h1 t
  have h14 : ¬ p 0 6 := fun t => c786 h t h8 h4 h10 _x10 h1
  have h15 : p 4 5 := Classical.byContradiction (fun t => c9051 h h2 h12 t _x3)
  have h16 : p 2 7 := Classical.byContradiction (fun t => c1803 h h14 h3 h13 h2 t h5)
  have h17 : p 0 7 := Classical.byContradiction (fun t => c9298 h h13 h2 h5 t h14)
  exact c810 h h17 h11 _x10 h15 h4 h16
theorem c10624 (_x1 : ¬ p 0 1) (_x12 : p 1 6) (_x6 : p 0 6) (_x3 : ¬ p 0 3) : False := by
  have h0 : p 1 3 := Classical.byContradiction (fun t => c10566 h t)
  have h1 : p 4 6 := Classical.byContradiction (fun t => c10444 h t)
  have h2 : ¬ p 3 7 := fun t => c10225 h t
  have h3 : ¬ p 0 4 := fun t => c10615 h t _x3
  have h4 : ¬ p 1 4 := fun t => c10623 h t _x3
  have h5 : p 1 5 := Classical.byContradiction (fun t => c9130 h h2 h3 h4 t _x3)
  have h6 : p 2 5 := Classical.byContradiction (fun t => c9133 h h2 t _x3 h3)
  have h7 : p 4 5 := Classical.byContradiction (fun t => c9339 h t _x1 _x3 h2 h4)
  have h8 : p 2 7 := Classical.byContradiction (fun t => c9119 h h2 t _x3 h4 _x1)
  have h9 : ¬ p 2 3 := fun t => c2094 h _x12 h0 t h6 h7 h1
  have h10 : ¬ p 0 7 := fun t => c1048 h t _x6 _x12 h5 h6 h8
  exact c9123 h h9 _x1 h10 h4 h2
theorem c10625 (_x26 : ¬ p 5 6) (_x17 : p 2 6) (_x3 : ¬ p 0 3) : False := by
  have h0 : p 4 6 := Classical.byContradiction (fun t => c10444 h t)
  have h1 : ¬ p 3 7 := fun t => c10225 h t
  have h2 : p 1 3 := Classical.byContradiction (fun t => c10566 h t)
  have h3 : ¬ p 0 4 := fun t => c10615 h t _x3
  have h4 : p 2 5 := Classical.byContradiction (fun t => c9133 h h1 t _x3 h3)
  have h5 : ¬ p 1 4 := fun t => c10623 h t _x3
  have h6 : p 1 5 := Classical.byContradiction (fun t => c9130 h h1 h3 h5 t _x3)
  have h7 : ¬ p 3 4 := fun t => c2108 h h6 h2 t h0 _x17 h4
  have h8 : p 0 6 := Classical.byContradiction (fun t => c7995 h h3 h6 h4 _x26 h1 h2 _x3 _x17 t)
  have h9 : p 1 6 := Classical.byContradiction (fun t => c9354 h t h7 h5 h1 _x26)
  have h10 : p 0 1 := Classical.byContradiction (fun t => c10624 h t h9 h8 _x3)
  have h11 : ¬ p 3 5 := fun t => c378 h h8 h10 h2 t h4 _x17
  have h12 : p 2 7 := Classical.byContradiction (fun t => c9132 h h3 t h11 _x3)
  have h13 : ¬ p 0 7 := fun t => c1048 h t h8 h9 h6 h4 h12
  have h14 : p 2 3 := Classical.byContradiction (fun t => c9061 h h3 t h11 h13)
  have h15 : p 3 6 := Classical.byContradiction (fun t => c9147 h h3 _x26 t h7 h13)
  exact c386 h h8 h10 h6 h4 h14 h15
theorem c10626 (_x1 : ¬ p 0 1) (_x17 : p 2 6) (_x3 : ¬ p 0 3) : False := by
  have h0 : p 1 3 := Classical.byContradiction (fun t => c10566 h t)
  have h1 : p 4 6 := Classical.byContradiction (fun t => c10444 h t)
  have h2 : ¬ p 3 7 := fun t => c10225 h t
  have h3 : ¬ p 0 4 := fun t => c10615 h t _x3
  have h4 : p 2 5 := Classical.byContradiction (fun t => c9133 h h2 t _x3 h3)
  have h5 : ¬ p 1 4 := fun t => c10623 h t _x3
  have h6 : p 1 5 := Classical.byContradiction (fun t => c9130 h h2 h3 h5 t _x3)
  have h7 : ¬ p 3 4 := fun t => c2108 h h6 h0 t h1 _x17 h4
  have h8 : p 4 5 := Classical.byContradiction (fun t => c9339 h t _x1 _x3 h2 h5)
  have h9 : p 2 7 := Classical.byContradiction (fun t => c9119 h h2 t _x3 h5 _x1)
  have h10 : p 0 5 := Classical.byContradiction (fun t => c9366 h t _x1 h7 h2 h5)
  have h11 : ¬ p 2 3 := fun t => c2098 h h6 h0 t _x17 h1 h8
  have h12 : ¬ p 0 7 := fun t => c1946 h t h10 h8 h1 _x17 h9
  exact c9123 h h11 _x1 h12 h5 h2
theorem c10627 (_x2 : p 0 2) (_x17 : p 2 6) (_x3 : ¬ p 0 3) : False := by
  have h0 : p 4 6 := Classical.byContradiction (fun t => c10444 h t)
  have h1 : p 1 3 := Classical.byContradiction (fun t => c10566 h t)
  have h2 : ¬ p 3 7 := fun t => c10225 h t
  have h3 : p 0 1 := Classical.byContradiction (fun t => c10626 h t _x17 _x3)
  have h4 : p 5 6 := Classical.byContradiction (fun t => c10625 h t _x17 _x3)
  have h5 : ¬ p 0 4 := fun t => c10615 h t _x3
  have h6 : ¬ p 1 4 := fun t => c10623 h t _x3
  have h7 : p 1 5 := Classical.byContradiction (fun t => c9130 h h2 h5 h6 t _x3)
  have h8 : p 2 5 := Classical.byContradiction (fun t => c9133 h h2 t _x3 h5)
  have h9 : ¬ p 3 6 := fun t => c384 h _x2 h3 h1 t h4 h8
  have h10 : ¬ p 4 5 := fun t => c704 h _x2 h3 h7 t h0 _x17
  have h11 : ¬ p 3 5 := fun t => c380 h _x2 h3 h1 t h4 _x17
  have h12 : p 0 6 := Classical.byContradiction (fun t => c9142 h h5 h9 h10 h2 t)
  have h13 : p 2 7 := Classical.byContradiction (fun t => c9132 h h5 t h11 _x3)
  have h14 : p 1 7 := Classical.byContradiction (fun t => c9129 h t h5 h6 _x3 h11)
  exact c1002 h h12 h3 h14 h13 h8 h4
theorem c10628 (_x17 : p 2 6) (_x3 : ¬ p 0 3) : False := by
  have h0 : p 1 3 := Classical.byContradiction (fun t => c10566 h t)
  have h1 : p 4 6 := Classical.byContradiction (fun t => c10444 h t)
  have h2 : ¬ p 3 7 := fun t => c10225 h t
  have h3 : ¬ p 0 4 := fun t => c10615 h t _x3
  have h4 : ¬ p 1 4 := fun t => c10623 h t _x3
  have h5 : p 1 5 := Classical.byContradiction (fun t => c9130 h h2 h3 h4 t _x3)
  have h6 : p 2 5 := Classical.byContradiction (fun t => c9133 h h2 t _x3 h3)
  have h7 : ¬ p 3 4 := fun t => c2108 h h5 h0 t h1 _x17 h6
  have h8 : p 5 6 := Classical.byContradiction (fun t => c10625 h t _x17 _x3)
  have h9 : p 0 1 := Classical.byContradiction (fun t => c10626 h t _x17 _x3)
  have h10 : ¬ p 0 2 := fun t => c10627 h t _x17 _x3
  have h11 : p 4 5 := Classical.byContradiction (fun t => c9051 h h2 h10 t _x3)
  have h12 : p 1 7 := Classical.byContradiction (fun t => c9106 h h2 t _x3 h4 h10)
  have h13 : p 0 5 := Classical.byContradiction (fun t => c9050 h h7 h10 h2 t)
  have h14 : ¬ p 4 7 := fun t => c1460 h h13 h9 h12 t h1 h8
  have h15 : ¬ p 1 2 := fun t => c682 h h13 h9 t _x17 h1 h11
  exact c295 h _x3 h10 h15 h4 h14 h2
theorem c10629 (_x1 : ¬ p 0 1) (_x3 : ¬ p 0 3) : False := by
  have h0 : p 4 6 := Classical.byContradiction (fun t => c10444 h t)
  have h1 : p 1 3 := Classical.byContradiction (fun t => c10566 h t)
  have h2 : ¬ p 3 7 := fun t => c10225 h t
  have h3 : ¬ p 2 6 := fun t => c10628 h t _x3
  have h4 : p 5 6 := Classical.byContradiction (fun t => c10621 h t h3 _x3)
  have h5 : ¬ p 1 4 := fun t => c10623 h t _x3
  have h6 : ¬ p 0 4 := fun t => c10615 h t _x3
  have h7 : p 2 5 := Classical.byContradiction (fun t => c9133 h h2 t _x3 h6)
  have h8 : p 4 5 := Classical.byContradiction (fun t => c9339 h t _x1 _x3 h2 h5)
  have h9 : p 3 6 := Classical.byContradiction (fun t => c9343 h _x1 _x3 t h5 h3)
  have h10 : ¬ p 1 7 := fun t => c10590 h _x1 h3 t h4 h5 h7 _x3
  have h11 : ¬ p 1 2 := fun t => c2072 h h1 t h7 h8 h0 h9
  exact c9034 h h2 h6 h11 h10 _x3
theorem c10630 (_x2 : p 0 2) (_x3 : ¬ p 0 3) : False := by
  have h0 : p 1 3 := Classical.byContradiction (fun t => c10566 h t)
  have h1 : p 4 6 := Classical.byContradiction (fun t => c10444 h t)
  have h2 : ¬ p 3 7 := fun t => c10225 h t
  have h3 : p 0 1 := Classical.byContradiction (fun t => c10629 h t _x3)
  have h4 : ¬ p 2 6 := fun t => c10628 h t _x3
  have h5 : p 5 6 := Classical.byContradiction (fun t => c10621 h t h4 _x3)
  have h6 : ¬ p 0 4 := fun t => c10615 h t _x3
  have h7 : ¬ p 1 4 := fun t => c10623 h t _x3
  have h8 : p 1 5 := Classical.byContradiction (fun t => c9130 h h2 h6 h7 t _x3)
  have h9 : p 2 5 := Classical.byContradiction (fun t => c9133 h h2 t _x3 h6)
  have h10 : ¬ p 3 6 := fun t => c384 h _x2 h3 h0 t h5 h9
  have h11 : p 1 7 := Classical.byContradiction (fun t => c9219 h h10 h2 h7 t h4)
  have h12 : p 4 5 := Classical.byContradiction (fun t => c8935 h h10 h4 h2 t)
  have h13 : p 1 2 := Classical.byContradiction (fun t => c227 h h6 _x3 h10 h4 t h7)
  have h14 : ¬ p 4 7 := fun t => c836 h _x2 h3 h11 t h12 h9
  have h15 : ¬ p 0 6 := fun t => c726 h t _x2 h13 h8 h12 h1
  exact c9035 h h2 h14 h4 _x3 h15
theorem c10631 (_x6 : p 0 6) (_x3 : ¬ p 0 3) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : p 1 3 := Classical.byContradiction (fun t => c10566 h t)
  have h2 : p 4 6 := Classical.byContradiction (fun t => c10444 h t)
  have h3 : ¬ p 1 4 := fun t => c10623 h t _x3
  have h4 : ¬ p 0 2 := fun t => c10630 h t _x3
  have h5 : p 1 7 := Classical.byContradiction (fun t => c9106 h h0 t _x3 h3 h4)
  have h6 : p 4 5 := Classical.byContradiction (fun t => c9051 h h0 h4 t _x3)
  have h7 : p 0 1 := Classical.byContradiction (fun t => c10629 h t _x3)
  have h8 : ¬ p 2 6 := fun t => c10628 h t _x3
  have h9 : p 5 6 := Classical.byContradiction (fun t => c10621 h t h8 _x3)
  have h10 : ¬ p 0 4 := fun t => c10615 h t _x3
  have h11 : p 2 5 := Classical.byContradiction (fun t => c9133 h h0 t _x3 h10)
  have h12 : ¬ p 3 5 := fun t => c1062 h _x6 h7 h1 t h6 h2
  have h13 : ¬ p 2 7 := fun t => c1002 h _x6 h7 h5 t h11 h9
  exact c9132 h h10 h13 h12 _x3
theorem c10632 (_x4 : ¬ p 0 4) (_x3 : ¬ p 0 3) : False := by
  have h0 : p 1 3 := Classical.byContradiction (fun t => c10566 h t)
  have h1 : p 4 6 := Classical.byContradiction (fun t => c10444 h t)
  have h2 : ¬ p 3 7 := fun t => c10225 h t
  have h3 : p 2 5 := Classical.byContradiction (fun t => c9133 h h2 t _x3 _x4)
  have h4 : ¬ p 1 4 := fun t => c10623 h t _x3
  have h5 : p 1 5 := Classical.byContradiction (fun t => c9130 h h2 _x4 h4 t _x3)
  have h6 : ¬ p 2 6 := fun t => c10628 h t _x3
  have h7 : p 5 6 := Classical.byContradiction (fun t => c10621 h t h6 _x3)
  have h8 : p 0 1 := Classical.byContradiction (fun t => c10629 h t _x3)
  have h9 : ¬ p 0 2 := fun t => c10630 h t _x3
  have h10 : p 4 5 := Classical.byContradiction (fun t => c9051 h h2 h9 t _x3)
  have h11 : p 1 7 := Classical.byContradiction (fun t => c9106 h h2 t _x3 h4 h9)
  have h12 : ¬ p 0 6 := fun t => c10631 h t _x3
  have h13 : p 4 7 := Classical.byContradiction (fun t => c9035 h h2 t h6 _x3 h12)
  have h14 : ¬ p 3 5 := fun t => c2502 h h11 h0 t h7 h1 h13
  have h15 : ¬ p 0 7 := fun t => c1446 h t h8 h5 h7 h1 h13
  have h16 : ¬ p 2 3 := fun t => c2214 h h11 h0 t h3 h10 h13
  exact c8948 h h16 h14 h12 h15 h6
theorem c10633 (_x3 : ¬ p 0 3) : False := by
  have h0 : ¬ p 0 4 := fun t => c10615 h t _x3
  exact c10632 h h0 _x3
theorem c10634 (_x2 : p 0 2) : False := by
  have h0 : p 0 3 := Classical.byContradiction (fun t => c10633 h t)
  exact c5541 h h0 _x2
theorem c10635 (_x13 : ¬ p 1 7) (_x20 : ¬ p 3 5) (_x26 : ¬ p 5 6) (_x1 : ¬ p 0 1) (_x17 : p 2 6) (_x4 : p 0 4) (_x10 : p 1 4) : False := by
  have h0 : p 0 3 := Classical.byContradiction (fun t => c10633 h t)
  have h1 : p 4 6 := Classical.byContradiction (fun t => c10444 h t)
  have h2 : ¬ p 0 2 := fun t => c10634 h t
  have h3 : p 1 3 := Classical.byContradiction (fun t => c10566 h t)
  have h4 : ¬ p 1 2 := fun t => c208 h _x4 h0 h3 t _x17 h1
  have h5 : p 2 3 := Classical.byContradiction (fun t => c9015 h _x13 t h2 _x1 _x20)
  have h6 : p 0 6 := Classical.byContradiction (fun t => c9002 h _x26 h4 t h2 _x13)
  exact c232 h h6 _x4 _x10 h3 h5 _x17
theorem c10636 (_x6 : p 0 6) (_x13 : p 1 7) (_x16 : p 2 5) (_x1 : ¬ p 0 1) (_x17 : p 2 6) : False := by
  have h0 : p 4 6 := Classical.byContradiction (fun t => c10444 h t)
  have h1 : p 1 3 := Classical.byContradiction (fun t => c10566 h t)
  have h2 : p 0 3 := Classical.byContradiction (fun t => c10633 h t)
  have h3 : ¬ p 0 2 := fun t => c10634 h t
  have h4 : ¬ p 4 7 := fun t => c1324 h _x6 h2 h1 _x13 t h0
  have h5 : ¬ p 1 5 := fun t => c450 h _x6 h2 h1 t _x16 _x17
  exact c9093 h _x1 h3 h5 h4
theorem c10637 (_x16 : p 2 5) (_x26 : ¬ p 5 6) (_x1 : ¬ p 0 1) (_x17 : p 2 6) (_x4 : p 0 4) (_x10 : p 1 4) : False := by
  have h0 : p 4 6 := Classical.byContradiction (fun t => c10444 h t)
  have h1 : ¬ p 0 2 := fun t => c10634 h t
  have h2 : ¬ p 3 7 := fun t => c10225 h t
  have h3 : p 0 3 := Classical.byContradiction (fun t => c10633 h t)
  have h4 : ¬ p 3 5 := fun t => c1584 h _x4 h3 t _x16 _x17 h0
  have h5 : p 1 7 := Classical.byContradiction (fun t => c10635 h t h4 _x26 _x1 _x17 _x4 _x10)
  have h6 : ¬ p 0 6 := fun t => c10636 h t h5 _x16 _x1 _x17
  have h7 : p 2 3 := Classical.byContradiction (fun t => c9270 h t _x26 h6 h1 h2)
  have h8 : p 2 7 := Classical.byContradiction (fun t => c1841 h h6 h1 t h2 h4 _x26)
  exact c340 h _x4 h3 h7 h8 h5 _x10
theorem c10638 (_x13 : ¬ p 1 7) (_x26 : ¬ p 5 6) (_x1 : ¬ p 0 1) (_x17 : p 2 6) (_x4 : p 0 4) (_x10 : p 1 4) : False := by
  have h0 : p 0 3 := Classical.byContradiction (fun t => c10633 h t)
  have h1 : p 4 6 := Classical.byContradiction (fun t => c10444 h t)
  have h2 : ¬ p 0 2 := fun t => c10634 h t
  have h3 : p 1 3 := Classical.byContradiction (fun t => c10566 h t)
  have h4 : ¬ p 3 7 := fun t => c10225 h t
  have h5 : ¬ p 2 5 := fun t => c10637 h t _x26 _x1 _x17 _x4 _x10
  have h6 : ¬ p 1 2 := fun t => c208 h _x4 h0 h3 t _x17 h1
  have h7 : p 3 6 := Classical.byContradiction (fun t => c2357 h _x13 h6 h5 _x26 t h4)
  have h8 : p 0 6 := Classical.byContradiction (fun t => c9002 h _x26 h6 t h2 _x13)
  have h9 : p 4 5 := Classical.byContradiction (fun t => c9097 h _x1 _x13 h2 t)
  have h10 : ¬ p 0 5 := fun t => c1174 h h8 t h9 _x10 h3 h7
  have h11 : ¬ p 2 3 := fun t => c232 h h8 _x4 _x10 h3 t _x17
  exact c9378 h _x1 h6 h4 h10 h11
theorem c10639 (_x25 : ¬ p 4 7) (_x16 : ¬ p 2 5) (_x26 : ¬ p 5 6) (_x1 : ¬ p 0 1) (_x8 : ¬ p 1 2) (_x4 : p 0 4) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : ¬ p 0 2 := fun t => c10634 h t
  have h2 : p 1 3 := Classical.byContradiction (fun t => c10566 h t)
  have h3 : p 4 6 := Classical.byContradiction (fun t => c10444 h t)
  have h4 : p 3 6 := Classical.byContradiction (fun t => c9033 h h0 _x16 _x25 t _x26)
  have h5 : p 1 5 := Classical.byContradiction (fun t => c9093 h _x1 h1 t _x25)
  have h6 : p 0 5 := Classical.byContradiction (fun t => c9065 h _x8 _x1 t _x25)
  exact c1164 h h6 _x4 h3 h4 h2 h5
theorem c10640 (_x26 : ¬ p 5 6) (_x1 : ¬ p 0 1) (_x17 : p 2 6) (_x4 : p 0 4) (_x10 : p 1 4) : False := by
  have h0 : p 0 3 := Classical.byContradiction (fun t => c10633 h t)
  have h1 : p 4 6 := Classical.byContradiction (fun t => c10444 h t)
  have h2 : p 1 3 := Classical.byContradiction (fun t => c10566 h t)
  have h3 : ¬ p 3 7 := fun t => c10225 h t
  have h4 : ¬ p 0 2 := fun t => c10634 h t
  have h5 : ¬ p 1 2 := fun t => c208 h _x4 h0 h2 t _x17 h1
  have h6 : ¬ p 2 5 := fun t => c10637 h t _x26 _x1 _x17 _x4 _x10
  have h7 : p 1 7 := Classical.byContradiction (fun t => c10638 h t _x26 _x1 _x17 _x4 _x10)
  have h8 : p 4 7 := Classical.byContradiction (fun t => c10639 h t h6 _x26 _x1 h5 _x4)
  have h9 : ¬ p 0 6 := fun t => c1324 h t h0 h2 h7 h8 h1
  have h10 : ¬ p 2 3 := fun t => c2306 h h7 h2 t _x17 h1 h8
  exact c9270 h h10 _x26 h9 h4 h3
theorem c10641 (_x1 : ¬ p 0 1) (_x17 : p 2 6) (_x10 : p 1 4) (_x4 : p 0 4) : False := by
  have h0 : ¬ p 0 2 := fun t => c10634 h t
  have h1 : p 1 3 := Classical.byContradiction (fun t => c10566 h t)
  have h2 : p 4 6 := Classical.byContradiction (fun t => c10444 h t)
  have h3 : ¬ p 3 7 := fun t => c10225 h t
  have h4 : p 0 3 := Classical.byContradiction (fun t => c10633 h t)
  have h5 : p 5 6 := Classical.byContradiction (fun t => c10640 h t _x1 _x17 _x4 _x10)
  have h6 : ¬ p 1 5 := fun t => c1112 h _x4 h4 h1 t h5 h2
  have h7 : p 2 3 := Classical.byContradiction (fun t => c9301 h _x1 t h6 h3 h0)
  have h8 : p 4 7 := Classical.byContradiction (fun t => c9093 h _x1 h0 h6 t)
  have h9 : ¬ p 4 5 := fun t => c2100 h _x10 h1 h7 _x17 h5 t
  have h10 : ¬ p 1 7 := fun t => c2306 h t h1 h7 _x17 h2 h8
  exact c9097 h _x1 h10 h0 h9
theorem c10642 (_x16 : p 2 5) (_x26 : ¬ p 5 6) (_x17 : p 2 6) (_x4 : p 0 4) (_x10 : p 1 4) : False := by
  have h0 : p 1 3 := Classical.byContradiction (fun t => c10566 h t)
  have h1 : ¬ p 0 2 := fun t => c10634 h t
  have h2 : ¬ p 3 7 := fun t => c10225 h t
  have h3 : p 4 6 := Classical.byContradiction (fun t => c10444 h t)
  have h4 : p 0 3 := Classical.byContradiction (fun t => c10633 h t)
  have h5 : p 0 1 := Classical.byContradiction (fun t => c10641 h t _x17 _x10 _x4)
  have h6 : ¬ p 2 3 := fun t => c136 h _x4 h5 h0 t _x17 h3
  have h7 : p 0 6 := Classical.byContradiction (fun t => c9270 h h6 _x26 t h1 h2)
  have h8 : ¬ p 1 2 := fun t => c208 h _x4 h4 h0 t _x17 h3
  have h9 : p 1 6 := Classical.byContradiction (fun t => c9353 h t _x26 h6 h2 h8)
  have h10 : ¬ p 3 5 := fun t => c1584 h _x4 h4 t _x16 _x17 h3
  have h11 : ¬ p 0 5 := fun t => c694 h t h5 _x10 h3 _x17 _x16
  have h12 : p 3 4 := Classical.byContradiction (fun t => c9050 h t h1 h2 h11)
  have h13 : p 4 7 := Classical.byContradiction (fun t => c9399 h h11 t h2 h1 h10)
  exact c8278 h h13 h11 h10 h8 h12 h3 h4 h5 h9 h7
theorem c10643 (_x23 : p 4 5) (_x25 : ¬ p 4 7) (_x21 : p 3 6) (_x13 : ¬ p 1 7) (_x6 : p 0 6) (_x10 : p 1 4) : False := by
  have h0 : p 4 6 := Classical.byContradiction (fun t => c10444 h t)
  have h1 : p 0 3 := Classical.byContradiction (fun t => c10633 h t)
  have h2 : p 1 3 := Classical.byContradiction (fun t => c10566 h t)
  have h3 : ¬ p 0 2 := fun t => c10634 h t
  have h4 : ¬ p 1 5 := fun t => c1110 h _x6 h1 h2 t _x23 h0
  have h5 : ¬ p 0 5 := fun t => c1174 h _x6 t _x23 _x10 h2 _x21
  exact c9417 h h5 _x13 h4 h3 _x25
theorem c10644 (_x25 : ¬ p 4 7) (_x21 : p 3 6) (_x13 : ¬ p 1 7) (_x6 : p 0 6) (_x14 : ¬ p 2 3) (_x10 : p 1 4) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : ¬ p 0 2 := fun t => c10634 h t
  have h2 : p 4 6 := Classical.byContradiction (fun t => c10444 h t)
  have h3 : p 0 3 := Classical.byContradiction (fun t => c10633 h t)
  have h4 : ¬ p 4 5 := fun t => c10643 h t _x25 _x21 _x13 _x6 _x10
  have h5 : p 1 5 := Classical.byContradiction (fun t => c9326 h _x13 _x14 t h0 h4)
  have h6 : p 0 5 := Classical.byContradiction (fun t => c1641 h t h1 _x14 h0 _x25 h4)
  exact c1138 h h6 h3 _x21 h2 _x10 h5
theorem c10645 (_x23 : p 4 5) (_x7 : ¬ p 0 7) (_x21 : p 3 6) (_x6 : p 0 6) (_x14 : ¬ p 2 3) (_x8 : ¬ p 1 2) (_x10 : p 1 4) : False := by
  have h0 : p 4 6 := Classical.byContradiction (fun t => c10444 h t)
  have h1 : p 0 3 := Classical.byContradiction (fun t => c10633 h t)
  have h2 : p 1 3 := Classical.byContradiction (fun t => c10566 h t)
  have h3 : ¬ p 3 7 := fun t => c10225 h t
  have h4 : ¬ p 1 5 := fun t => c1110 h _x6 h1 h2 t _x23 h0
  have h5 : ¬ p 0 5 := fun t => c1174 h _x6 t _x23 _x10 h2 _x21
  exact c589 h _x7 h5 h4 _x8 _x14 h3
theorem c10646 (_x13 : ¬ p 1 7) (_x16 : ¬ p 2 5) (_x26 : ¬ p 5 6) (_x14 : ¬ p 2 3) (_x8 : ¬ p 1 2) (_x17 : p 2 6) (_x10 : p 1 4) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : p 1 3 := Classical.byContradiction (fun t => c10566 h t)
  have h2 : p 4 6 := Classical.byContradiction (fun t => c10444 h t)
  have h3 : ¬ p 0 2 := fun t => c10634 h t
  have h4 : p 0 3 := Classical.byContradiction (fun t => c10633 h t)
  have h5 : p 0 6 := Classical.byContradiction (fun t => c9270 h _x14 _x26 t h3 h0)
  have h6 : p 1 6 := Classical.byContradiction (fun t => c9353 h t _x26 _x14 h0 _x8)
  have h7 : p 3 6 := Classical.byContradiction (fun t => c2357 h _x13 _x8 _x16 _x26 t h0)
  have h8 : p 4 7 := Classical.byContradiction (fun t => c10644 h t h7 _x13 h5 _x14 _x10)
  have h9 : ¬ p 0 7 := fun t => c1322 h t h4 h1 h6 h2 h8
  have h10 : ¬ p 4 5 := fun t => c10645 h t h9 h7 h5 _x14 _x8 _x10
  have h11 : p 3 4 := Classical.byContradiction (fun t => c9381 h _x14 _x8 h10 _x13 t)
  exact c9843 h h10 h4 h2 h3 h9 h6 _x13 _x17 h11
theorem c10647 (_x26 : ¬ p 5 6) (_x17 : p 2 6) (_x4 : p 0 4) (_x10 : p 1 4) : False := by
  have h0 : p 1 3 := Classical.byContradiction (fun t => c10566 h t)
  have h1 : ¬ p 3 7 := fun t => c10225 h t
  have h2 : ¬ p 0 2 := fun t => c10634 h t
  have h3 : p 4 6 := Classical.byContradiction (fun t => c10444 h t)
  have h4 : p 0 3 := Classical.byContradiction (fun t => c10633 h t)
  have h5 : p 0 1 := Classical.byContradiction (fun t => c10641 h t _x17 _x10 _x4)
  have h6 : ¬ p 2 3 := fun t => c136 h _x4 h5 h0 t _x17 h3
  have h7 : ¬ p 1 2 := fun t => c208 h _x4 h4 h0 t _x17 h3
  have h8 : p 0 6 := Classical.byContradiction (fun t => c9270 h h6 _x26 t h2 h1)
  have h9 : ¬ p 2 5 := fun t => c10642 h t _x26 _x17 _x4 _x10
  have h10 : p 1 7 := Classical.byContradiction (fun t => c10646 h t h9 _x26 h6 h7 _x17 _x10)
  have h11 : ¬ p 4 7 := fun t => c1324 h h8 h4 h0 h10 t h3
  have h12 : p 3 6 := Classical.byContradiction (fun t => c9033 h h1 h9 h11 t _x26)
  have h13 : ¬ p 0 7 := fun t => c1334 h t h4 h12 h3 _x10 h10
  have h14 : ¬ p 4 5 := fun t => c10645 h t h13 h12 h8 h6 h7 _x10
  have h15 : p 1 5 := Classical.byContradiction (fun t => c845 h h13 h2 h7 t h14 h11)
  have h16 : p 0 5 := Classical.byContradiction (fun t => c1641 h t h2 h6 h1 h11 h14)
  exact c1138 h h16 h4 h12 h3 _x10 h15
theorem c10648 (_x17 : p 2 6) (_x4 : p 0 4) (_x10 : p 1 4) : False := by
  have h0 : ¬ p 0 2 := fun t => c10634 h t
  have h1 : ¬ p 3 7 := fun t => c10225 h t
  have h2 : p 0 3 := Classical.byContradiction (fun t => c10633 h t)
  have h3 : p 1 3 := Classical.byContradiction (fun t => c10566 h t)
  have h4 : p 4 6 := Classical.byContradiction (fun t => c10444 h t)
  have h5 : ¬ p 1 2 := fun t => c208 h _x4 h2 h3 t _x17 h4
  have h6 : p 0 1 := Classical.byContradiction (fun t => c10641 h t _x17 _x10 _x4)
  have h7 : ¬ p 2 3 := fun t => c136 h _x4 h6 h3 t _x17 h4
  have h8 : p 5 6 := Classical.byContradiction (fun t => c10647 h t _x17 _x4 _x10)
  have h9 : ¬ p 1 5 := fun t => c1112 h _x4 h2 h3 t h8 h4
  have h10 : ¬ p 0 5 := fun t => c1108 h t h2 h3 _x10 h4 h8
  have h11 : p 3 4 := Classical.byContradiction (fun t => c9077 h h1 t h9 h5)
  have h12 : p 1 7 := Classical.byContradiction (fun t => c547 h h10 h0 h7 h1 t h9)
  have h13 : p 0 7 := Classical.byContradiction (fun t => c589 h t h10 h9 h5 h7 h1)
  have h14 : ¬ p 2 7 := fun t => c2310 h h12 h3 h11 h4 _x17 t
  have h15 : ¬ p 1 6 := fun t => c1326 h h13 h2 h11 h4 t h12
  have h16 : ¬ p 3 6 := fun t => c1352 h h13 _x4 h4 t h3 h12
  exact c9344 h h7 h16 h9 h14 h15
theorem c10649 (_x14 : ¬ p 2 3) (_x6 : p 0 6) (_x13 : ¬ p 1 7) (_x16 : ¬ p 2 5) (_x26 : ¬ p 5 6) (_x17 : ¬ p 2 6) (_x10 : p 1 4) : False := by
  have h0 : p 1 3 := Classical.byContradiction (fun t => c10566 h t)
  have h1 : p 4 6 := Classical.byContradiction (fun t => c10444 h t)
  have h2 : ¬ p 0 2 := fun t => c10634 h t
  have h3 : ¬ p 3 7 := fun t => c10225 h t
  have h4 : p 0 3 := Classical.byContradiction (fun t => c10633 h t)
  have h5 : p 3 4 := Classical.byContradiction (fun t => c8934 h h3 t _x17 _x26)
  have h6 : p 1 6 := Classical.byContradiction (fun t => c2421 h _x13 t _x26 _x16 _x14 h3)
  have h7 : p 1 5 := Classical.byContradiction (fun t => c2405 h _x13 t _x26 _x17 _x14 h3)
  have h8 : ¬ p 0 5 := fun t => c1124 h t h4 h5 h1 h6 h7
  have h9 : ¬ p 4 5 := fun t => c1110 h _x6 h4 h0 h7 t h1
  have h10 : p 3 6 := Classical.byContradiction (fun t => c8941 h h8 _x17 h2 h3 t)
  have h11 : p 0 7 := Classical.byContradiction (fun t => c1877 h t h8 _x26 _x17 _x14 h3)
  have h12 : p 4 7 := Classical.byContradiction (fun t => c2585 h _x17 _x14 h3 t h9 _x26)
  exact c1330 h h11 h4 h10 h6 _x10 h12
theorem c10650 (_x6 : p 0 6) (_x13 : ¬ p 1 7) (_x16 : ¬ p 2 5) (_x1 : p 0 1) (_x26 : ¬ p 5 6) (_x17 : ¬ p 2 6) (_x10 : p 1 4) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : ¬ p 0 2 := fun t => c10634 h t
  have h2 : p 0 3 := Classical.byContradiction (fun t => c10633 h t)
  have h3 : p 1 3 := Classical.byContradiction (fun t => c10566 h t)
  have h4 : p 4 6 := Classical.byContradiction (fun t => c10444 h t)
  have h5 : p 2 3 := Classical.byContradiction (fun t => c10649 h t _x6 _x13 _x16 _x26 _x17 _x10)
  have h6 : ¬ p 1 2 := fun t => c214 h _x6 h2 h5 t _x10 h4
  have h7 : p 3 5 := Classical.byContradiction (fun t => c2365 h _x13 h6 _x17 _x26 t h0)
  have h8 : p 3 6 := Classical.byContradiction (fun t => c2357 h _x13 h6 _x16 _x26 t h0)
  have h9 : ¬ p 4 5 := fun t => c1062 h _x6 _x1 h3 h7 t h4
  have h10 : ¬ p 0 5 := fun t => c1078 h t _x1 _x10 h4 h8 h7
  have h11 : p 1 6 := Classical.byContradiction (fun t => c8964 h _x13 h9 _x17 t)
  have h12 : p 4 7 := Classical.byContradiction (fun t => c849 h h10 h1 h6 _x13 t h9)
  have h13 : p 0 7 := Classical.byContradiction (fun t => c9413 h h9 h6 t _x13 h10)
  exact c1322 h h13 h2 h3 h11 h4 h12
theorem c10651 (_x13 : ¬ p 1 7) (_x16 : ¬ p 2 5) (_x1 : p 0 1) (_x26 : ¬ p 5 6) (_x4 : p 0 4) (_x10 : p 1 4) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : ¬ p 0 2 := fun t => c10634 h t
  have h2 : p 4 6 := Classical.byContradiction (fun t => c10444 h t)
  have h3 : p 0 3 := Classical.byContradiction (fun t => c10633 h t)
  have h4 : ¬ p 2 6 := fun t => c10648 h t _x4 _x10
  have h5 : ¬ p 0 6 := fun t => c10650 h t _x13 _x16 _x1 _x26 h4 _x10
  have h6 : p 2 3 := Classical.byContradiction (fun t => c9270 h t _x26 h5 h1 h0)
  have h7 : p 1 6 := Classical.byContradiction (fun t => c9161 h _x13 _x16 h1 h5 t)
  have h8 : p 1 2 := Classical.byContradiction (fun t => c9002 h _x26 t h5 h1 _x13)
  exact c216 h _x4 h3 h6 h8 h7 h2
theorem c10652 (_x6 : p 0 6) (_x13 : p 1 7) (_x1 : p 0 1) (_x26 : ¬ p 5 6) (_x17 : ¬ p 2 6) : False := by
  have h0 : p 0 3 := Classical.byContradiction (fun t => c10633 h t)
  have h1 : ¬ p 3 7 := fun t => c10225 h t
  have h2 : ¬ p 0 2 := fun t => c10634 h t
  have h3 : p 1 3 := Classical.byContradiction (fun t => c10566 h t)
  have h4 : p 4 6 := Classical.byContradiction (fun t => c10444 h t)
  have h5 : p 3 4 := Classical.byContradiction (fun t => c8934 h h1 t _x17 _x26)
  have h6 : ¬ p 0 7 := fun t => c1368 h t _x6 h4 h5 h3 _x13
  have h7 : ¬ p 4 7 := fun t => c1324 h _x6 h0 h3 _x13 t h4
  have h8 : p 3 5 := Classical.byContradiction (fun t => c1837 h h6 h2 _x17 _x26 t h1)
  have h9 : p 4 5 := Classical.byContradiction (fun t => c1909 h h6 h2 _x17 _x26 t h7)
  exact c1062 h _x6 _x1 h3 h8 h9 h4
theorem c10653 (_x16 : ¬ p 2 5) (_x1 : p 0 1) (_x26 : ¬ p 5 6) (_x4 : p 0 4) (_x10 : p 1 4) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : ¬ p 0 2 := fun t => c10634 h t
  have h2 : p 4 6 := Classical.byContradiction (fun t => c10444 h t)
  have h3 : p 0 3 := Classical.byContradiction (fun t => c10633 h t)
  have h4 : ¬ p 2 6 := fun t => c10648 h t _x4 _x10
  have h5 : p 1 7 := Classical.byContradiction (fun t => c10651 h t _x16 _x1 _x26 _x4 _x10)
  have h6 : ¬ p 0 6 := fun t => c10652 h t h5 _x1 _x26 h4
  have h7 : p 3 6 := Classical.byContradiction (fun t => c9163 h t _x16 h6 h0 h1)
  have h8 : p 4 7 := Classical.byContradiction (fun t => c9054 h _x26 h1 t h6)
  exact c1320 h h3 _x1 h5 h8 h2 h7
theorem c10654 (_x14 : ¬ p 2 3) (_x25 : p 4 7) (_x6 : p 0 6) (_x13 : ¬ p 1 7) (_x1 : p 0 1) (_x26 : ¬ p 5 6) (_x17 : ¬ p 2 6) : False := by
  have h0 : p 0 3 := Classical.byContradiction (fun t => c10633 h t)
  have h1 : ¬ p 3 7 := fun t => c10225 h t
  have h2 : p 1 3 := Classical.byContradiction (fun t => c10566 h t)
  have h3 : p 4 6 := Classical.byContradiction (fun t => c10444 h t)
  have h4 : p 3 4 := Classical.byContradiction (fun t => c8934 h h1 t _x17 _x26)
  have h5 : p 1 5 := Classical.byContradiction (fun t => c2405 h _x13 t _x26 _x17 _x14 h1)
  have h6 : ¬ p 4 5 := fun t => c1110 h _x6 h0 h2 h5 t h3
  have h7 : ¬ p 0 5 := fun t => c1166 h _x6 t h5 h2 h4 h3
  have h8 : p 3 6 := Classical.byContradiction (fun t => c8935 h t _x17 h1 h6)
  have h9 : p 0 7 := Classical.byContradiction (fun t => c9412 h h7 h6 _x14 t h1)
  exact c1298 h h9 _x1 h2 h8 h3 _x25
theorem c10655 (_x25 : p 4 7) (_x6 : p 0 6) (_x13 : ¬ p 1 7) (_x1 : p 0 1) (_x26 : ¬ p 5 6) (_x4 : p 0 4) (_x10 : p 1 4) : False := by
  have h0 : p 0 3 := Classical.byContradiction (fun t => c10633 h t)
  have h1 : ¬ p 0 2 := fun t => c10634 h t
  have h2 : ¬ p 3 7 := fun t => c10225 h t
  have h3 : p 1 3 := Classical.byContradiction (fun t => c10566 h t)
  have h4 : p 4 6 := Classical.byContradiction (fun t => c10444 h t)
  have h5 : p 2 5 := Classical.byContradiction (fun t => c10653 h t _x1 _x26 _x4 _x10)
  have h6 : ¬ p 2 6 := fun t => c10648 h t _x4 _x10
  have h7 : p 2 3 := Classical.byContradiction (fun t => c10654 h t _x25 _x6 _x13 _x1 _x26 h6)
  have h8 : ¬ p 0 5 := fun t => c112 h t _x4 _x10 h3 h7 h5
  have h9 : ¬ p 1 2 := fun t => c214 h _x6 h0 h7 t _x10 h4
  have h10 : p 3 6 := Classical.byContradiction (fun t => c8941 h h8 h6 h1 h2 t)
  have h11 : p 0 7 := Classical.byContradiction (fun t => c1039 h t h8 _x26 h6 h9 _x13)
  exact c1298 h h11 _x1 h3 h10 h4 _x25
theorem c10656 (_x6 : p 0 6) (_x13 : ¬ p 1 7) (_x1 : p 0 1) (_x26 : ¬ p 5 6) (_x4 : p 0 4) (_x10 : p 1 4) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : p 4 6 := Classical.byContradiction (fun t => c10444 h t)
  have h2 : p 0 3 := Classical.byContradiction (fun t => c10633 h t)
  have h3 : ¬ p 2 6 := fun t => c10648 h t _x4 _x10
  have h4 : ¬ p 4 7 := fun t => c10655 h t _x6 _x13 _x1 _x26 _x4 _x10
  have h5 : p 3 5 := Classical.byContradiction (fun t => c9032 h h0 h4 h3 _x26 t)
  have h6 : p 1 5 := Classical.byContradiction (fun t => c8969 h _x26 _x13 t h4 h3)
  exact c1126 h _x6 h2 h5 h6 _x10 h1
theorem c10657 (_x13 : ¬ p 1 7) (_x1 : p 0 1) (_x26 : ¬ p 5 6) (_x4 : p 0 4) (_x10 : p 1 4) : False := by
  have h0 : p 1 3 := Classical.byContradiction (fun t => c10566 h t)
  have h1 : p 4 6 := Classical.byContradiction (fun t => c10444 h t)
  have h2 : ¬ p 0 2 := fun t => c10634 h t
  have h3 : ¬ p 3 7 := fun t => c10225 h t
  have h4 : p 2 5 := Classical.byContradiction (fun t => c10653 h t _x1 _x26 _x4 _x10)
  have h5 : ¬ p 2 6 := fun t => c10648 h t _x4 _x10
  have h6 : ¬ p 0 6 := fun t => c10656 h t _x13 _x1 _x26 _x4 _x10
  have h7 : p 2 3 := Classical.byContradiction (fun t => c9270 h t _x26 h6 h2 h3)
  have h8 : p 1 2 := Classical.byContradiction (fun t => c9002 h _x26 t h6 h2 _x13)
  have h9 : ¬ p 0 5 := fun t => c112 h t _x4 _x10 h0 h7 h4
  have h10 : ¬ p 3 6 := fun t => c124 h _x4 _x1 h8 h7 t h1
  exact c8941 h h9 h5 h2 h3 h10
theorem c10658 (_x1 : p 0 1) (_x26 : ¬ p 5 6) (_x4 : p 0 4) (_x10 : p 1 4) : False := by
  have h0 : p 1 3 := Classical.byContradiction (fun t => c10566 h t)
  have h1 : p 4 6 := Classical.byContradiction (fun t => c10444 h t)
  have h2 : p 0 3 := Classical.byContradiction (fun t => c10633 h t)
  have h3 : ¬ p 0 2 := fun t => c10634 h t
  have h4 : ¬ p 3 7 := fun t => c10225 h t
  have h5 : ¬ p 2 6 := fun t => c10648 h t _x4 _x10
  have h6 : p 2 5 := Classical.byContradiction (fun t => c10653 h t _x1 _x26 _x4 _x10)
  have h7 : p 1 7 := Classical.byContradiction (fun t => c10657 h t _x1 _x26 _x4 _x10)
  have h8 : ¬ p 0 6 := fun t => c10652 h t h7 _x1 _x26 h5
  have h9 : p 2 3 := Classical.byContradiction (fun t => c9270 h t _x26 h8 h3 h4)
  have h10 : p 4 7 := Classical.byContradiction (fun t => c9054 h _x26 h3 t h8)
  have h11 : ¬ p 0 5 := fun t => c112 h t _x4 _x10 h0 h9 h6
  have h12 : ¬ p 3 6 := fun t => c1320 h h2 _x1 h7 h10 h1 t
  exact c8941 h h11 h5 h3 h4 h12
theorem c10659 (_x6 : p 0 6) (_x1 : ¬ p 0 1) (_x26 : ¬ p 5 6) (_x17 : ¬ p 2 6) (_x10 : p 1 4) : False := by
  have h0 : p 1 3 := Classical.byContradiction (fun t => c10566 h t)
  have h1 : ¬ p 3 7 := fun t => c10225 h t
  have h2 : ¬ p 0 2 := fun t => c10634 h t
  have h3 : p 4 6 := Classical.byContradiction (fun t => c10444 h t)
  have h4 : p 0 3 := Classical.byContradiction (fun t => c10633 h t)
  have h5 : p 1 7 := Classical.byContradiction (fun t => c8971 h t _x1 _x17 h2 _x26)
  have h6 : p 3 4 := Classical.byContradiction (fun t => c8934 h h1 t _x17 _x26)
  have h7 : ¬ p 0 7 := fun t => c1368 h t _x6 h3 h6 h0 h5
  have h8 : ¬ p 4 7 := fun t => c1324 h _x6 h4 h0 h5 t h3
  have h9 : p 3 5 := Classical.byContradiction (fun t => c1837 h h7 h2 _x17 _x26 t h1)
  have h10 : p 1 5 := Classical.byContradiction (fun t => c9093 h _x1 h2 t h8)
  exact c1126 h _x6 h4 h9 h10 _x10 h3
theorem c10660 (_x26 : ¬ p 5 6) (_x4 : p 0 4) (_x10 : p 1 4) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : ¬ p 0 2 := fun t => c10634 h t
  have h2 : p 0 3 := Classical.byContradiction (fun t => c10633 h t)
  have h3 : ¬ p 2 6 := fun t => c10648 h t _x4 _x10
  have h4 : ¬ p 0 1 := fun t => c10658 h t _x26 _x4 _x10
  have h5 : p 1 7 := Classical.byContradiction (fun t => c8971 h t h4 h3 h1 _x26)
  have h6 : ¬ p 0 6 := fun t => c10659 h t h4 _x26 h3 _x10
  have h7 : p 2 3 := Classical.byContradiction (fun t => c9270 h t _x26 h6 h1 h0)
  have h8 : p 4 7 := Classical.byContradiction (fun t => c9054 h _x26 h1 t h6)
  have h9 : ¬ p 1 2 := fun t => c336 h _x4 h2 h7 t h5 h8
  have h10 : ¬ p 2 7 := fun t => c340 h _x4 h2 h7 t h5 _x10
  exact c9278 h h4 h10 _x26 h6 h9
theorem c10661 (_x1 : p 0 1) (_x21 : p 3 6) (_x5 : ¬ p 0 5) (_x26 : p 5 6) (_x4 : p 0 4) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : ¬ p 0 2 := fun t => c10634 h t
  have h2 : p 1 3 := Classical.byContradiction (fun t => c10566 h t)
  have h3 : p 4 6 := Classical.byContradiction (fun t => c10444 h t)
  have h4 : ¬ p 3 5 := fun t => c1064 h _x4 _x1 h2 t _x26 h3
  have h5 : ¬ p 4 5 := fun t => c1068 h _x4 _x1 h2 _x21 _x26 t
  have h6 : p 4 7 := Classical.byContradiction (fun t => c9399 h _x5 t h0 h1 h4)
  have h7 : p 0 7 := Classical.byContradiction (fun t => c9242 h t h0 h1 h4 h5)
  exact c1298 h h7 _x1 h2 _x21 h3 h6
theorem c10662 (_x13 : ¬ p 1 7) (_x4 : p 0 4) (_x10 : p 1 4) : False := by
  have h0 : p 0 3 := Classical.byContradiction (fun t => c10633 h t)
  have h1 : p 4 6 := Classical.byContradiction (fun t => c10444 h t)
  have h2 : ¬ p 0 2 := fun t => c10634 h t
  have h3 : ¬ p 3 7 := fun t => c10225 h t
  have h4 : p 1 3 := Classical.byContradiction (fun t => c10566 h t)
  have h5 : p 5 6 := Classical.byContradiction (fun t => c10660 h t _x4 _x10)
  have h6 : ¬ p 1 5 := fun t => c1112 h _x4 h0 h4 t h5 h1
  have h7 : ¬ p 0 5 := fun t => c1108 h t h0 h4 _x10 h1 h5
  have h8 : ¬ p 2 6 := fun t => c10648 h t _x4 _x10
  have h9 : p 3 6 := Classical.byContradiction (fun t => c8941 h h7 h8 h2 h3 t)
  have h10 : ¬ p 0 1 := fun t => c10661 h t h9 h7 h5 _x4
  have h11 : p 2 3 := Classical.byContradiction (fun t => c9301 h h10 t h6 h3 h2)
  have h12 : ¬ p 2 5 := fun t => c1568 h _x4 h0 h11 t h5 h1
  have h13 : p 0 6 := Classical.byContradiction (fun t => c9181 h _x13 h10 h8 h12 t)
  have h14 : p 3 5 := Classical.byContradiction (fun t => c523 h h2 h10 _x13 h3 t h12)
  exact c1142 h h13 _x4 _x10 h4 h14 h5
theorem c10663 (_x4 : p 0 4) (_x10 : p 1 4) : False := by
  have h0 : p 0 3 := Classical.byContradiction (fun t => c10633 h t)
  have h1 : p 4 6 := Classical.byContradiction (fun t => c10444 h t)
  have h2 : ¬ p 0 2 := fun t => c10634 h t
  have h3 : ¬ p 3 7 := fun t => c10225 h t
  have h4 : p 1 3 := Classical.byContradiction (fun t => c10566 h t)
  have h5 : ¬ p 2 6 := fun t => c10648 h t _x4 _x10
  have h6 : p 5 6 := Classical.byContradiction (fun t => c10660 h t _x4 _x10)
  have h7 : ¬ p 1 5 := fun t => c1112 h _x4 h0 h4 t h6 h1
  have h8 : ¬ p 0 5 := fun t => c1108 h t h0 h4 _x10 h1 h6
  have h9 : p 3 6 := Classical.byContradiction (fun t => c8941 h h8 h5 h2 h3 t)
  have h10 : ¬ p 0 1 := fun t => c10661 h t h9 h8 h6 _x4
  have h11 : p 2 3 := Classical.byContradiction (fun t => c9301 h h10 t h7 h3 h2)
  have h12 : p 4 7 := Classical.byContradiction (fun t => c9093 h h10 h2 h7 t)
  have h13 : ¬ p 2 5 := fun t => c1568 h _x4 h0 h11 t h6 h1
  have h14 : p 1 7 := Classical.byContradiction (fun t => c10662 h t _x4 _x10)
  have h15 : ¬ p 0 7 := fun t => c1334 h t h0 h9 h1 _x10 h14
  have h16 : ¬ p 1 6 := fun t => c1332 h _x4 h0 h9 t h14 h12
  exact c8951 h h10 h16 h15 h13 h5
theorem c10664 (_x1 : p 0 1) (_x26 : ¬ p 5 6) (_x17 : p 2 6) (_x10 : p 1 4) : False := by
  have h0 : ¬ p 0 2 := fun t => c10634 h t
  have h1 : p 4 6 := Classical.byContradiction (fun t => c10444 h t)
  have h2 : p 0 3 := Classical.byContradiction (fun t => c10633 h t)
  have h3 : p 1 3 := Classical.byContradiction (fun t => c10566 h t)
  have h4 : ¬ p 3 7 := fun t => c10225 h t
  have h5 : ¬ p 0 4 := fun t => c10663 h t _x10
  have h6 : ¬ p 2 3 := fun t => c154 h h2 _x1 _x10 h1 _x17 t
  have h7 : p 0 5 := Classical.byContradiction (fun t => c9062 h h6 h5 h4 t)
  have h8 : p 4 5 := Classical.byContradiction (fun t => c9141 h t h5 h0 h4 h6)
  have h9 : ¬ p 1 2 := fun t => c682 h h7 _x1 t _x17 h1 h8
  have h10 : ¬ p 1 6 := fun t => c1114 h h7 h2 h3 t h1 h8
  exact c9353 h h10 _x26 h6 h4 h9
theorem c10665 (_x13 : ¬ p 1 7) (_x26 : ¬ p 5 6) (_x17 : p 2 6) (_x10 : p 1 4) : False := by
  have h0 : ¬ p 0 2 := fun t => c10634 h t
  have h1 : p 1 3 := Classical.byContradiction (fun t => c10566 h t)
  have h2 : p 4 6 := Classical.byContradiction (fun t => c10444 h t)
  have h3 : p 0 3 := Classical.byContradiction (fun t => c10633 h t)
  have h4 : ¬ p 3 7 := fun t => c10225 h t
  have h5 : ¬ p 0 1 := fun t => c10664 h t _x26 _x17 _x10
  have h6 : ¬ p 0 4 := fun t => c10663 h t _x10
  have h7 : p 2 5 := Classical.byContradiction (fun t => c9180 h h6 t h5 _x13)
  have h8 : p 3 4 := Classical.byContradiction (fun t => c9368 h h4 _x13 t h5 h0)
  have h9 : p 4 5 := Classical.byContradiction (fun t => c9097 h h5 _x13 h0 t)
  have h10 : ¬ p 3 5 := fun t => c2112 h _x10 h1 t h7 _x17 h2
  have h11 : ¬ p 0 6 := fun t => c1578 h t h3 h8 h9 h7 _x17
  exact c1385 h h11 h5 _x13 h4 h10 _x26
theorem c10666 (_x6 : p 0 6) (_x26 : ¬ p 5 6) (_x17 : p 2 6) (_x10 : p 1 4) : False := by
  have h0 : p 4 6 := Classical.byContradiction (fun t => c10444 h t)
  have h1 : p 1 3 := Classical.byContradiction (fun t => c10566 h t)
  have h2 : ¬ p 3 7 := fun t => c10225 h t
  have h3 : ¬ p 0 2 := fun t => c10634 h t
  have h4 : p 0 3 := Classical.byContradiction (fun t => c10633 h t)
  have h5 : p 1 7 := Classical.byContradiction (fun t => c10665 h t _x26 _x17 _x10)
  have h6 : ¬ p 0 1 := fun t => c10664 h t _x26 _x17 _x10
  have h7 : ¬ p 0 4 := fun t => c10663 h t _x10
  have h8 : ¬ p 2 5 := fun t => c10636 h _x6 h5 t h6 _x17
  have h9 : ¬ p 4 7 := fun t => c1324 h _x6 h4 h1 h5 t h0
  have h10 : p 3 4 := Classical.byContradiction (fun t => c9131 h h8 h7 t h3 h2)
  have h11 : p 1 2 := Classical.byContradiction (fun t => c9166 h t h8 h6 h9 h7)
  exact c222 h _x6 h4 h10 _x10 h11 _x17
theorem c10667 (_x26 : ¬ p 5 6) (_x17 : p 2 6) (_x10 : p 1 4) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : p 4 6 := Classical.byContradiction (fun t => c10444 h t)
  have h2 : p 1 3 := Classical.byContradiction (fun t => c10566 h t)
  have h3 : ¬ p 0 4 := fun t => c10663 h t _x10
  have h4 : p 1 7 := Classical.byContradiction (fun t => c10665 h t _x26 _x17 _x10)
  have h5 : ¬ p 0 6 := fun t => c10666 h t _x26 _x17 _x10
  have h6 : p 2 7 := Classical.byContradiction (fun t => c9063 h _x26 t h3 h5)
  have h7 : p 3 4 := Classical.byContradiction (fun t => c9148 h _x26 t h5 h3 h0)
  exact c2310 h h4 h2 h7 h1 _x17 h6
theorem c10668 (_x17 : p 2 6) (_x10 : p 1 4) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : p 0 3 := Classical.byContradiction (fun t => c10633 h t)
  have h2 : ¬ p 0 2 := fun t => c10634 h t
  have h3 : p 4 6 := Classical.byContradiction (fun t => c10444 h t)
  have h4 : p 1 3 := Classical.byContradiction (fun t => c10566 h t)
  have h5 : ¬ p 0 4 := fun t => c10663 h t _x10
  have h6 : p 5 6 := Classical.byContradiction (fun t => c10667 h t _x17 _x10)
  have h7 : ¬ p 0 5 := fun t => c1108 h t h1 h4 _x10 h3 h6
  have h8 : p 2 3 := Classical.byContradiction (fun t => c9062 h t h5 h0 h7)
  have h9 : p 3 4 := Classical.byContradiction (fun t => c9050 h t h2 h0 h7)
  have h10 : ¬ p 4 5 := fun t => c2100 h _x10 h4 h8 _x17 h6 t
  have h11 : ¬ p 0 1 := fun t => c154 h h1 t _x10 h3 _x17 h8
  have h12 : ¬ p 1 5 := fun t => c2136 h t _x10 h9 h8 _x17 h6
  have h13 : p 1 7 := Classical.byContradiction (fun t => c9097 h h11 t h2 h10)
  have h14 : p 4 7 := Classical.byContradiction (fun t => c9093 h h11 h2 h12 t)
  exact c2306 h h13 h4 h8 _x17 h3 h14
theorem c10669 (_x1 : p 0 1) (_x26 : ¬ p 5 6) (_x10 : p 1 4) : False := by
  have h0 : p 4 6 := Classical.byContradiction (fun t => c10444 h t)
  have h1 : ¬ p 0 2 := fun t => c10634 h t
  have h2 : ¬ p 3 7 := fun t => c10225 h t
  have h3 : p 1 3 := Classical.byContradiction (fun t => c10566 h t)
  have h4 : p 0 3 := Classical.byContradiction (fun t => c10633 h t)
  have h5 : ¬ p 2 6 := fun t => c10668 h t _x10
  have h6 : ¬ p 0 4 := fun t => c10663 h t _x10
  have h7 : p 4 7 := Classical.byContradiction (fun t => c8945 h _x26 h1 h5 t h6)
  have h8 : p 0 7 := Classical.byContradiction (fun t => c8954 h h6 _x26 h5 t)
  have h9 : ¬ p 1 6 := fun t => c1322 h h8 h4 h3 t h0 h7
  have h10 : p 3 4 := Classical.byContradiction (fun t => c8934 h h2 t h5 _x26)
  have h11 : ¬ p 3 6 := fun t => c1298 h h8 _x1 h3 t h0 h7
  have h12 : p 0 5 := Classical.byContradiction (fun t => c8941 h t h5 h1 h2 h11)
  have h13 : p 4 5 := Classical.byContradiction (fun t => c8935 h h11 h5 h2 t)
  have h14 : ¬ p 3 5 := fun t => c1290 h h8 h12 t h3 _x10 h7
  have h15 : ¬ p 1 5 := fun t => c1286 h h8 h12 t h3 h10 h7
  have h16 : ¬ p 1 7 := fun t => c1234 h h12 h4 h3 t h7 h13
  have h17 : p 2 3 := Classical.byContradiction (fun t => c8963 h h16 t h14 h9 h5)
  have h18 : p 2 7 := Classical.byContradiction (fun t => c2401 h h16 h15 h14 h11 h5 t)
  exact c274 h h4 _x1 _x10 h7 h18 h17
theorem c10670 (_x26 : ¬ p 5 6) (_x10 : p 1 4) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : p 1 3 := Classical.byContradiction (fun t => c10566 h t)
  have h2 : p 4 6 := Classical.byContradiction (fun t => c10444 h t)
  have h3 : ¬ p 0 2 := fun t => c10634 h t
  have h4 : p 0 3 := Classical.byContradiction (fun t => c10633 h t)
  have h5 : ¬ p 2 6 := fun t => c10668 h t _x10
  have h6 : ¬ p 0 4 := fun t => c10663 h t _x10
  have h7 : p 0 7 := Classical.byContradiction (fun t => c8954 h h6 _x26 h5 t)
  have h8 : p 3 4 := Classical.byContradiction (fun t => c8934 h h0 t h5 _x26)
  have h9 : p 4 7 := Classical.byContradiction (fun t => c8945 h _x26 h3 h5 t h6)
  have h10 : ¬ p 1 6 := fun t => c1322 h h7 h4 h1 t h2 h9
  have h11 : ¬ p 0 1 := fun t => c10669 h t _x26 _x10
  have h12 : p 1 7 := Classical.byContradiction (fun t => c8971 h t h11 h5 h3 _x26)
  have h13 : p 1 5 := Classical.byContradiction (fun t => c8962 h h11 _x26 h5 t h6)
  have h14 : p 4 5 := Classical.byContradiction (fun t => c9341 h h11 _x26 h10 h3 t)
  exact c1242 h h7 h4 h8 h14 h13 h12
theorem c10671 (_x1 : p 0 1) (_x10 : p 1 4) : False := by
  have h0 : p 1 3 := Classical.byContradiction (fun t => c10566 h t)
  have h1 : p 4 6 := Classical.byContradiction (fun t => c10444 h t)
  have h2 : p 0 3 := Classical.byContradiction (fun t => c10633 h t)
  have h3 : ¬ p 0 2 := fun t => c10634 h t
  have h4 : ¬ p 3 7 := fun t => c10225 h t
  have h5 : p 5 6 := Classical.byContradiction (fun t => c10670 h t _x10)
  have h6 : ¬ p 0 4 := fun t => c10663 h t _x10
  have h7 : ¬ p 0 5 := fun t => c1108 h t h2 h0 _x10 h1 h5
  have h8 : p 2 3 := Classical.byContradiction (fun t => c9062 h t h6 h4 h7)
  have h9 : ¬ p 2 5 := fun t => c2096 h _x10 h0 h8 t h5 h1
  have h10 : p 3 4 := Classical.byContradiction (fun t => c9050 h t h3 h4 h7)
  have h11 : ¬ p 2 6 := fun t => c10668 h t _x10
  have h12 : p 3 6 := Classical.byContradiction (fun t => c8941 h h7 h11 h3 h4 t)
  have h13 : ¬ p 3 5 := fun t => c1080 h h2 _x1 _x10 h1 h5 t
  have h14 : ¬ p 1 5 := fun t => c1092 h h2 _x1 t h5 h1 h10
  have h15 : p 4 7 := Classical.byContradiction (fun t => c1659 h h6 h3 h9 h13 h4 t)
  have h16 : p 0 7 := Classical.byContradiction (fun t => c9211 h h4 h13 t h9 h6)
  have h17 : p 1 6 := Classical.byContradiction (fun t => c9358 h h6 t h11 h14 h7)
  exact c1306 h h16 _x1 h17 h12 h10 h15
theorem c10672 (_x10 : p 1 4) : False := by
  have h0 : ¬ p 0 2 := fun t => c10634 h t
  have h1 : p 0 3 := Classical.byContradiction (fun t => c10633 h t)
  have h2 : ¬ p 3 7 := fun t => c10225 h t
  have h3 : p 1 3 := Classical.byContradiction (fun t => c10566 h t)
  have h4 : p 4 6 := Classical.byContradiction (fun t => c10444 h t)
  have h5 : ¬ p 0 4 := fun t => c10663 h t _x10
  have h6 : ¬ p 2 6 := fun t => c10668 h t _x10
  have h7 : p 5 6 := Classical.byContradiction (fun t => c10670 h t _x10)
  have h8 : ¬ p 0 5 := fun t => c1108 h t h1 h3 _x10 h4 h7
  have h9 : p 2 3 := Classical.byContradiction (fun t => c9062 h t h5 h2 h8)
  have h10 : p 3 6 := Classical.byContradiction (fun t => c8941 h h8 h6 h0 h2 t)
  have h11 : ¬ p 2 5 := fun t => c2096 h _x10 h3 h9 t h7 h4
  have h12 : ¬ p 0 1 := fun t => c10671 h t _x10
  have h13 : p 1 7 := Classical.byContradiction (fun t => c9180 h h5 h11 h12 t)
  have h14 : ¬ p 0 7 := fun t => c1334 h t h1 h10 h4 _x10 h13
  have h15 : p 3 5 := Classical.byContradiction (fun t => c9211 h h2 t h14 h11 h5)
  have h16 : ¬ p 1 2 := fun t => c2048 h _x10 t h9 h15 h7 h4
  have h17 : ¬ p 4 7 := fun t => c2502 h h13 h3 h15 h7 h4 t
  exact c9166 h h16 h11 h12 h17 h5
theorem c10673 (_x14 : ¬ p 2 3) (_x8 : ¬ p 1 2) (_x26 : ¬ p 5 6) : False := by
  have h0 : ¬ p 1 4 := fun t => c10672 h t
  have h1 : ¬ p 3 7 := fun t => c10225 h t
  have h2 : ¬ p 0 2 := fun t => c10634 h t
  have h3 : p 1 3 := Classical.byContradiction (fun t => c10566 h t)
  have h4 : p 4 6 := Classical.byContradiction (fun t => c10444 h t)
  have h5 : p 0 3 := Classical.byContradiction (fun t => c10633 h t)
  have h6 : p 1 5 := Classical.byContradiction (fun t => c9085 h _x14 h1 h0 t)
  have h7 : p 4 5 := Classical.byContradiction (fun t => c9383 h t _x8 _x14 h0 h1)
  have h8 : p 0 6 := Classical.byContradiction (fun t => c9270 h _x14 _x26 t h2 h1)
  exact c1110 h h8 h5 h3 h6 h7 h4
theorem c10674 (_x13 : ¬ p 1 7) (_x4 : p 0 4) (_x26 : ¬ p 5 6) (_x17 : p 2 6) : False := by
  have h0 : p 0 3 := Classical.byContradiction (fun t => c10633 h t)
  have h1 : p 4 6 := Classical.byContradiction (fun t => c10444 h t)
  have h2 : p 1 3 := Classical.byContradiction (fun t => c10566 h t)
  have h3 : ¬ p 1 4 := fun t => c10672 h t
  have h4 : ¬ p 3 7 := fun t => c10225 h t
  have h5 : ¬ p 0 2 := fun t => c10634 h t
  have h6 : ¬ p 1 2 := fun t => c208 h _x4 h0 h2 t _x17 h1
  have h7 : p 2 3 := Classical.byContradiction (fun t => c10673 h t h6 _x26)
  have h8 : ¬ p 0 1 := fun t => c136 h _x4 t h2 h7 _x17 h1
  have h9 : p 0 5 := Classical.byContradiction (fun t => c9044 h _x13 h5 t h3)
  have h10 : p 3 4 := Classical.byContradiction (fun t => c9368 h h4 _x13 t h8 h5)
  have h11 : p 4 5 := Classical.byContradiction (fun t => c9097 h h8 _x13 h5 t)
  have h12 : p 0 6 := Classical.byContradiction (fun t => c9002 h _x26 h6 t h5 _x13)
  exact c1632 h h12 h9 h11 h10 h7 _x17
theorem c10675 (_x4 : p 0 4) (_x26 : ¬ p 5 6) (_x17 : p 2 6) : False := by
  have h0 : p 0 3 := Classical.byContradiction (fun t => c10633 h t)
  have h1 : p 4 6 := Classical.byContradiction (fun t => c10444 h t)
  have h2 : p 1 3 := Classical.byContradiction (fun t => c10566 h t)
  have h3 : ¬ p 0 2 := fun t => c10634 h t
  have h4 : ¬ p 1 4 := fun t => c10672 h t
  have h5 : ¬ p 1 2 := fun t => c208 h _x4 h0 h2 t _x17 h1
  have h6 : p 2 3 := Classical.byContradiction (fun t => c10673 h t h5 _x26)
  have h7 : ¬ p 0 1 := fun t => c136 h _x4 t h2 h6 _x17 h1
  have h8 : p 1 7 := Classical.byContradiction (fun t => c10674 h t _x4 _x26 _x17)
  have h9 : ¬ p 4 7 := fun t => c2306 h h8 h2 h6 _x17 h1 t
  have h10 : p 0 6 := Classical.byContradiction (fun t => c9054 h _x26 h3 h9 t)
  have h11 : p 2 5 := Classical.byContradiction (fun t => c9182 h t h3 h7 h9 h4)
  exact c10636 h h10 h8 h11 h7 _x17
theorem c10676 (_x13 : ¬ p 1 7) (_x1 : p 0 1) (_x26 : ¬ p 5 6) (_x17 : p 2 6) : False := by
  have h0 : ¬ p 0 2 := fun t => c10634 h t
  have h1 : p 1 3 := Classical.byContradiction (fun t => c10566 h t)
  have h2 : p 0 3 := Classical.byContradiction (fun t => c10633 h t)
  have h3 : p 4 6 := Classical.byContradiction (fun t => c10444 h t)
  have h4 : ¬ p 1 4 := fun t => c10672 h t
  have h5 : ¬ p 0 4 := fun t => c10675 h t _x26 _x17
  have h6 : p 0 5 := Classical.byContradiction (fun t => c9044 h _x13 h0 t h4)
  have h7 : p 2 5 := Classical.byContradiction (fun t => c9127 h h5 t _x13 h4 h0)
  have h8 : ¬ p 3 6 := fun t => c382 h h6 _x1 h1 t _x17 h7
  have h9 : ¬ p 3 4 := fun t => c1580 h h6 h2 t h3 _x17 h7
  exact c9416 h _x13 h8 h9 _x26 h4
theorem c10677 (_x6 : p 0 6) (_x13 : p 1 7) (_x1 : p 0 1) (_x4 : ¬ p 0 4) (_x17 : p 2 6) : False := by
  have h0 : ¬ p 1 4 := fun t => c10672 h t
  have h1 : p 1 3 := Classical.byContradiction (fun t => c10566 h t)
  have h2 : p 0 3 := Classical.byContradiction (fun t => c10633 h t)
  have h3 : ¬ p 0 2 := fun t => c10634 h t
  have h4 : ¬ p 3 7 := fun t => c10225 h t
  have h5 : p 4 6 := Classical.byContradiction (fun t => c10444 h t)
  have h6 : ¬ p 4 7 := fun t => c1324 h _x6 h2 h1 _x13 t h5
  have h7 : ¬ p 2 7 := fun t => c648 h _x6 h2 h1 _x13 t _x17
  have h8 : p 1 5 := Classical.byContradiction (fun t => c9128 h _x4 h7 h3 h0 t)
  have h9 : ¬ p 2 5 := fun t => c450 h _x6 h2 h1 h8 t _x17
  have h10 : p 3 4 := Classical.byContradiction (fun t => c9131 h h9 _x4 t h3 h4)
  have h11 : p 3 5 := Classical.byContradiction (fun t => c1659 h _x4 h3 h9 t h4 h6)
  exact c1082 h _x6 _x1 h8 h11 h10 h5
theorem c10678 (_x1 : p 0 1) (_x26 : ¬ p 5 6) (_x17 : p 2 6) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : p 4 6 := Classical.byContradiction (fun t => c10444 h t)
  have h2 : p 1 3 := Classical.byContradiction (fun t => c10566 h t)
  have h3 : ¬ p 0 4 := fun t => c10675 h t _x26 _x17
  have h4 : p 1 7 := Classical.byContradiction (fun t => c10676 h t _x1 _x26 _x17)
  have h5 : ¬ p 0 6 := fun t => c10677 h t h4 _x1 h3 _x17
  have h6 : p 2 7 := Classical.byContradiction (fun t => c9063 h _x26 t h3 h5)
  have h7 : p 3 4 := Classical.byContradiction (fun t => c9148 h _x26 t h5 h3 h0)
  exact c2310 h h4 h2 h7 h1 _x17 h6
theorem c10679 (_x13 : ¬ p 1 7) (_x26 : ¬ p 5 6) (_x17 : p 2 6) : False := by
  have h0 : ¬ p 1 4 := fun t => c10672 h t
  have h1 : ¬ p 3 7 := fun t => c10225 h t
  have h2 : ¬ p 0 2 := fun t => c10634 h t
  have h3 : p 4 6 := Classical.byContradiction (fun t => c10444 h t)
  have h4 : p 0 3 := Classical.byContradiction (fun t => c10633 h t)
  have h5 : ¬ p 0 1 := fun t => c10678 h t _x26 _x17
  have h6 : ¬ p 0 4 := fun t => c10675 h t _x26 _x17
  have h7 : p 0 5 := Classical.byContradiction (fun t => c9044 h _x13 h2 t h0)
  have h8 : p 2 3 := Classical.byContradiction (fun t => c307 h h6 h2 t h1 _x13 h0)
  have h9 : p 4 5 := Classical.byContradiction (fun t => c9097 h h5 _x13 h2 t)
  exact c1570 h h7 h4 h8 _x17 h3 h9
theorem c10680 (_x6 : p 0 6) (_x13 : p 1 7) (_x17 : p 2 6) (_x1 : ¬ p 0 1) : False := by
  have h0 : ¬ p 1 4 := fun t => c10672 h t
  have h1 : ¬ p 0 2 := fun t => c10634 h t
  have h2 : p 1 3 := Classical.byContradiction (fun t => c10566 h t)
  have h3 : p 0 3 := Classical.byContradiction (fun t => c10633 h t)
  have h4 : p 4 6 := Classical.byContradiction (fun t => c10444 h t)
  have h5 : ¬ p 2 5 := fun t => c10636 h _x6 _x13 t _x1 _x17
  have h6 : ¬ p 4 7 := fun t => c1324 h _x6 h3 h2 _x13 t h4
  exact c9182 h h5 h1 _x1 h6 h0
theorem c10681 (_x26 : ¬ p 5 6) (_x17 : p 2 6) : False := by
  have h0 : p 1 3 := Classical.byContradiction (fun t => c10566 h t)
  have h1 : p 4 6 := Classical.byContradiction (fun t => c10444 h t)
  have h2 : ¬ p 0 2 := fun t => c10634 h t
  have h3 : ¬ p 3 7 := fun t => c10225 h t
  have h4 : ¬ p 1 4 := fun t => c10672 h t
  have h5 : ¬ p 0 1 := fun t => c10678 h t _x26 _x17
  have h6 : p 1 7 := Classical.byContradiction (fun t => c10679 h t _x26 _x17)
  have h7 : ¬ p 0 6 := fun t => c10680 h t h6 _x17 h5
  have h8 : p 4 7 := Classical.byContradiction (fun t => c9281 h h5 _x26 h7 h4 t)
  have h9 : p 2 3 := Classical.byContradiction (fun t => c9270 h t _x26 h7 h2 h3)
  exact c2306 h h6 h0 h9 _x17 h1 h8
theorem c10682 (_x4 : p 0 4) (_x1 : p 0 1) (_x17 : p 2 6) : False := by
  have h0 : p 0 3 := Classical.byContradiction (fun t => c10633 h t)
  have h1 : p 1 3 := Classical.byContradiction (fun t => c10566 h t)
  have h2 : p 4 6 := Classical.byContradiction (fun t => c10444 h t)
  have h3 : ¬ p 1 4 := fun t => c10672 h t
  have h4 : ¬ p 3 7 := fun t => c10225 h t
  have h5 : p 5 6 := Classical.byContradiction (fun t => c10681 h t _x17)
  have h6 : ¬ p 1 5 := fun t => c1112 h _x4 h0 h1 t h5 h2
  have h7 : ¬ p 2 3 := fun t => c136 h _x4 _x1 h1 t _x17 h2
  exact c9085 h h7 h4 h3 h6
theorem c10683 (_x13 : ¬ p 1 7) (_x1 : p 0 1) (_x17 : p 2 6) : False := by
  have h0 : ¬ p 1 4 := fun t => c10672 h t
  have h1 : ¬ p 3 7 := fun t => c10225 h t
  have h2 : ¬ p 0 2 := fun t => c10634 h t
  have h3 : p 1 3 := Classical.byContradiction (fun t => c10566 h t)
  have h4 : ¬ p 0 4 := fun t => c10682 h t _x1 _x17
  have h5 : p 5 6 := Classical.byContradiction (fun t => c10681 h t _x17)
  have h6 : p 0 5 := Classical.byContradiction (fun t => c9044 h _x13 h2 t h0)
  have h7 : p 2 3 := Classical.byContradiction (fun t => c307 h h4 h2 t h1 _x13 h0)
  exact c376 h h6 _x1 h3 h7 _x17 h5
theorem c10684 (_x14 : ¬ p 2 3) (_x1 : p 0 1) (_x17 : p 2 6) : False := by
  have h0 : ¬ p 1 4 := fun t => c10672 h t
  have h1 : ¬ p 3 7 := fun t => c10225 h t
  have h2 : ¬ p 0 2 := fun t => c10634 h t
  have h3 : p 4 6 := Classical.byContradiction (fun t => c10444 h t)
  have h4 : p 0 3 := Classical.byContradiction (fun t => c10633 h t)
  have h5 : p 1 3 := Classical.byContradiction (fun t => c10566 h t)
  have h6 : ¬ p 0 4 := fun t => c10682 h t _x1 _x17
  have h7 : p 1 7 := Classical.byContradiction (fun t => c10683 h t _x1 _x17)
  have h8 : ¬ p 0 6 := fun t => c10677 h t h7 _x1 h6 _x17
  have h9 : p 5 6 := Classical.byContradiction (fun t => c10681 h t _x17)
  have h10 : p 1 5 := Classical.byContradiction (fun t => c9085 h _x14 h1 h0 t)
  have h11 : p 0 5 := Classical.byContradiction (fun t => c9062 h _x14 h6 h1 t)
  have h12 : p 4 5 := Classical.byContradiction (fun t => c9141 h t h6 h2 h1 _x14)
  have h13 : ¬ p 3 4 := fun t => c1092 h h4 _x1 h10 h9 h3 t
  have h14 : ¬ p 1 2 := fun t => c448 h h11 h4 h5 t _x17 h9
  have h15 : ¬ p 1 6 := fun t => c1114 h h11 h4 h5 t h3 h12
  exact c239 h h8 h6 h13 _x14 h14 h15
theorem c10685 (_x1 : p 0 1) (_x17 : p 2 6) : False := by
  have h0 : p 0 3 := Classical.byContradiction (fun t => c10633 h t)
  have h1 : ¬ p 3 7 := fun t => c10225 h t
  have h2 : ¬ p 1 4 := fun t => c10672 h t
  have h3 : ¬ p 0 2 := fun t => c10634 h t
  have h4 : p 4 6 := Classical.byContradiction (fun t => c10444 h t)
  have h5 : p 1 3 := Classical.byContradiction (fun t => c10566 h t)
  have h6 : p 5 6 := Classical.byContradiction (fun t => c10681 h t _x17)
  have h7 : ¬ p 0 4 := fun t => c10682 h t _x1 _x17
  have h8 : p 1 7 := Classical.byContradiction (fun t => c10683 h t _x1 _x17)
  have h9 : p 2 3 := Classical.byContradiction (fun t => c10684 h t _x1 _x17)
  have h10 : ¬ p 0 5 := fun t => c376 h t _x1 h5 h9 _x17 h6
  have h11 : ¬ p 1 5 := fun t => c394 h h0 _x1 t h6 _x17 h9
  have h12 : p 3 4 := Classical.byContradiction (fun t => c9050 h t h3 h1 h10)
  have h13 : p 2 7 := Classical.byContradiction (fun t => c9128 h h7 t h3 h2 h11)
  exact c2310 h h8 h5 h12 h4 _x17 h13
theorem c10686 (_x11 : ¬ p 1 5) (_x17 : p 2 6) : False := by
  have h0 : ¬ p 1 4 := fun t => c10672 h t
  have h1 : ¬ p 3 7 := fun t => c10225 h t
  have h2 : ¬ p 0 2 := fun t => c10634 h t
  have h3 : p 0 3 := Classical.byContradiction (fun t => c10633 h t)
  have h4 : p 4 6 := Classical.byContradiction (fun t => c10444 h t)
  have h5 : ¬ p 0 1 := fun t => c10685 h t _x17
  have h6 : p 0 7 := Classical.byContradiction (fun t => c9043 h h2 t _x11 h0)
  have h7 : p 2 3 := Classical.byContradiction (fun t => c9085 h t h1 h0 _x11)
  have h8 : p 4 7 := Classical.byContradiction (fun t => c9093 h h5 h2 _x11 t)
  exact c1778 h h6 h3 h7 _x17 h4 h8
theorem c10687 (_x13 : ¬ p 1 7) (_x17 : p 2 6) : False := by
  have h0 : p 1 3 := Classical.byContradiction (fun t => c10566 h t)
  have h1 : ¬ p 1 4 := fun t => c10672 h t
  have h2 : ¬ p 3 7 := fun t => c10225 h t
  have h3 : ¬ p 0 2 := fun t => c10634 h t
  have h4 : p 4 6 := Classical.byContradiction (fun t => c10444 h t)
  have h5 : p 0 3 := Classical.byContradiction (fun t => c10633 h t)
  have h6 : p 5 6 := Classical.byContradiction (fun t => c10681 h t _x17)
  have h7 : p 1 5 := Classical.byContradiction (fun t => c10686 h t _x17)
  have h8 : ¬ p 0 4 := fun t => c1112 h t h5 h0 h7 h6 h4
  have h9 : ¬ p 0 1 := fun t => c10685 h t _x17
  have h10 : p 0 5 := Classical.byContradiction (fun t => c9044 h _x13 h3 t h1)
  have h11 : p 2 3 := Classical.byContradiction (fun t => c307 h h8 h3 t h2 _x13 h1)
  have h12 : p 4 5 := Classical.byContradiction (fun t => c9097 h h9 _x13 h3 t)
  exact c1570 h h10 h5 h11 _x17 h4 h12
theorem c10688 (_x14 : ¬ p 2 3) (_x17 : p 2 6) : False := by
  have h0 : p 4 6 := Classical.byContradiction (fun t => c10444 h t)
  have h1 : p 0 3 := Classical.byContradiction (fun t => c10633 h t)
  have h2 : ¬ p 3 7 := fun t => c10225 h t
  have h3 : ¬ p 1 4 := fun t => c10672 h t
  have h4 : p 1 3 := Classical.byContradiction (fun t => c10566 h t)
  have h5 : ¬ p 0 1 := fun t => c10685 h t _x17
  have h6 : p 1 7 := Classical.byContradiction (fun t => c10687 h t _x17)
  have h7 : ¬ p 0 6 := fun t => c10680 h t h6 _x17 h5
  have h8 : p 5 6 := Classical.byContradiction (fun t => c10681 h t _x17)
  have h9 : p 1 5 := Classical.byContradiction (fun t => c10686 h t _x17)
  have h10 : ¬ p 0 4 := fun t => c1112 h t h1 h4 h9 h8 h0
  have h11 : p 0 5 := Classical.byContradiction (fun t => c9062 h _x14 h10 h2 t)
  have h12 : p 0 7 := Classical.byContradiction (fun t => c9123 h _x14 h5 t h3 h2)
  have h13 : p 3 6 := Classical.byContradiction (fun t => c9224 h _x14 h5 t h3 h7)
  exact c1424 h h12 h11 h8 h13 h4 h6
theorem c10689 (_x17 : p 2 6) : False := by
  have h0 : p 1 3 := Classical.byContradiction (fun t => c10566 h t)
  have h1 : p 4 6 := Classical.byContradiction (fun t => c10444 h t)
  have h2 : ¬ p 3 7 := fun t => c10225 h t
  have h3 : ¬ p 0 2 := fun t => c10634 h t
  have h4 : ¬ p 1 4 := fun t => c10672 h t
  have h5 : p 5 6 := Classical.byContradiction (fun t => c10681 h t _x17)
  have h6 : ¬ p 0 1 := fun t => c10685 h t _x17
  have h7 : p 1 5 := Classical.byContradiction (fun t => c10686 h t _x17)
  have h8 : p 1 7 := Classical.byContradiction (fun t => c10687 h t _x17)
  have h9 : ¬ p 0 6 := fun t => c10680 h t h8 _x17 h6
  have h10 : p 2 3 := Classical.byContradiction (fun t => c10688 h t _x17)
  have h11 : ¬ p 4 7 := fun t => c2306 h h8 h0 h10 _x17 h1 t
  have h12 : ¬ p 4 5 := fun t => c2098 h h7 h0 h10 _x17 h1 t
  have h13 : p 3 6 := Classical.byContradiction (fun t => c9222 h h2 t h9 h3 h11)
  have h14 : p 2 7 := Classical.byContradiction (fun t => c9017 h h6 t h3 h12 h4)
  exact c2408 h h8 h7 h5 h13 h10 h14
theorem c10690 (_x26 : ¬ p 5 6) (_x1 : p 0 1) : False := by
  have h0 : ¬ p 1 4 := fun t => c10672 h t
  have h1 : p 4 6 := Classical.byContradiction (fun t => c10444 h t)
  have h2 : p 0 3 := Classical.byContradiction (fun t => c10633 h t)
  have h3 : ¬ p 0 2 := fun t => c10634 h t
  have h4 : ¬ p 3 7 := fun t => c10225 h t
  have h5 : ¬ p 2 6 := fun t => c10689 h t
  have h6 : p 3 4 := Classical.byContradiction (fun t => c8934 h h4 t h5 _x26)
  have h7 : p 1 7 := Classical.byContradiction (fun t => c8967 h _x26 t h5 h0)
  have h8 : ¬ p 0 6 := fun t => c10652 h t h7 _x1 _x26 h5
  have h9 : p 1 5 := Classical.byContradiction (fun t => c9041 h _x26 h3 t h8 h0)
  have h10 : p 4 7 := Classical.byContradiction (fun t => c9054 h _x26 h3 t h8)
  have h11 : ¬ p 3 6 := fun t => c1320 h h2 _x1 h7 h10 h1 t
  have h12 : ¬ p 0 5 := fun t => c1244 h t h2 h6 h10 h7 h9
  exact c8941 h h12 h5 h3 h4 h11
theorem c10691 (_x4 : p 0 4) (_x1 : p 0 1) : False := by
  have h0 : p 0 3 := Classical.byContradiction (fun t => c10633 h t)
  have h1 : p 1 3 := Classical.byContradiction (fun t => c10566 h t)
  have h2 : ¬ p 0 2 := fun t => c10634 h t
  have h3 : ¬ p 2 6 := fun t => c10689 h t
  have h4 : ¬ p 1 4 := fun t => c10672 h t
  have h5 : ¬ p 3 7 := fun t => c10225 h t
  have h6 : p 4 6 := Classical.byContradiction (fun t => c10444 h t)
  have h7 : p 5 6 := Classical.byContradiction (fun t => c10690 h t _x1)
  have h8 : ¬ p 1 5 := fun t => c1112 h _x4 h0 h1 t h7 h6
  have h9 : ¬ p 3 5 := fun t => c1064 h _x4 _x1 h1 t h7 h6
  have h10 : p 0 7 := Classical.byContradiction (fun t => c9043 h h2 t h8 h4)
  have h11 : p 2 3 := Classical.byContradiction (fun t => c9085 h t h5 h4 h8)
  have h12 : p 3 6 := Classical.byContradiction (fun t => c9395 h h9 t h3 h8 h4)
  have h13 : p 2 7 := Classical.byContradiction (fun t => c8998 h h5 t h9 h8 h4)
  exact c1808 h h10 _x4 h6 h12 h11 h13
theorem c10692 (_x13 : ¬ p 1 7) (_x1 : p 0 1) : False := by
  have h0 : ¬ p 2 6 := fun t => c10689 h t
  have h1 : ¬ p 0 2 := fun t => c10634 h t
  have h2 : ¬ p 1 4 := fun t => c10672 h t
  have h3 : p 4 6 := Classical.byContradiction (fun t => c10444 h t)
  have h4 : p 1 3 := Classical.byContradiction (fun t => c10566 h t)
  have h5 : ¬ p 3 7 := fun t => c10225 h t
  have h6 : ¬ p 0 4 := fun t => c10691 h t _x1
  have h7 : p 5 6 := Classical.byContradiction (fun t => c10690 h t _x1)
  have h8 : p 0 5 := Classical.byContradiction (fun t => c9044 h _x13 h1 t h2)
  have h9 : p 2 3 := Classical.byContradiction (fun t => c307 h h6 h1 t h5 _x13 h2)
  have h10 : p 3 6 := Classical.byContradiction (fun t => c9219 h t h5 h2 _x13 h0)
  have h11 : p 2 5 := Classical.byContradiction (fun t => c9127 h h6 t _x13 h2 h1)
  have h12 : ¬ p 3 4 := fun t => c1060 h h8 _x1 h4 t h3 h7
  have h13 : ¬ p 1 6 := fun t => c402 h h8 _x1 t h10 h9 h11
  have h14 : ¬ p 0 6 := fun t => c374 h t _x1 h4 h9 h11 h7
  exact c1347 h h14 h6 h12 h5 _x13 h13
theorem c10693 (_x14 : ¬ p 2 3) (_x1 : p 0 1) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : p 4 6 := Classical.byContradiction (fun t => c10444 h t)
  have h2 : p 0 3 := Classical.byContradiction (fun t => c10633 h t)
  have h3 : p 1 3 := Classical.byContradiction (fun t => c10566 h t)
  have h4 : ¬ p 1 4 := fun t => c10672 h t
  have h5 : ¬ p 0 2 := fun t => c10634 h t
  have h6 : ¬ p 0 4 := fun t => c10691 h t _x1
  have h7 : p 5 6 := Classical.byContradiction (fun t => c10690 h t _x1)
  have h8 : p 1 5 := Classical.byContradiction (fun t => c9085 h _x14 h0 h4 t)
  have h9 : p 0 5 := Classical.byContradiction (fun t => c9062 h _x14 h6 h0 t)
  have h10 : p 4 5 := Classical.byContradiction (fun t => c9141 h t h6 h5 h0 _x14)
  have h11 : ¬ p 3 4 := fun t => c1092 h h2 _x1 h8 h7 h1 t
  have h12 : ¬ p 0 6 := fun t => c1110 h t h2 h3 h8 h10 h1
  have h13 : ¬ p 1 6 := fun t => c1114 h h9 h2 h3 t h1 h10
  exact c185 h h12 h5 _x14 h11 h4 h13
theorem c10694 (_x6 : p 0 6) (_x1 : p 0 1) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : p 0 3 := Classical.byContradiction (fun t => c10633 h t)
  have h2 : p 1 3 := Classical.byContradiction (fun t => c10566 h t)
  have h3 : p 4 6 := Classical.byContradiction (fun t => c10444 h t)
  have h4 : ¬ p 0 2 := fun t => c10634 h t
  have h5 : ¬ p 1 4 := fun t => c10672 h t
  have h6 : p 2 3 := Classical.byContradiction (fun t => c10693 h t _x1)
  have h7 : p 1 7 := Classical.byContradiction (fun t => c10692 h t _x1)
  have h8 : ¬ p 0 4 := fun t => c10691 h t _x1
  have h9 : p 5 6 := Classical.byContradiction (fun t => c10690 h t _x1)
  have h10 : ¬ p 2 5 := fun t => c374 h _x6 _x1 h2 h6 t h9
  have h11 : p 3 4 := Classical.byContradiction (fun t => c9131 h h10 h8 t h4 h0)
  have h12 : ¬ p 1 5 := fun t => c1092 h h1 _x1 t h9 h3 h11
  have h13 : ¬ p 0 7 := fun t => c1368 h t _x6 h3 h11 h2 h7
  exact c9043 h h4 h13 h12 h5
theorem c10695 (_x5 : ¬ p 0 5) (_x1 : p 0 1) : False := by
  have h0 : ¬ p 0 2 := fun t => c10634 h t
  have h1 : ¬ p 3 7 := fun t => c10225 h t
  have h2 : ¬ p 2 6 := fun t => c10689 h t
  have h3 : p 4 6 := Classical.byContradiction (fun t => c10444 h t)
  have h4 : p 0 3 := Classical.byContradiction (fun t => c10633 h t)
  have h5 : ¬ p 0 6 := fun t => c10694 h t _x1
  have h6 : p 1 7 := Classical.byContradiction (fun t => c10692 h t _x1)
  have h7 : p 3 6 := Classical.byContradiction (fun t => c8941 h _x5 h2 h0 h1 t)
  have h8 : p 4 7 := Classical.byContradiction (fun t => c9258 h _x5 t h5 h2)
  exact c1320 h h4 _x1 h6 h8 h3 h7
theorem c10696 (_x1 : p 0 1) : False := by
  have h0 : p 4 6 := Classical.byContradiction (fun t => c10444 h t)
  have h1 : ¬ p 2 6 := fun t => c10689 h t
  have h2 : ¬ p 0 2 := fun t => c10634 h t
  have h3 : ¬ p 3 7 := fun t => c10225 h t
  have h4 : p 1 3 := Classical.byContradiction (fun t => c10566 h t)
  have h5 : p 5 6 := Classical.byContradiction (fun t => c10690 h t _x1)
  have h6 : ¬ p 0 4 := fun t => c10691 h t _x1
  have h7 : p 1 7 := Classical.byContradiction (fun t => c10692 h t _x1)
  have h8 : ¬ p 0 6 := fun t => c10694 h t _x1
  have h9 : p 0 5 := Classical.byContradiction (fun t => c10695 h t _x1)
  have h10 : ¬ p 3 4 := fun t => c1060 h h9 _x1 h4 t h0 h5
  have h11 : ¬ p 4 7 := fun t => c1460 h h9 _x1 h7 t h0 h5
  have h12 : p 2 5 := Classical.byContradiction (fun t => c9131 h t h6 h10 h2 h3)
  have h13 : p 2 7 := Classical.byContradiction (fun t => c1803 h h8 h6 h10 h3 t h1)
  have h14 : p 3 6 := Classical.byContradiction (fun t => c1763 h h6 h2 h1 t h3 h11)
  exact c2390 h h7 h4 h14 h5 h12 h13
theorem c10697 (_x26 : ¬ p 5 6) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : ¬ p 1 4 := fun t => c10672 h t
  have h2 : ¬ p 0 2 := fun t => c10634 h t
  have h3 : p 4 6 := Classical.byContradiction (fun t => c10444 h t)
  have h4 : p 0 3 := Classical.byContradiction (fun t => c10633 h t)
  have h5 : p 1 3 := Classical.byContradiction (fun t => c10566 h t)
  have h6 : ¬ p 0 1 := fun t => c10696 h t
  have h7 : ¬ p 2 6 := fun t => c10689 h t
  have h8 : p 3 4 := Classical.byContradiction (fun t => c8934 h h0 t h7 _x26)
  have h9 : p 1 7 := Classical.byContradiction (fun t => c8967 h _x26 t h7 h1)
  have h10 : p 0 5 := Classical.byContradiction (fun t => c8960 h _x26 t h6 h7 h1)
  have h11 : p 4 5 := Classical.byContradiction (fun t => c691 h h2 h6 h1 t _x26 h7)
  have h12 : ¬ p 1 6 := fun t => c1114 h h10 h4 h5 t h3 h11
  have h13 : ¬ p 4 7 := fun t => c1234 h h10 h4 h5 h9 t h11
  have h14 : ¬ p 0 7 := fun t => c1296 h t h10 h11 h8 h5 h9
  exact c9359 h h6 h14 h12 h13 h7
theorem c10698 (_x4 : p 0 4) : False := by
  have h0 : p 1 3 := Classical.byContradiction (fun t => c10566 h t)
  have h1 : ¬ p 1 4 := fun t => c10672 h t
  have h2 : p 0 3 := Classical.byContradiction (fun t => c10633 h t)
  have h3 : p 5 6 := Classical.byContradiction (fun t => c10697 h t)
  have h4 : ¬ p 3 7 := fun t => c10225 h t
  have h5 : ¬ p 0 2 := fun t => c10634 h t
  have h6 : ¬ p 2 6 := fun t => c10689 h t
  have h7 : ¬ p 0 1 := fun t => c10696 h t
  have h8 : p 4 6 := Classical.byContradiction (fun t => c10444 h t)
  have h9 : ¬ p 1 5 := fun t => c1112 h _x4 h2 h0 t h3 h8
  have h10 : p 0 7 := Classical.byContradiction (fun t => c9043 h h5 t h9 h1)
  have h11 : p 2 3 := Classical.byContradiction (fun t => c9085 h t h4 h1 h9)
  have h12 : p 4 7 := Classical.byContradiction (fun t => c9093 h h7 h5 h9 t)
  have h13 : ¬ p 3 5 := fun t => c1974 h h10 h2 t h3 h8 h12
  have h14 : p 2 7 := Classical.byContradiction (fun t => c511 h h5 h7 h9 h13 h4 t)
  have h15 : p 3 6 := Classical.byContradiction (fun t => c391 h h5 h7 h9 h13 t h6)
  exact c1808 h h10 _x4 h8 h15 h11 h14
theorem c10699 (_x13 : ¬ p 1 7) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : ¬ p 0 2 := fun t => c10634 h t
  have h2 : p 4 6 := Classical.byContradiction (fun t => c10444 h t)
  have h3 : ¬ p 0 4 := fun t => c10698 h t
  have h4 : ¬ p 2 6 := fun t => c10689 h t
  have h5 : ¬ p 0 1 := fun t => c10696 h t
  have h6 : ¬ p 1 4 := fun t => c10672 h t
  have h7 : p 0 5 := Classical.byContradiction (fun t => c9044 h _x13 h1 t h6)
  have h8 : p 2 3 := Classical.byContradiction (fun t => c307 h h3 h1 t h0 _x13 h6)
  have h9 : p 3 6 := Classical.byContradiction (fun t => c9219 h t h0 h6 _x13 h4)
  have h10 : p 2 5 := Classical.byContradiction (fun t => c9127 h h3 t _x13 h6 h1)
  have h11 : p 3 4 := Classical.byContradiction (fun t => c9368 h h0 _x13 t h5 h1)
  have h12 : p 4 5 := Classical.byContradiction (fun t => c9097 h h5 _x13 h1 t)
  have h13 : ¬ p 0 6 := fun t => c1622 h t h7 h10 h8 h11 h2
  have h14 : p 2 7 := Classical.byContradiction (fun t => c959 h h13 h3 h6 _x13 t h4)
  exact c9642 h h5 h14 h12 h6 h3 _x13 h4 h8 h13 h9
theorem c10700 (_x14 : ¬ p 2 3) : False := by
  have h0 : ¬ p 0 4 := fun t => c10698 h t
  have h1 : ¬ p 0 1 := fun t => c10696 h t
  have h2 : ¬ p 0 2 := fun t => c10634 h t
  have h3 : ¬ p 3 7 := fun t => c10225 h t
  have h4 : ¬ p 1 4 := fun t => c10672 h t
  have h5 : p 0 3 := Classical.byContradiction (fun t => c10633 h t)
  have h6 : p 1 3 := Classical.byContradiction (fun t => c10566 h t)
  have h7 : p 1 5 := Classical.byContradiction (fun t => c9085 h _x14 h3 h4 t)
  have h8 : p 0 7 := Classical.byContradiction (fun t => c9123 h _x14 h1 t h4 h3)
  have h9 : p 4 5 := Classical.byContradiction (fun t => c9141 h t h0 h2 h3 _x14)
  have h10 : p 4 7 := Classical.byContradiction (fun t => c275 h h2 h1 h4 t h3 _x14)
  exact c1230 h h8 h5 h6 h7 h9 h10
theorem c10701 (_x6 : p 0 6) : False := by
  have h0 : p 4 6 := Classical.byContradiction (fun t => c10444 h t)
  have h1 : p 1 3 := Classical.byContradiction (fun t => c10566 h t)
  have h2 : ¬ p 3 7 := fun t => c10225 h t
  have h3 : ¬ p 0 4 := fun t => c10698 h t
  have h4 : ¬ p 0 1 := fun t => c10696 h t
  have h5 : p 5 6 := Classical.byContradiction (fun t => c10697 h t)
  have h6 : p 1 7 := Classical.byContradiction (fun t => c10699 h t)
  have h7 : p 2 3 := Classical.byContradiction (fun t => c10700 h t)
  have h8 : p 0 3 := Classical.byContradiction (fun t => c10633 h t)
  have h9 : ¬ p 1 4 := fun t => c10672 h t
  have h10 : ¬ p 0 2 := fun t => c10634 h t
  have h11 : ¬ p 2 6 := fun t => c10689 h t
  have h12 : ¬ p 4 7 := fun t => c1324 h _x6 h8 h1 h6 t h0
  have h13 : p 3 6 := Classical.byContradiction (fun t => c1763 h h3 h10 h11 t h2 h12)
  have h14 : p 1 5 := Classical.byContradiction (fun t => c9093 h h4 h10 t h12)
  have h15 : p 2 5 := Classical.byContradiction (fun t => c9182 h t h10 h4 h12 h9)
  have h16 : ¬ p 0 7 := fun t => c1406 h t h8 h13 h5 h14 h6
  have h17 : ¬ p 1 6 := fun t => c458 h _x6 h8 h7 h15 h14 t
  exact c945 h h16 h10 h11 h17 h9 h12
theorem c10702 (_x5 : ¬ p 0 5) : False := by
  have h0 : ¬ p 0 2 := fun t => c10634 h t
  have h1 : ¬ p 3 7 := fun t => c10225 h t
  have h2 : ¬ p 0 1 := fun t => c10696 h t
  have h3 : ¬ p 1 4 := fun t => c10672 h t
  have h4 : ¬ p 0 6 := fun t => c10701 h t
  have h5 : ¬ p 2 6 := fun t => c10689 h t
  have h6 : p 2 3 := Classical.byContradiction (fun t => c10700 h t)
  have h7 : p 1 7 := Classical.byContradiction (fun t => c10699 h t)
  have h8 : p 5 6 := Classical.byContradiction (fun t => c10697 h t)
  have h9 : p 3 6 := Classical.byContradiction (fun t => c8941 h _x5 h5 h0 h1 t)
  have h10 : p 2 7 := Classical.byContradiction (fun t => c9066 h t h2 _x5 h3)
  have h11 : p 1 5 := Classical.byContradiction (fun t => c9428 h _x5 h3 t h4 h5)
  exact c2408 h h7 h11 h8 h9 h6 h10
theorem c10703 (_x11 : ¬ p 1 5) : False := by
  have h0 : ¬ p 1 4 := fun t => c10672 h t
  have h1 : ¬ p 0 2 := fun t => c10634 h t
  have h2 : ¬ p 0 4 := fun t => c10698 h t
  have h3 : ¬ p 0 6 := fun t => c10701 h t
  have h4 : ¬ p 3 7 := fun t => c10225 h t
  have h5 : ¬ p 0 1 := fun t => c10696 h t
  have h6 : p 2 3 := Classical.byContradiction (fun t => c10700 h t)
  have h7 : p 5 6 := Classical.byContradiction (fun t => c10697 h t)
  have h8 : p 0 5 := Classical.byContradiction (fun t => c10702 h t)
  have h9 : p 0 7 := Classical.byContradiction (fun t => c9043 h h1 t _x11 h0)
  have h10 : p 2 7 := Classical.byContradiction (fun t => c9128 h h2 t h1 h0 _x11)
  have h11 : p 3 6 := Classical.byContradiction (fun t => c9305 h t h4 _x11 h3 h5)
  exact c1880 h h9 h8 h7 h11 h6 h10
theorem c10704 (_x18 : p 2 7) : False := by
  have h0 : p 1 5 := Classical.byContradiction (fun t => c10703 h t)
  have h1 : p 1 7 := Classical.byContradiction (fun t => c10699 h t)
  have h2 : p 0 3 := Classical.byContradiction (fun t => c10633 h t)
  have h3 : p 2 3 := Classical.byContradiction (fun t => c10700 h t)
  have h4 : p 0 5 := Classical.byContradiction (fun t => c10702 h t)
  exact c580 h h4 h2 h3 _x18 h1 h0
theorem c10705 (_x19 : ¬ p 3 4) : False := by
  have h0 : ¬ p 2 7 := fun t => c10704 h t
  have h1 : ¬ p 0 2 := fun t => c10634 h t
  have h2 : ¬ p 1 4 := fun t => c10672 h t
  have h3 : ¬ p 3 7 := fun t => c10225 h t
  have h4 : ¬ p 0 1 := fun t => c10696 h t
  exact c271 h h1 h4 h2 _x19 h3 h0
theorem c10708 (_x25 : ¬ p 4 7) : False := by
  have h0 : ¬ p 2 7 := fun t => c10704 h t
  have h1 : ¬ p 0 1 := fun t => c10696 h t
  have h2 : ¬ p 1 4 := fun t => c10672 h t
  have h3 : ¬ p 2 6 := fun t => c10689 h t
  have h4 : ¬ p 0 6 := fun t => c10701 h t
  exact c919 h h4 h1 h2 _x25 h0 h3
theorem impossible  : False := by
  have h0 : p 4 7 := Classical.byContradiction (fun t => c10708 h t)
  have h1 : p 3 4 := Classical.byContradiction (fun t => c10705 h t)
  have h2 : p 1 7 := Classical.byContradiction (fun t => c10699 h t)
  have h3 : p 0 5 := Classical.byContradiction (fun t => c10702 h t)
  have h4 : p 0 3 := Classical.byContradiction (fun t => c10633 h t)
  have h5 : p 1 5 := Classical.byContradiction (fun t => c10703 h t)
  exact c1244 h h3 h4 h1 h0 h2 h5
#print axioms impossible
end A5.SixCert
