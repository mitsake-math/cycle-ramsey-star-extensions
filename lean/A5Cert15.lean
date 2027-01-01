import A5Cert14
namespace A5.SixCert
variable {p : I → I → Prop} (h : NoHex p)
include h
theorem c3009 (_x19 : ¬ p 3 4) (_x20 : ¬ p 3 5) (_x22 : p 3 7) (_x13 : ¬ p 1 7) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 4 := fun t => c3005 h t _x13 _x24 _x25 _x26 _x27
  have h1 : ¬ p 4 5 := fun t => c2875 h t _x24 _x27 _x26 _x25
  have h2 : ¬ p 1 2 := fun t => c2942 h t _x24 _x25 _x26 _x27
  have h3 : ¬ p 1 5 := fun t => c2990 h t _x24 _x25 _x26 _x27
  have h4 : ¬ p 0 6 := fun t => c3007 h t _x20 _x22 _x13 _x24 _x25 _x26 _x27
  have h5 : p 2 6 := Classical.byContradiction (fun t => c773 h h4 h0 h1 h3 h2 t)
  have h6 : p 0 1 := Classical.byContradiction (fun t => c3008 h t h5 _x20 _x22 h0 _x24 _x25 _x26 _x27)
  have h7 : p 0 2 := Classical.byContradiction (fun t => c57 h h0 t h2 h3 _x20 _x19)
  have h8 : p 0 7 := Classical.byContradiction (fun t => c1273 h t h0 _x19 _x20 h3 _x13)
  have h9 : p 1 6 := Classical.byContradiction (fun t => c1153 h h4 h0 _x19 _x20 h3 t)
  have h10 : ¬ p 2 5 := fun t => c1902 h h8 h7 t _x26 _x24 _x25
  have h11 : ¬ p 0 3 := fun t => c1840 h t h7 h5 _x26 _x27 _x22
  have h12 : ¬ p 1 4 := fun t => c946 h h8 h7 h5 h9 t _x25
  have h13 : ¬ p 2 3 := fun t => c610 h h8 h6 h9 h5 t _x22
  exact c99 h h0 h11 h13 h10 h3 h12
theorem c3010 (_x20 : ¬ p 3 5) (_x22 : p 3 7) (_x13 : ¬ p 1 7) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 4 := fun t => c3005 h t _x13 _x24 _x25 _x26 _x27
  have h1 : ¬ p 1 5 := fun t => c2990 h t _x24 _x25 _x26 _x27
  have h2 : ¬ p 1 2 := fun t => c2942 h t _x24 _x25 _x26 _x27
  have h3 : ¬ p 4 5 := fun t => c2875 h t _x24 _x27 _x26 _x25
  have h4 : ¬ p 0 6 := fun t => c3007 h t _x20 _x22 _x13 _x24 _x25 _x26 _x27
  have h5 : p 2 6 := Classical.byContradiction (fun t => c773 h h4 h0 h3 h1 h2 t)
  have h6 : p 3 4 := Classical.byContradiction (fun t => c3009 h t _x20 _x22 _x13 _x24 _x25 _x26 _x27)
  have h7 : ¬ p 2 3 := fun t => c2572 h h5 t h6 _x25 _x27 _x26
  have h8 : ¬ p 2 5 := fun t => c2626 h h5 t _x27 _x22 h6 _x24
  have h9 : p 0 3 := Classical.byContradiction (fun t => c95 h h0 t h7 h2 h1 h3)
  have h10 : p 0 7 := Classical.byContradiction (fun t => c895 h t h0 h3 h8 h2 _x13)
  exact c1970 h h10 h9 h6 _x24 _x26 _x27
theorem c3011 (_x17 : p 2 6) (_x22 : p 3 7) (_x13 : ¬ p 1 7) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 3 5 := Classical.byContradiction (fun t => c3010 h t _x22 _x13 _x24 _x25 _x26 _x27)
  have h1 : ¬ p 0 4 := fun t => c3005 h t _x13 _x24 _x25 _x26 _x27
  have h2 : ¬ p 1 5 := fun t => c2990 h t _x24 _x25 _x26 _x27
  have h3 : ¬ p 1 2 := fun t => c2942 h t _x24 _x25 _x26 _x27
  have h4 : ¬ p 4 5 := fun t => c2875 h t _x24 _x27 _x26 _x25
  have h5 : ¬ p 2 3 := fun t => c2576 h _x17 t h0 _x27 _x25 _x24
  have h6 : ¬ p 2 5 := fun t => c2616 h _x17 t h0 _x22 _x25 _x24
  have h7 : p 0 3 := Classical.byContradiction (fun t => c95 h h1 t h5 h3 h2 h4)
  have h8 : p 0 7 := Classical.byContradiction (fun t => c895 h t h1 h4 h6 h3 _x13)
  exact c1974 h h8 h7 h0 _x26 _x24 _x25
theorem c3012 (_x22 : p 3 7) (_x13 : ¬ p 1 7) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 4 := fun t => c3005 h t _x13 _x24 _x25 _x26 _x27
  have h1 : ¬ p 1 5 := fun t => c2990 h t _x24 _x25 _x26 _x27
  have h2 : ¬ p 1 2 := fun t => c2942 h t _x24 _x25 _x26 _x27
  have h3 : ¬ p 4 5 := fun t => c2875 h t _x24 _x27 _x26 _x25
  have h4 : p 3 5 := Classical.byContradiction (fun t => c3010 h t _x22 _x13 _x24 _x25 _x26 _x27)
  have h5 : ¬ p 2 6 := fun t => c3011 h t _x22 _x13 _x24 _x25 _x26 _x27
  have h6 : p 0 6 := Classical.byContradiction (fun t => c773 h t h0 h3 h1 h2 h5)
  have h7 : ¬ p 0 3 := fun t => c1976 h h6 t h4 _x27 _x25 _x24
  have h8 : p 2 3 := Classical.byContradiction (fun t => c95 h h0 h7 t h2 h1 h3)
  have h9 : ¬ p 2 7 := fun t => c2574 h t h8 h4 _x26 _x24 _x25
  have h10 : ¬ p 0 2 := fun t => c1756 h h6 t h8 _x22 _x25 _x24
  exact c871 h h0 h10 h9 _x13 h1 h3
theorem c3013 (_x20 : p 3 5) (_x13 : ¬ p 1 7) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 5 := fun t => c2875 h t _x24 _x27 _x26 _x25
  have h1 : ¬ p 0 4 := fun t => c3005 h t _x13 _x24 _x25 _x26 _x27
  have h2 : ¬ p 1 5 := fun t => c2990 h t _x24 _x25 _x26 _x27
  have h3 : ¬ p 3 7 := fun t => c3012 h t _x13 _x24 _x25 _x26 _x27
  have h4 : p 0 3 := Classical.byContradiction (fun t => c1255 h h1 t h3 _x13 h2 h0)
  have h5 : ¬ p 1 2 := fun t => c2942 h t _x24 _x25 _x26 _x27
  have h6 : ¬ p 0 6 := fun t => c1976 h t h4 _x20 _x27 _x25 _x24
  have h7 : ¬ p 0 7 := fun t => c1974 h t h4 _x20 _x26 _x24 _x25
  have h8 : p 2 6 := Classical.byContradiction (fun t => c773 h h6 h1 h0 h2 h5 t)
  have h9 : p 2 5 := Classical.byContradiction (fun t => c895 h h7 h1 h0 t h5 _x13)
  have h10 : p 1 3 := Classical.byContradiction (fun t => c1277 h h7 h1 h0 h2 t h3)
  have h11 : p 2 7 := Classical.byContradiction (fun t => c893 h h7 h1 h0 h2 h5 t)
  have h12 : ¬ p 1 4 := fun t => c2112 h t h10 _x20 h9 h8 _x24
  have h13 : ¬ p 3 6 := fun t => c2614 h h11 h9 _x20 t _x24 _x25
  exact c2907 h h1 h3 h8 h10 h13 h2 h12 h11 h6 _x26
theorem c3014 (_x7 : ¬ p 0 7) (_x16 : p 2 5) (_x1 : p 0 1) (_x20 : ¬ p 3 5) (_x22 : ¬ p 3 7) (_x4 : ¬ p 0 4) (_x11 : ¬ p 1 5) (_x8 : ¬ p 1 2) (_x25 : p 4 7) (_x27 : p 5 7) : False := by
  have h0 : p 0 2 := Classical.byContradiction (fun t => c533 h _x7 t _x8 _x11 _x20 _x22)
  have h1 : p 1 4 := Classical.byContradiction (fun t => c1265 h _x7 _x4 t _x11 _x20 _x22)
  exact c816 h h0 _x1 h1 _x25 _x27 _x16
theorem c3016 (_x7 : ¬ p 0 7) (_x20 : ¬ p 3 5) (_x22 : ¬ p 3 7) (_x4 : ¬ p 0 4) (_x13 : ¬ p 1 7) (_x11 : ¬ p 1 5) (_x8 : ¬ p 1 2) (_x23 : ¬ p 4 5) (_x25 : p 4 7) (_x27 : p 5 7) : False := by
  have h0 : p 0 1 := Classical.byContradiction (fun t => c1215 h _x4 t _x13 _x22 _x20 _x23)
  have h1 : p 2 5 := Classical.byContradiction (fun t => c895 h _x7 _x4 _x23 t _x8 _x13)
  exact c3014 h _x7 h1 h0 _x20 _x22 _x4 _x11 _x8 _x25 _x27
theorem c3018 (_x13 : ¬ p 1 7) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 1 5 := fun t => c2990 h t _x24 _x25 _x26 _x27
  have h1 : ¬ p 1 2 := fun t => c2942 h t _x24 _x25 _x26 _x27
  have h2 : ¬ p 4 5 := fun t => c2875 h t _x24 _x27 _x26 _x25
  have h3 : ¬ p 0 4 := fun t => c3005 h t _x13 _x24 _x25 _x26 _x27
  have h4 : ¬ p 3 7 := fun t => c3012 h t _x13 _x24 _x25 _x26 _x27
  have h5 : p 0 3 := Classical.byContradiction (fun t => c1255 h h3 t h4 _x13 h0 h2)
  have h6 : ¬ p 3 5 := fun t => c3013 h t _x13 _x24 _x25 _x26 _x27
  have h7 : p 2 4 := Classical.byContradiction (fun t => c2177 h _x13 h1 t h2 h6 h4)
  have h8 : p 0 7 := Classical.byContradiction (fun t => c3016 h t h6 h4 h3 _x13 h0 h1 h2 _x25 _x27)
  have h9 : ¬ p 3 4 := fun t => c1970 h h8 h5 t _x24 _x26 _x27
  have h10 : ¬ p 0 2 := fun t => c1898 h h8 t h7 _x24 _x26 _x27
  exact c57 h h3 h10 h1 h0 h6 h9
theorem c3019 (_x2 : ¬ p 0 2) (_x20 : ¬ p 3 5) (_x4 : ¬ p 0 4) (_x13 : p 1 7) (_x11 : ¬ p 1 5) (_x8 : ¬ p 1 2) (_x23 : ¬ p 4 5) (_x24 : p 4 6) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 1 3 := Classical.byContradiction (fun t => c51 h _x4 _x2 _x8 t _x20 _x23)
  have h1 : p 3 4 := Classical.byContradiction (fun t => c57 h _x4 _x2 _x8 _x11 _x20 t)
  exact c2498 h _x13 h0 h1 _x24 _x26 _x27
theorem c3020 (_x7 : p 0 7) (_x20 : ¬ p 3 5) (_x4 : ¬ p 0 4) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 5 := fun t => c2875 h t _x24 _x27 _x26 _x25
  have h1 : ¬ p 1 2 := fun t => c2942 h t _x24 _x25 _x26 _x27
  have h2 : ¬ p 1 5 := fun t => c2990 h t _x24 _x25 _x26 _x27
  have h3 : p 1 7 := Classical.byContradiction (fun t => c3018 h t _x24 _x25 _x26 _x27)
  have h4 : p 0 2 := Classical.byContradiction (fun t => c3019 h t _x20 _x4 h3 h2 h1 h0 _x24 _x26 _x27)
  have h5 : ¬ p 2 5 := fun t => c1902 h _x7 h4 t _x26 _x24 _x25
  have h6 : ¬ p 2 4 := fun t => c1898 h _x7 h4 t _x24 _x26 _x27
  have h7 : p 0 3 := Classical.byContradiction (fun t => c105 h _x4 t _x20 h2 h1 h6)
  have h8 : ¬ p 3 4 := fun t => c1970 h _x7 h7 t _x24 _x26 _x27
  have h9 : p 0 1 := Classical.byContradiction (fun t => c9 h _x4 t h1 h5 _x20 h8)
  have h10 : ¬ p 0 5 := fun t => c1460 h t h9 h3 _x25 _x24 _x26
  have h11 : ¬ p 2 6 := fun t => c936 h h4 h9 h3 _x25 _x24 t
  have h12 : ¬ p 3 6 := fun t => c1392 h h7 h9 h3 _x27 _x26 t
  exact c1603 h h10 _x4 h6 h11 h12 _x20
theorem c3021 (_x20 : ¬ p 3 5) (_x22 : ¬ p 3 7) (_x4 : ¬ p 0 4) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 1 7 := Classical.byContradiction (fun t => c3018 h t _x24 _x25 _x26 _x27)
  have h1 : ¬ p 1 5 := fun t => c2990 h t _x24 _x25 _x26 _x27
  have h2 : ¬ p 1 2 := fun t => c2942 h t _x24 _x25 _x26 _x27
  have h3 : ¬ p 4 5 := fun t => c2875 h t _x24 _x27 _x26 _x25
  have h4 : p 0 2 := Classical.byContradiction (fun t => c3019 h t _x20 _x4 h0 h1 h2 h3 _x24 _x26 _x27)
  have h5 : ¬ p 0 7 := fun t => c3020 h t _x20 _x4 _x24 _x25 _x26 _x27
  have h6 : p 1 3 := Classical.byContradiction (fun t => c1277 h h5 _x4 h3 h1 t _x22)
  have h7 : p 2 7 := Classical.byContradiction (fun t => c893 h h5 _x4 h3 h1 h2 t)
  have h8 : p 1 4 := Classical.byContradiction (fun t => c1265 h h5 _x4 t h1 _x20 _x22)
  have h9 : ¬ p 3 4 := fun t => c2498 h h0 h6 t _x24 _x26 _x27
  have h10 : ¬ p 0 6 := fun t => c952 h t h4 h7 h0 h8 _x24
  have h11 : ¬ p 2 5 := fun t => c2462 h h0 h8 _x24 _x26 t h7
  have h12 : ¬ p 3 6 := fun t => c2512 h h8 h6 t _x26 _x27 _x25
  have h13 : ¬ p 0 3 := fun t => c324 h t h4 h7 _x25 h8 h6
  have h14 : p 2 6 := Classical.byContradiction (fun t => c1577 h h10 h13 h9 h3 h11 t)
  exact c2887 h h9 h11 h0 h1 h14 h12 h10 h3 _x24 _x25
theorem c3022 (_x22 : ¬ p 3 7) (_x4 : ¬ p 0 4) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 1 7 := Classical.byContradiction (fun t => c3018 h t _x24 _x25 _x26 _x27)
  have h1 : ¬ p 1 5 := fun t => c2990 h t _x24 _x25 _x26 _x27
  have h2 : ¬ p 1 2 := fun t => c2942 h t _x24 _x25 _x26 _x27
  have h3 : ¬ p 4 5 := fun t => c2875 h t _x24 _x27 _x26 _x25
  have h4 : p 3 5 := Classical.byContradiction (fun t => c3021 h t _x22 _x4 _x24 _x25 _x26 _x27)
  have h5 : ¬ p 1 3 := fun t => c2502 h h0 t h4 _x26 _x24 _x25
  have h6 : p 0 7 := Classical.byContradiction (fun t => c1277 h t _x4 h3 h1 h5 _x22)
  have h7 : ¬ p 0 3 := fun t => c1974 h h6 t h4 _x26 _x24 _x25
  have h8 : p 2 3 := Classical.byContradiction (fun t => c95 h _x4 h7 t h2 h1 h3)
  have h9 : ¬ p 2 7 := fun t => c2574 h t h8 h4 _x26 _x24 _x25
  have h10 : ¬ p 2 6 := fun t => c2576 h t h8 h4 _x27 _x25 _x24
  have h11 : p 3 4 := Classical.byContradiction (fun t => c2197 h h1 h2 h9 _x22 t h3)
  have h12 : p 0 6 := Classical.byContradiction (fun t => c773 h t _x4 h3 h1 h2 h10)
  exact c2034 h h6 h12 _x24 h11 h4 _x27
theorem c3025 (_x18 : p 2 7) (_x9 : ¬ p 1 3) (_x20 : p 3 5) (_x22 : p 3 7) (_x4 : ¬ p 0 4) (_x11 : ¬ p 1 5) (_x8 : ¬ p 1 2) (_x23 : ¬ p 4 5) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) : False := by
  have h0 : ¬ p 2 4 := fun t => c2606 h _x18 t _x24 _x26 _x20 _x22
  have h1 : ¬ p 2 3 := fun t => c2574 h _x18 t _x20 _x26 _x24 _x25
  have h2 : p 0 3 := Classical.byContradiction (fun t => c95 h _x4 t h1 _x8 _x11 _x23)
  have h3 : p 0 5 := Classical.byContradiction (fun t => c115 h t _x4 h0 h1 _x9 _x11)
  exact c1988 h h3 h2 _x22 _x25 _x24 _x26
theorem c3026 (_x9 : ¬ p 1 3) (_x20 : p 3 5) (_x26 : p 5 6) (_x22 : p 3 7) (_x4 : ¬ p 0 4) (_x11 : ¬ p 1 5) (_x8 : ¬ p 1 2) (_x23 : ¬ p 4 5) (_x24 : p 4 6) (_x25 : p 4 7) : False := by
  have h0 : ¬ p 2 7 := fun t => c3025 h t _x9 _x20 _x22 _x4 _x11 _x8 _x23 _x24 _x25 _x26
  have h1 : p 0 7 := Classical.byContradiction (fun t => c893 h t _x4 _x23 _x11 _x8 h0)
  have h2 : ¬ p 0 3 := fun t => c1974 h h1 t _x20 _x26 _x24 _x25
  have h3 : p 2 3 := Classical.byContradiction (fun t => c95 h _x4 h2 t _x8 _x11 _x23)
  have h4 : p 2 5 := Classical.byContradiction (fun t => c87 h _x4 h2 _x9 _x8 t _x23)
  exact c2588 h h4 h3 _x22 _x25 _x24 _x26
theorem c3027 (_x20 : p 3 5) (_x22 : p 3 7) (_x4 : ¬ p 0 4) (_x13 : p 1 7) (_x11 : ¬ p 1 5) (_x8 : ¬ p 1 2) (_x23 : ¬ p 4 5) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) : False := by
  have h0 : ¬ p 1 3 := fun t => c2502 h _x13 t _x20 _x26 _x24 _x25
  exact c3026 h h0 _x20 _x26 _x22 _x4 _x11 _x8 _x23 _x24 _x25
theorem c3028 (_x15 : p 2 4) (_x4 : ¬ p 0 4) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 5 := fun t => c2875 h t _x24 _x27 _x26 _x25
  have h1 : ¬ p 1 2 := fun t => c2942 h t _x24 _x25 _x26 _x27
  have h2 : ¬ p 1 5 := fun t => c2990 h t _x24 _x25 _x26 _x27
  have h3 : p 1 7 := Classical.byContradiction (fun t => c3018 h t _x24 _x25 _x26 _x27)
  have h4 : p 3 7 := Classical.byContradiction (fun t => c3022 h t _x4 _x24 _x25 _x26 _x27)
  have h5 : ¬ p 3 5 := fun t => c3027 h t h4 _x4 h3 h2 h1 h0 _x24 _x25 _x26
  have h6 : p 0 2 := Classical.byContradiction (fun t => c3019 h t h5 _x4 h3 h2 h1 h0 _x24 _x26 _x27)
  have h7 : ¬ p 0 7 := fun t => c3020 h t h5 _x4 _x24 _x25 _x26 _x27
  have h8 : p 2 7 := Classical.byContradiction (fun t => c893 h h7 _x4 h0 h2 h1 t)
  have h9 : ¬ p 0 5 := fun t => c1916 h t h6 h8 _x25 _x24 _x26
  have h10 : ¬ p 2 3 := fun t => c2592 h _x15 t h4 _x27 _x26 _x24
  have h11 : ¬ p 0 6 := fun t => c1900 h t h6 _x15 _x25 _x27 _x26
  have h12 : p 0 1 := Classical.byContradiction (fun t => c3 h _x4 t h1 h10 h5 h0)
  have h13 : p 0 3 := Classical.byContradiction (fun t => c95 h _x4 t h10 h1 h2 h0)
  have h14 : p 1 6 := Classical.byContradiction (fun t => c479 h h11 h9 h5 h10 h1 t)
  exact c1384 h h13 h12 h14 _x26 _x27 h4
theorem c3029 (_x4 : ¬ p 0 4) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 1 7 := Classical.byContradiction (fun t => c3018 h t _x24 _x25 _x26 _x27)
  have h1 : ¬ p 1 5 := fun t => c2990 h t _x24 _x25 _x26 _x27
  have h2 : ¬ p 1 2 := fun t => c2942 h t _x24 _x25 _x26 _x27
  have h3 : ¬ p 4 5 := fun t => c2875 h t _x24 _x27 _x26 _x25
  have h4 : p 3 7 := Classical.byContradiction (fun t => c3022 h t _x4 _x24 _x25 _x26 _x27)
  have h5 : ¬ p 3 5 := fun t => c3027 h t h4 _x4 h0 h1 h2 h3 _x24 _x25 _x26
  have h6 : p 0 2 := Classical.byContradiction (fun t => c3019 h t h5 _x4 h0 h1 h2 h3 _x24 _x26 _x27)
  have h7 : ¬ p 0 7 := fun t => c3020 h t h5 _x4 _x24 _x25 _x26 _x27
  have h8 : p 2 7 := Classical.byContradiction (fun t => c893 h h7 _x4 h3 h1 h2 t)
  have h9 : ¬ p 0 5 := fun t => c1916 h t h6 h8 _x25 _x24 _x26
  have h10 : ¬ p 2 4 := fun t => c3028 h t _x4 _x24 _x25 _x26 _x27
  have h11 : p 0 3 := Classical.byContradiction (fun t => c105 h _x4 t h5 h1 h2 h10)
  have h12 : p 1 3 := Classical.byContradiction (fun t => c113 h h9 _x4 h10 h2 t h5)
  have h13 : ¬ p 2 5 := fun t => c556 h h11 h6 t _x27 h0 h12
  have h14 : ¬ p 1 4 := fun t => c324 h h11 h6 h8 _x25 t h12
  have h15 : ¬ p 0 6 := fun t => c1396 h t h11 h12 h0 _x27 _x26
  have h16 : ¬ p 2 6 := fun t => c1840 h h11 h6 t _x26 _x27 h4
  exact c761 h h15 _x4 h14 h1 h13 h16
theorem c3030 (_x2 : p 0 2) (_x3 : ¬ p 0 3) (_x20 : ¬ p 3 5) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 1 2 := fun t => c2942 h t _x24 _x25 _x26 _x27
  have h1 : ¬ p 4 5 := fun t => c2875 h t _x24 _x27 _x26 _x25
  have h2 : p 1 7 := Classical.byContradiction (fun t => c3018 h t _x24 _x25 _x26 _x27)
  have h3 : p 0 4 := Classical.byContradiction (fun t => c3029 h t _x24 _x25 _x26 _x27)
  have h4 : ¬ p 0 1 := fun t => c1464 h h3 t h2 _x27 _x26 _x24
  have h5 : p 2 4 := Classical.byContradiction (fun t => c7 h _x3 h4 h0 t h1 _x20)
  have h6 : ¬ p 1 5 := fun t => c2990 h t _x24 _x25 _x26 _x27
  have h7 : ¬ p 2 6 := fun t => c1912 h h3 _x2 t _x26 _x27 _x25
  have h8 : ¬ p 0 6 := fun t => c1900 h t _x2 h5 _x25 _x27 _x26
  exact c461 h h8 _x3 _x20 h6 h0 h7
theorem c3031 (_x22 : p 3 7) (_x20 : ¬ p 3 5) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 4 := Classical.byContradiction (fun t => c3029 h t _x24 _x25 _x26 _x27)
  have h1 : p 1 7 := Classical.byContradiction (fun t => c3018 h t _x24 _x25 _x26 _x27)
  have h2 : ¬ p 1 5 := fun t => c2990 h t _x24 _x25 _x26 _x27
  have h3 : ¬ p 1 2 := fun t => c2942 h t _x24 _x25 _x26 _x27
  have h4 : ¬ p 4 5 := fun t => c2875 h t _x24 _x27 _x26 _x25
  have h5 : ¬ p 0 3 := fun t => c1992 h h0 t _x22 _x27 _x26 _x24
  have h6 : ¬ p 0 2 := fun t => c3030 h t h5 _x20 _x24 _x25 _x26 _x27
  have h7 : p 3 4 := Classical.byContradiction (fun t => c59 h h5 h6 h3 h2 h4 t)
  have h8 : p 1 4 := Classical.byContradiction (fun t => c55 h h5 h6 h3 t h4 _x20)
  have h9 : ¬ p 0 6 := fun t => c1996 h t h0 h7 _x22 _x27 _x26
  have h10 : ¬ p 3 6 := fun t => c2522 h h1 h8 h7 t _x26 _x27
  exact c413 h h9 h6 h3 h2 _x20 h10
theorem c3032 (_x3 : ¬ p 0 3) (_x20 : ¬ p 3 5) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 3 7 := fun t => c3031 h t _x20 _x24 _x25 _x26 _x27
  have h1 : p 1 7 := Classical.byContradiction (fun t => c3018 h t _x24 _x25 _x26 _x27)
  have h2 : p 0 4 := Classical.byContradiction (fun t => c3029 h t _x24 _x25 _x26 _x27)
  have h3 : ¬ p 0 1 := fun t => c1464 h h2 t h1 _x27 _x26 _x24
  have h4 : ¬ p 1 5 := fun t => c2990 h t _x24 _x25 _x26 _x27
  have h5 : ¬ p 1 2 := fun t => c2942 h t _x24 _x25 _x26 _x27
  have h6 : ¬ p 4 5 := fun t => c2875 h t _x24 _x27 _x26 _x25
  have h7 : p 2 4 := Classical.byContradiction (fun t => c7 h _x3 h3 h5 t h6 _x20)
  have h8 : ¬ p 0 2 := fun t => c3030 h t _x3 _x20 _x24 _x25 _x26 _x27
  have h9 : ¬ p 0 6 := fun t => c2997 h t h7 _x20 h0 h3 h2 h4 _x25 _x26 _x27
  have h10 : p 0 7 := Classical.byContradiction (fun t => c533 h t h8 h5 h4 _x20 h0)
  have h11 : p 2 6 := Classical.byContradiction (fun t => c461 h h9 _x3 _x20 h4 h5 t)
  exact c1922 h h10 h2 h7 h11 _x26 _x27
theorem c3033 (_x6 : ¬ p 0 6) (_x21 : ¬ p 3 6) (_x22 : ¬ p 3 7) (_x20 : ¬ p 3 5) (_x1 : ¬ p 0 1) (_x4 : p 0 4) (_x11 : ¬ p 1 5) (_x8 : ¬ p 1 2) (_x24 : p 4 6) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 2 := Classical.byContradiction (fun t => c413 h _x6 t _x8 _x11 _x20 _x21)
  have h1 : p 2 7 := Classical.byContradiction (fun t => c603 h _x6 _x1 _x8 t _x22 _x21)
  exact c1920 h _x4 h0 h1 _x27 _x26 _x24
theorem c3034 (_x20 : ¬ p 3 5) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 1 7 := Classical.byContradiction (fun t => c3018 h t _x24 _x25 _x26 _x27)
  have h1 : p 0 4 := Classical.byContradiction (fun t => c3029 h t _x24 _x25 _x26 _x27)
  have h2 : ¬ p 0 1 := fun t => c1464 h h1 t h0 _x27 _x26 _x24
  have h3 : ¬ p 1 5 := fun t => c2990 h t _x24 _x25 _x26 _x27
  have h4 : ¬ p 1 2 := fun t => c2942 h t _x24 _x25 _x26 _x27
  have h5 : ¬ p 4 5 := fun t => c2875 h t _x24 _x27 _x26 _x25
  have h6 : ¬ p 3 7 := fun t => c3031 h t _x20 _x24 _x25 _x26 _x27
  have h7 : p 0 3 := Classical.byContradiction (fun t => c3032 h t _x20 _x24 _x25 _x26 _x27)
  have h8 : ¬ p 3 6 := fun t => c1984 h h1 h7 t _x26 _x27 _x25
  have h9 : p 0 6 := Classical.byContradiction (fun t => c3033 h t h8 h6 _x20 h2 h1 h3 h4 _x24 _x26 _x27)
  have h10 : ¬ p 1 4 := fun t => c1468 h h9 h1 t h0 _x27 _x26
  have h11 : ¬ p 1 3 := fun t => c1396 h h9 h7 t h0 _x27 _x26
  have h12 : ¬ p 2 4 := fun t => c2997 h h9 t _x20 h6 h2 h1 h3 _x25 _x26 _x27
  have h13 : p 2 7 := Classical.byContradiction (fun t => c2199 h h10 h4 t h6 _x20 h5)
  have h14 : p 0 2 := Classical.byContradiction (fun t => c23 h t h2 h11 _x20 h5 h12)
  exact c1920 h h1 h14 h13 _x27 _x26 _x24
theorem c3035 (_x3 : p 0 3) (_x22 : ¬ p 3 7) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 1 7 := Classical.byContradiction (fun t => c3018 h t _x24 _x25 _x26 _x27)
  have h1 : p 3 5 := Classical.byContradiction (fun t => c3034 h t _x24 _x25 _x26 _x27)
  have h2 : ¬ p 1 3 := fun t => c2502 h h0 t h1 _x26 _x24 _x25
  have h3 : p 0 4 := Classical.byContradiction (fun t => c3029 h t _x24 _x25 _x26 _x27)
  have h4 : ¬ p 0 1 := fun t => c1464 h h3 t h0 _x27 _x26 _x24
  have h5 : ¬ p 1 2 := fun t => c2942 h t _x24 _x25 _x26 _x27
  have h6 : ¬ p 4 5 := fun t => c2875 h t _x24 _x27 _x26 _x25
  have h7 : ¬ p 3 6 := fun t => c1984 h h3 _x3 t _x26 _x27 _x25
  have h8 : ¬ p 1 4 := fun t => c1252 h h3 _x3 h1 _x27 h0 t
  have h9 : ¬ p 0 6 := fun t => c1976 h t _x3 h1 _x27 _x25 _x24
  have h10 : ¬ p 0 7 := fun t => c1974 h t _x3 h1 _x26 _x24 _x25
  have h11 : p 2 7 := Classical.byContradiction (fun t => c603 h h9 h4 h5 t _x22 h7)
  have h12 : p 0 5 := Classical.byContradiction (fun t => c1173 h h9 t h6 h8 h2 h7)
  have h13 : p 2 6 := Classical.byContradiction (fun t => c601 h h10 h4 h5 t h7 _x22)
  exact c1938 h h12 h3 _x25 h11 h13 _x26
theorem c3036 (_x21 : ¬ p 3 6) (_x6 : ¬ p 0 6) (_x3 : ¬ p 0 3) (_x22 : ¬ p 3 7) (_x9 : ¬ p 1 3) (_x20 : p 3 5) (_x1 : ¬ p 0 1) (_x4 : p 0 4) (_x11 : ¬ p 1 5) (_x8 : ¬ p 1 2) (_x23 : ¬ p 4 5) (_x24 : p 4 6) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 2 7 := Classical.byContradiction (fun t => c603 h _x6 _x1 _x8 t _x22 _x21)
  have h1 : p 3 4 := Classical.byContradiction (fun t => c1085 h _x6 _x1 _x11 _x23 t _x21)
  have h2 : ¬ p 0 2 := fun t => c1920 h _x4 t h0 _x27 _x26 _x24
  have h3 : ¬ p 2 6 := fun t => c2634 h h0 t _x24 h1 _x20 _x27
  have h4 : p 2 4 := Classical.byContradiction (fun t => c75 h _x3 h2 t _x23 _x11 _x9)
  have h5 : p 2 5 := Classical.byContradiction (fun t => c429 h _x6 h2 t _x11 _x9 _x21)
  exact c2764 h h5 h3 _x27 _x8 _x21 h4 _x4 h1 _x6 _x22 _x24 _x26
theorem c3037 (_x6 : ¬ p 0 6) (_x22 : ¬ p 3 7) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 3 := fun t => c3035 h t _x22 _x24 _x25 _x26 _x27
  have h1 : p 1 7 := Classical.byContradiction (fun t => c3018 h t _x24 _x25 _x26 _x27)
  have h2 : p 3 5 := Classical.byContradiction (fun t => c3034 h t _x24 _x25 _x26 _x27)
  have h3 : ¬ p 1 3 := fun t => c2502 h h1 t h2 _x26 _x24 _x25
  have h4 : p 0 4 := Classical.byContradiction (fun t => c3029 h t _x24 _x25 _x26 _x27)
  have h5 : ¬ p 0 1 := fun t => c1464 h h4 t h1 _x27 _x26 _x24
  have h6 : ¬ p 1 5 := fun t => c2990 h t _x24 _x25 _x26 _x27
  have h7 : ¬ p 1 2 := fun t => c2942 h t _x24 _x25 _x26 _x27
  have h8 : ¬ p 4 5 := fun t => c2875 h t _x24 _x27 _x26 _x25
  have h9 : p 3 6 := Classical.byContradiction (fun t => c3036 h t _x6 h0 _x22 h3 h2 h5 h4 h6 h7 h8 _x24 _x26 _x27)
  have h10 : ¬ p 0 7 := fun t => c2002 h t h4 _x24 h9 h2 _x27
  have h11 : ¬ p 1 4 := fun t => c2530 h h1 t _x24 h9 h2 _x27
  have h12 : p 0 5 := Classical.byContradiction (fun t => c1293 h h10 t h8 h11 h3 _x22)
  have h13 : p 3 4 := Classical.byContradiction (fun t => c1205 h h10 h5 h6 h8 t _x22)
  have h14 : p 2 6 := Classical.byContradiction (fun t => c665 h h10 _x6 t h7 h3 _x22)
  have h15 : p 2 5 := Classical.byContradiction (fun t => c2901 h t h0 h14 h3 h9 h6 h11 h8 _x25 _x26 _x27)
  exact c1612 h h12 h4 h13 h9 h14 h15
theorem c3038 (_x17 : p 2 6) (_x10 : ¬ p 1 4) (_x6 : p 0 6) (_x3 : ¬ p 0 3) (_x20 : p 3 5) (_x1 : ¬ p 0 1) (_x4 : p 0 4) (_x23 : ¬ p 4 5) (_x24 : p 4 6) (_x25 : p 4 7) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 2 3 := fun t => c2576 h _x17 t _x20 _x27 _x25 _x24
  have h1 : ¬ p 2 5 := fun t => c1940 h _x6 _x4 _x25 _x27 t _x17
  exact c33 h _x3 _x1 _x10 _x23 h1 h0
theorem c3039 (_x22 : ¬ p 3 7) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 1 7 := Classical.byContradiction (fun t => c3018 h t _x24 _x25 _x26 _x27)
  have h1 : p 3 5 := Classical.byContradiction (fun t => c3034 h t _x24 _x25 _x26 _x27)
  have h2 : ¬ p 1 3 := fun t => c2502 h h0 t h1 _x26 _x24 _x25
  have h3 : p 0 4 := Classical.byContradiction (fun t => c3029 h t _x24 _x25 _x26 _x27)
  have h4 : ¬ p 0 1 := fun t => c1464 h h3 t h0 _x27 _x26 _x24
  have h5 : ¬ p 1 5 := fun t => c2990 h t _x24 _x25 _x26 _x27
  have h6 : ¬ p 1 2 := fun t => c2942 h t _x24 _x25 _x26 _x27
  have h7 : ¬ p 4 5 := fun t => c2875 h t _x24 _x27 _x26 _x25
  have h8 : ¬ p 0 3 := fun t => c3035 h t _x22 _x24 _x25 _x26 _x27
  have h9 : p 0 6 := Classical.byContradiction (fun t => c3037 h t _x22 _x24 _x25 _x26 _x27)
  have h10 : ¬ p 3 6 := fun t => c2012 h h9 h3 _x25 _x27 h1 t
  have h11 : ¬ p 1 4 := fun t => c1468 h h9 h3 t h0 _x27 _x26
  have h12 : ¬ p 2 6 := fun t => c3038 h t h11 h9 h8 h1 h4 h3 h7 _x24 _x25 _x27
  have h13 : p 2 5 := Classical.byContradiction (fun t => c387 h h8 h4 h5 t h12 h10)
  have h14 : p 2 4 := Classical.byContradiction (fun t => c2117 h h5 h2 h10 h12 t h7)
  have h15 : p 0 7 := Classical.byContradiction (fun t => c601 h t h4 h6 h12 h10 _x22)
  exact c1966 h h15 h9 _x26 h13 h14 _x25
theorem c3040 (_x17 : ¬ p 2 6) (_x3 : ¬ p 0 3) (_x22 : p 3 7) (_x20 : p 3 5) (_x4 : p 0 4) (_x13 : p 1 7) (_x8 : ¬ p 1 2) (_x23 : ¬ p 4 5) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) : False := by
  have h0 : ¬ p 1 4 := fun t => c2534 h _x13 t _x24 _x26 _x20 _x22
  have h1 : ¬ p 0 6 := fun t => c2008 h t _x4 _x25 _x22 _x20 _x26
  have h2 : ¬ p 0 7 := fun t => c2006 h t _x4 _x24 _x26 _x20 _x22
  have h3 : ¬ p 1 3 := fun t => c2502 h _x13 t _x20 _x26 _x24 _x25
  have h4 : p 2 4 := Classical.byContradiction (fun t => c209 h h1 _x3 h3 h0 t _x17)
  have h5 : p 0 5 := Classical.byContradiction (fun t => c789 h h1 t _x23 h0 _x8 _x17)
  have h6 : ¬ p 2 7 := fun t => c2606 h t h4 _x24 _x26 _x20 _x22
  have h7 : ¬ p 3 6 := fun t => c2010 h h5 _x4 _x25 _x22 t _x26
  have h8 : ¬ p 1 6 := fun t => c1482 h h5 _x4 _x25 _x13 t _x26
  exact c653 h h2 _x3 h7 h8 _x8 h6
theorem c3041 (_x24 : p 4 6) (_x25 : p 4 7) (_x27 : p 5 7) (_x26 : p 5 6) : False := by
  have h0 : ¬ p 4 5 := fun t => c2875 h t _x24 _x27 _x26 _x25
  have h1 : ¬ p 1 2 := fun t => c2942 h t _x24 _x25 _x26 _x27
  have h2 : ¬ p 1 5 := fun t => c2990 h t _x24 _x25 _x26 _x27
  have h3 : p 1 7 := Classical.byContradiction (fun t => c3018 h t _x24 _x25 _x26 _x27)
  have h4 : p 0 4 := Classical.byContradiction (fun t => c3029 h t _x24 _x25 _x26 _x27)
  have h5 : ¬ p 0 1 := fun t => c1464 h h4 t h3 _x27 _x26 _x24
  have h6 : p 3 5 := Classical.byContradiction (fun t => c3034 h t _x24 _x25 _x26 _x27)
  have h7 : p 3 7 := Classical.byContradiction (fun t => c3039 h t _x24 _x25 _x26 _x27)
  have h8 : ¬ p 0 3 := fun t => c1992 h h4 t h7 _x27 _x26 _x24
  have h9 : p 2 6 := Classical.byContradiction (fun t => c3040 h t h8 h7 h6 h4 h3 h1 h0 _x24 _x25 _x26)
  have h10 : ¬ p 2 3 := fun t => c2576 h h9 t h6 _x27 _x25 _x24
  have h11 : ¬ p 2 4 := fun t => c2608 h h9 t _x25 h7 h6 _x26
  exact c45 h h8 h5 h2 h0 h11 h10
theorem c3042 (_x17 : p 2 6) (_x23 : ¬ p 4 5) (_x13 : p 1 7) (_x3 : ¬ p 0 3) (_x22 : p 3 7) (_x20 : p 3 5) (_x4 : p 0 4) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 6 := fun t => c2008 h t _x4 _x25 _x22 _x20 _x26
  have h1 : ¬ p 4 6 := fun t => c3041 h t _x25 _x27 _x26
  have h2 : ¬ p 1 2 := fun t => c2366 h _x13 t _x17 _x26 _x20 _x22
  have h3 : ¬ p 0 2 := fun t => c1912 h _x4 t _x17 _x26 _x27 _x25
  have h4 : ¬ p 2 4 := fun t => c2608 h _x17 t _x25 _x22 _x20 _x26
  have h5 : p 1 5 := Classical.byContradiction (fun t => c725 h h0 h3 h2 t _x23 h1)
  have h6 : ¬ p 0 1 := fun t => c1204 h _x4 t h5 _x20 _x22 _x25
  have h7 : p 2 5 := Classical.byContradiction (fun t => c677 h h0 h6 h2 t _x23 h1)
  have h8 : p 3 6 := Classical.byContradiction (fun t => c127 h _x3 h6 h2 h4 h1 t)
  exact c2398 h _x13 h5 h7 _x17 h8 _x22
theorem c3043 (_x9 : p 1 3) (_x8 : ¬ p 1 2) (_x17 : ¬ p 2 6) (_x23 : ¬ p 4 5) (_x13 : p 1 7) (_x20 : p 3 5) (_x4 : p 0 4) (_x24 : ¬ p 4 6) (_x25 : p 4 7) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 1 := fun t => c1184 h _x4 t _x9 _x20 _x27 _x25
  have h1 : ¬ p 0 5 := fun t => c1282 h t _x4 _x25 _x13 _x9 _x20
  exact c681 h h1 h0 _x8 _x17 _x24 _x23
theorem c3044 (_x8 : ¬ p 1 2) (_x17 : ¬ p 2 6) (_x23 : ¬ p 4 5) (_x13 : p 1 7) (_x3 : ¬ p 0 3) (_x6 : ¬ p 0 6) (_x22 : p 3 7) (_x20 : p 3 5) (_x4 : p 0 4) (_x24 : ¬ p 4 6) (_x25 : p 4 7) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 1 3 := fun t => c3043 h t _x8 _x17 _x23 _x13 _x20 _x4 _x24 _x25 _x27
  have h1 : p 2 4 := Classical.byContradiction (fun t => c205 h _x6 _x3 h0 _x8 t _x24)
  have h2 : p 1 5 := Classical.byContradiction (fun t => c1109 h _x6 _x3 h0 t _x23 _x24)
  have h3 : ¬ p 2 3 := fun t => c2274 h _x13 h2 _x20 t h1 _x25
  have h4 : p 1 4 := Classical.byContradiction (fun t => c213 h _x6 _x3 h3 _x8 t _x24)
  have h5 : p 2 5 := Classical.byContradiction (fun t => c1565 h _x6 _x3 h3 t _x23 _x24)
  exact c2250 h _x13 h4 h1 h5 _x20 _x22
theorem c3045 (_x15 : p 2 4) (_x8 : p 1 2) (_x23 : ¬ p 4 5) (_x13 : p 1 7) (_x3 : ¬ p 0 3) (_x20 : p 3 5) (_x4 : p 0 4) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 6 := fun t => c3041 h t _x25 _x27 _x26
  have h1 : ¬ p 1 6 := fun t => c2428 h t _x8 _x15 _x25 _x27 _x26
  have h2 : ¬ p 0 5 := fun t => c888 h t _x4 _x15 _x8 _x13 _x27
  have h3 : ¬ p 1 3 := fun t => c2184 h t _x8 _x15 _x25 _x27 _x20
  exact c1113 h h2 _x3 h3 h1 h0 _x23
theorem c3046 (_x9 : ¬ p 1 3) (_x15 : ¬ p 2 4) (_x17 : ¬ p 2 6) (_x23 : ¬ p 4 5) (_x13 : p 1 7) (_x3 : ¬ p 0 3) (_x22 : p 3 7) (_x20 : p 3 5) (_x4 : p 0 4) (_x24 : ¬ p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) : False := by
  have h0 : ¬ p 0 6 := fun t => c2008 h t _x4 _x25 _x22 _x20 _x26
  have h1 : p 1 5 := Classical.byContradiction (fun t => c1109 h h0 _x3 _x9 t _x23 _x24)
  have h2 : p 1 4 := Classical.byContradiction (fun t => c209 h h0 _x3 _x9 t _x15 _x17)
  have h3 : ¬ p 0 1 := fun t => c1204 h _x4 t h1 _x20 _x22 _x25
  have h4 : ¬ p 3 6 := fun t => c2538 h h1 h2 _x25 _x22 t _x26
  have h5 : ¬ p 0 5 := fun t => c1268 h t _x4 h2 _x13 _x22 _x20
  exact c1065 h h5 h3 _x9 h4 _x24 _x23
theorem c3047 (_x23 : ¬ p 4 5) (_x13 : p 1 7) (_x3 : ¬ p 0 3) (_x22 : p 3 7) (_x20 : p 3 5) (_x4 : p 0 4) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 6 := fun t => c2008 h t _x4 _x25 _x22 _x20 _x26
  have h1 : ¬ p 4 6 := fun t => c3041 h t _x25 _x27 _x26
  have h2 : ¬ p 2 6 := fun t => c3042 h t _x23 _x13 _x3 _x22 _x20 _x4 _x25 _x26 _x27
  have h3 : p 1 2 := Classical.byContradiction (fun t => c3044 h t h2 _x23 _x13 _x3 h0 _x22 _x20 _x4 h1 _x25 _x27)
  have h4 : ¬ p 2 4 := fun t => c3045 h t h3 _x23 _x13 _x3 _x20 _x4 _x25 _x26 _x27
  have h5 : p 1 3 := Classical.byContradiction (fun t => c3046 h t h4 h2 _x23 _x13 _x3 _x22 _x20 _x4 h1 _x25 _x26)
  have h6 : ¬ p 0 1 := fun t => c1184 h _x4 t h5 _x20 _x27 _x25
  have h7 : ¬ p 0 5 := fun t => c1282 h t _x4 _x25 _x13 h5 _x20
  have h8 : p 1 6 := Classical.byContradiction (fun t => c709 h h7 h6 t h2 h4 _x23)
  have h9 : p 2 3 := Classical.byContradiction (fun t => c1569 h h7 _x3 t h2 h1 _x23)
  exact c2356 h h8 h3 h9 _x22 _x27 _x26
theorem c3048 (_x8 : p 1 2) (_x17 : ¬ p 2 6) (_x1 : ¬ p 0 1) (_x23 : p 4 5) (_x13 : p 1 7) (_x3 : ¬ p 0 3) (_x22 : p 3 7) (_x20 : p 3 5) (_x24 : ¬ p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) : False := by
  have h0 : ¬ p 2 4 := fun t => c2178 h _x13 _x8 t _x23 _x20 _x22
  have h1 : ¬ p 2 3 := fun t => c2166 h _x13 _x8 t _x20 _x23 _x25
  have h2 : p 1 6 := Classical.byContradiction (fun t => c165 h _x3 _x1 t _x24 h0 h1)
  have h3 : p 1 4 := Classical.byContradiction (fun t => c153 h _x3 _x1 t _x24 _x17 h1)
  exact c2536 h h2 h3 _x25 _x22 _x20 _x26
theorem c3049 (_x15 : ¬ p 2 4) (_x8 : ¬ p 1 2) (_x1 : ¬ p 0 1) (_x23 : p 4 5) (_x13 : p 1 7) (_x3 : ¬ p 0 3) (_x6 : ¬ p 0 6) (_x24 : ¬ p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) : False := by
  have h0 : p 1 3 := Classical.byContradiction (fun t => c205 h _x6 _x3 t _x8 _x15 _x24)
  have h1 : p 3 6 := Classical.byContradiction (fun t => c127 h _x3 _x1 _x8 _x15 _x24 t)
  exact c2510 h _x13 h0 h1 _x26 _x23 _x25
theorem c3050 (_x9 : p 1 3) (_x15 : p 2 4) (_x12 : ¬ p 1 6) (_x8 : ¬ p 1 2) (_x23 : p 4 5) (_x13 : p 1 7) (_x3 : ¬ p 0 3) (_x20 : p 3 5) (_x4 : p 0 4) (_x25 : p 4 7) (_x26 : p 5 6) : False := by
  have h0 : ¬ p 3 6 := fun t => c2510 h _x13 _x9 t _x26 _x23 _x25
  have h1 : ¬ p 0 7 := fun t => c1280 h t _x4 _x23 _x20 _x9 _x13
  have h2 : ¬ p 2 7 := fun t => c2234 h _x13 _x9 _x20 _x23 _x15 t
  exact c653 h h1 _x3 h0 _x12 _x8 h2
theorem c3051 (_x18 : p 2 7) (_x21 : ¬ p 3 6) (_x9 : ¬ p 1 3) (_x15 : p 2 4) (_x19 : p 3 4) (_x17 : ¬ p 2 6) (_x13 : p 1 7) (_x22 : p 3 7) (_x20 : p 3 5) (_x4 : p 0 4) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 1 5 := fun t => c2276 h _x13 t _x20 _x19 _x15 _x18
  have h1 : ¬ p 0 2 := fun t => c1678 h _x4 t _x18 _x27 _x20 _x19
  have h2 : ¬ p 0 5 := fun t => c1724 h t _x4 _x15 _x18 _x22 _x20
  exact c441 h h2 h1 _x17 _x21 _x9 h0
theorem c3052 (_x21 : ¬ p 3 6) (_x9 : ¬ p 1 3) (_x15 : p 2 4) (_x12 : ¬ p 1 6) (_x19 : p 3 4) (_x8 : ¬ p 1 2) (_x17 : ¬ p 2 6) (_x23 : p 4 5) (_x13 : p 1 7) (_x3 : ¬ p 0 3) (_x6 : ¬ p 0 6) (_x22 : p 3 7) (_x20 : p 3 5) (_x4 : p 0 4) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 2 7 := fun t => c3051 h t _x21 _x9 _x15 _x19 _x17 _x13 _x22 _x20 _x4 _x27
  have h1 : p 0 7 := Classical.byContradiction (fun t => c653 h t _x3 _x21 _x12 _x8 h0)
  have h2 : ¬ p 0 2 := fun t => c1650 h h1 t _x15 _x23 _x20 _x22
  have h3 : ¬ p 1 5 := fun t => c1274 h h1 _x4 _x19 _x20 t _x13
  have h4 : ¬ p 2 5 := fun t => c1722 h h1 _x4 _x15 t _x20 _x22
  exact c429 h _x6 h2 h4 h3 _x9 _x21
theorem c3053 (_x17 : ¬ p 2 6) (_x13 : p 1 7) (_x3 : ¬ p 0 3) (_x22 : p 3 7) (_x20 : p 3 5) (_x4 : p 0 4) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 4 5 := Classical.byContradiction (fun t => c3047 h t _x13 _x3 _x22 _x20 _x4 _x25 _x26 _x27)
  have h1 : ¬ p 0 1 := fun t => c1216 h _x4 t _x13 _x22 _x20 h0
  have h2 : ¬ p 0 6 := fun t => c2008 h t _x4 _x25 _x22 _x20 _x26
  have h3 : ¬ p 4 6 := fun t => c3041 h t _x25 _x27 _x26
  have h4 : ¬ p 1 2 := fun t => c3048 h t _x17 h1 h0 _x13 _x3 _x22 _x20 h3 _x25 _x26
  have h5 : p 3 4 := Classical.byContradiction (fun t => c131 h _x3 h1 h4 _x17 h3 t)
  have h6 : ¬ p 1 6 := fun t => c2568 h _x13 t _x26 h0 h5 _x22
  have h7 : p 2 4 := Classical.byContradiction (fun t => c3049 h t h4 h1 h0 _x13 _x3 h2 h3 _x25 _x26)
  have h8 : ¬ p 1 3 := fun t => c3050 h t h7 h6 h4 h0 _x13 _x3 _x20 _x4 _x25 _x26
  have h9 : p 3 6 := Classical.byContradiction (fun t => c3052 h t h8 h7 h6 h5 h4 _x17 h0 _x13 _x3 h2 _x22 _x20 _x4 _x27)
  have h10 : ¬ p 2 7 := fun t => c2598 h t h7 h0 _x26 h9 _x22
  have h11 : ¬ p 0 7 := fun t => c1994 h t _x4 h5 h9 _x26 _x27
  exact c645 h h11 _x3 h8 h6 _x17 h10
theorem c3054 (_x13 : p 1 7) (_x3 : ¬ p 0 3) (_x22 : p 3 7) (_x20 : p 3 5) (_x4 : p 0 4) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 6 := fun t => c2008 h t _x4 _x25 _x22 _x20 _x26
  have h1 : ¬ p 4 6 := fun t => c3041 h t _x25 _x27 _x26
  have h2 : p 4 5 := Classical.byContradiction (fun t => c3047 h t _x13 _x3 _x22 _x20 _x4 _x25 _x26 _x27)
  have h3 : ¬ p 0 1 := fun t => c1216 h _x4 t _x13 _x22 _x20 h2
  have h4 : p 2 6 := Classical.byContradiction (fun t => c3053 h t _x13 _x3 _x22 _x20 _x4 _x25 _x26 _x27)
  have h5 : ¬ p 1 2 := fun t => c2438 h _x13 t h4 _x26 h2 _x25
  have h6 : ¬ p 2 4 := fun t => c2608 h h4 t _x25 _x22 _x20 _x26
  exact c3049 h h6 h5 h3 h2 _x13 _x3 h0 h1 _x25 _x26
theorem c3055 (_x8 : ¬ p 1 2) (_x14 : ¬ p 2 3) (_x15 : ¬ p 2 4) (_x13 : ¬ p 1 7) (_x3 : ¬ p 0 3) (_x6 : ¬ p 0 6) (_x20 : p 3 5) (_x4 : p 0 4) (_x24 : ¬ p 4 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 7 := Classical.byContradiction (fun t => c983 h t _x6 _x24 _x15 _x8 _x13)
  have h1 : p 1 3 := Classical.byContradiction (fun t => c205 h _x6 _x3 t _x8 _x15 _x24)
  have h2 : p 1 4 := Classical.byContradiction (fun t => c213 h _x6 _x3 _x14 _x8 t _x24)
  exact c1262 h h0 _x4 h2 h1 _x20 _x27
theorem c3056 (_x17 : p 2 6) (_x23 : p 4 5) (_x3 : ¬ p 0 3) (_x22 : p 3 7) (_x20 : p 3 5) (_x4 : p 0 4) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 1 7 := fun t => c3054 h t _x3 _x22 _x20 _x4 _x25 _x26 _x27
  have h1 : ¬ p 0 6 := fun t => c2008 h t _x4 _x25 _x22 _x20 _x26
  have h2 : ¬ p 4 6 := fun t => c3041 h t _x25 _x27 _x26
  have h3 : ¬ p 0 2 := fun t => c1912 h _x4 t _x17 _x26 _x27 _x25
  have h4 : ¬ p 2 4 := fun t => c2608 h _x17 t _x25 _x22 _x20 _x26
  have h5 : ¬ p 2 3 := fun t => c2586 h _x17 t _x22 _x25 _x23 _x26
  have h6 : p 1 2 := Classical.byContradiction (fun t => c3055 h t h5 h4 h0 _x3 h1 _x20 _x4 h2 _x27)
  have h7 : ¬ p 1 4 := fun t => c2440 h t h6 _x17 _x26 _x27 _x25
  have h8 : ¬ p 1 3 := fun t => c2368 h t h6 _x17 _x26 _x27 _x22
  exact c181 h h1 h3 h5 h8 h7 h2
theorem c3057 (_x9 : ¬ p 1 3) (_x15 : ¬ p 2 4) (_x8 : p 1 2) (_x17 : ¬ p 2 6) (_x23 : p 4 5) (_x13 : ¬ p 1 7) (_x3 : ¬ p 0 3) (_x6 : ¬ p 0 6) (_x22 : p 3 7) (_x20 : p 3 5) : False := by
  have h0 : p 1 4 := Classical.byContradiction (fun t => c209 h _x6 _x3 _x9 t _x15 _x17)
  have h1 : p 2 7 := Classical.byContradiction (fun t => c647 h _x6 _x3 _x9 _x13 t _x17)
  exact c2200 h h0 _x8 h1 _x22 _x20 _x23
theorem c3058 (_x15 : ¬ p 2 4) (_x8 : p 1 2) (_x17 : ¬ p 2 6) (_x23 : p 4 5) (_x13 : ¬ p 1 7) (_x3 : ¬ p 0 3) (_x6 : ¬ p 0 6) (_x22 : p 3 7) (_x20 : p 3 5) (_x4 : p 0 4) (_x24 : ¬ p 4 6) (_x25 : p 4 7) (_x27 : p 5 7) : False := by
  have h0 : p 1 3 := Classical.byContradiction (fun t => c3057 h t _x15 _x8 _x17 _x23 _x13 _x3 _x6 _x22 _x20)
  have h1 : ¬ p 0 1 := fun t => c1188 h _x4 t h0 _x22 _x27 _x23
  have h2 : ¬ p 2 7 := fun t => c2204 h h0 _x8 t _x25 _x23 _x20
  exact c929 h _x6 h1 _x13 h2 _x15 _x24
theorem c3059 (_x8 : p 1 2) (_x17 : ¬ p 2 6) (_x27 : p 5 7) (_x23 : p 4 5) (_x13 : ¬ p 1 7) (_x3 : ¬ p 0 3) (_x6 : ¬ p 0 6) (_x22 : p 3 7) (_x20 : p 3 5) (_x4 : p 0 4) (_x24 : ¬ p 4 6) (_x25 : p 4 7) : False := by
  have h0 : p 2 4 := Classical.byContradiction (fun t => c3058 h t _x8 _x17 _x23 _x13 _x3 _x6 _x22 _x20 _x4 _x24 _x25 _x27)
  have h1 : ¬ p 1 3 := fun t => c2180 h t _x8 h0 _x23 _x27 _x22
  have h2 : ¬ p 1 5 := fun t => c2182 h t _x8 h0 _x25 _x22 _x20
  have h3 : p 2 7 := Classical.byContradiction (fun t => c647 h _x6 _x3 h1 _x13 t _x17)
  have h4 : ¬ p 0 5 := fun t => c1724 h t _x4 h0 h3 _x22 _x20
  have h5 : ¬ p 1 4 := fun t => c2200 h t _x8 h3 _x22 _x20 _x23
  have h6 : ¬ p 0 2 := fun t => c1672 h _x4 t h3 _x22 _x20 _x23
  exact c753 h h4 h6 _x17 _x24 h5 h2
theorem c3060 (_x9 : ¬ p 1 3) (_x15 : p 2 4) (_x8 : ¬ p 1 2) (_x17 : ¬ p 2 6) (_x23 : p 4 5) (_x13 : ¬ p 1 7) (_x3 : ¬ p 0 3) (_x6 : ¬ p 0 6) (_x22 : p 3 7) (_x20 : p 3 5) (_x4 : p 0 4) (_x24 : ¬ p 4 6) (_x26 : p 5 6) : False := by
  have h0 : p 2 7 := Classical.byContradiction (fun t => c647 h _x6 _x3 _x9 _x13 t _x17)
  have h1 : ¬ p 0 5 := fun t => c1724 h t _x4 _x15 h0 _x22 _x20
  have h2 : ¬ p 0 2 := fun t => c1672 h _x4 t h0 _x22 _x20 _x23
  have h3 : ¬ p 3 6 := fun t => c2598 h h0 _x15 _x23 _x26 t _x22
  have h4 : p 2 5 := Classical.byContradiction (fun t => c473 h _x6 h1 t _x8 _x9 h3)
  have h5 : p 0 7 := Classical.byContradiction (fun t => c637 h t h2 _x17 h3 _x9 _x13)
  have h6 : p 1 4 := Classical.byContradiction (fun t => c203 h _x3 h2 _x17 _x24 t _x9)
  have h7 : p 1 5 := Classical.byContradiction (fun t => c441 h h1 h2 _x17 h3 _x9 t)
  exact c882 h h5 _x4 h6 h7 h4 h0
theorem c3061 (_x18 : p 2 7) (_x9 : p 1 3) (_x15 : p 2 4) (_x17 : ¬ p 2 6) (_x23 : p 4 5) (_x22 : p 3 7) (_x20 : p 3 5) (_x4 : p 0 4) (_x24 : ¬ p 4 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 1 5 := fun t => c2238 h t _x9 _x22 _x18 _x15 _x23
  have h1 : ¬ p 1 4 := fun t => c2236 h t _x9 _x20 _x27 _x18 _x15
  have h2 : ¬ p 0 5 := fun t => c1724 h t _x4 _x15 _x18 _x22 _x20
  have h3 : ¬ p 0 2 := fun t => c1672 h _x4 t _x18 _x22 _x20 _x23
  exact c753 h h2 h3 _x17 _x24 h1 h0
theorem c3062 (_x15 : p 2 4) (_x23 : p 4 5) (_x3 : ¬ p 0 3) (_x22 : p 3 7) (_x20 : p 3 5) (_x4 : p 0 4) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 6 := fun t => c3041 h t _x25 _x27 _x26
  have h1 : ¬ p 0 6 := fun t => c2008 h t _x4 _x25 _x22 _x20 _x26
  have h2 : ¬ p 1 7 := fun t => c3054 h t _x3 _x22 _x20 _x4 _x25 _x26 _x27
  have h3 : ¬ p 2 6 := fun t => c3056 h t _x23 _x3 _x22 _x20 _x4 _x25 _x26 _x27
  have h4 : ¬ p 1 2 := fun t => c3059 h t h3 _x27 _x23 h2 _x3 h1 _x22 _x20 _x4 h0 _x25
  have h5 : p 1 3 := Classical.byContradiction (fun t => c3060 h t _x15 h4 h3 _x23 h2 _x3 h1 _x22 _x20 _x4 h0 _x26)
  have h6 : ¬ p 1 6 := fun t => c2514 h t h5 _x22 _x25 _x23 _x26
  have h7 : ¬ p 0 1 := fun t => c1188 h _x4 t h5 _x22 _x27 _x23
  have h8 : ¬ p 2 7 := fun t => c3061 h t h5 _x15 h3 _x23 _x22 _x20 _x4 h0 _x27
  have h9 : p 3 6 := Classical.byContradiction (fun t => c619 h _x3 h7 h2 h8 h3 t)
  have h10 : p 2 3 := Classical.byContradiction (fun t => c651 h h1 _x3 t h8 h2 h6)
  exact c2584 h _x15 h10 h9 _x26 _x27 _x25
theorem c3063 (_x23 : p 4 5) (_x3 : ¬ p 0 3) (_x22 : p 3 7) (_x20 : p 3 5) (_x4 : p 0 4) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 1 7 := fun t => c3054 h t _x3 _x22 _x20 _x4 _x25 _x26 _x27
  have h1 : ¬ p 0 6 := fun t => c2008 h t _x4 _x25 _x22 _x20 _x26
  have h2 : ¬ p 4 6 := fun t => c3041 h t _x25 _x27 _x26
  have h3 : ¬ p 2 6 := fun t => c3056 h t _x23 _x3 _x22 _x20 _x4 _x25 _x26 _x27
  have h4 : ¬ p 1 2 := fun t => c3059 h t h3 _x27 _x23 h0 _x3 h1 _x22 _x20 _x4 h2 _x25
  have h5 : ¬ p 2 4 := fun t => c3062 h t _x23 _x3 _x22 _x20 _x4 _x25 _x26 _x27
  have h6 : p 0 7 := Classical.byContradiction (fun t => c983 h t h1 h2 h5 h4 h0)
  have h7 : p 1 3 := Classical.byContradiction (fun t => c205 h h1 _x3 t h4 h5 h2)
  have h8 : p 2 3 := Classical.byContradiction (fun t => c3055 h h4 t h5 h0 _x3 h1 _x20 _x4 h2 _x27)
  have h9 : ¬ p 3 6 := fun t => c1998 h h6 _x4 _x23 _x26 t _x22
  have h10 : ¬ p 1 6 := fun t => c2514 h t h7 _x22 _x25 _x23 _x26
  have h11 : ¬ p 0 2 := fun t => c1644 h _x4 t h8 _x22 _x27 _x23
  have h12 : ¬ p 2 7 := fun t => c1736 h h6 _x4 _x23 _x20 h8 t
  exact c641 h _x3 h11 h12 h0 h10 h9
theorem c3064 (_x15 : ¬ p 2 4) (_x8 : ¬ p 1 2) (_x17 : ¬ p 2 6) (_x3 : ¬ p 0 3) (_x22 : p 3 7) (_x20 : p 3 5) (_x4 : p 0 4) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 5 := fun t => c3063 h t _x3 _x22 _x20 _x4 _x25 _x26 _x27
  have h1 : ¬ p 1 7 := fun t => c3054 h t _x3 _x22 _x20 _x4 _x25 _x26 _x27
  have h2 : ¬ p 0 6 := fun t => c2008 h t _x4 _x25 _x22 _x20 _x26
  have h3 : ¬ p 4 6 := fun t => c3041 h t _x25 _x27 _x26
  have h4 : p 0 7 := Classical.byContradiction (fun t => c983 h t h2 h3 _x15 _x8 h1)
  have h5 : p 1 3 := Classical.byContradiction (fun t => c205 h h2 _x3 t _x8 _x15 h3)
  have h6 : p 2 3 := Classical.byContradiction (fun t => c3055 h _x8 t _x15 h1 _x3 h2 _x20 _x4 h3 _x27)
  have h7 : ¬ p 1 4 := fun t => c1262 h h4 _x4 t h5 _x20 _x27
  have h8 : ¬ p 0 2 := fun t => c1640 h _x4 t h6 _x20 _x27 _x25
  have h9 : p 3 6 := Classical.byContradiction (fun t => c175 h _x3 h8 _x8 h7 h3 t)
  have h10 : p 0 5 := Classical.byContradiction (fun t => c789 h h2 t h0 h7 _x8 _x17)
  exact c2010 h h10 _x4 _x25 _x22 h9 _x26
theorem c3065 (_x9 : p 1 3) (_x15 : p 2 4) (_x8 : ¬ p 1 2) (_x17 : ¬ p 2 6) (_x23 : ¬ p 4 5) (_x6 : ¬ p 0 6) (_x22 : p 3 7) (_x20 : p 3 5) (_x4 : p 0 4) (_x24 : ¬ p 4 6) (_x25 : p 4 7) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 1 := fun t => c1184 h _x4 t _x9 _x20 _x27 _x25
  have h1 : p 2 5 := Classical.byContradiction (fun t => c677 h _x6 h0 _x8 t _x23 _x24)
  have h2 : ¬ p 1 5 := fun t => c2242 h t _x9 _x22 _x25 _x15 h1
  have h3 : ¬ p 0 2 := fun t => c1660 h _x4 t h1 _x20 _x22 _x25
  exact c703 h h3 h0 h2 _x23 _x24 _x17
theorem c3066 (_x8 : ¬ p 1 2) (_x17 : ¬ p 2 6) (_x3 : ¬ p 0 3) (_x22 : p 3 7) (_x20 : p 3 5) (_x4 : p 0 4) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 5 := fun t => c3063 h t _x3 _x22 _x20 _x4 _x25 _x26 _x27
  have h1 : ¬ p 1 7 := fun t => c3054 h t _x3 _x22 _x20 _x4 _x25 _x26 _x27
  have h2 : ¬ p 0 6 := fun t => c2008 h t _x4 _x25 _x22 _x20 _x26
  have h3 : ¬ p 4 6 := fun t => c3041 h t _x25 _x27 _x26
  have h4 : p 2 4 := Classical.byContradiction (fun t => c3064 h t _x8 _x17 _x3 _x22 _x20 _x4 _x25 _x26 _x27)
  have h5 : ¬ p 1 3 := fun t => c3065 h t h4 _x8 _x17 h0 h2 _x22 _x20 _x4 h3 _x25 _x27
  have h6 : p 1 5 := Classical.byContradiction (fun t => c1109 h h2 _x3 h5 t h0 h3)
  have h7 : p 2 7 := Classical.byContradiction (fun t => c647 h h2 _x3 h5 h1 t _x17)
  have h8 : ¬ p 0 1 := fun t => c1204 h _x4 t h6 _x20 _x22 _x25
  have h9 : ¬ p 0 5 := fun t => c1724 h t _x4 h4 h7 _x22 _x20
  exact c681 h h9 h8 _x8 _x17 h3 h0
theorem c3067 (_x15 : p 2 4) (_x8 : p 1 2) (_x23 : ¬ p 4 5) (_x3 : ¬ p 0 3) (_x6 : ¬ p 0 6) (_x22 : p 3 7) (_x20 : p 3 5) (_x24 : ¬ p 4 6) (_x25 : p 4 7) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 1 3 := fun t => c2184 h t _x8 _x15 _x25 _x27 _x20
  have h1 : ¬ p 1 5 := fun t => c2182 h t _x8 _x15 _x25 _x22 _x20
  exact c1109 h _x6 _x3 h0 h1 _x23 _x24
theorem c3068 (_x9 : ¬ p 1 3) (_x17 : ¬ p 2 6) (_x3 : ¬ p 0 3) (_x22 : p 3 7) (_x20 : p 3 5) (_x4 : p 0 4) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 6 := fun t => c3041 h t _x25 _x27 _x26
  have h1 : ¬ p 0 6 := fun t => c2008 h t _x4 _x25 _x22 _x20 _x26
  have h2 : ¬ p 4 5 := fun t => c3063 h t _x3 _x22 _x20 _x4 _x25 _x26 _x27
  have h3 : p 1 2 := Classical.byContradiction (fun t => c3066 h t _x17 _x3 _x22 _x20 _x4 _x25 _x26 _x27)
  have h4 : ¬ p 2 4 := fun t => c3067 h t h3 h2 _x3 h1 _x22 _x20 h0 _x25 _x27
  have h5 : p 1 5 := Classical.byContradiction (fun t => c1109 h h1 _x3 _x9 t h2 h0)
  have h6 : p 1 4 := Classical.byContradiction (fun t => c209 h h1 _x3 _x9 t h4 _x17)
  have h7 : ¬ p 0 1 := fun t => c1204 h _x4 t h5 _x20 _x22 _x25
  have h8 : ¬ p 2 3 := fun t => c2168 h h6 h3 t _x20 _x27 _x25
  have h9 : ¬ p 1 6 := fun t => c2536 h t h6 _x25 _x22 _x20 _x26
  exact c165 h _x3 h7 h9 h0 h4 h8
theorem c3069 (_x17 : ¬ p 2 6) (_x3 : ¬ p 0 3) (_x22 : p 3 7) (_x20 : p 3 5) (_x4 : p 0 4) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 5 := fun t => c3063 h t _x3 _x22 _x20 _x4 _x25 _x26 _x27
  have h1 : ¬ p 1 7 := fun t => c3054 h t _x3 _x22 _x20 _x4 _x25 _x26 _x27
  have h2 : ¬ p 0 6 := fun t => c2008 h t _x4 _x25 _x22 _x20 _x26
  have h3 : ¬ p 4 6 := fun t => c3041 h t _x25 _x27 _x26
  have h4 : p 1 2 := Classical.byContradiction (fun t => c3066 h t _x17 _x3 _x22 _x20 _x4 _x25 _x26 _x27)
  have h5 : ¬ p 2 4 := fun t => c3067 h t h4 h0 _x3 h2 _x22 _x20 h3 _x25 _x27
  have h6 : p 1 3 := Classical.byContradiction (fun t => c3068 h t _x17 _x3 _x22 _x20 _x4 _x25 _x26 _x27)
  have h7 : ¬ p 0 1 := fun t => c1184 h _x4 t h6 _x20 _x27 _x25
  have h8 : ¬ p 0 2 := fun t => c292 h _x4 t h4 h6 _x22 _x25
  have h9 : p 2 7 := Classical.byContradiction (fun t => c929 h h2 h7 h1 t h5 h3)
  have h10 : p 1 5 := Classical.byContradiction (fun t => c701 h h2 h7 t h0 h5 _x17)
  have h11 : ¬ p 3 6 := fun t => c2376 h h6 h4 h9 _x27 _x26 t
  have h12 : ¬ p 1 6 := fun t => c2370 h t h4 h9 _x22 _x20 _x26
  have h13 : ¬ p 3 4 := fun t => c2202 h h10 h4 h9 _x25 t _x20
  exact c163 h h8 h7 h12 h11 h13 h5
theorem c3070 (_x8 : p 1 2) (_x15 : ¬ p 2 4) (_x2 : ¬ p 0 2) (_x17 : p 2 6) (_x23 : ¬ p 4 5) (_x3 : ¬ p 0 3) (_x6 : ¬ p 0 6) (_x22 : p 3 7) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 6 := fun t => c3041 h t _x25 _x27 _x26
  have h1 : ¬ p 1 4 := fun t => c2440 h t _x8 _x17 _x26 _x27 _x25
  have h2 : ¬ p 1 3 := fun t => c2368 h t _x8 _x17 _x26 _x27 _x22
  have h3 : p 2 5 := Classical.byContradiction (fun t => c83 h _x3 _x2 t _x23 h1 h2)
  have h4 : p 3 6 := Classical.byContradiction (fun t => c189 h _x6 _x2 _x15 h1 h2 t)
  have h5 : p 1 6 := Classical.byContradiction (fun t => c195 h _x3 _x2 _x15 h0 t h2)
  exact c2360 h h5 _x8 h3 _x27 _x22 h4
theorem c3071 (_x3 : ¬ p 0 3) (_x22 : p 3 7) (_x20 : p 3 5) (_x4 : p 0 4) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 6 := fun t => c2008 h t _x4 _x25 _x22 _x20 _x26
  have h1 : ¬ p 4 6 := fun t => c3041 h t _x25 _x27 _x26
  have h2 : ¬ p 1 7 := fun t => c3054 h t _x3 _x22 _x20 _x4 _x25 _x26 _x27
  have h3 : ¬ p 4 5 := fun t => c3063 h t _x3 _x22 _x20 _x4 _x25 _x26 _x27
  have h4 : p 2 6 := Classical.byContradiction (fun t => c3069 h t _x3 _x22 _x20 _x4 _x25 _x26 _x27)
  have h5 : ¬ p 0 2 := fun t => c1912 h _x4 t h4 _x26 _x27 _x25
  have h6 : ¬ p 2 4 := fun t => c2608 h h4 t _x25 _x22 _x20 _x26
  have h7 : ¬ p 1 2 := fun t => c3070 h t h6 h5 h4 h3 _x3 h0 _x22 _x25 _x26 _x27
  have h8 : p 1 5 := Classical.byContradiction (fun t => c725 h h0 h5 h7 t h3 h1)
  have h9 : p 1 3 := Classical.byContradiction (fun t => c205 h h0 _x3 t h7 h6 h1)
  have h10 : ¬ p 0 1 := fun t => c1204 h _x4 t h8 _x20 _x22 _x25
  have h11 : ¬ p 2 7 := fun t => c2394 h h8 h9 _x22 t h4 _x26
  exact c929 h h0 h10 h2 h11 h6 h1
theorem c3072 (_x11 : p 1 5) (_x15 : ¬ p 2 4) (_x2 : ¬ p 0 2) (_x21 : ¬ p 3 6) (_x3 : p 0 3) (_x22 : p 3 7) (_x20 : p 3 5) (_x4 : p 0 4) (_x24 : ¬ p 4 6) (_x25 : p 4 7) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 1 := fun t => c1204 h _x4 t _x11 _x20 _x22 _x25
  have h1 : ¬ p 1 3 := fun t => c1232 h _x4 _x3 t _x11 _x27 _x25
  exact c143 h _x2 h0 h1 _x21 _x24 _x15
theorem c3073 (_x17 : p 2 6) (_x23 : ¬ p 4 5) (_x22 : p 3 7) (_x20 : p 3 5) (_x4 : p 0 4) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 3 := Classical.byContradiction (fun t => c3071 h t _x22 _x20 _x4 _x25 _x26 _x27)
  have h1 : ¬ p 3 6 := fun t => c1984 h _x4 h0 t _x26 _x27 _x25
  have h2 : ¬ p 0 6 := fun t => c2008 h t _x4 _x25 _x22 _x20 _x26
  have h3 : ¬ p 4 6 := fun t => c3041 h t _x25 _x27 _x26
  have h4 : ¬ p 0 2 := fun t => c1912 h _x4 t _x17 _x26 _x27 _x25
  have h5 : ¬ p 2 4 := fun t => c2608 h _x17 t _x25 _x22 _x20 _x26
  have h6 : ¬ p 1 5 := fun t => c3072 h t h5 h4 h1 h0 _x22 _x20 _x4 h3 _x25 _x27
  have h7 : p 1 2 := Classical.byContradiction (fun t => c725 h h2 h4 t h6 _x23 h3)
  have h8 : p 1 6 := Classical.byContradiction (fun t => c737 h h2 h4 h5 _x23 h6 t)
  have h9 : ¬ p 1 7 := fun t => c2366 h t h7 _x17 _x26 _x20 _x22
  have h10 : ¬ p 0 1 := fun t => c372 h h0 t h7 _x17 _x26 _x20
  have h11 : ¬ p 2 7 := fun t => c2370 h h8 h7 t _x22 _x20 _x26
  have h12 : ¬ p 2 3 := fun t => c2356 h h8 h7 t _x22 _x27 _x26
  exact c617 h h2 h10 h9 h11 h12 h1
theorem c3074 (_x2 : ¬ p 0 2) (_x15 : ¬ p 2 4) (_x23 : ¬ p 4 5) (_x22 : p 3 7) (_x20 : p 3 5) (_x4 : p 0 4) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 2 6 := fun t => c3073 h t _x23 _x22 _x20 _x4 _x25 _x26 _x27
  have h1 : p 0 3 := Classical.byContradiction (fun t => c3071 h t _x22 _x20 _x4 _x25 _x26 _x27)
  have h2 : ¬ p 3 6 := fun t => c1984 h _x4 h1 t _x26 _x27 _x25
  have h3 : ¬ p 0 6 := fun t => c2008 h t _x4 _x25 _x22 _x20 _x26
  have h4 : ¬ p 4 6 := fun t => c3041 h t _x25 _x27 _x26
  have h5 : ¬ p 1 5 := fun t => c3072 h t _x15 _x2 h2 h1 _x22 _x20 _x4 h4 _x25 _x27
  have h6 : p 0 1 := Classical.byContradiction (fun t => c703 h _x2 t h5 _x23 h4 h0)
  have h7 : p 1 6 := Classical.byContradiction (fun t => c737 h h3 _x2 _x15 _x23 h5 t)
  exact c1456 h _x4 h6 h7 _x26 _x27 _x25
theorem c3075 (_x15 : ¬ p 2 4) (_x8 : p 1 2) (_x23 : ¬ p 4 5) (_x22 : p 3 7) (_x20 : p 3 5) (_x4 : p 0 4) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 2 6 := fun t => c3073 h t _x23 _x22 _x20 _x4 _x25 _x26 _x27
  have h1 : p 0 3 := Classical.byContradiction (fun t => c3071 h t _x22 _x20 _x4 _x25 _x26 _x27)
  have h2 : ¬ p 3 6 := fun t => c1984 h _x4 h1 t _x26 _x27 _x25
  have h3 : p 0 2 := Classical.byContradiction (fun t => c3074 h t _x15 _x23 _x22 _x20 _x4 _x25 _x26 _x27)
  have h4 : ¬ p 1 3 := fun t => c292 h _x4 h3 _x8 t _x22 _x25
  have h5 : ¬ p 1 5 := fun t => c848 h _x4 h3 _x8 t _x27 _x25
  exact c2117 h h5 h4 h2 h0 _x15 _x23
theorem c3076 (_x8 : p 1 2) (_x23 : ¬ p 4 5) (_x22 : p 3 7) (_x20 : p 3 5) (_x4 : p 0 4) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 3 := Classical.byContradiction (fun t => c3071 h t _x22 _x20 _x4 _x25 _x26 _x27)
  have h1 : ¬ p 4 6 := fun t => c3041 h t _x25 _x27 _x26
  have h2 : p 2 4 := Classical.byContradiction (fun t => c3075 h t _x8 _x23 _x22 _x20 _x4 _x25 _x26 _x27)
  have h3 : ¬ p 1 6 := fun t => c2428 h t _x8 h2 _x25 _x27 _x26
  have h4 : ¬ p 0 2 := fun t => c1656 h h0 t h2 _x25 _x27 _x20
  have h5 : ¬ p 0 1 := fun t => c248 h h0 t _x8 h2 _x25 _x22
  have h6 : ¬ p 2 5 := fun t => c1716 h _x4 h0 _x22 _x27 t h2
  exact c715 h h4 h5 h3 h1 _x23 h6
theorem c3077 (_x15 : p 2 4) (_x8 : ¬ p 1 2) (_x17 : ¬ p 2 6) (_x23 : ¬ p 4 5) (_x21 : ¬ p 3 6) (_x3 : p 0 3) (_x6 : ¬ p 0 6) (_x22 : p 3 7) (_x20 : p 3 5) (_x4 : p 0 4) (_x24 : ¬ p 4 6) (_x25 : p 4 7) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 1 3 := fun t => c3065 h t _x15 _x8 _x17 _x23 _x6 _x22 _x20 _x4 _x24 _x25 _x27
  have h1 : ¬ p 2 5 := fun t => c1716 h _x4 _x3 _x22 _x27 t _x15
  exact c2071 h h0 _x8 h1 _x23 _x24 _x21
theorem c3078 (_x23 : ¬ p 4 5) (_x22 : p 3 7) (_x20 : p 3 5) (_x4 : p 0 4) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 3 := Classical.byContradiction (fun t => c3071 h t _x22 _x20 _x4 _x25 _x26 _x27)
  have h1 : ¬ p 3 6 := fun t => c1984 h _x4 h0 t _x26 _x27 _x25
  have h2 : ¬ p 0 6 := fun t => c2008 h t _x4 _x25 _x22 _x20 _x26
  have h3 : ¬ p 4 6 := fun t => c3041 h t _x25 _x27 _x26
  have h4 : ¬ p 2 6 := fun t => c3073 h t _x23 _x22 _x20 _x4 _x25 _x26 _x27
  have h5 : ¬ p 1 2 := fun t => c3076 h t _x23 _x22 _x20 _x4 _x25 _x26 _x27
  have h6 : ¬ p 2 4 := fun t => c3077 h t h5 h4 _x23 h1 h0 h2 _x22 _x20 _x4 h3 _x25 _x27
  have h7 : p 0 2 := Classical.byContradiction (fun t => c3074 h t h6 _x23 _x22 _x20 _x4 _x25 _x26 _x27)
  have h8 : ¬ p 2 3 := fun t => c1640 h _x4 h7 t _x20 _x27 _x25
  have h9 : ¬ p 2 5 := fun t => c1660 h _x4 h7 t _x20 _x22 _x25
  have h10 : p 1 5 := Classical.byContradiction (fun t => c2049 h t h5 h8 h1 h3 _x23)
  have h11 : p 0 1 := Classical.byContradiction (fun t => c677 h h2 t h5 h9 _x23 h3)
  exact c1204 h _x4 h11 h10 _x20 _x22 _x25
theorem c3079 (_x1 : p 0 1) (_x2 : p 0 2) (_x23 : p 4 5) (_x21 : ¬ p 3 6) (_x3 : p 0 3) (_x22 : p 3 7) (_x20 : p 3 5) (_x4 : p 0 4) (_x24 : ¬ p 4 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 2 7 := fun t => c1672 h _x4 _x2 t _x22 _x20 _x23
  have h1 : ¬ p 2 3 := fun t => c1644 h _x4 _x2 t _x22 _x27 _x23
  have h2 : ¬ p 1 4 := fun t => c1196 h _x3 _x1 t _x23 _x27 _x22
  have h3 : ¬ p 1 7 := fun t => c1216 h _x4 _x1 t _x22 _x20 _x23
  exact c2335 h h3 h2 _x24 _x21 h1 h0
theorem c3080 (_x2 : p 0 2) (_x15 : ¬ p 2 4) (_x23 : p 4 5) (_x21 : ¬ p 3 6) (_x3 : p 0 3) (_x6 : ¬ p 0 6) (_x22 : p 3 7) (_x20 : p 3 5) (_x4 : p 0 4) (_x24 : ¬ p 4 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 2 3 := fun t => c1644 h _x4 _x2 t _x22 _x27 _x23
  have h1 : ¬ p 2 7 := fun t => c1672 h _x4 _x2 t _x22 _x20 _x23
  have h2 : ¬ p 0 1 := fun t => c3079 h t _x2 _x23 _x21 _x3 _x22 _x20 _x4 _x24 _x27
  have h3 : p 1 7 := Classical.byContradiction (fun t => c929 h _x6 h2 t h1 _x15 _x24)
  have h4 : p 1 4 := Classical.byContradiction (fun t => c145 h _x6 h2 t _x15 h0 _x21)
  exact c1252 h _x4 _x3 _x20 _x27 h3 h4
theorem c3081 (_x16 : ¬ p 2 5) (_x5 : p 0 5) (_x11 : ¬ p 1 5) (_x2 : ¬ p 0 2) (_x15 : ¬ p 2 4) (_x23 : p 4 5) (_x21 : ¬ p 3 6) (_x6 : ¬ p 0 6) (_x22 : p 3 7) (_x24 : ¬ p 4 6) (_x25 : p 4 7) : False := by
  have h0 : p 0 1 := Classical.byContradiction (fun t => c697 h _x6 t _x11 _x16 _x15 _x24)
  have h1 : p 1 3 := Classical.byContradiction (fun t => c429 h _x6 _x2 _x16 _x11 t _x21)
  exact c1186 h _x5 h0 h1 _x22 _x25 _x23
theorem c3082 (_x1 : p 0 1) (_x2 : ¬ p 0 2) (_x15 : ¬ p 2 4) (_x23 : p 4 5) (_x21 : ¬ p 3 6) (_x3 : p 0 3) (_x6 : ¬ p 0 6) (_x22 : p 3 7) (_x4 : p 0 4) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 1 4 := fun t => c1196 h _x3 _x1 t _x23 _x27 _x22
  have h1 : ¬ p 1 3 := fun t => c1188 h _x4 _x1 t _x22 _x27 _x23
  exact c189 h _x6 _x2 _x15 h0 h1 _x21
theorem c3083 (_x5 : p 0 5) (_x15 : ¬ p 2 4) (_x23 : p 4 5) (_x21 : ¬ p 3 6) (_x3 : p 0 3) (_x6 : ¬ p 0 6) (_x22 : p 3 7) (_x20 : p 3 5) (_x4 : p 0 4) (_x24 : ¬ p 4 6) (_x25 : p 4 7) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 2 := fun t => c3080 h t _x15 _x23 _x21 _x3 _x6 _x22 _x20 _x4 _x24 _x27
  have h1 : ¬ p 0 1 := fun t => c3082 h t h0 _x15 _x23 _x21 _x3 _x6 _x22 _x4 _x27
  have h2 : ¬ p 1 5 := fun t => c3072 h t _x15 h0 _x21 _x3 _x22 _x20 _x4 _x24 _x25 _x27
  have h3 : p 2 5 := Classical.byContradiction (fun t => c3081 h t _x5 h2 h0 _x15 _x23 _x21 _x6 _x22 _x24 _x25)
  have h4 : ¬ p 2 3 := fun t => c1740 h _x5 _x4 _x25 _x22 t h3
  have h5 : ¬ p 2 7 := fun t => c1704 h _x4 _x3 _x20 h3 t _x25
  have h6 : p 1 7 := Classical.byContradiction (fun t => c929 h _x6 h1 t h5 _x15 _x24)
  have h7 : p 1 4 := Classical.byContradiction (fun t => c155 h h0 h1 t _x24 _x21 h4)
  exact c1252 h _x4 _x3 _x20 _x27 h6 h7
theorem c3084 (_x15 : ¬ p 2 4) (_x22 : p 3 7) (_x20 : p 3 5) (_x4 : p 0 4) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 4 5 := Classical.byContradiction (fun t => c3078 h t _x22 _x20 _x4 _x25 _x26 _x27)
  have h1 : p 0 3 := Classical.byContradiction (fun t => c3071 h t _x22 _x20 _x4 _x25 _x26 _x27)
  have h2 : ¬ p 3 6 := fun t => c1984 h _x4 h1 t _x26 _x27 _x25
  have h3 : ¬ p 0 6 := fun t => c2008 h t _x4 _x25 _x22 _x20 _x26
  have h4 : ¬ p 4 6 := fun t => c3041 h t _x25 _x27 _x26
  have h5 : ¬ p 0 2 := fun t => c3080 h t _x15 h0 h2 h1 h3 _x22 _x20 _x4 h4 _x27
  have h6 : ¬ p 1 5 := fun t => c3072 h t _x15 h5 h2 h1 _x22 _x20 _x4 h4 _x25 _x27
  have h7 : ¬ p 0 1 := fun t => c3082 h t h5 _x15 h0 h2 h1 h3 _x22 _x4 _x27
  have h8 : ¬ p 0 5 := fun t => c3083 h t _x15 h0 h2 h1 h3 _x22 _x20 _x4 h4 _x25 _x27
  have h9 : p 1 3 := Classical.byContradiction (fun t => c143 h h5 h7 t h2 h4 _x15)
  have h10 : p 1 6 := Classical.byContradiction (fun t => c739 h h8 h5 _x15 h4 t h6)
  exact c2514 h h10 h9 _x22 _x25 h0 _x26
theorem c3085 (_x11 : ¬ p 1 5) (_x16 : ¬ p 2 5) (_x2 : ¬ p 0 2) (_x18 : ¬ p 2 7) (_x23 : p 4 5) (_x3 : p 0 3) (_x6 : ¬ p 0 6) (_x22 : p 3 7) (_x4 : p 0 4) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 3 6 := fun t => c1984 h _x4 _x3 t _x26 _x27 _x25
  have h1 : ¬ p 4 6 := fun t => c3041 h t _x25 _x27 _x26
  have h2 : p 1 3 := Classical.byContradiction (fun t => c429 h _x6 _x2 _x16 _x11 t h0)
  have h3 : p 1 4 := Classical.byContradiction (fun t => c741 h _x6 _x2 _x16 _x11 t h1)
  have h4 : ¬ p 1 6 := fun t => c2514 h t h2 _x22 _x25 _x23 _x26
  have h5 : ¬ p 1 7 := fun t => c1236 h _x4 _x3 h2 t _x27 _x23
  have h6 : ¬ p 0 5 := fun t => c1264 h t _x4 h3 h2 _x22 _x27
  exact c1035 h _x6 h6 _x16 _x18 h5 h4
theorem c3086 (_x22 : p 3 7) (_x20 : p 3 5) (_x4 : p 0 4) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 6 := fun t => c2008 h t _x4 _x25 _x22 _x20 _x26
  have h1 : p 0 3 := Classical.byContradiction (fun t => c3071 h t _x22 _x20 _x4 _x25 _x26 _x27)
  have h2 : ¬ p 3 6 := fun t => c1984 h _x4 h1 t _x26 _x27 _x25
  have h3 : p 4 5 := Classical.byContradiction (fun t => c3078 h t _x22 _x20 _x4 _x25 _x26 _x27)
  have h4 : p 2 4 := Classical.byContradiction (fun t => c3084 h t _x22 _x20 _x4 _x25 _x26 _x27)
  have h5 : ¬ p 2 7 := fun t => c1708 h _x4 h1 _x20 _x27 t h4
  have h6 : ¬ p 0 2 := fun t => c1656 h h1 t h4 _x25 _x27 _x20
  have h7 : ¬ p 2 5 := fun t => c1716 h _x4 h1 _x22 _x27 t h4
  have h8 : p 1 5 := Classical.byContradiction (fun t => c3085 h t h7 h6 h5 h3 h1 h0 _x22 _x4 _x25 _x26 _x27)
  have h9 : ¬ p 1 7 := fun t => c1248 h _x4 h1 _x20 h8 t _x25
  have h10 : ¬ p 1 3 := fun t => c1232 h _x4 h1 t h8 _x27 _x25
  exact c639 h h0 h6 h5 h9 h10 h2
theorem c3089 (_x9 : p 1 3) (_x17 : ¬ p 2 6) (_x2 : ¬ p 0 2) (_x21 : ¬ p 3 6) (_x3 : p 0 3) (_x23 : p 4 5) (_x22 : ¬ p 3 7) (_x20 : p 3 5) (_x4 : p 0 4) (_x25 : p 4 7) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 1 := fun t => c1184 h _x4 t _x9 _x20 _x27 _x25
  have h1 : ¬ p 1 7 := fun t => c1236 h _x4 _x3 _x9 t _x27 _x23
  exact c623 h _x2 h0 h1 _x22 _x21 _x17
theorem c3090 (_x15 : p 2 4) (_x2 : ¬ p 0 2) (_x3 : p 0 3) (_x23 : p 4 5) (_x20 : p 3 5) (_x4 : p 0 4) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 3 6 := fun t => c1984 h _x4 _x3 t _x26 _x27 _x25
  have h1 : ¬ p 3 7 := fun t => c3086 h t _x20 _x4 _x25 _x26 _x27
  have h2 : ¬ p 4 6 := fun t => c3041 h t _x25 _x27 _x26
  have h3 : ¬ p 2 6 := fun t => c1588 h _x4 _x3 _x20 _x26 t _x15
  have h4 : ¬ p 2 7 := fun t => c1708 h _x4 _x3 _x20 _x27 t _x15
  have h5 : ¬ p 1 3 := fun t => c3089 h t h3 _x2 h0 _x3 _x23 h1 _x20 _x4 _x25 _x27
  have h6 : p 1 4 := Classical.byContradiction (fun t => c2321 h t h5 h1 h4 h3 h2)
  have h7 : ¬ p 0 1 := fun t => c1200 h _x3 t h6 _x25 _x27 _x20
  have h8 : ¬ p 1 7 := fun t => c1252 h _x4 _x3 _x20 _x27 t h6
  exact c623 h _x2 h7 h8 h1 h0 h3
theorem c3091 (_x9 : ¬ p 1 3) (_x15 : ¬ p 2 4) (_x2 : ¬ p 0 2) (_x21 : ¬ p 3 6) (_x3 : p 0 3) (_x23 : p 4 5) (_x22 : ¬ p 3 7) (_x20 : p 3 5) (_x4 : p 0 4) (_x24 : ¬ p 4 6) (_x25 : p 4 7) (_x27 : p 5 7) : False := by
  have h0 : p 0 1 := Classical.byContradiction (fun t => c143 h _x2 t _x9 _x21 _x24 _x15)
  have h1 : ¬ p 1 7 := fun t => c1220 h _x3 h0 t _x25 _x23 _x20
  have h2 : ¬ p 1 4 := fun t => c1200 h _x3 h0 t _x25 _x27 _x20
  have h3 : p 2 7 := Classical.byContradiction (fun t => c2317 h h1 _x9 _x21 _x24 _x15 t)
  have h4 : p 2 6 := Classical.byContradiction (fun t => c2325 h h1 h2 _x15 t _x21 _x22)
  have h5 : p 0 6 := Classical.byContradiction (fun t => c189 h t _x2 _x15 h2 _x9 _x21)
  exact c1928 h h5 _x4 _x23 _x27 h3 h4
theorem c3092 (_x2 : ¬ p 0 2) (_x3 : p 0 3) (_x23 : p 4 5) (_x20 : p 3 5) (_x4 : p 0 4) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 3 6 := fun t => c1984 h _x4 _x3 t _x26 _x27 _x25
  have h1 : ¬ p 3 7 := fun t => c3086 h t _x20 _x4 _x25 _x26 _x27
  have h2 : ¬ p 4 6 := fun t => c3041 h t _x25 _x27 _x26
  have h3 : ¬ p 2 4 := fun t => c3090 h t _x2 _x3 _x23 _x20 _x4 _x25 _x26 _x27
  have h4 : p 1 3 := Classical.byContradiction (fun t => c3091 h t h3 _x2 h0 _x3 _x23 h1 _x20 _x4 h2 _x25 _x27)
  have h5 : ¬ p 1 7 := fun t => c1236 h _x4 _x3 h4 t _x27 _x23
  have h6 : ¬ p 1 6 := fun t => c1116 h _x4 _x3 h4 t _x26 _x23
  have h7 : p 2 6 := Classical.byContradiction (fun t => c3089 h h4 t _x2 h0 _x3 _x23 h1 _x20 _x4 _x25 _x27)
  have h8 : p 2 3 := Classical.byContradiction (fun t => c2349 h h5 h6 h2 h3 t h1)
  exact c1572 h _x4 _x3 h8 h7 _x26 _x23
theorem c3093 (_x9 : p 1 3) (_x15 : ¬ p 2 4) (_x2 : p 0 2) (_x21 : ¬ p 3 6) (_x3 : p 0 3) (_x23 : p 4 5) (_x22 : ¬ p 3 7) (_x20 : p 3 5) (_x4 : p 0 4) (_x24 : ¬ p 4 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 1 7 := fun t => c1236 h _x4 _x3 _x9 t _x27 _x23
  have h1 : ¬ p 1 2 := fun t => c52 h _x4 _x2 t _x9 _x20 _x23
  exact c2285 h h0 h1 _x15 _x24 _x21 _x22
theorem c3094 (_x3 : p 0 3) (_x23 : p 4 5) (_x20 : p 3 5) (_x4 : p 0 4) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 3 7 := fun t => c3086 h t _x20 _x4 _x25 _x26 _x27
  have h1 : ¬ p 4 6 := fun t => c3041 h t _x25 _x27 _x26
  have h2 : ¬ p 3 6 := fun t => c1984 h _x4 _x3 t _x26 _x27 _x25
  have h3 : p 0 2 := Classical.byContradiction (fun t => c3092 h t _x3 _x23 _x20 _x4 _x25 _x26 _x27)
  have h4 : ¬ p 2 6 := fun t => c1912 h _x4 h3 t _x26 _x27 _x25
  have h5 : ¬ p 2 7 := fun t => c1676 h _x3 h3 t _x25 _x23 _x20
  have h6 : ¬ p 2 4 := fun t => c1656 h _x3 h3 t _x25 _x27 _x20
  have h7 : ¬ p 1 3 := fun t => c3093 h t h6 h3 h2 _x3 _x23 h0 _x20 _x4 h1 _x27
  have h8 : p 1 4 := Classical.byContradiction (fun t => c2321 h t h7 h0 h5 h4 h1)
  have h9 : p 1 7 := Classical.byContradiction (fun t => c2317 h t h7 h2 h1 h6 h5)
  exact c1252 h _x4 _x3 _x20 _x27 h9 h8
theorem c3095 (_x13 : p 1 7) (_x2 : p 0 2) (_x21 : ¬ p 3 6) (_x9 : ¬ p 1 3) (_x15 : ¬ p 2 4) (_x3 : ¬ p 0 3) (_x23 : p 4 5) (_x4 : p 0 4) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 6 := fun t => c3041 h t _x25 _x27 _x26
  have h1 : ¬ p 1 2 := fun t => c852 h _x4 _x2 t _x13 _x27 _x23
  have h2 : p 0 6 := Classical.byContradiction (fun t => c205 h t _x3 _x9 h1 _x15 h0)
  have h3 : p 0 1 := Classical.byContradiction (fun t => c127 h _x3 t h1 _x15 h0 _x21)
  exact c1458 h h2 h3 _x13 _x25 _x23 _x26
theorem c3096 (_x2 : p 0 2) (_x21 : ¬ p 3 6) (_x9 : ¬ p 1 3) (_x15 : ¬ p 2 4) (_x23 : p 4 5) (_x20 : p 3 5) (_x4 : p 0 4) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 3 := fun t => c3094 h t _x23 _x20 _x4 _x25 _x26 _x27
  have h1 : ¬ p 3 7 := fun t => c3086 h t _x20 _x4 _x25 _x26 _x27
  have h2 : ¬ p 4 6 := fun t => c3041 h t _x25 _x27 _x26
  have h3 : ¬ p 2 3 := fun t => c1640 h _x4 _x2 t _x20 _x27 _x25
  have h4 : ¬ p 1 7 := fun t => c3095 h t _x2 _x21 _x9 _x15 h0 _x23 _x4 _x25 _x26 _x27
  have h5 : p 2 7 := Classical.byContradiction (fun t => c2317 h h4 _x9 _x21 h2 _x15 t)
  have h6 : p 1 2 := Classical.byContradiction (fun t => c2285 h h4 t _x15 h2 _x21 h1)
  have h7 : p 1 6 := Classical.byContradiction (fun t => c2349 h h4 t h2 _x15 h3 h1)
  exact c2442 h h7 h6 h5 _x25 _x23 _x26
theorem c3097 (_x21 : ¬ p 3 6) (_x9 : ¬ p 1 3) (_x15 : ¬ p 2 4) (_x23 : p 4 5) (_x20 : p 3 5) (_x4 : p 0 4) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 3 := fun t => c3094 h t _x23 _x20 _x4 _x25 _x26 _x27
  have h1 : ¬ p 4 6 := fun t => c3041 h t _x25 _x27 _x26
  have h2 : ¬ p 0 2 := fun t => c3096 h t _x21 _x9 _x15 _x23 _x20 _x4 _x25 _x26 _x27
  have h3 : p 1 6 := Classical.byContradiction (fun t => c195 h h0 h2 _x15 h1 t _x9)
  have h4 : p 0 1 := Classical.byContradiction (fun t => c143 h h2 t _x9 _x21 h1 _x15)
  exact c1456 h _x4 h4 h3 _x26 _x27 _x25
theorem c3098 (_x9 : ¬ p 1 3) (_x15 : ¬ p 2 4) (_x23 : p 4 5) (_x20 : p 3 5) (_x4 : p 0 4) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 3 := fun t => c3094 h t _x23 _x20 _x4 _x25 _x26 _x27
  have h1 : ¬ p 3 7 := fun t => c3086 h t _x20 _x4 _x25 _x26 _x27
  have h2 : ¬ p 4 6 := fun t => c3041 h t _x25 _x27 _x26
  have h3 : p 3 6 := Classical.byContradiction (fun t => c3097 h t _x9 _x15 _x23 _x20 _x4 _x25 _x26 _x27)
  have h4 : ¬ p 0 6 := fun t => c2012 h t _x4 _x25 _x27 _x20 h3
  have h5 : p 2 7 := Classical.byContradiction (fun t => c1791 h h4 h0 h1 t _x15 h2)
  have h6 : p 1 2 := Classical.byContradiction (fun t => c205 h h4 h0 _x9 t _x15 h2)
  have h7 : ¬ p 1 6 := fun t => c2374 h t h6 h5 _x27 _x20 h3
  have h8 : ¬ p 2 3 := fun t => c2582 h h5 t h3 _x26 _x23 _x25
  have h9 : ¬ p 0 1 := fun t => c804 h _x4 t h6 h5 _x27 _x23
  exact c165 h h0 h9 h7 h2 _x15 h8
theorem c3099 (_x21 : p 3 6) (_x9 : p 1 3) (_x23 : p 4 5) (_x20 : p 3 5) (_x4 : p 0 4) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 3 := fun t => c3094 h t _x23 _x20 _x4 _x25 _x26 _x27
  have h1 : ¬ p 3 7 := fun t => c3086 h t _x20 _x4 _x25 _x26 _x27
  have h2 : ¬ p 4 6 := fun t => c3041 h t _x25 _x27 _x26
  have h3 : ¬ p 0 6 := fun t => c2012 h t _x4 _x25 _x27 _x20 _x21
  have h4 : ¬ p 1 4 := fun t => c2512 h t _x9 _x21 _x26 _x27 _x25
  have h5 : ¬ p 1 7 := fun t => c2510 h t _x9 _x21 _x26 _x23 _x25
  exact c1335 h h3 h0 h1 h5 h4 h2
theorem c3100 (_x15 : ¬ p 2 4) (_x23 : p 4 5) (_x20 : p 3 5) (_x4 : p 0 4) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 3 := fun t => c3094 h t _x23 _x20 _x4 _x25 _x26 _x27
  have h1 : ¬ p 3 7 := fun t => c3086 h t _x20 _x4 _x25 _x26 _x27
  have h2 : ¬ p 4 6 := fun t => c3041 h t _x25 _x27 _x26
  have h3 : p 1 3 := Classical.byContradiction (fun t => c3098 h t _x15 _x23 _x20 _x4 _x25 _x26 _x27)
  have h4 : ¬ p 0 1 := fun t => c1184 h _x4 t h3 _x20 _x27 _x25
  have h5 : ¬ p 3 6 := fun t => c3099 h t h3 _x23 _x20 _x4 _x25 _x26 _x27
  have h6 : p 1 2 := Classical.byContradiction (fun t => c127 h h0 h4 t _x15 h2 h5)
  have h7 : ¬ p 2 7 := fun t => c2204 h h3 h6 t _x25 _x23 _x20
  have h8 : p 0 7 := Classical.byContradiction (fun t => c1789 h t h0 h5 h2 _x15 h7)
  have h9 : p 1 4 := Classical.byContradiction (fun t => c267 h h0 h4 t _x15 h7 h1)
  exact c1262 h h8 _x4 h9 h3 _x20 _x27
theorem c3101 (_x10 : p 1 4) (_x21 : ¬ p 3 6) (_x8 : ¬ p 1 2) (_x1 : ¬ p 0 1) (_x9 : p 1 3) (_x15 : p 2 4) (_x22 : ¬ p 3 7) (_x20 : p 3 5) (_x4 : p 0 4) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 2 6 := fun t => c2116 h _x10 _x9 _x20 _x26 t _x15
  have h1 : ¬ p 0 7 := fun t => c1262 h t _x4 _x10 _x9 _x20 _x27
  exact c601 h h1 _x1 _x8 h0 _x21 _x22
theorem c3102 (_x9 : p 1 3) (_x23 : p 4 5) (_x20 : p 3 5) (_x4 : p 0 4) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 2 4 := Classical.byContradiction (fun t => c3100 h t _x23 _x20 _x4 _x25 _x26 _x27)
  have h1 : ¬ p 0 3 := fun t => c3094 h t _x23 _x20 _x4 _x25 _x26 _x27
  have h2 : ¬ p 3 7 := fun t => c3086 h t _x20 _x4 _x25 _x26 _x27
  have h3 : ¬ p 4 6 := fun t => c3041 h t _x25 _x27 _x26
  have h4 : ¬ p 0 1 := fun t => c1184 h _x4 t _x9 _x20 _x27 _x25
  have h5 : ¬ p 1 2 := fun t => c2184 h _x9 t h0 _x25 _x27 _x20
  have h6 : ¬ p 3 6 := fun t => c3099 h t _x9 _x23 _x20 _x4 _x25 _x26 _x27
  have h7 : ¬ p 1 4 := fun t => c3101 h t h6 h5 h4 _x9 h0 h2 _x20 _x4 _x26 _x27
  have h8 : p 0 7 := Classical.byContradiction (fun t => c1301 h t h4 h7 h3 h6 h2)
  have h9 : p 0 2 := Classical.byContradiction (fun t => c175 h h1 t h5 h7 h3 h6)
  have h10 : ¬ p 2 6 := fun t => c1922 h h8 _x4 h0 t _x26 _x27
  have h11 : ¬ p 3 4 := fun t => c1646 h h8 h9 h0 t _x20 _x27
  exact c131 h h1 h4 h5 h10 h3 h11
theorem c3103 (_x1 : ¬ p 0 1) (_x10 : ¬ p 1 4) (_x21 : ¬ p 3 6) (_x15 : p 2 4) (_x3 : ¬ p 0 3) (_x22 : ¬ p 3 7) (_x20 : p 3 5) (_x4 : p 0 4) (_x24 : ¬ p 4 6) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 7 := Classical.byContradiction (fun t => c1301 h t _x1 _x10 _x24 _x21 _x22)
  have h1 : ¬ p 2 6 := fun t => c1922 h h0 _x4 _x15 t _x26 _x27
  have h2 : ¬ p 2 3 := fun t => c1718 h h0 _x4 _x15 t _x20 _x27
  exact c153 h _x3 _x1 _x10 _x24 h1 h2
theorem c3104 (_x7 : p 0 7) (_x10 : ¬ p 1 4) (_x21 : ¬ p 3 6) (_x23 : p 4 5) (_x20 : p 3 5) (_x4 : p 0 4) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 6 := fun t => c3041 h t _x25 _x27 _x26
  have h1 : ¬ p 3 7 := fun t => c3086 h t _x20 _x4 _x25 _x26 _x27
  have h2 : ¬ p 0 3 := fun t => c3094 h t _x23 _x20 _x4 _x25 _x26 _x27
  have h3 : p 2 4 := Classical.byContradiction (fun t => c3100 h t _x23 _x20 _x4 _x25 _x26 _x27)
  have h4 : p 0 1 := Classical.byContradiction (fun t => c3103 h t _x10 _x21 h3 h2 h1 _x20 _x4 h0 _x26 _x27)
  have h5 : ¬ p 1 2 := fun t => c794 h _x7 h4 t h3 _x23 _x27
  have h6 : ¬ p 2 3 := fun t => c1718 h _x7 _x4 h3 t _x20 _x27
  have h7 : p 2 7 := Classical.byContradiction (fun t => c2299 h _x10 h5 t h1 _x21 h0)
  have h8 : p 0 2 := Classical.byContradiction (fun t => c175 h h2 t h5 _x10 h0 _x21)
  have h9 : p 0 6 := Classical.byContradiction (fun t => c213 h t h2 h6 h5 _x10 h0)
  exact c1914 h h9 h8 h7 _x25 _x23 _x26
theorem c3105 (_x10 : ¬ p 1 4) (_x21 : ¬ p 3 6) (_x23 : p 4 5) (_x20 : p 3 5) (_x4 : p 0 4) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 1 3 := fun t => c3102 h t _x23 _x20 _x4 _x25 _x26 _x27
  have h1 : p 2 4 := Classical.byContradiction (fun t => c3100 h t _x23 _x20 _x4 _x25 _x26 _x27)
  have h2 : ¬ p 0 3 := fun t => c3094 h t _x23 _x20 _x4 _x25 _x26 _x27
  have h3 : ¬ p 3 7 := fun t => c3086 h t _x20 _x4 _x25 _x26 _x27
  have h4 : ¬ p 4 6 := fun t => c3041 h t _x25 _x27 _x26
  have h5 : p 0 1 := Classical.byContradiction (fun t => c3103 h t _x10 _x21 h1 h2 h3 _x20 _x4 h4 _x26 _x27)
  have h6 : ¬ p 0 7 := fun t => c3104 h t _x10 _x21 _x23 _x20 _x4 _x25 _x26 _x27
  have h7 : p 1 7 := Classical.byContradiction (fun t => c1333 h h6 h2 _x21 h4 _x10 t)
  have h8 : p 0 6 := Classical.byContradiction (fun t => c1365 h h6 t h4 _x10 h0 h3)
  exact c1458 h h8 h5 h7 _x25 _x23 _x26
theorem c3106 (_x13 : p 1 7) (_x7 : ¬ p 0 7) (_x1 : p 0 1) (_x10 : p 1 4) (_x15 : p 2 4) (_x23 : p 4 5) (_x22 : ¬ p 3 7) (_x20 : p 3 5) (_x4 : p 0 4) (_x24 : ¬ p 4 6) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 3 4 := fun t => c1222 h _x4 _x1 _x13 _x27 _x20 t
  have h1 : ¬ p 0 2 := fun t => c840 h t _x1 _x13 _x27 _x23 _x15
  have h2 : ¬ p 2 6 := fun t => c2450 h _x13 _x10 _x15 t _x26 _x27
  exact c1765 h _x7 h1 h2 _x24 h0 _x22
theorem c3107 (_x2 : ¬ p 0 2) (_x7 : ¬ p 0 7) (_x6 : ¬ p 0 6) (_x12 : ¬ p 1 6) (_x1 : p 0 1) (_x21 : ¬ p 3 6) (_x9 : ¬ p 1 3) (_x23 : p 4 5) (_x22 : ¬ p 3 7) (_x4 : p 0 4) (_x27 : p 5 7) : False := by
  have h0 : p 2 7 := Classical.byContradiction (fun t => c643 h _x6 _x2 t _x22 _x9 _x12)
  have h1 : p 1 2 := Classical.byContradiction (fun t => c625 h _x7 _x2 t _x12 _x21 _x22)
  exact c804 h _x4 _x1 h1 h0 _x27 _x23
theorem c3108 (_x7 : ¬ p 0 7) (_x1 : p 0 1) (_x21 : ¬ p 3 6) (_x23 : p 4 5) (_x20 : p 3 5) (_x4 : p 0 4) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 1 4 := Classical.byContradiction (fun t => c3105 h t _x21 _x23 _x20 _x4 _x25 _x26 _x27)
  have h1 : ¬ p 0 6 := fun t => c1444 h t _x1 h0 _x25 _x27 _x26
  have h2 : ¬ p 1 6 := fun t => c1456 h _x4 _x1 t _x26 _x27 _x25
  have h3 : ¬ p 1 3 := fun t => c3102 h t _x23 _x20 _x4 _x25 _x26 _x27
  have h4 : p 2 4 := Classical.byContradiction (fun t => c3100 h t _x23 _x20 _x4 _x25 _x26 _x27)
  have h5 : ¬ p 0 3 := fun t => c3094 h t _x23 _x20 _x4 _x25 _x26 _x27
  have h6 : ¬ p 3 7 := fun t => c3086 h t _x20 _x4 _x25 _x26 _x27
  have h7 : ¬ p 4 6 := fun t => c3041 h t _x25 _x27 _x26
  have h8 : ¬ p 1 7 := fun t => c3106 h t _x7 _x1 h0 h4 _x23 h6 _x20 _x4 h7 _x26 _x27
  have h9 : p 3 4 := Classical.byContradiction (fun t => c1367 h _x7 h1 h7 t h3 h8)
  have h10 : p 0 2 := Classical.byContradiction (fun t => c3107 h t _x7 h1 h2 _x1 _x21 h3 _x23 h6 _x4 _x27)
  have h11 : ¬ p 2 6 := fun t => c1912 h _x4 h10 t _x26 _x27 _x25
  have h12 : ¬ p 2 7 := fun t => c1678 h _x4 h10 t _x27 _x20 h9
  exact c645 h _x7 h5 h3 h2 h11 h12
theorem c3109 (_x1 : p 0 1) (_x21 : ¬ p 3 6) (_x23 : p 4 5) (_x20 : p 3 5) (_x4 : p 0 4) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 1 4 := Classical.byContradiction (fun t => c3105 h t _x21 _x23 _x20 _x4 _x25 _x26 _x27)
  have h1 : p 2 4 := Classical.byContradiction (fun t => c3100 h t _x23 _x20 _x4 _x25 _x26 _x27)
  have h2 : ¬ p 0 3 := fun t => c3094 h t _x23 _x20 _x4 _x25 _x26 _x27
  have h3 : ¬ p 3 7 := fun t => c3086 h t _x20 _x4 _x25 _x26 _x27
  have h4 : ¬ p 1 6 := fun t => c1456 h _x4 _x1 t _x26 _x27 _x25
  have h5 : ¬ p 0 6 := fun t => c1444 h t _x1 h0 _x25 _x27 _x26
  have h6 : p 0 7 := Classical.byContradiction (fun t => c3108 h t _x1 _x21 _x23 _x20 _x4 _x25 _x26 _x27)
  have h7 : ¬ p 1 2 := fun t => c794 h h6 _x1 t h1 _x23 _x27
  have h8 : ¬ p 2 3 := fun t => c1718 h h6 _x4 h1 t _x20 _x27
  have h9 : ¬ p 2 5 := fun t => c806 h h6 _x1 h0 h1 t _x27
  have h10 : p 2 7 := Classical.byContradiction (fun t => c659 h h5 h2 h3 t h7 h4)
  have h11 : p 1 5 := Classical.byContradiction (fun t => c457 h h5 h2 h8 h9 t h4)
  exact c822 h h6 _x1 h11 _x23 h1 h10
theorem c3110 (_x19 : p 3 4) (_x13 : p 1 7) (_x18 : p 2 7) (_x17 : ¬ p 2 6) (_x7 : p 0 7) (_x1 : ¬ p 0 1) (_x21 : ¬ p 3 6) (_x15 : p 2 4) (_x3 : ¬ p 0 3) (_x20 : p 3 5) (_x4 : p 0 4) : False := by
  have h0 : ¬ p 1 5 := fun t => c2276 h _x13 t _x20 _x19 _x15 _x18
  have h1 : ¬ p 2 5 := fun t => c1730 h _x7 _x4 _x19 _x20 t _x18
  exact c387 h _x3 _x1 h0 h1 _x17 _x21
theorem c3111 (_x7 : p 0 7) (_x1 : ¬ p 0 1) (_x10 : p 1 4) (_x21 : ¬ p 3 6) (_x15 : p 2 4) (_x3 : ¬ p 0 3) (_x23 : p 4 5) (_x22 : ¬ p 3 7) (_x20 : p 3 5) (_x4 : p 0 4) (_x24 : ¬ p 4 6) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 2 6 := fun t => c1922 h _x7 _x4 _x15 t _x26 _x27
  have h1 : ¬ p 2 3 := fun t => c1718 h _x7 _x4 _x15 t _x20 _x27
  have h2 : ¬ p 1 6 := fun t => c1466 h _x7 _x4 _x10 t _x26 _x27
  have h3 : p 2 7 := Classical.byContradiction (fun t => c611 h _x3 _x1 h2 h0 t _x22)
  have h4 : ¬ p 0 6 := fun t => c1924 h t _x4 _x15 h3 _x27 _x26
  have h5 : p 1 7 := Classical.byContradiction (fun t => c621 h h4 _x1 t _x22 h1 h0)
  have h6 : ¬ p 3 4 := fun t => c3110 h t h5 h3 h0 _x7 _x1 _x21 _x15 _x3 _x20 _x4
  have h7 : p 0 2 := Classical.byContradiction (fun t => c167 h t _x1 h2 _x24 h6 h1)
  have h8 : p 1 2 := Classical.byContradiction (fun t => c121 h h4 _x1 t h1 h6 _x24)
  exact c852 h _x4 h7 h8 h5 _x27 _x23
theorem c3112 (_x18 : p 2 7) (_x6 : ¬ p 0 6) (_x7 : ¬ p 0 7) (_x1 : ¬ p 0 1) (_x10 : p 1 4) (_x9 : ¬ p 1 3) (_x15 : p 2 4) (_x22 : ¬ p 3 7) (_x20 : p 3 5) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 6 := fun t => c3041 h t _x25 _x27 _x26
  have h1 : ¬ p 1 6 := fun t => c2452 h t _x10 _x15 _x18 _x27 _x26
  have h2 : p 3 4 := Classical.byContradiction (fun t => c1309 h _x7 _x1 h1 h0 t _x22)
  have h3 : ¬ p 1 2 := fun t => c2206 h _x10 t _x18 _x27 _x20 h2
  have h4 : ¬ p 2 6 := fun t => c2638 h _x18 t _x26 _x20 h2 _x25
  exact c665 h _x7 _x6 h4 h3 _x9 _x22
theorem c3113 (_x6 : ¬ p 0 6) (_x7 : ¬ p 0 7) (_x1 : ¬ p 0 1) (_x10 : p 1 4) (_x21 : ¬ p 3 6) (_x9 : ¬ p 1 3) (_x15 : p 2 4) (_x22 : ¬ p 3 7) (_x20 : p 3 5) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 2 7 := fun t => c3112 h t _x6 _x7 _x1 _x10 _x9 _x15 _x22 _x20 _x25 _x26 _x27
  have h1 : p 1 2 := Classical.byContradiction (fun t => c669 h _x7 _x6 _x21 _x9 t h0)
  have h2 : p 2 6 := Classical.byContradiction (fun t => c607 h _x6 _x1 _x9 _x22 h0 t)
  exact c2440 h _x10 h1 h2 _x26 _x27 _x25
theorem c3114 (_x21 : ¬ p 3 6) (_x23 : p 4 5) (_x20 : p 3 5) (_x4 : p 0 4) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 1 3 := fun t => c3102 h t _x23 _x20 _x4 _x25 _x26 _x27
  have h1 : p 2 4 := Classical.byContradiction (fun t => c3100 h t _x23 _x20 _x4 _x25 _x26 _x27)
  have h2 : ¬ p 0 3 := fun t => c3094 h t _x23 _x20 _x4 _x25 _x26 _x27
  have h3 : ¬ p 3 7 := fun t => c3086 h t _x20 _x4 _x25 _x26 _x27
  have h4 : ¬ p 4 6 := fun t => c3041 h t _x25 _x27 _x26
  have h5 : p 1 4 := Classical.byContradiction (fun t => c3105 h t _x21 _x23 _x20 _x4 _x25 _x26 _x27)
  have h6 : ¬ p 0 1 := fun t => c3109 h t _x21 _x23 _x20 _x4 _x25 _x26 _x27
  have h7 : ¬ p 0 7 := fun t => c3111 h t h6 h5 _x21 h1 h2 _x23 h3 _x20 _x4 h4 _x26 _x27
  have h8 : p 0 6 := Classical.byContradiction (fun t => c3113 h t h7 h6 h5 _x21 h0 h1 h3 _x20 _x25 _x26 _x27)
  have h9 : ¬ p 1 7 := fun t => c1468 h h8 _x4 h5 t _x27 _x26
  have h10 : ¬ p 2 3 := fun t => c1598 h h8 _x4 h1 t _x20 _x26
  have h11 : ¬ p 0 2 := fun t => c1900 h h8 t h1 _x25 _x27 _x26
  have h12 : ¬ p 2 7 := fun t => c1924 h h8 _x4 h1 t _x27 _x26
  have h13 : p 1 6 := Classical.byContradiction (fun t => c613 h h7 h6 t _x21 h10 h12)
  have h14 : ¬ p 2 5 := fun t => c2736 h h9 h7 h11 h0 h5 t h10 _x21 _x25 _x27
  have h15 : ¬ p 1 5 := fun t => c1484 h h8 _x4 _x25 _x27 t h13
  exact c551 h h2 h11 h14 h15 h9 h3
theorem c3115 (_x1 : ¬ p 0 1) (_x23 : p 4 5) (_x20 : p 3 5) (_x4 : p 0 4) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 2 4 := Classical.byContradiction (fun t => c3100 h t _x23 _x20 _x4 _x25 _x26 _x27)
  have h1 : p 3 6 := Classical.byContradiction (fun t => c3114 h t _x23 _x20 _x4 _x25 _x26 _x27)
  have h2 : ¬ p 2 6 := fun t => c2612 h t h0 _x25 _x27 _x20 h1
  have h3 : ¬ p 2 3 := fun t => c2584 h h0 t h1 _x26 _x27 _x25
  have h4 : ¬ p 0 6 := fun t => c2012 h t _x4 _x25 _x27 _x20 h1
  have h5 : ¬ p 0 3 := fun t => c3094 h t _x23 _x20 _x4 _x25 _x26 _x27
  have h6 : ¬ p 3 7 := fun t => c3086 h t _x20 _x4 _x25 _x26 _x27
  have h7 : ¬ p 4 6 := fun t => c3041 h t _x25 _x27 _x26
  have h8 : p 1 7 := Classical.byContradiction (fun t => c621 h h4 _x1 t h6 h3 h2)
  have h9 : p 1 4 := Classical.byContradiction (fun t => c153 h h5 _x1 t h7 h2 h3)
  have h10 : ¬ p 1 6 := fun t => c2560 h h8 t h1 _x20 _x23 _x25
  have h11 : ¬ p 3 4 := fun t => c2522 h h8 h9 t h1 _x26 _x27
  have h12 : p 0 2 := Classical.byContradiction (fun t => c167 h t _x1 h10 h7 h11 h3)
  have h13 : p 1 2 := Classical.byContradiction (fun t => c121 h h4 _x1 t h3 h11 h7)
  exact c852 h _x4 h12 h13 h8 _x27 _x23
theorem c3116 (_x13 : p 1 7) (_x10 : p 1 4) (_x12 : ¬ p 1 6) (_x1 : p 0 1) (_x15 : p 2 4) (_x3 : ¬ p 0 3) (_x23 : p 4 5) (_x22 : ¬ p 3 7) (_x20 : p 3 5) (_x4 : p 0 4) (_x24 : ¬ p 4 6) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 3 4 := fun t => c1222 h _x4 _x1 _x13 _x27 _x20 t
  have h1 : ¬ p 0 2 := fun t => c840 h t _x1 _x13 _x27 _x23 _x15
  have h2 : p 0 7 := Classical.byContradiction (fun t => c3106 h _x13 t _x1 _x10 _x15 _x23 _x22 _x20 _x4 _x24 _x26 _x27)
  have h3 : p 1 2 := Classical.byContradiction (fun t => c179 h _x3 h1 t _x12 _x24 h0)
  exact c794 h h2 _x1 h3 _x15 _x23 _x27
theorem c3117 (_x13 : ¬ p 1 7) (_x1 : p 0 1) (_x17 : ¬ p 2 6) (_x6 : ¬ p 0 6) (_x9 : ¬ p 1 3) (_x3 : ¬ p 0 3) (_x23 : p 4 5) (_x22 : ¬ p 3 7) (_x4 : p 0 4) (_x27 : p 5 7) : False := by
  have h0 : p 1 2 := Classical.byContradiction (fun t => c657 h _x6 _x3 _x22 _x13 t _x17)
  have h1 : p 2 7 := Classical.byContradiction (fun t => c647 h _x6 _x3 _x9 _x13 t _x17)
  exact c804 h _x4 _x1 h0 h1 _x27 _x23
theorem c3118 (_x23 : p 4 5) (_x20 : p 3 5) (_x4 : p 0 4) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 3 7 := fun t => c3086 h t _x20 _x4 _x25 _x26 _x27
  have h1 : ¬ p 4 6 := fun t => c3041 h t _x25 _x27 _x26
  have h2 : ¬ p 0 3 := fun t => c3094 h t _x23 _x20 _x4 _x25 _x26 _x27
  have h3 : p 2 4 := Classical.byContradiction (fun t => c3100 h t _x23 _x20 _x4 _x25 _x26 _x27)
  have h4 : ¬ p 1 3 := fun t => c3102 h t _x23 _x20 _x4 _x25 _x26 _x27
  have h5 : p 3 6 := Classical.byContradiction (fun t => c3114 h t _x23 _x20 _x4 _x25 _x26 _x27)
  have h6 : ¬ p 0 6 := fun t => c2012 h t _x4 _x25 _x27 _x20 h5
  have h7 : ¬ p 2 6 := fun t => c2612 h t h3 _x25 _x27 _x20 h5
  have h8 : p 0 1 := Classical.byContradiction (fun t => c3115 h t _x23 _x20 _x4 _x25 _x26 _x27)
  have h9 : ¬ p 1 6 := fun t => c1456 h _x4 h8 t _x26 _x27 _x25
  have h10 : p 1 7 := Classical.byContradiction (fun t => c3117 h t h8 h7 h6 h4 h2 _x23 h0 _x4 _x27)
  have h11 : ¬ p 3 4 := fun t => c1222 h _x4 h8 h10 _x27 _x20 t
  have h12 : ¬ p 1 4 := fun t => c3116 h h10 t h9 h8 h3 h2 _x23 h0 _x20 _x4 h1 _x26 _x27
  exact c2786 h _x4 h5 h3 h11 h6 h12 h0 _x23 _x25 _x26 _x27
theorem c3119 (_x15 : p 2 4) (_x13 : p 1 7) (_x3 : ¬ p 0 3) (_x1 : p 0 1) (_x20 : p 3 5) (_x4 : p 0 4) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 3 4 := fun t => c1222 h _x4 _x1 _x13 _x27 _x20 t
  have h1 : ¬ p 1 3 := fun t => c1184 h _x4 _x1 t _x20 _x27 _x25
  have h2 : ¬ p 1 6 := fun t => c1456 h _x4 _x1 t _x26 _x27 _x25
  have h3 : ¬ p 4 5 := fun t => c3118 h t _x20 _x4 _x25 _x26 _x27
  have h4 : ¬ p 4 6 := fun t => c3041 h t _x25 _x27 _x26
  have h5 : ¬ p 1 2 := fun t => c3045 h _x15 t h3 _x13 _x3 _x20 _x4 _x25 _x26 _x27
  have h6 : ¬ p 2 5 := fun t => c838 h _x4 _x1 _x13 _x27 t _x15
  have h7 : p 0 2 := Classical.byContradiction (fun t => c179 h _x3 t h5 h2 h4 h0)
  have h8 : p 2 6 := Classical.byContradiction (fun t => c2105 h h2 h1 h0 h3 h6 t)
  exact c1912 h _x4 h7 h8 _x26 _x27 _x25
theorem c3120 (_x13 : p 1 7) (_x10 : ¬ p 1 4) (_x3 : ¬ p 0 3) (_x1 : p 0 1) (_x20 : p 3 5) (_x4 : p 0 4) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 6 := fun t => c3041 h t _x25 _x27 _x26
  have h1 : ¬ p 1 3 := fun t => c1184 h _x4 _x1 t _x20 _x27 _x25
  have h2 : ¬ p 4 5 := fun t => c3118 h t _x20 _x4 _x25 _x26 _x27
  have h3 : ¬ p 1 6 := fun t => c1456 h _x4 _x1 t _x26 _x27 _x25
  have h4 : p 0 5 := Classical.byContradiction (fun t => c1113 h t _x3 h1 h3 h0 h2)
  have h5 : ¬ p 3 7 := fun t => c3086 h t _x20 _x4 _x25 _x26 _x27
  have h6 : ¬ p 2 4 := fun t => c3119 h t _x13 _x3 _x1 _x20 _x4 _x25 _x26 _x27
  have h7 : p 2 7 := Classical.byContradiction (fun t => c2319 h h3 h1 h5 t h6 h0)
  have h8 : ¬ p 2 3 := fun t => c518 h h4 _x1 _x13 h7 t _x20
  have h9 : p 2 5 := Classical.byContradiction (fun t => c2093 h h3 h1 h8 t h2 h0)
  have h10 : p 0 6 := Classical.byContradiction (fun t => c217 h t _x3 h8 h6 _x10 h3)
  exact c1936 h h10 _x4 _x25 h7 h9 _x26
theorem c3121 (_x10 : ¬ p 1 4) (_x3 : ¬ p 0 3) (_x1 : p 0 1) (_x20 : p 3 5) (_x4 : p 0 4) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 1 3 := fun t => c1184 h _x4 _x1 t _x20 _x27 _x25
  have h1 : ¬ p 1 6 := fun t => c1456 h _x4 _x1 t _x26 _x27 _x25
  have h2 : ¬ p 4 5 := fun t => c3118 h t _x20 _x4 _x25 _x26 _x27
  have h3 : ¬ p 3 7 := fun t => c3086 h t _x20 _x4 _x25 _x26 _x27
  have h4 : ¬ p 4 6 := fun t => c3041 h t _x25 _x27 _x26
  have h5 : ¬ p 1 7 := fun t => c3120 h t _x10 _x3 _x1 _x20 _x4 _x25 _x26 _x27
  have h6 : p 0 6 := Classical.byContradiction (fun t => c1335 h t _x3 h3 h5 _x10 h4)
  have h7 : ¬ p 3 6 := fun t => c2012 h h6 _x4 _x25 _x27 _x20 t
  have h8 : p 1 5 := Classical.byContradiction (fun t => c2545 h h5 t h2 h4 h7 h3)
  have h9 : p 2 4 := Classical.byContradiction (fun t => c2796 h h5 _x3 _x4 h7 t _x10 h3 _x25 _x26 _x27)
  have h10 : p 0 7 := Classical.byContradiction (fun t => c1333 h t _x3 h7 h4 _x10 h5)
  have h11 : ¬ p 2 6 := fun t => c706 h _x4 _x1 h8 _x26 t h9
  have h12 : ¬ p 3 4 := fun t => c1202 h h10 _x1 h8 _x20 t _x25
  have h13 : ¬ p 2 5 := fun t => c818 h h10 _x1 h8 t h9 _x25
  exact c2105 h h1 h0 h12 h2 h13 h11
theorem c3122 (_x15 : p 2 4) (_x13 : ¬ p 1 7) (_x10 : p 1 4) (_x5 : p 0 5) (_x3 : ¬ p 0 3) (_x1 : p 0 1) (_x22 : ¬ p 3 7) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 6 := fun t => c1444 h t _x1 _x10 _x25 _x27 _x26
  have h1 : ¬ p 1 2 := fun t => c796 h _x5 _x1 t _x15 _x25 _x27
  have h2 : ¬ p 2 6 := fun t => c688 h _x5 _x1 _x10 _x15 t _x26
  exact c657 h h0 _x3 _x22 _x13 h1 h2
theorem c3123 (_x15 : ¬ p 2 4) (_x6 : ¬ p 0 6) (_x10 : p 1 4) (_x5 : p 0 5) (_x3 : ¬ p 0 3) (_x9 : ¬ p 1 3) (_x12 : ¬ p 1 6) (_x22 : ¬ p 3 7) (_x4 : p 0 4) (_x24 : ¬ p 4 6) (_x27 : p 5 7) : False := by
  have h0 : p 2 7 := Classical.byContradiction (fun t => c2319 h _x12 _x9 _x22 t _x15 _x24)
  have h1 : p 1 2 := Classical.byContradiction (fun t => c205 h _x6 _x3 _x9 t _x15 _x24)
  exact c880 h _x5 _x4 _x10 h1 h0 _x27
theorem c3124 (_x3 : ¬ p 0 3) (_x1 : p 0 1) (_x20 : p 3 5) (_x4 : p 0 4) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 1 3 := fun t => c1184 h _x4 _x1 t _x20 _x27 _x25
  have h1 : ¬ p 1 6 := fun t => c1456 h _x4 _x1 t _x26 _x27 _x25
  have h2 : ¬ p 4 5 := fun t => c3118 h t _x20 _x4 _x25 _x26 _x27
  have h3 : ¬ p 3 7 := fun t => c3086 h t _x20 _x4 _x25 _x26 _x27
  have h4 : ¬ p 4 6 := fun t => c3041 h t _x25 _x27 _x26
  have h5 : p 0 5 := Classical.byContradiction (fun t => c1113 h t _x3 h0 h1 h4 h2)
  have h6 : p 1 4 := Classical.byContradiction (fun t => c3121 h t _x3 _x1 _x20 _x4 _x25 _x26 _x27)
  have h7 : ¬ p 0 6 := fun t => c1444 h t _x1 h6 _x25 _x27 _x26
  have h8 : p 2 4 := Classical.byContradiction (fun t => c3123 h t h7 h6 h5 _x3 h0 h1 h3 _x4 h4 _x27)
  have h9 : ¬ p 1 7 := fun t => c3119 h h8 t _x3 _x1 _x20 _x4 _x25 _x26 _x27
  exact c3122 h h8 h9 h6 h5 _x3 _x1 h3 _x25 _x26 _x27
theorem c3125 (_x15 : p 2 4) (_x10 : ¬ p 1 4) (_x3 : p 0 3) (_x9 : ¬ p 1 3) (_x22 : ¬ p 3 7) (_x20 : p 3 5) (_x4 : p 0 4) (_x24 : ¬ p 4 6) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 2 6 := fun t => c1588 h _x4 _x3 _x20 _x26 t _x15
  have h1 : ¬ p 2 7 := fun t => c1708 h _x4 _x3 _x20 _x27 t _x15
  exact c2321 h _x10 _x9 _x22 h1 h0 _x24
theorem c3126 (_x1 : p 0 1) (_x20 : p 3 5) (_x4 : p 0 4) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 5 := fun t => c3118 h t _x20 _x4 _x25 _x26 _x27
  have h1 : ¬ p 3 7 := fun t => c3086 h t _x20 _x4 _x25 _x26 _x27
  have h2 : ¬ p 4 6 := fun t => c3041 h t _x25 _x27 _x26
  have h3 : ¬ p 1 6 := fun t => c1456 h _x4 _x1 t _x26 _x27 _x25
  have h4 : ¬ p 1 3 := fun t => c1184 h _x4 _x1 t _x20 _x27 _x25
  have h5 : p 0 3 := Classical.byContradiction (fun t => c3124 h t _x1 _x20 _x4 _x25 _x26 _x27)
  have h6 : ¬ p 3 6 := fun t => c1984 h _x4 h5 t _x26 _x27 _x25
  have h7 : ¬ p 1 4 := fun t => c1200 h h5 _x1 t _x25 _x27 _x20
  have h8 : ¬ p 2 4 := fun t => c3125 h t h7 h5 h4 h1 _x20 _x4 h2 _x26 _x27
  have h9 : p 2 7 := Classical.byContradiction (fun t => c2319 h h3 h4 h1 t h8 h2)
  have h10 : ¬ p 1 2 := fun t => c492 h h5 _x1 t h9 _x27 _x20
  have h11 : ¬ p 2 5 := fun t => c1704 h _x4 h5 _x20 t h9 _x25
  exact c2071 h h4 h10 h11 h0 h2 h6
theorem c3127 (_x9 : ¬ p 1 3) (_x15 : ¬ p 2 4) (_x3 : p 0 3) (_x20 : p 3 5) (_x4 : p 0 4) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 3 6 := fun t => c1984 h _x4 _x3 t _x26 _x27 _x25
  have h1 : ¬ p 0 1 := fun t => c3126 h t _x20 _x4 _x25 _x26 _x27
  have h2 : ¬ p 4 5 := fun t => c3118 h t _x20 _x4 _x25 _x26 _x27
  have h3 : ¬ p 3 7 := fun t => c3086 h t _x20 _x4 _x25 _x26 _x27
  have h4 : ¬ p 4 6 := fun t => c3041 h t _x25 _x27 _x26
  have h5 : p 0 2 := Classical.byContradiction (fun t => c143 h t h1 _x9 h0 h4 _x15)
  have h6 : ¬ p 2 6 := fun t => c1912 h _x4 h5 t _x26 _x27 _x25
  have h7 : ¬ p 2 3 := fun t => c1640 h _x4 h5 t _x20 _x27 _x25
  have h8 : p 1 5 := Classical.byContradiction (fun t => c2097 h t _x9 h7 h6 h4 h2)
  have h9 : p 0 6 := Classical.byContradiction (fun t => c133 h t h1 _x9 h7 _x15 h4)
  have h10 : ¬ p 1 7 := fun t => c1248 h _x4 _x3 _x20 h8 t _x25
  have h11 : ¬ p 1 6 := fun t => c1484 h h9 _x4 _x25 _x27 h8 t
  exact c2349 h h10 h11 h4 _x15 h7 h3
theorem c3128 (_x15 : ¬ p 2 4) (_x3 : p 0 3) (_x20 : p 3 5) (_x4 : p 0 4) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 3 6 := fun t => c1984 h _x4 _x3 t _x26 _x27 _x25
  have h1 : ¬ p 0 1 := fun t => c3126 h t _x20 _x4 _x25 _x26 _x27
  have h2 : ¬ p 4 5 := fun t => c3118 h t _x20 _x4 _x25 _x26 _x27
  have h3 : ¬ p 3 7 := fun t => c3086 h t _x20 _x4 _x25 _x26 _x27
  have h4 : ¬ p 4 6 := fun t => c3041 h t _x25 _x27 _x26
  have h5 : p 1 3 := Classical.byContradiction (fun t => c3127 h t _x15 _x3 _x20 _x4 _x25 _x26 _x27)
  have h6 : ¬ p 1 5 := fun t => c1232 h _x4 _x3 h5 t _x27 _x25
  have h7 : p 1 7 := Classical.byContradiction (fun t => c2545 h t h6 h2 h4 h0 h3)
  have h8 : ¬ p 1 4 := fun t => c1252 h _x4 _x3 _x20 _x27 h7 t
  have h9 : ¬ p 0 5 := fun t => c1282 h t _x4 _x25 h7 h5 _x20
  have h10 : ¬ p 0 6 := fun t => c1396 h t _x3 h5 h7 _x27 _x26
  have h11 : p 0 7 := Classical.byContradiction (fun t => c1301 h t h1 h8 h4 h0 h3)
  have h12 : p 1 2 := Classical.byContradiction (fun t => c781 h h10 h9 h6 t _x15 h4)
  have h13 : p 2 5 := Classical.byContradiction (fun t => c697 h h10 h1 h6 t _x15 h4)
  exact c566 h h11 _x3 h5 h12 h13 _x27
theorem c3129 (_x3 : p 0 3) (_x20 : p 3 5) (_x4 : p 0 4) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 1 := fun t => c3126 h t _x20 _x4 _x25 _x26 _x27
  have h1 : ¬ p 4 5 := fun t => c3118 h t _x20 _x4 _x25 _x26 _x27
  have h2 : ¬ p 3 7 := fun t => c3086 h t _x20 _x4 _x25 _x26 _x27
  have h3 : ¬ p 4 6 := fun t => c3041 h t _x25 _x27 _x26
  have h4 : ¬ p 3 6 := fun t => c1984 h _x4 _x3 t _x26 _x27 _x25
  have h5 : p 2 4 := Classical.byContradiction (fun t => c3128 h t _x3 _x20 _x4 _x25 _x26 _x27)
  have h6 : ¬ p 2 6 := fun t => c1588 h _x4 _x3 _x20 _x26 t h5
  have h7 : ¬ p 2 7 := fun t => c1708 h _x4 _x3 _x20 _x27 t h5
  have h8 : ¬ p 0 2 := fun t => c1656 h _x3 t h5 _x25 _x27 _x20
  have h9 : p 2 5 := Classical.byContradiction (fun t => c2617 h h7 t h1 h3 h4 h2)
  have h10 : p 1 6 := Classical.byContradiction (fun t => c615 h h8 h0 t h4 h2 h7)
  have h11 : p 1 7 := Classical.byContradiction (fun t => c623 h h8 h0 t h2 h4 h6)
  exact c2494 h h11 h10 _x26 h9 h5 _x25
theorem c3130 (_x13 : p 1 7) (_x21 : ¬ p 3 6) (_x15 : p 2 4) (_x20 : p 3 5) (_x4 : p 0 4) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 6 := fun t => c3041 h t _x25 _x27 _x26
  have h1 : ¬ p 3 7 := fun t => c3086 h t _x20 _x4 _x25 _x26 _x27
  have h2 : ¬ p 0 3 := fun t => c3129 h t _x20 _x4 _x25 _x26 _x27
  have h3 : ¬ p 0 1 := fun t => c3126 h t _x20 _x4 _x25 _x26 _x27
  have h4 : p 1 4 := Classical.byContradiction (fun t => c3103 h h3 t _x21 _x15 h2 h1 _x20 _x4 h0 _x26 _x27)
  have h5 : ¬ p 4 5 := fun t => c3118 h t _x20 _x4 _x25 _x26 _x27
  have h6 : p 1 5 := Classical.byContradiction (fun t => c1087 h h2 h3 t h5 h0 _x21)
  have h7 : ¬ p 2 3 := fun t => c2246 h _x13 h4 _x15 t _x20 _x27
  have h8 : ¬ p 2 6 := fun t => c2450 h _x13 h4 _x15 t _x26 _x27
  have h9 : ¬ p 0 6 := fun t => c1468 h t _x4 h4 _x13 _x27 _x26
  have h10 : ¬ p 1 2 := fun t => c3045 h _x15 t h5 _x13 h2 _x20 _x4 _x25 _x26 _x27
  have h11 : p 0 5 := Classical.byContradiction (fun t => c1569 h t h2 h7 h8 h0 h5)
  have h12 : p 2 7 := Classical.byContradiction (fun t => c603 h h9 h3 h10 t h1 _x21)
  exact c892 h h11 _x4 _x15 h12 _x13 h6
theorem c3131 (_x17 : ¬ p 2 6) (_x13 : ¬ p 1 7) (_x10 : p 1 4) (_x11 : p 1 5) (_x21 : ¬ p 3 6) (_x3 : ¬ p 0 3) (_x1 : ¬ p 0 1) (_x22 : ¬ p 3 7) (_x4 : p 0 4) (_x27 : p 5 7) : False := by
  have h0 : p 2 7 := Classical.byContradiction (fun t => c619 h _x3 _x1 _x13 t _x17 _x21)
  have h1 : p 0 2 := Classical.byContradiction (fun t => c623 h t _x1 _x13 _x22 _x21 _x17)
  exact c876 h _x4 h1 h0 _x27 _x11 _x10
theorem c3132 (_x21 : ¬ p 3 6) (_x15 : p 2 4) (_x20 : p 3 5) (_x4 : p 0 4) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 3 := fun t => c3129 h t _x20 _x4 _x25 _x26 _x27
  have h1 : ¬ p 0 1 := fun t => c3126 h t _x20 _x4 _x25 _x26 _x27
  have h2 : ¬ p 4 5 := fun t => c3118 h t _x20 _x4 _x25 _x26 _x27
  have h3 : ¬ p 3 7 := fun t => c3086 h t _x20 _x4 _x25 _x26 _x27
  have h4 : ¬ p 4 6 := fun t => c3041 h t _x25 _x27 _x26
  have h5 : p 1 5 := Classical.byContradiction (fun t => c1087 h h0 h1 t h2 h4 _x21)
  have h6 : p 1 4 := Classical.byContradiction (fun t => c3103 h h1 t _x21 _x15 h0 h3 _x20 _x4 h4 _x26 _x27)
  have h7 : ¬ p 1 7 := fun t => c3130 h t _x21 _x15 _x20 _x4 _x25 _x26 _x27
  have h8 : p 2 6 := Classical.byContradiction (fun t => c3131 h t h7 h6 h5 _x21 h0 h1 h3 _x4 _x27)
  have h9 : ¬ p 0 2 := fun t => c1912 h _x4 t h8 _x26 _x27 _x25
  have h10 : ¬ p 2 7 := fun t => c2466 h h5 h6 _x25 t h8 _x26
  have h11 : ¬ p 1 6 := fun t => c2484 h t h5 _x27 _x25 _x15 h8
  exact c615 h h9 h1 h11 _x21 h3 h10
theorem c3133 (_x15 : p 2 4) (_x20 : p 3 5) (_x4 : p 0 4) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 3 := fun t => c3129 h t _x20 _x4 _x25 _x26 _x27
  have h1 : ¬ p 0 1 := fun t => c3126 h t _x20 _x4 _x25 _x26 _x27
  have h2 : ¬ p 4 5 := fun t => c3118 h t _x20 _x4 _x25 _x26 _x27
  have h3 : ¬ p 3 7 := fun t => c3086 h t _x20 _x4 _x25 _x26 _x27
  have h4 : ¬ p 4 6 := fun t => c3041 h t _x25 _x27 _x26
  have h5 : p 3 6 := Classical.byContradiction (fun t => c3132 h t _x15 _x20 _x4 _x25 _x26 _x27)
  have h6 : ¬ p 0 6 := fun t => c2012 h t _x4 _x25 _x27 _x20 h5
  have h7 : ¬ p 2 3 := fun t => c2584 h _x15 t h5 _x26 _x27 _x25
  have h8 : ¬ p 2 6 := fun t => c2612 h t _x15 _x25 _x27 _x20 h5
  have h9 : p 0 5 := Classical.byContradiction (fun t => c1569 h t h0 h7 h8 h4 h2)
  have h10 : p 2 5 := Classical.byContradiction (fun t => c1565 h h6 h0 h7 t h2 h4)
  have h11 : p 1 7 := Classical.byContradiction (fun t => c621 h h6 h1 t h3 h7 h8)
  have h12 : p 1 4 := Classical.byContradiction (fun t => c153 h h0 h1 t h4 h8 h7)
  have h13 : ¬ p 1 3 := fun t => c1282 h h9 _x4 _x25 h11 t _x20
  have h14 : ¬ p 2 7 := fun t => c884 h h9 _x4 h12 h11 t h10
  exact c607 h h6 h1 h13 h3 h14 h8
theorem c3134 (_x17 : ¬ p 2 6) (_x13 : p 1 7) (_x18 : p 2 7) (_x6 : ¬ p 0 6) (_x21 : p 3 6) (_x15 : ¬ p 2 4) (_x1 : ¬ p 0 1) (_x23 : ¬ p 4 5) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 6 := fun t => c3041 h t _x25 _x27 _x26
  have h1 : p 1 5 := Classical.byContradiction (fun t => c701 h _x6 _x1 t _x23 _x15 _x17)
  have h2 : ¬ p 3 4 := fun t => c2550 h _x13 h1 _x26 _x21 t _x25
  have h3 : ¬ p 2 3 := fun t => c2408 h _x13 h1 _x26 _x21 t _x18
  have h4 : p 1 2 := Classical.byContradiction (fun t => c121 h _x6 _x1 t h3 h2 h0)
  have h5 : p 1 3 := Classical.byContradiction (fun t => c137 h _x6 _x1 t h2 _x15 _x17)
  exact c2376 h h5 h4 _x18 _x27 _x26 _x21
theorem c3135 (_x13 : p 1 7) (_x21 : p 3 6) (_x20 : p 3 5) (_x4 : p 0 4) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 6 := fun t => c3041 h t _x25 _x27 _x26
  have h1 : ¬ p 0 3 := fun t => c3129 h t _x20 _x4 _x25 _x26 _x27
  have h2 : ¬ p 3 7 := fun t => c3086 h t _x20 _x4 _x25 _x26 _x27
  have h3 : ¬ p 2 4 := fun t => c3133 h t _x20 _x4 _x25 _x26 _x27
  have h4 : ¬ p 0 6 := fun t => c2012 h t _x4 _x25 _x27 _x20 _x21
  have h5 : p 2 7 := Classical.byContradiction (fun t => c1791 h h4 h1 h2 t h3 h0)
  have h6 : ¬ p 0 1 := fun t => c3126 h t _x20 _x4 _x25 _x26 _x27
  have h7 : ¬ p 4 5 := fun t => c3118 h t _x20 _x4 _x25 _x26 _x27
  have h8 : p 2 6 := Classical.byContradiction (fun t => c3134 h t _x13 h5 h4 _x21 h3 h6 h7 _x25 _x26 _x27)
  have h9 : ¬ p 0 2 := fun t => c1912 h _x4 t h8 _x26 _x27 _x25
  have h10 : ¬ p 1 2 := fun t => c2362 h _x13 t h8 _x21 _x20 _x27
  have h11 : ¬ p 1 5 := fun t => c2402 h _x13 t _x20 _x21 h8 h5
  exact c725 h h4 h9 h10 h11 h7 h0
theorem c3136 (_x21 : p 3 6) (_x20 : p 3 5) (_x4 : p 0 4) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 2 4 := fun t => c3133 h t _x20 _x4 _x25 _x26 _x27
  have h1 : ¬ p 0 3 := fun t => c3129 h t _x20 _x4 _x25 _x26 _x27
  have h2 : ¬ p 0 1 := fun t => c3126 h t _x20 _x4 _x25 _x26 _x27
  have h3 : ¬ p 3 7 := fun t => c3086 h t _x20 _x4 _x25 _x26 _x27
  have h4 : ¬ p 4 6 := fun t => c3041 h t _x25 _x27 _x26
  have h5 : ¬ p 0 6 := fun t => c2012 h t _x4 _x25 _x27 _x20 _x21
  have h6 : p 2 7 := Classical.byContradiction (fun t => c1791 h h5 h1 h3 t h0 h4)
  have h7 : ¬ p 1 7 := fun t => c3135 h t _x21 _x20 _x4 _x25 _x26 _x27
  have h8 : p 1 4 := Classical.byContradiction (fun t => c1335 h h5 h1 h3 h7 t h4)
  have h9 : p 3 4 := Classical.byContradiction (fun t => c1313 h h5 h2 h7 h3 t h4)
  have h10 : ¬ p 1 3 := fun t => c2512 h h8 t _x21 _x26 _x27 _x25
  have h11 : ¬ p 1 6 := fun t => c2540 h t h8 _x25 _x27 _x20 _x21
  have h12 : ¬ p 0 7 := fun t => c1994 h t _x4 h9 _x21 _x26 _x27
  have h13 : ¬ p 0 2 := fun t => c1678 h _x4 t h6 _x27 _x20 h9
  have h14 : ¬ p 2 6 := fun t => c2638 h h6 t _x26 _x20 h9 _x25
  exact c633 h h12 h13 h14 h11 h10 h3
theorem c3137 (_x20 : p 3 5) (_x4 : p 0 4) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 6 := fun t => c3041 h t _x25 _x27 _x26
  have h1 : ¬ p 3 7 := fun t => c3086 h t _x20 _x4 _x25 _x26 _x27
  have h2 : ¬ p 4 5 := fun t => c3118 h t _x20 _x4 _x25 _x26 _x27
  have h3 : ¬ p 0 1 := fun t => c3126 h t _x20 _x4 _x25 _x26 _x27
  have h4 : ¬ p 0 3 := fun t => c3129 h t _x20 _x4 _x25 _x26 _x27
  have h5 : ¬ p 2 4 := fun t => c3133 h t _x20 _x4 _x25 _x26 _x27
  have h6 : ¬ p 3 6 := fun t => c3136 h t _x20 _x4 _x25 _x26 _x27
  have h7 : p 1 5 := Classical.byContradiction (fun t => c1087 h h4 h3 t h2 h0 h6)
  have h8 : p 1 2 := Classical.byContradiction (fun t => c127 h h4 h3 t h5 h0 h6)
  have h9 : ¬ p 0 2 := fun t => c848 h _x4 t h8 h7 _x27 _x25
  have h10 : p 2 5 := Classical.byContradiction (fun t => c1543 h h4 h9 t h2 h0 h6)
  have h11 : p 0 7 := Classical.byContradiction (fun t => c1757 h t h9 h5 h0 h6 h1)
  have h12 : p 1 3 := Classical.byContradiction (fun t => c143 h h9 h3 t h6 h0 h5)
  have h13 : ¬ p 1 4 := fun t => c878 h h11 _x4 t h8 h10 _x27
  have h14 : p 2 6 := Classical.byContradiction (fun t => c147 h h4 h3 h13 h5 t h6)
  have h15 : p 2 7 := Classical.byContradiction (fun t => c267 h h4 h3 h13 h5 t h1)
  have h16 : p 1 7 := Classical.byContradiction (fun t => c2796 h t h4 _x4 h6 h5 h13 h1 _x25 _x26 _x27)
  exact c2382 h h16 h12 _x20 _x26 h14 h15
theorem c3138 (_x2 : ¬ p 0 2) (_x13 : p 1 7) (_x21 : ¬ p 3 6) (_x15 : ¬ p 2 4) (_x1 : ¬ p 0 1) (_x4 : p 0 4) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 3 5 := fun t => c3137 h t _x4 _x25 _x26 _x27
  have h1 : ¬ p 4 6 := fun t => c3041 h t _x25 _x27 _x26
  have h2 : p 1 3 := Classical.byContradiction (fun t => c143 h _x2 _x1 t _x21 h1 _x15)
  have h3 : p 0 5 := Classical.byContradiction (fun t => c1533 h t _x2 _x15 h1 _x21 h0)
  have h4 : ¬ p 3 4 := fun t => c1272 h h3 _x4 t h2 _x13 _x27
  have h5 : ¬ p 1 6 := fun t => c1482 h h3 _x4 _x25 _x13 t _x26
  exact c163 h _x2 _x1 h5 _x21 h4 _x15
theorem c3139 (_x12 : ¬ p 1 6) (_x14 : ¬ p 2 3) (_x9 : p 1 3) (_x15 : ¬ p 2 4) (_x1 : ¬ p 0 1) (_x20 : ¬ p 3 5) (_x4 : p 0 4) (_x24 : ¬ p 4 6) (_x25 : p 4 7) (_x27 : p 5 7) : False := by
  have h0 : p 0 3 := Classical.byContradiction (fun t => c165 h t _x1 _x12 _x24 _x15 _x14)
  have h1 : p 1 5 := Classical.byContradiction (fun t => c2153 h _x12 t _x20 _x14 _x15 _x24)
  exact c1232 h _x4 h0 _x9 h1 _x27 _x25
theorem c3140 (_x9 : p 1 3) (_x2 : p 0 2) (_x13 : p 1 7) (_x15 : ¬ p 2 4) (_x1 : ¬ p 0 1) (_x4 : p 0 4) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 3 5 := fun t => c3137 h t _x4 _x25 _x26 _x27
  have h1 : ¬ p 4 6 := fun t => c3041 h t _x25 _x27 _x26
  have h2 : ¬ p 2 3 := fun t => c304 h _x4 _x2 t _x9 _x13 _x25
  have h3 : p 1 6 := Classical.byContradiction (fun t => c3139 h t h2 _x9 _x15 _x1 h0 _x4 h1 _x25 _x27)
  have h4 : ¬ p 0 5 := fun t => c1482 h t _x4 _x25 _x13 h3 _x26
  have h5 : p 0 6 := Classical.byContradiction (fun t => c1625 h t h4 h0 h2 _x15 h1)
  have h6 : ¬ p 1 2 := fun t => c1012 h h5 _x2 t _x13 _x27 _x26
  have h7 : ¬ p 3 4 := fun t => c2500 h h3 _x9 t _x25 _x27 _x26
  exact c5 h h4 _x1 h6 _x15 h7 h0
theorem c3141 (_x5 : ¬ p 0 5) (_x9 : ¬ p 1 3) (_x17 : ¬ p 2 6) (_x2 : p 0 2) (_x13 : p 1 7) (_x21 : ¬ p 3 6) (_x1 : ¬ p 0 1) (_x20 : ¬ p 3 5) (_x4 : p 0 4) (_x24 : ¬ p 4 6) (_x27 : p 5 7) : False := by
  have h0 : p 1 2 := Classical.byContradiction (fun t => c369 h _x5 _x1 t _x17 _x21 _x20)
  have h1 : p 4 5 := Classical.byContradiction (fun t => c1065 h _x5 _x1 _x9 _x21 _x24 t)
  exact c852 h _x4 _x2 h0 _x13 _x27 h1
theorem c3142 (_x13 : p 1 7) (_x21 : ¬ p 3 6) (_x15 : ¬ p 2 4) (_x1 : ¬ p 0 1) (_x4 : p 0 4) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 3 5 := fun t => c3137 h t _x4 _x25 _x26 _x27
  have h1 : ¬ p 4 6 := fun t => c3041 h t _x25 _x27 _x26
  have h2 : p 0 2 := Classical.byContradiction (fun t => c3138 h t _x13 _x21 _x15 _x1 _x4 _x25 _x26 _x27)
  have h3 : ¬ p 2 6 := fun t => c1912 h _x4 h2 t _x26 _x27 _x25
  have h4 : ¬ p 1 3 := fun t => c3140 h t h2 _x13 _x15 _x1 _x4 _x25 _x26 _x27
  have h5 : p 0 5 := Classical.byContradiction (fun t => c3141 h t h4 h3 h2 _x13 _x21 _x1 h0 _x4 h1 _x27)
  have h6 : ¬ p 1 6 := fun t => c1482 h h5 _x4 _x25 _x13 t _x26
  have h7 : p 4 5 := Classical.byContradiction (fun t => c2113 h h6 h4 h0 t _x15 h3)
  have h8 : p 2 5 := Classical.byContradiction (fun t => c2109 h h6 h4 h0 t _x15 h1)
  have h9 : ¬ p 1 2 := fun t => c852 h _x4 h2 t _x13 _x27 h7
  have h10 : ¬ p 1 5 := fun t => c864 h _x4 h2 h8 t _x13 _x25
  exact c2061 h h10 h9 _x15 h1 _x21 h0
theorem c3143 (_x12 : ¬ p 1 6) (_x9 : ¬ p 1 3) (_x2 : p 0 2) (_x21 : ¬ p 3 6) (_x15 : ¬ p 2 4) (_x1 : ¬ p 0 1) (_x4 : p 0 4) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 1 7 := fun t => c3142 h t _x21 _x15 _x1 _x4 _x25 _x26 _x27
  have h1 : ¬ p 4 6 := fun t => c3041 h t _x25 _x27 _x26
  have h2 : p 2 7 := Classical.byContradiction (fun t => c2317 h h0 _x9 _x21 h1 _x15 t)
  have h3 : ¬ p 2 6 := fun t => c1912 h _x4 _x2 t _x26 _x27 _x25
  have h4 : ¬ p 3 5 := fun t => c3137 h t _x4 _x25 _x26 _x27
  have h5 : p 4 5 := Classical.byContradiction (fun t => c2113 h _x12 _x9 h4 t _x15 h3)
  have h6 : p 2 5 := Classical.byContradiction (fun t => c2109 h _x12 _x9 h4 t _x15 h1)
  have h7 : ¬ p 0 6 := fun t => c1914 h t _x2 h2 _x25 h5 _x26
  have h8 : p 3 4 := Classical.byContradiction (fun t => c137 h h7 _x1 _x9 t _x15 h3)
  have h9 : p 2 3 := Classical.byContradiction (fun t => c133 h h7 _x1 _x9 t _x15 h1)
  have h10 : ¬ p 0 3 := fun t => c1680 h t _x2 h2 _x27 h5 h8
  have h11 : ¬ p 3 7 := fun t => c1666 h _x4 _x2 h6 _x27 t h8
  have h12 : ¬ p 0 7 := fun t => c1634 h t _x2 h9 h8 h5 _x27
  have h13 : p 1 4 := Classical.byContradiction (fun t => c147 h h10 _x1 t _x15 h3 _x21)
  have h14 : ¬ p 1 5 := fun t => c3131 h h3 h0 h13 t _x21 h10 _x1 h11 _x4 _x27
  exact c1431 h h12 h7 _x12 h14 h4 h11
theorem c3144 (_x23 : p 4 5) (_x12 : p 1 6) (_x18 : p 2 7) (_x9 : ¬ p 1 3) (_x2 : p 0 2) (_x15 : ¬ p 2 4) (_x1 : ¬ p 0 1) (_x4 : p 0 4) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 6 := fun t => c3041 h t _x25 _x27 _x26
  have h1 : ¬ p 1 2 := fun t => c732 h _x4 _x2 t _x12 _x26 _x23
  have h2 : ¬ p 0 6 := fun t => c1914 h t _x2 _x18 _x25 _x23 _x26
  have h3 : p 0 3 := Classical.byContradiction (fun t => c205 h h2 t _x9 h1 _x15 h0)
  have h4 : p 2 3 := Classical.byContradiction (fun t => c133 h h2 _x1 _x9 t _x15 h0)
  exact c1692 h _x4 h3 h4 _x18 _x27 _x23
theorem c3145 (_x9 : ¬ p 1 3) (_x2 : p 0 2) (_x21 : ¬ p 3 6) (_x15 : ¬ p 2 4) (_x1 : ¬ p 0 1) (_x4 : p 0 4) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 2 6 := fun t => c1912 h _x4 _x2 t _x26 _x27 _x25
  have h1 : ¬ p 1 7 := fun t => c3142 h t _x21 _x15 _x1 _x4 _x25 _x26 _x27
  have h2 : ¬ p 3 5 := fun t => c3137 h t _x4 _x25 _x26 _x27
  have h3 : ¬ p 4 6 := fun t => c3041 h t _x25 _x27 _x26
  have h4 : p 2 7 := Classical.byContradiction (fun t => c2317 h h1 _x9 _x21 h3 _x15 t)
  have h5 : p 1 6 := Classical.byContradiction (fun t => c3143 h t _x9 _x2 _x21 _x15 _x1 _x4 _x25 _x26 _x27)
  have h6 : ¬ p 4 5 := fun t => c3144 h t h5 h4 _x9 _x2 _x15 _x1 _x4 _x25 _x26 _x27
  have h7 : p 1 2 := Classical.byContradiction (fun t => c2083 h _x9 t h0 h3 h6 h2)
  have h8 : p 1 5 := Classical.byContradiction (fun t => c2117 h t _x9 _x21 h0 _x15 h6)
  exact c848 h _x4 _x2 h7 h8 _x27 _x25
theorem c3146 (_x8 : p 1 2) (_x18 : p 2 7) (_x12 : p 1 6) (_x9 : p 1 3) (_x2 : p 0 2) (_x15 : ¬ p 2 4) (_x4 : p 0 4) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 2 3 := fun t => c2380 h _x12 _x9 t _x18 _x27 _x26
  have h1 : ¬ p 4 6 := fun t => c3041 h t _x25 _x27 _x26
  have h2 : ¬ p 3 7 := fun t => c292 h _x4 _x2 _x8 _x9 t _x25
  have h3 : ¬ p 0 7 := fun t => c1010 h t _x2 _x8 _x12 _x26 _x27
  have h4 : ¬ p 0 6 := fun t => c972 h t _x4 _x25 _x18 _x8 _x12
  exact c1821 h h3 h4 h1 _x15 h0 h2
theorem c3147 (_x8 : ¬ p 1 2) (_x23 : ¬ p 4 5) (_x19 : ¬ p 3 4) (_x9 : p 1 3) (_x17 : ¬ p 2 6) (_x21 : ¬ p 3 6) (_x15 : ¬ p 2 4) (_x1 : ¬ p 0 1) (_x4 : p 0 4) (_x24 : ¬ p 4 6) (_x25 : p 4 7) (_x27 : p 5 7) : False := by
  have h0 : p 0 3 := Classical.byContradiction (fun t => c127 h t _x1 _x8 _x15 _x24 _x21)
  have h1 : p 1 5 := Classical.byContradiction (fun t => c2077 h t _x8 _x17 _x21 _x19 _x23)
  exact c1232 h _x4 h0 _x9 h1 _x27 _x25
theorem c3148 (_x23 : ¬ p 4 5) (_x12 : p 1 6) (_x2 : p 0 2) (_x21 : ¬ p 3 6) (_x15 : ¬ p 2 4) (_x1 : ¬ p 0 1) (_x4 : p 0 4) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 1 3 := Classical.byContradiction (fun t => c3145 h t _x2 _x21 _x15 _x1 _x4 _x25 _x26 _x27)
  have h1 : ¬ p 3 4 := fun t => c2500 h _x12 h0 t _x25 _x27 _x26
  have h2 : ¬ p 2 6 := fun t => c1912 h _x4 _x2 t _x26 _x27 _x25
  have h3 : ¬ p 3 5 := fun t => c3137 h t _x4 _x25 _x26 _x27
  have h4 : ¬ p 4 6 := fun t => c3041 h t _x25 _x27 _x26
  have h5 : p 1 2 := Classical.byContradiction (fun t => c3147 h t _x23 h1 h0 h2 _x21 _x15 _x1 _x4 h4 _x25 _x27)
  have h6 : ¬ p 3 7 := fun t => c292 h _x4 _x2 h5 h0 t _x25
  have h7 : ¬ p 2 7 := fun t => c3146 h h5 t _x12 h0 _x2 _x15 _x4 _x25 _x26 _x27
  exact c2635 h h7 h2 h4 _x23 h3 h6
theorem c3149 (_x12 : p 1 6) (_x2 : p 0 2) (_x21 : ¬ p 3 6) (_x15 : ¬ p 2 4) (_x1 : ¬ p 0 1) (_x4 : p 0 4) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 1 3 := Classical.byContradiction (fun t => c3145 h t _x2 _x21 _x15 _x1 _x4 _x25 _x26 _x27)
  have h1 : ¬ p 4 6 := fun t => c3041 h t _x25 _x27 _x26
  have h2 : p 4 5 := Classical.byContradiction (fun t => c3148 h t _x12 _x2 _x21 _x15 _x1 _x4 _x25 _x26 _x27)
  have h3 : ¬ p 0 3 := fun t => c1116 h _x4 t h0 _x12 _x26 h2
  have h4 : ¬ p 1 2 := fun t => c732 h _x4 _x2 t _x12 _x26 h2
  exact c127 h h3 _x1 h4 _x15 h1 _x21
theorem c3150 (_x8 : ¬ p 1 2) (_x9 : p 1 3) (_x21 : ¬ p 3 6) (_x15 : ¬ p 2 4) (_x1 : ¬ p 0 1) (_x20 : ¬ p 3 5) (_x4 : p 0 4) (_x24 : ¬ p 4 6) (_x25 : p 4 7) (_x27 : p 5 7) : False := by
  have h0 : p 0 3 := Classical.byContradiction (fun t => c127 h t _x1 _x8 _x15 _x24 _x21)
  have h1 : p 1 5 := Classical.byContradiction (fun t => c2061 h t _x8 _x15 _x24 _x21 _x20)
  exact c1232 h _x4 h0 _x9 h1 _x27 _x25
theorem c3151 (_x2 : p 0 2) (_x21 : ¬ p 3 6) (_x15 : ¬ p 2 4) (_x1 : ¬ p 0 1) (_x4 : p 0 4) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 1 7 := fun t => c3142 h t _x21 _x15 _x1 _x4 _x25 _x26 _x27
  have h1 : ¬ p 3 5 := fun t => c3137 h t _x4 _x25 _x26 _x27
  have h2 : ¬ p 4 6 := fun t => c3041 h t _x25 _x27 _x26
  have h3 : ¬ p 2 6 := fun t => c1912 h _x4 _x2 t _x26 _x27 _x25
  have h4 : p 1 3 := Classical.byContradiction (fun t => c3145 h t _x2 _x21 _x15 _x1 _x4 _x25 _x26 _x27)
  have h5 : ¬ p 1 6 := fun t => c3149 h t _x2 _x21 _x15 _x1 _x4 _x25 _x26 _x27
  have h6 : p 2 3 := Classical.byContradiction (fun t => c3139 h h5 t h4 _x15 _x1 h1 _x4 h2 _x25 _x27)
  have h7 : p 1 2 := Classical.byContradiction (fun t => c3150 h t h4 _x21 _x15 _x1 h1 _x4 h2 _x25 _x27)
  have h8 : ¬ p 3 7 := fun t => c292 h _x4 _x2 h7 h4 t _x25
  have h9 : p 1 4 := Classical.byContradiction (fun t => c2325 h h0 t _x15 h3 _x21 h8)
  have h10 : p 2 5 := Classical.byContradiction (fun t => c2415 h h0 h5 h3 t h1 h8)
  exact c2216 h h9 h4 h6 h10 _x27 _x25
theorem c3152 (_x12 : ¬ p 1 6) (_x8 : p 1 2) (_x9 : p 1 3) (_x2 : ¬ p 0 2) (_x21 : ¬ p 3 6) (_x15 : ¬ p 2 4) (_x1 : ¬ p 0 1) (_x20 : ¬ p 3 5) (_x25 : p 4 7) (_x27 : p 5 7) : False := by
  have h0 : p 2 5 := Classical.byContradiction (fun t => c403 h _x2 _x1 _x12 _x21 _x20 t)
  have h1 : p 3 4 := Classical.byContradiction (fun t => c163 h _x2 _x1 _x12 _x21 t _x15)
  exact c2196 h _x9 _x8 h0 _x27 _x25 h1
theorem c3153 (_x21 : ¬ p 3 6) (_x15 : ¬ p 2 4) (_x1 : ¬ p 0 1) (_x4 : p 0 4) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 3 5 := fun t => c3137 h t _x4 _x25 _x26 _x27
  have h1 : ¬ p 4 6 := fun t => c3041 h t _x25 _x27 _x26
  have h2 : ¬ p 1 7 := fun t => c3142 h t _x21 _x15 _x1 _x4 _x25 _x26 _x27
  have h3 : ¬ p 0 2 := fun t => c3151 h t _x21 _x15 _x1 _x4 _x25 _x26 _x27
  have h4 : p 1 3 := Classical.byContradiction (fun t => c143 h h3 _x1 t _x21 h1 _x15)
  have h5 : p 0 5 := Classical.byContradiction (fun t => c1533 h t h3 _x15 h1 _x21 h0)
  have h6 : p 1 2 := Classical.byContradiction (fun t => c3150 h t h4 _x21 _x15 _x1 h0 _x4 h1 _x25 _x27)
  have h7 : p 1 6 := Classical.byContradiction (fun t => c3152 h t h6 h4 h3 _x21 _x15 _x1 h0 _x25 _x27)
  have h8 : ¬ p 3 4 := fun t => c2500 h h7 h4 t _x25 _x27 _x26
  have h9 : p 3 7 := Classical.byContradiction (fun t => c283 h h3 _x1 h2 t h8 _x15)
  have h10 : p 1 5 := Classical.byContradiction (fun t => c43 h h3 _x1 t h0 h8 _x15)
  exact c1284 h h5 _x4 _x25 h9 h4 h10
theorem c3154 (_x8 : p 1 2) (_x16 : p 2 5) (_x9 : p 1 3) (_x3 : ¬ p 0 3) (_x21 : p 3 6) (_x15 : ¬ p 2 4) (_x1 : ¬ p 0 1) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 1 4 := fun t => c2512 h t _x9 _x21 _x26 _x27 _x25
  have h1 : ¬ p 2 7 := fun t => c2376 h _x9 _x8 t _x27 _x26 _x21
  have h2 : ¬ p 3 4 := fun t => c2196 h _x9 _x8 _x16 _x27 _x25 t
  have h3 : p 3 7 := Classical.byContradiction (fun t => c267 h _x3 _x1 h0 _x15 h1 t)
  have h4 : p 1 7 := Classical.byContradiction (fun t => c279 h _x3 _x1 t h1 _x15 h2)
  exact c2358 h h4 _x8 _x16 _x26 _x21 h3
theorem c3155 (_x9 : p 1 3) (_x2 : ¬ p 0 2) (_x15 : ¬ p 2 4) (_x1 : ¬ p 0 1) (_x4 : p 0 4) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 3 6 := Classical.byContradiction (fun t => c3153 h t _x15 _x1 _x4 _x25 _x26 _x27)
  have h1 : ¬ p 0 3 := fun t => c1984 h _x4 t h0 _x26 _x27 _x25
  have h2 : ¬ p 3 5 := fun t => c3137 h t _x4 _x25 _x26 _x27
  have h3 : ¬ p 4 6 := fun t => c3041 h t _x25 _x27 _x26
  have h4 : ¬ p 1 4 := fun t => c2512 h t _x9 h0 _x26 _x27 _x25
  have h5 : p 2 5 := Classical.byContradiction (fun t => c27 h h1 _x1 h4 _x15 t h2)
  have h6 : p 1 5 := Classical.byContradiction (fun t => c71 h h1 _x2 _x15 h4 t h2)
  have h7 : ¬ p 1 2 := fun t => c3154 h t h5 _x9 h1 h0 _x15 _x1 _x25 _x26 _x27
  have h8 : p 4 5 := Classical.byContradiction (fun t => c7 h h1 _x1 h7 _x15 t h2)
  have h9 : ¬ p 1 7 := fun t => c2510 h t _x9 h0 _x26 h8 _x25
  have h10 : ¬ p 0 6 := fun t => c1158 h t _x4 h8 h6 _x9 h0
  have h11 : p 3 7 := Classical.byContradiction (fun t => c311 h h1 _x2 _x15 h4 h9 t)
  have h12 : p 0 7 := Classical.byContradiction (fun t => c983 h t h10 h3 _x15 h7 h9)
  have h13 : p 2 3 := Classical.byContradiction (fun t => c213 h h10 h1 t h7 h4 h3)
  exact c1734 h h12 _x4 h8 h5 h13 h11
theorem c3156 (_x8 : ¬ p 1 2) (_x9 : ¬ p 1 3) (_x2 : ¬ p 0 2) (_x3 : ¬ p 0 3) (_x21 : p 3 6) (_x15 : ¬ p 2 4) (_x1 : ¬ p 0 1) (_x20 : ¬ p 3 5) (_x4 : p 0 4) (_x24 : ¬ p 4 6) (_x25 : p 4 7) (_x27 : p 5 7) : False := by
  have h0 : p 4 5 := Classical.byContradiction (fun t => c23 h _x2 _x1 _x9 _x20 t _x15)
  have h1 : p 1 6 := Classical.byContradiction (fun t => c195 h _x3 _x2 _x15 _x24 t _x9)
  have h2 : p 0 6 := Classical.byContradiction (fun t => c205 h t _x3 _x9 _x8 _x15 _x24)
  have h3 : ¬ p 3 7 := fun t => c2000 h h2 _x4 h0 _x27 t _x21
  have h4 : ¬ p 1 7 := fun t => c1472 h h2 _x4 h0 _x27 t h1
  have h5 : p 0 5 := Classical.byContradiction (fun t => c537 h t _x2 _x8 h4 h3 _x20)
  have h6 : p 3 4 := Classical.byContradiction (fun t => c283 h _x2 _x1 h4 h3 t _x15)
  exact c2028 h h2 h5 _x27 _x25 h6 _x21
theorem c3157 (_x22 : ¬ p 3 7) (_x18 : ¬ p 2 7) (_x12 : p 1 6) (_x2 : ¬ p 0 2) (_x3 : ¬ p 0 3) (_x15 : ¬ p 2 4) (_x1 : ¬ p 0 1) (_x20 : ¬ p 3 5) (_x4 : p 0 4) (_x24 : ¬ p 4 6) (_x25 : p 4 7) (_x27 : p 5 7) : False := by
  have h0 : p 1 5 := Classical.byContradiction (fun t => c511 h _x2 _x1 t _x20 _x22 _x18)
  have h1 : p 0 6 := Classical.byContradiction (fun t => c1791 h t _x3 _x22 _x18 _x15 _x24)
  exact c1484 h h1 _x4 _x25 _x27 h0 _x12
theorem c3158 (_x2 : ¬ p 0 2) (_x15 : ¬ p 2 4) (_x1 : ¬ p 0 1) (_x4 : p 0 4) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 3 6 := Classical.byContradiction (fun t => c3153 h t _x15 _x1 _x4 _x25 _x26 _x27)
  have h1 : ¬ p 0 3 := fun t => c1984 h _x4 t h0 _x26 _x27 _x25
  have h2 : ¬ p 3 5 := fun t => c3137 h t _x4 _x25 _x26 _x27
  have h3 : ¬ p 4 6 := fun t => c3041 h t _x25 _x27 _x26
  have h4 : ¬ p 1 3 := fun t => c3155 h t _x2 _x15 _x1 _x4 _x25 _x26 _x27
  have h5 : p 1 6 := Classical.byContradiction (fun t => c195 h h1 _x2 _x15 h3 t h4)
  have h6 : p 4 5 := Classical.byContradiction (fun t => c23 h _x2 _x1 h4 h2 t _x15)
  have h7 : p 1 2 := Classical.byContradiction (fun t => c3156 h t h4 _x2 h1 h0 _x15 _x1 h2 _x4 h3 _x25 _x27)
  have h8 : ¬ p 2 7 := fun t => c2442 h h5 h7 t _x25 h6 _x26
  have h9 : p 3 7 := Classical.byContradiction (fun t => c3157 h t h8 h5 _x2 h1 _x15 _x1 h2 _x4 h3 _x25 _x27)
  have h10 : ¬ p 2 3 := fun t => c2356 h h5 h7 t h9 _x27 _x26
  have h11 : ¬ p 0 6 := fun t => c2000 h t _x4 h6 _x27 h9 h0
  exact c133 h h11 _x1 h4 h10 _x15 h3
theorem c3159 (_x23 : p 4 5) (_x22 : p 3 7) (_x9 : ¬ p 1 3) (_x2 : p 0 2) (_x21 : p 3 6) (_x15 : ¬ p 2 4) (_x1 : ¬ p 0 1) (_x4 : p 0 4) (_x24 : ¬ p 4 6) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 2 3 := fun t => c1524 h _x4 _x2 t _x21 _x26 _x23
  have h1 : ¬ p 0 6 := fun t => c2000 h t _x4 _x23 _x27 _x22 _x21
  exact c133 h h1 _x1 _x9 h0 _x15 _x24
theorem c3160 (_x22 : p 3 7) (_x8 : p 1 2) (_x9 : ¬ p 1 3) (_x15 : ¬ p 2 4) (_x1 : ¬ p 0 1) (_x4 : p 0 4) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 2 := Classical.byContradiction (fun t => c3158 h t _x15 _x1 _x4 _x25 _x26 _x27)
  have h1 : ¬ p 2 6 := fun t => c1912 h _x4 h0 t _x26 _x27 _x25
  have h2 : p 3 6 := Classical.byContradiction (fun t => c3153 h t _x15 _x1 _x4 _x25 _x26 _x27)
  have h3 : ¬ p 0 3 := fun t => c1984 h _x4 t h2 _x26 _x27 _x25
  have h4 : ¬ p 3 5 := fun t => c3137 h t _x4 _x25 _x26 _x27
  have h5 : ¬ p 4 6 := fun t => c3041 h t _x25 _x27 _x26
  have h6 : ¬ p 0 5 := fun t => c2010 h t _x4 _x25 _x22 h2 _x26
  have h7 : ¬ p 4 5 := fun t => c3159 h t _x22 _x9 h0 h2 _x15 _x1 _x4 h5 _x26 _x27
  have h8 : p 1 6 := Classical.byContradiction (fun t => c1099 h h3 _x1 t h5 h7 h4)
  have h9 : p 2 3 := Classical.byContradiction (fun t => c1569 h h6 h3 t h1 h5 h7)
  exact c2356 h h8 _x8 h9 _x22 _x27 _x26
theorem c3161 (_x23 : ¬ p 4 5) (_x22 : ¬ p 3 7) (_x8 : p 1 2) (_x9 : ¬ p 1 3) (_x17 : ¬ p 2 6) (_x3 : ¬ p 0 3) (_x1 : ¬ p 0 1) (_x20 : ¬ p 3 5) (_x4 : p 0 4) (_x24 : ¬ p 4 6) (_x25 : p 4 7) : False := by
  have h0 : p 1 6 := Classical.byContradiction (fun t => c1099 h _x3 _x1 t _x24 _x23 _x20)
  have h1 : p 0 6 := Classical.byContradiction (fun t => c1061 h t _x1 _x9 _x20 _x23 _x24)
  have h2 : p 2 7 := Classical.byContradiction (fun t => c2635 h t _x17 _x24 _x23 _x20 _x22)
  exact c972 h h1 _x4 _x25 h2 _x8 h0
theorem c3162 (_x8 : p 1 2) (_x9 : ¬ p 1 3) (_x15 : ¬ p 2 4) (_x1 : ¬ p 0 1) (_x4 : p 0 4) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 2 := Classical.byContradiction (fun t => c3158 h t _x15 _x1 _x4 _x25 _x26 _x27)
  have h1 : ¬ p 2 6 := fun t => c1912 h _x4 h0 t _x26 _x27 _x25
  have h2 : p 3 6 := Classical.byContradiction (fun t => c3153 h t _x15 _x1 _x4 _x25 _x26 _x27)
  have h3 : ¬ p 0 3 := fun t => c1984 h _x4 t h2 _x26 _x27 _x25
  have h4 : ¬ p 3 5 := fun t => c3137 h t _x4 _x25 _x26 _x27
  have h5 : ¬ p 4 6 := fun t => c3041 h t _x25 _x27 _x26
  have h6 : ¬ p 3 7 := fun t => c3160 h t _x8 _x9 _x15 _x1 _x4 _x25 _x26 _x27
  have h7 : p 4 5 := Classical.byContradiction (fun t => c3161 h t h6 _x8 _x9 h1 h3 _x1 h4 _x4 h5 _x25)
  have h8 : ¬ p 2 3 := fun t => c1524 h _x4 h0 t h2 _x26 h7
  have h9 : ¬ p 1 6 := fun t => c732 h _x4 h0 _x8 t _x26 h7
  have h10 : ¬ p 1 7 := fun t => c852 h _x4 h0 _x8 t _x27 h7
  exact c2349 h h10 h9 h5 _x15 h8 h6
theorem c3163 (_x9 : ¬ p 1 3) (_x15 : ¬ p 2 4) (_x1 : ¬ p 0 1) (_x4 : p 0 4) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 2 := Classical.byContradiction (fun t => c3158 h t _x15 _x1 _x4 _x25 _x26 _x27)
  have h1 : ¬ p 2 6 := fun t => c1912 h _x4 h0 t _x26 _x27 _x25
  have h2 : p 3 6 := Classical.byContradiction (fun t => c3153 h t _x15 _x1 _x4 _x25 _x26 _x27)
  have h3 : ¬ p 0 3 := fun t => c1984 h _x4 t h2 _x26 _x27 _x25
  have h4 : ¬ p 3 5 := fun t => c3137 h t _x4 _x25 _x26 _x27
  have h5 : ¬ p 4 6 := fun t => c3041 h t _x25 _x27 _x26
  have h6 : ¬ p 1 2 := fun t => c3162 h t _x9 _x15 _x1 _x4 _x25 _x26 _x27
  have h7 : p 0 6 := Classical.byContradiction (fun t => c205 h t h3 _x9 h6 _x15 h5)
  have h8 : p 4 5 := Classical.byContradiction (fun t => c2083 h _x9 h6 h1 h5 t h4)
  have h9 : p 3 4 := Classical.byContradiction (fun t => c131 h h3 _x1 h6 h1 h5 t)
  have h10 : ¬ p 2 7 := fun t => c1914 h h7 h0 t _x25 h8 _x26
  have h11 : ¬ p 3 7 := fun t => c2000 h h7 _x4 h8 _x27 t h2
  have h12 : ¬ p 0 5 := fun t => c2028 h h7 t _x27 _x25 h9 h2
  exact c489 h h12 _x1 h6 h10 h11 h4
theorem c3164 (_x15 : ¬ p 2 4) (_x1 : ¬ p 0 1) (_x4 : p 0 4) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 3 5 := fun t => c3137 h t _x4 _x25 _x26 _x27
  have h1 : ¬ p 4 6 := fun t => c3041 h t _x25 _x27 _x26
  have h2 : p 3 6 := Classical.byContradiction (fun t => c3153 h t _x15 _x1 _x4 _x25 _x26 _x27)
  have h3 : ¬ p 0 3 := fun t => c1984 h _x4 t h2 _x26 _x27 _x25
  have h4 : p 0 2 := Classical.byContradiction (fun t => c3158 h t _x15 _x1 _x4 _x25 _x26 _x27)
  have h5 : ¬ p 2 6 := fun t => c1912 h _x4 h4 t _x26 _x27 _x25
  have h6 : p 1 3 := Classical.byContradiction (fun t => c3163 h t _x15 _x1 _x4 _x25 _x26 _x27)
  have h7 : ¬ p 1 4 := fun t => c2512 h t h6 h2 _x26 _x27 _x25
  have h8 : p 2 5 := Classical.byContradiction (fun t => c27 h h3 _x1 h7 _x15 t h0)
  have h9 : ¬ p 3 4 := fun t => c1546 h _x4 h4 h8 _x26 h2 t
  have h10 : ¬ p 1 2 := fun t => c3154 h t h8 h6 h3 h2 _x15 _x1 _x25 _x26 _x27
  exact c131 h h3 _x1 h10 h5 h1 h9
theorem c3165 (_x21 : p 3 6) (_x9 : p 1 3) (_x1 : ¬ p 0 1) (_x4 : p 0 4) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 2 4 := Classical.byContradiction (fun t => c3164 h t _x1 _x4 _x25 _x26 _x27)
  have h1 : ¬ p 3 5 := fun t => c3137 h t _x4 _x25 _x26 _x27
  have h2 : ¬ p 4 6 := fun t => c3041 h t _x25 _x27 _x26
  have h3 : ¬ p 0 3 := fun t => c1984 h _x4 t _x21 _x26 _x27 _x25
  have h4 : ¬ p 2 3 := fun t => c2584 h h0 t _x21 _x26 _x27 _x25
  have h5 : ¬ p 1 4 := fun t => c2512 h t _x9 _x21 _x26 _x27 _x25
  have h6 : p 2 6 := Classical.byContradiction (fun t => c153 h h3 _x1 h5 h2 t h4)
  have h7 : ¬ p 0 2 := fun t => c1912 h _x4 t h6 _x26 _x27 _x25
  have h8 : ¬ p 1 7 := fun t => c2314 h t _x9 _x21 h6 h0 _x25
  have h9 : p 4 5 := Classical.byContradiction (fun t => c35 h h7 _x1 h5 t h1 h4)
  have h10 : p 1 5 := Classical.byContradiction (fun t => c2991 h h6 h4 h0 h1 _x4 h8 t _x25 _x26 _x27)
  exact c2118 h h10 _x9 _x21 h6 h0 h9
theorem c3166 (_x10 : ¬ p 1 4) (_x7 : ¬ p 0 7) (_x17 : p 2 6) (_x3 : ¬ p 0 3) (_x2 : ¬ p 0 2) (_x21 : ¬ p 3 6) (_x9 : p 1 3) (_x1 : ¬ p 0 1) (_x24 : ¬ p 4 6) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 2 3 := Classical.byContradiction (fun t => c155 h _x2 _x1 _x10 _x24 _x21 t)
  have h1 : p 1 7 := Classical.byContradiction (fun t => c1333 h _x7 _x3 _x21 _x24 _x10 t)
  exact c2378 h h1 _x9 h0 _x17 _x26 _x27
theorem c3167 (_x17 : p 2 6) (_x3 : ¬ p 0 3) (_x2 : ¬ p 0 2) (_x9 : p 1 3) (_x1 : ¬ p 0 1) (_x4 : p 0 4) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 3 6 := fun t => c3165 h t _x9 _x1 _x4 _x25 _x26 _x27
  have h1 : p 2 4 := Classical.byContradiction (fun t => c3164 h t _x1 _x4 _x25 _x26 _x27)
  have h2 : ¬ p 3 5 := fun t => c3137 h t _x4 _x25 _x26 _x27
  have h3 : ¬ p 4 6 := fun t => c3041 h t _x25 _x27 _x26
  have h4 : ¬ p 0 7 := fun t => c1922 h t _x4 h1 _x17 _x26 _x27
  have h5 : p 1 4 := Classical.byContradiction (fun t => c3166 h t h4 _x17 _x3 _x2 h0 _x9 _x1 h3 _x26 _x27)
  have h6 : ¬ p 1 7 := fun t => c2450 h t h5 h1 _x17 _x26 _x27
  have h7 : ¬ p 1 2 := fun t => c2440 h h5 t _x17 _x26 _x27 _x25
  have h8 : p 2 5 := Classical.byContradiction (fun t => c583 h h4 _x3 h2 t h7 h6)
  have h9 : ¬ p 3 7 := fun t => c2244 h h5 _x9 t _x27 h8 h1
  exact c2838 h h0 h4 h7 h8 _x2 h6 _x1 h5 h9 _x25 _x27
theorem c3168 (_x13 : ¬ p 1 7) (_x11 : p 1 5) (_x23 : p 4 5) (_x17 : ¬ p 2 6) (_x3 : ¬ p 0 3) (_x2 : ¬ p 0 2) (_x21 : ¬ p 3 6) (_x9 : p 1 3) (_x15 : p 2 4) (_x1 : ¬ p 0 1) : False := by
  have h0 : p 3 7 := Classical.byContradiction (fun t => c623 h _x2 _x1 _x13 t _x21 _x17)
  have h1 : p 2 7 := Classical.byContradiction (fun t => c619 h _x3 _x1 _x13 t _x17 _x21)
  exact c2238 h _x11 _x9 h0 h1 _x15 _x23
theorem c3169 (_x22 : p 3 7) (_x11 : p 1 5) (_x23 : p 4 5) (_x2 : ¬ p 0 2) (_x21 : ¬ p 3 6) (_x9 : p 1 3) (_x15 : p 2 4) (_x1 : ¬ p 0 1) (_x20 : ¬ p 3 5) (_x25 : p 4 7) (_x26 : p 5 6) : False := by
  have h0 : ¬ p 1 6 := fun t => c2514 h t _x9 _x22 _x25 _x23 _x26
  have h1 : ¬ p 2 5 := fun t => c2242 h _x11 _x9 _x22 _x25 _x15 t
  exact c403 h _x2 _x1 h0 _x21 _x20 h1
theorem c3170 (_x16 : ¬ p 2 5) (_x22 : ¬ p 3 7) (_x6 : ¬ p 0 6) (_x10 : p 1 4) (_x17 : ¬ p 2 6) (_x3 : ¬ p 0 3) (_x1 : ¬ p 0 1) (_x20 : ¬ p 3 5) (_x4 : p 0 4) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 7 := Classical.byContradiction (fun t => c1887 h t _x6 _x17 _x16 _x20 _x22)
  have h1 : p 1 6 := Classical.byContradiction (fun t => c399 h _x3 _x1 t _x17 _x16 _x20)
  exact c1466 h h0 _x4 _x10 h1 _x26 _x27
theorem c3171 (_x3 : ¬ p 0 3) (_x2 : ¬ p 0 2) (_x9 : p 1 3) (_x1 : ¬ p 0 1) (_x4 : p 0 4) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 3 6 := fun t => c3165 h t _x9 _x1 _x4 _x25 _x26 _x27
  have h1 : p 2 4 := Classical.byContradiction (fun t => c3164 h t _x1 _x4 _x25 _x26 _x27)
  have h2 : ¬ p 3 5 := fun t => c3137 h t _x4 _x25 _x26 _x27
  have h3 : ¬ p 4 6 := fun t => c3041 h t _x25 _x27 _x26
  have h4 : ¬ p 2 6 := fun t => c3167 h t _x3 _x2 _x9 _x1 _x4 _x25 _x26 _x27
  have h5 : p 4 5 := Classical.byContradiction (fun t => c1555 h _x3 _x2 h4 h3 t h2)
  have h6 : p 1 5 := Classical.byContradiction (fun t => c391 h _x2 _x1 t h2 h0 h4)
  have h7 : ¬ p 2 3 := fun t => c2212 h h6 _x9 t h1 _x25 _x27
  have h8 : p 1 4 := Classical.byContradiction (fun t => c155 h _x2 _x1 t h3 h0 h7)
  have h9 : p 1 7 := Classical.byContradiction (fun t => c3168 h t h6 h5 h4 _x3 _x2 h0 _x9 h1 _x1)
  have h10 : ¬ p 0 6 := fun t => c1480 h t _x4 _x25 h9 h6 _x26
  have h11 : ¬ p 3 7 := fun t => c3169 h t h6 h5 _x2 h0 _x9 h1 _x1 h2 _x25 _x26
  have h12 : p 2 5 := Classical.byContradiction (fun t => c3170 h t h11 h10 h8 h4 _x3 _x1 h2 _x4 _x26 _x27)
  have h13 : ¬ p 1 6 := fun t => c2494 h h9 t _x26 h12 h1 _x25
  have h14 : ¬ p 3 4 := fun t => c2222 h h9 _x9 t h1 h12 _x27
  exact c167 h _x2 _x1 h13 h3 h14 h7
theorem c3172 (_x2 : ¬ p 0 2) (_x9 : p 1 3) (_x1 : ¬ p 0 1) (_x4 : p 0 4) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 3 6 := fun t => c3165 h t _x9 _x1 _x4 _x25 _x26 _x27
  have h1 : p 2 4 := Classical.byContradiction (fun t => c3164 h t _x1 _x4 _x25 _x26 _x27)
  have h2 : ¬ p 3 5 := fun t => c3137 h t _x4 _x25 _x26 _x27
  have h3 : p 0 3 := Classical.byContradiction (fun t => c3171 h t _x2 _x9 _x1 _x4 _x25 _x26 _x27)
  have h4 : ¬ p 1 5 := fun t => c1232 h _x4 h3 _x9 t _x27 _x25
  have h5 : p 2 6 := Classical.byContradiction (fun t => c391 h _x2 _x1 h4 h2 h0 t)
  have h6 : ¬ p 0 7 := fun t => c1922 h t _x4 h1 h5 _x26 _x27
  have h7 : ¬ p 1 6 := fun t => c212 h _x4 h3 _x9 t h5 h1
  have h8 : p 2 5 := Classical.byContradiction (fun t => c403 h _x2 _x1 h7 h0 h2 t)
  have h9 : ¬ p 3 7 := fun t => c1716 h _x4 h3 t _x27 h8 h1
  have h10 : ¬ p 0 6 := fun t => c1940 h t _x4 _x25 _x27 h8 h5
  exact c1431 h h6 h10 h7 h4 h2 h9
theorem c3173 (_x3 : p 0 3) (_x6 : ¬ p 0 6) (_x17 : ¬ p 2 6) (_x2 : p 0 2) (_x21 : ¬ p 3 6) (_x9 : p 1 3) (_x15 : p 2 4) (_x1 : ¬ p 0 1) (_x20 : ¬ p 3 5) (_x4 : p 0 4) (_x24 : ¬ p 4 6) (_x25 : p 4 7) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 1 5 := fun t => c1232 h _x4 _x3 _x9 t _x27 _x25
  have h1 : ¬ p 1 7 := fun t => c316 h _x3 _x2 _x15 _x25 t _x9
  have h2 : p 3 4 := Classical.byContradiction (fun t => c1081 h _x6 _x1 h0 _x20 t _x24)
  have h3 : p 2 3 := Classical.byContradiction (fun t => c389 h _x6 _x1 h0 _x20 t _x17)
  have h4 : p 2 7 := Classical.byContradiction (fun t => c2401 h h1 h0 _x20 _x21 _x17 t)
  have h5 : ¬ p 4 5 := fun t => c1680 h _x3 _x2 h4 _x27 t h2
  have h6 : ¬ p 0 5 := fun t => c1684 h t _x3 h3 _x15 _x25 _x27
  have h7 : ¬ p 1 2 := fun t => c328 h _x4 _x3 _x9 t h4 _x25
  exact c681 h h6 _x1 h7 _x17 _x24 h5
theorem c3174 (_x11 : ¬ p 1 5) (_x3 : ¬ p 0 3) (_x6 : ¬ p 0 6) (_x17 : ¬ p 2 6) (_x21 : ¬ p 3 6) (_x9 : p 1 3) (_x1 : ¬ p 0 1) (_x20 : ¬ p 3 5) (_x24 : ¬ p 4 6) (_x25 : p 4 7) (_x27 : p 5 7) : False := by
  have h0 : p 2 5 := Classical.byContradiction (fun t => c387 h _x3 _x1 _x11 t _x17 _x21)
  have h1 : p 2 3 := Classical.byContradiction (fun t => c389 h _x6 _x1 _x11 _x20 t _x17)
  have h2 : p 1 4 := Classical.byContradiction (fun t => c1125 h _x6 _x3 _x20 _x11 t _x24)
  exact c2216 h h2 _x9 h1 h0 _x27 _x25
theorem c3175 (_x6 : ¬ p 0 6) (_x17 : ¬ p 2 6) (_x27 : p 5 7) (_x2 : p 0 2) (_x21 : ¬ p 3 6) (_x9 : p 1 3) (_x15 : p 2 4) (_x1 : ¬ p 0 1) (_x20 : ¬ p 3 5) (_x4 : p 0 4) (_x24 : ¬ p 4 6) (_x25 : p 4 7) : False := by
  have h0 : ¬ p 0 3 := fun t => c3173 h t _x6 _x17 _x2 _x21 _x9 _x15 _x1 _x20 _x4 _x24 _x25 _x27
  have h1 : p 1 5 := Classical.byContradiction (fun t => c3174 h t h0 _x6 _x17 _x21 _x9 _x1 _x20 _x24 _x25 _x27)
  have h2 : ¬ p 1 2 := fun t => c848 h _x4 _x2 t h1 _x27 _x25
  have h3 : p 0 5 := Classical.byContradiction (fun t => c369 h t _x1 h2 _x17 _x21 _x20)
  have h4 : p 3 4 := Classical.byContradiction (fun t => c131 h h0 _x1 h2 _x17 _x24 t)
  exact c74 h h3 _x2 _x15 h4 _x9 h1
theorem c3176 (_x9 : p 1 3) (_x1 : ¬ p 0 1) (_x4 : p 0 4) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 2 4 := Classical.byContradiction (fun t => c3164 h t _x1 _x4 _x25 _x26 _x27)
  have h1 : ¬ p 3 5 := fun t => c3137 h t _x4 _x25 _x26 _x27
  have h2 : ¬ p 4 6 := fun t => c3041 h t _x25 _x27 _x26
  have h3 : ¬ p 3 6 := fun t => c3165 h t _x9 _x1 _x4 _x25 _x26 _x27
  have h4 : p 0 2 := Classical.byContradiction (fun t => c3172 h t _x9 _x1 _x4 _x25 _x26 _x27)
  have h5 : ¬ p 2 6 := fun t => c1912 h _x4 h4 t _x26 _x27 _x25
  have h6 : ¬ p 0 6 := fun t => c1900 h t h4 h0 _x25 _x27 _x26
  exact c3175 h h6 h5 _x27 h4 h3 _x9 h0 _x1 h1 _x4 h2 _x25
theorem c3177 (_x11 : p 1 5) (_x3 : ¬ p 0 3) (_x16 : p 2 5) (_x6 : ¬ p 0 6) (_x17 : ¬ p 2 6) (_x2 : p 0 2) (_x21 : ¬ p 3 6) (_x15 : p 2 4) (_x1 : ¬ p 0 1) (_x20 : ¬ p 3 5) (_x4 : p 0 4) (_x24 : ¬ p 4 6) (_x25 : p 4 7) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 1 2 := fun t => c848 h _x4 _x2 t _x11 _x27 _x25
  have h1 : ¬ p 1 7 := fun t => c864 h _x4 _x2 _x16 _x11 t _x25
  have h2 : p 0 5 := Classical.byContradiction (fun t => c369 h t _x1 h0 _x17 _x21 _x20)
  have h3 : p 3 4 := Classical.byContradiction (fun t => c131 h _x3 _x1 h0 _x17 _x24 t)
  have h4 : p 0 7 := Classical.byContradiction (fun t => c655 h t _x3 _x21 _x17 h0 h1)
  have h5 : p 3 7 := Classical.byContradiction (fun t => c657 h _x6 _x3 t h1 h0 _x17)
  exact c1744 h h4 h2 _x16 _x15 h3 h5
theorem c3178 (_x3 : ¬ p 0 3) (_x2 : p 0 2) (_x21 : ¬ p 3 6) (_x1 : ¬ p 0 1) (_x4 : p 0 4) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 3 5 := fun t => c3137 h t _x4 _x25 _x26 _x27
  have h1 : ¬ p 1 3 := fun t => c3176 h t _x1 _x4 _x25 _x26 _x27
  have h2 : ¬ p 2 6 := fun t => c1912 h _x4 _x2 t _x26 _x27 _x25
  have h3 : p 2 4 := Classical.byContradiction (fun t => c3164 h t _x1 _x4 _x25 _x26 _x27)
  have h4 : ¬ p 0 6 := fun t => c1900 h t _x2 h3 _x25 _x27 _x26
  have h5 : p 2 5 := Classical.byContradiction (fun t => c377 h h4 _x1 h1 h0 t h2)
  have h6 : ¬ p 4 6 := fun t => c3041 h t _x25 _x27 _x26
  have h7 : p 4 5 := Classical.byContradiction (fun t => c1061 h h4 _x1 h1 h0 t h6)
  have h8 : ¬ p 1 5 := fun t => c3177 h t _x3 h5 h4 h2 _x2 _x21 h3 _x1 h0 _x4 h6 _x25 _x27
  have h9 : p 3 4 := Classical.byContradiction (fun t => c1081 h h4 _x1 h8 h0 t h6)
  have h10 : p 2 3 := Classical.byContradiction (fun t => c389 h h4 _x1 h8 h0 t h2)
  have h11 : p 1 4 := Classical.byContradiction (fun t => c1125 h h4 _x3 h0 h8 t h6)
  have h12 : p 1 2 := Classical.byContradiction (fun t => c461 h h4 _x3 h0 h8 t h2)
  have h13 : ¬ p 3 7 := fun t => c2194 h h11 h12 h5 _x27 t h9
  have h14 : ¬ p 0 7 := fun t => c1634 h t _x2 h10 h9 h7 _x27
  have h15 : ¬ p 1 6 := fun t => c2042 h t h12 h10 h9 h7 _x26
  exact c1431 h h14 h4 h15 h8 h0 h13
theorem c3179 (_x2 : p 0 2) (_x21 : ¬ p 3 6) (_x1 : ¬ p 0 1) (_x4 : p 0 4) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 1 3 := fun t => c3176 h t _x1 _x4 _x25 _x26 _x27
  have h1 : p 2 4 := Classical.byContradiction (fun t => c3164 h t _x1 _x4 _x25 _x26 _x27)
  have h2 : ¬ p 3 5 := fun t => c3137 h t _x4 _x25 _x26 _x27
  have h3 : ¬ p 4 6 := fun t => c3041 h t _x25 _x27 _x26
  have h4 : ¬ p 2 6 := fun t => c1912 h _x4 _x2 t _x26 _x27 _x25
  have h5 : ¬ p 0 6 := fun t => c1900 h t _x2 h1 _x25 _x27 _x26
  have h6 : p 4 5 := Classical.byContradiction (fun t => c1061 h h5 _x1 h0 h2 t h3)
  have h7 : p 2 5 := Classical.byContradiction (fun t => c377 h h5 _x1 h0 h2 t h4)
  have h8 : p 0 3 := Classical.byContradiction (fun t => c3178 h t _x2 _x21 _x1 _x4 _x25 _x26 _x27)
  have h9 : ¬ p 3 7 := fun t => c1652 h h8 _x2 h1 h6 _x27 t
  have h10 : ¬ p 2 3 := fun t => c1688 h _x4 h8 t h7 _x27 _x25
  have h11 : ¬ p 3 4 := fun t => c1668 h h8 _x2 h7 _x27 _x25 t
  have h12 : p 2 7 := Classical.byContradiction (fun t => c607 h h5 _x1 h0 h9 t h4)
  have h13 : p 1 5 := Classical.byContradiction (fun t => c389 h h5 _x1 t h2 h10 h4)
  have h14 : p 1 4 := Classical.byContradiction (fun t => c149 h h5 _x1 t h11 h10 h4)
  exact c876 h _x4 _x2 h12 _x27 h13 h14
theorem c3180 (_x3 : p 0 3) (_x16 : p 2 5) (_x17 : ¬ p 2 6) (_x21 : ¬ p 3 6) (_x1 : ¬ p 0 1) (_x4 : p 0 4) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 6 := fun t => c3041 h t _x25 _x27 _x26
  have h1 : ¬ p 1 3 := fun t => c3176 h t _x1 _x4 _x25 _x26 _x27
  have h2 : ¬ p 0 2 := fun t => c3179 h t _x21 _x1 _x4 _x25 _x26 _x27
  have h3 : p 3 4 := Classical.byContradiction (fun t => c139 h h2 _x1 h1 t h0 _x17)
  have h4 : p 2 4 := Classical.byContradiction (fun t => c3164 h t _x1 _x4 _x25 _x26 _x27)
  have h5 : ¬ p 3 7 := fun t => c1716 h _x4 _x3 t _x27 _x16 h4
  have h6 : ¬ p 0 7 := fun t => c1694 h t _x3 h3 h4 _x16 _x27
  have h7 : p 1 7 := Classical.byContradiction (fun t => c623 h h2 _x1 t h5 _x21 _x17)
  have h8 : p 1 6 := Classical.byContradiction (fun t => c633 h h6 h2 _x17 t h1 h5)
  exact c2494 h h7 h8 _x26 _x16 h4 _x25
theorem c3181 (_x22 : ¬ p 3 7) (_x6 : ¬ p 0 6) (_x17 : ¬ p 2 6) (_x2 : ¬ p 0 2) (_x21 : ¬ p 3 6) (_x9 : ¬ p 1 3) (_x15 : p 2 4) (_x1 : ¬ p 0 1) (_x20 : ¬ p 3 5) (_x4 : p 0 4) (_x25 : p 4 7) (_x26 : p 5 6) : False := by
  have h0 : p 2 5 := Classical.byContradiction (fun t => c377 h _x6 _x1 _x9 _x20 t _x17)
  have h1 : p 1 5 := Classical.byContradiction (fun t => c391 h _x2 _x1 t _x20 _x21 _x17)
  have h2 : p 1 7 := Classical.byContradiction (fun t => c623 h _x2 _x1 t _x22 _x21 _x17)
  have h3 : p 2 7 := Classical.byContradiction (fun t => c607 h _x6 _x1 _x9 _x22 t _x17)
  have h4 : ¬ p 1 6 := fun t => c2494 h h2 t _x26 h0 _x15 _x25
  have h5 : ¬ p 0 5 := fun t => c892 h t _x4 _x15 h3 h2 h1
  exact c437 h h5 _x2 _x17 h4 _x9 _x20
theorem c3182 (_x6 : ¬ p 0 6) (_x17 : ¬ p 2 6) (_x21 : ¬ p 3 6) (_x1 : ¬ p 0 1) (_x4 : p 0 4) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 6 := fun t => c3041 h t _x25 _x27 _x26
  have h1 : ¬ p 1 3 := fun t => c3176 h t _x1 _x4 _x25 _x26 _x27
  have h2 : ¬ p 0 2 := fun t => c3179 h t _x21 _x1 _x4 _x25 _x26 _x27
  have h3 : p 3 4 := Classical.byContradiction (fun t => c139 h h2 _x1 h1 t h0 _x17)
  have h4 : ¬ p 3 5 := fun t => c3137 h t _x4 _x25 _x26 _x27
  have h5 : p 1 5 := Classical.byContradiction (fun t => c391 h h2 _x1 t h4 _x21 _x17)
  have h6 : p 2 4 := Classical.byContradiction (fun t => c3164 h t _x1 _x4 _x25 _x26 _x27)
  have h7 : p 2 5 := Classical.byContradiction (fun t => c377 h _x6 _x1 h1 h4 t _x17)
  have h8 : ¬ p 0 3 := fun t => c3180 h t h7 _x17 _x21 _x1 _x4 _x25 _x26 _x27
  have h9 : p 1 4 := Classical.byContradiction (fun t => c203 h h8 h2 _x17 h0 t h1)
  have h10 : p 3 7 := Classical.byContradiction (fun t => c3181 h t _x6 _x17 h2 _x21 h1 h6 _x1 h4 _x4 _x25 _x26)
  have h11 : ¬ p 1 6 := fun t => c2524 h t h9 h3 h10 _x27 _x26
  have h12 : ¬ p 2 7 := fun t => c2260 h h5 h9 h3 h10 t h7
  have h13 : ¬ p 1 7 := fun t => c2272 h t h5 h7 h6 h3 h10
  exact c641 h h8 h2 h12 h13 h11 _x21
theorem c3183 (_x17 : ¬ p 2 6) (_x21 : ¬ p 3 6) (_x1 : ¬ p 0 1) (_x4 : p 0 4) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 2 := fun t => c3179 h t _x21 _x1 _x4 _x25 _x26 _x27
  have h1 : ¬ p 1 3 := fun t => c3176 h t _x1 _x4 _x25 _x26 _x27
  have h2 : p 2 4 := Classical.byContradiction (fun t => c3164 h t _x1 _x4 _x25 _x26 _x27)
  have h3 : ¬ p 3 5 := fun t => c3137 h t _x4 _x25 _x26 _x27
  have h4 : ¬ p 4 6 := fun t => c3041 h t _x25 _x27 _x26
  have h5 : p 1 5 := Classical.byContradiction (fun t => c391 h h0 _x1 t h3 _x21 _x17)
  have h6 : p 3 4 := Classical.byContradiction (fun t => c139 h h0 _x1 h1 t h4 _x17)
  have h7 : p 0 6 := Classical.byContradiction (fun t => c3182 h t _x17 _x21 _x1 _x4 _x25 _x26 _x27)
  have h8 : ¬ p 0 3 := fun t => c1972 h h7 t h6 _x25 _x27 _x26
  have h9 : ¬ p 2 7 := fun t => c1924 h h7 _x4 h2 t _x27 _x26
  have h10 : ¬ p 1 7 := fun t => c1480 h h7 _x4 _x25 t h5 _x26
  exact c619 h h8 _x1 h10 h9 _x17 _x21
theorem c3184 (_x6 : p 0 6) (_x17 : p 2 6) (_x1 : ¬ p 0 1) (_x4 : p 0 4) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 2 4 := Classical.byContradiction (fun t => c3164 h t _x1 _x4 _x25 _x26 _x27)
  have h1 : ¬ p 0 7 := fun t => c1922 h t _x4 h0 _x17 _x26 _x27
  have h2 : ¬ p 1 3 := fun t => c3176 h t _x1 _x4 _x25 _x26 _x27
  have h3 : ¬ p 3 5 := fun t => c3137 h t _x4 _x25 _x26 _x27
  have h4 : ¬ p 2 7 := fun t => c1924 h _x6 _x4 h0 t _x27 _x26
  have h5 : ¬ p 2 5 := fun t => c1940 h _x6 _x4 _x25 _x27 t _x17
  exact c497 h h1 _x1 h2 h3 h5 h4
theorem c3185 (_x18 : ¬ p 2 7) (_x23 : p 4 5) (_x6 : ¬ p 0 6) (_x7 : ¬ p 0 7) (_x17 : p 2 6) (_x2 : ¬ p 0 2) (_x21 : ¬ p 3 6) (_x9 : ¬ p 1 3) (_x25 : p 4 7) (_x26 : p 5 6) : False := by
  have h0 : p 1 2 := Classical.byContradiction (fun t => c669 h _x7 _x6 _x21 _x9 t _x18)
  have h1 : p 1 7 := Classical.byContradiction (fun t => c639 h _x6 _x2 _x18 t _x9 _x21)
  exact c2438 h h1 h0 _x17 _x26 _x23 _x25
theorem c3186 (_x21 : ¬ p 3 6) (_x1 : ¬ p 0 1) (_x4 : p 0 4) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 1 3 := fun t => c3176 h t _x1 _x4 _x25 _x26 _x27
  have h1 : p 2 4 := Classical.byContradiction (fun t => c3164 h t _x1 _x4 _x25 _x26 _x27)
  have h2 : ¬ p 3 5 := fun t => c3137 h t _x4 _x25 _x26 _x27
  have h3 : ¬ p 4 6 := fun t => c3041 h t _x25 _x27 _x26
  have h4 : ¬ p 0 2 := fun t => c3179 h t _x21 _x1 _x4 _x25 _x26 _x27
  have h5 : p 2 6 := Classical.byContradiction (fun t => c3183 h t _x21 _x1 _x4 _x25 _x26 _x27)
  have h6 : ¬ p 0 7 := fun t => c1922 h t _x4 h1 h5 _x26 _x27
  have h7 : ¬ p 0 6 := fun t => c3184 h t h5 _x1 _x4 _x25 _x26 _x27
  have h8 : p 4 5 := Classical.byContradiction (fun t => c1061 h h7 _x1 h0 h2 t h3)
  have h9 : p 2 7 := Classical.byContradiction (fun t => c3185 h t h8 h7 h6 h5 h4 _x21 h0 _x25 _x26)
  have h10 : ¬ p 0 5 := fun t => c1938 h t _x4 _x25 h9 h5 _x26
  have h11 : p 1 4 := Classical.byContradiction (fun t => c1077 h h10 _x1 t h3 _x21 h2)
  have h12 : ¬ p 1 7 := fun t => c2450 h t h11 h1 h5 _x26 _x27
  have h13 : ¬ p 1 5 := fun t => c2466 h t h11 _x25 h9 h5 _x26
  exact c1435 h h6 h7 _x21 h2 h13 h12
theorem c3187 (_x17 : p 2 6) (_x1 : ¬ p 0 1) (_x4 : p 0 4) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 2 4 := Classical.byContradiction (fun t => c3164 h t _x1 _x4 _x25 _x26 _x27)
  have h1 : p 3 6 := Classical.byContradiction (fun t => c3186 h t _x1 _x4 _x25 _x26 _x27)
  have h2 : ¬ p 2 3 := fun t => c2584 h h0 t h1 _x26 _x27 _x25
  have h3 : ¬ p 1 3 := fun t => c3176 h t _x1 _x4 _x25 _x26 _x27
  have h4 : ¬ p 3 5 := fun t => c3137 h t _x4 _x25 _x26 _x27
  have h5 : ¬ p 4 6 := fun t => c3041 h t _x25 _x27 _x26
  have h6 : ¬ p 0 2 := fun t => c1912 h _x4 t _x17 _x26 _x27 _x25
  have h7 : ¬ p 0 7 := fun t => c1922 h t _x4 h0 _x17 _x26 _x27
  have h8 : ¬ p 0 6 := fun t => c3184 h t _x17 _x1 _x4 _x25 _x26 _x27
  have h9 : p 1 4 := Classical.byContradiction (fun t => c181 h h8 h6 h2 h3 t h5)
  have h10 : p 4 5 := Classical.byContradiction (fun t => c1517 h h8 h6 h2 h4 t h5)
  have h11 : ¬ p 1 7 := fun t => c2450 h t h9 h0 _x17 _x26 _x27
  have h12 : ¬ p 3 7 := fun t => c2600 h _x17 h0 h10 _x27 t h1
  have h13 : p 3 4 := Classical.byContradiction (fun t => c1313 h h8 _x1 h11 h12 t h5)
  have h14 : p 2 5 := Classical.byContradiction (fun t => c553 h h7 h6 t h4 h3 h11)
  exact c2628 h _x17 h14 _x27 _x25 h13 h1
theorem c3188 (_x6 : ¬ p 0 6) (_x1 : ¬ p 0 1) (_x4 : p 0 4) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 6 := fun t => c3041 h t _x25 _x27 _x26
  have h1 : p 3 6 := Classical.byContradiction (fun t => c3186 h t _x1 _x4 _x25 _x26 _x27)
  have h2 : ¬ p 0 3 := fun t => c1984 h _x4 t h1 _x26 _x27 _x25
  have h3 : p 2 4 := Classical.byContradiction (fun t => c3164 h t _x1 _x4 _x25 _x26 _x27)
  have h4 : ¬ p 2 3 := fun t => c2584 h h3 t h1 _x26 _x27 _x25
  have h5 : ¬ p 2 6 := fun t => c3187 h t _x1 _x4 _x25 _x26 _x27
  have h6 : p 1 4 := Classical.byContradiction (fun t => c153 h h2 _x1 t h0 h5 h4)
  have h7 : ¬ p 1 3 := fun t => c3176 h t _x1 _x4 _x25 _x26 _x27
  have h8 : ¬ p 3 5 := fun t => c3137 h t _x4 _x25 _x26 _x27
  have h9 : p 2 5 := Classical.byContradiction (fun t => c377 h _x6 _x1 h7 h8 t h5)
  have h10 : p 1 5 := Classical.byContradiction (fun t => c389 h _x6 _x1 t h8 h4 h5)
  have h11 : ¬ p 3 7 := fun t => c2610 h h9 h3 _x25 t h1 _x26
  have h12 : p 2 7 := Classical.byContradiction (fun t => c607 h _x6 _x1 h7 h11 t h5)
  have h13 : ¬ p 3 4 := fun t => c2594 h h12 h3 t h1 _x26 _x27
  have h14 : ¬ p 0 2 := fun t => c876 h _x4 t h12 _x27 h10 h6
  exact c139 h h14 _x1 h7 h13 h0 h5
theorem c3189 (_x1 : ¬ p 0 1) (_x4 : p 0 4) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 3 5 := fun t => c3137 h t _x4 _x25 _x26 _x27
  have h1 : ¬ p 4 6 := fun t => c3041 h t _x25 _x27 _x26
  have h2 : p 2 4 := Classical.byContradiction (fun t => c3164 h t _x1 _x4 _x25 _x26 _x27)
  have h3 : ¬ p 1 3 := fun t => c3176 h t _x1 _x4 _x25 _x26 _x27
  have h4 : p 3 6 := Classical.byContradiction (fun t => c3186 h t _x1 _x4 _x25 _x26 _x27)
  have h5 : ¬ p 0 3 := fun t => c1984 h _x4 t h4 _x26 _x27 _x25
  have h6 : ¬ p 2 3 := fun t => c2584 h h2 t h4 _x26 _x27 _x25
  have h7 : ¬ p 2 6 := fun t => c3187 h t _x1 _x4 _x25 _x26 _x27
  have h8 : p 1 4 := Classical.byContradiction (fun t => c153 h h5 _x1 t h1 h7 h6)
  have h9 : p 0 6 := Classical.byContradiction (fun t => c3188 h t _x1 _x4 _x25 _x26 _x27)
  have h10 : ¬ p 0 2 := fun t => c1900 h h9 t h2 _x25 _x27 _x26
  have h11 : ¬ p 2 7 := fun t => c1924 h h9 _x4 h2 t _x27 _x26
  have h12 : ¬ p 1 7 := fun t => c1468 h h9 _x4 h8 t _x27 _x26
  have h13 : p 3 4 := Classical.byContradiction (fun t => c139 h h10 _x1 h3 t h1 h7)
  have h14 : p 0 5 := Classical.byContradiction (fun t => c517 h t _x1 h12 h11 h6 h0)
  exact c2028 h h9 h14 _x27 _x25 h13 h4
theorem c3190 (_x6 : p 0 6) (_x17 : ¬ p 2 6) (_x21 : p 3 6) (_x15 : p 2 4) (_x4 : p 0 4) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 2 3 := fun t => c2584 h _x15 t _x21 _x26 _x27 _x25
  have h1 : ¬ p 0 3 := fun t => c1984 h _x4 t _x21 _x26 _x27 _x25
  have h2 : p 0 1 := Classical.byContradiction (fun t => c3189 h t _x4 _x25 _x26 _x27)
  have h3 : ¬ p 1 6 := fun t => c1456 h _x4 h2 t _x26 _x27 _x25
  have h4 : ¬ p 3 5 := fun t => c3137 h t _x4 _x25 _x26 _x27
  have h5 : ¬ p 4 6 := fun t => c3041 h t _x25 _x27 _x26
  have h6 : ¬ p 1 4 := fun t => c1444 h _x6 h2 t _x25 _x27 _x26
  have h7 : ¬ p 0 2 := fun t => c1900 h _x6 t _x15 _x25 _x27 _x26
  have h8 : p 4 5 := Classical.byContradiction (fun t => c2143 h h3 h6 t h4 h0 _x17)
  have h9 : p 1 3 := Classical.byContradiction (fun t => c203 h h1 h7 _x17 h5 h6 t)
  exact c1068 h _x4 h2 h9 _x21 _x26 h8
theorem c3191 (_x9 : p 1 3) (_x17 : ¬ p 2 6) (_x14 : ¬ p 2 3) (_x21 : p 3 6) (_x4 : p 0 4) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 1 := Classical.byContradiction (fun t => c3189 h t _x4 _x25 _x26 _x27)
  have h1 : ¬ p 1 6 := fun t => c1456 h _x4 h0 t _x26 _x27 _x25
  have h2 : ¬ p 3 5 := fun t => c3137 h t _x4 _x25 _x26 _x27
  have h3 : ¬ p 4 5 := fun t => c1068 h _x4 h0 _x9 _x21 _x26 t
  have h4 : ¬ p 1 4 := fun t => c2512 h t _x9 _x21 _x26 _x27 _x25
  exact c2143 h h1 h4 h3 h2 _x14 _x17
theorem c3192 (_x10 : ¬ p 1 4) (_x9 : ¬ p 1 3) (_x6 : ¬ p 0 6) (_x14 : ¬ p 2 3) (_x3 : ¬ p 0 3) (_x15 : p 2 4) (_x1 : p 0 1) (_x20 : ¬ p 3 5) (_x24 : ¬ p 4 6) (_x25 : p 4 7) (_x27 : p 5 7) : False := by
  have h0 : p 1 5 := Classical.byContradiction (fun t => c1125 h _x6 _x3 _x20 t _x10 _x24)
  have h1 : p 0 2 := Classical.byContradiction (fun t => c181 h _x6 t _x14 _x9 _x10 _x24)
  exact c828 h h1 _x1 h0 _x27 _x25 _x15
theorem c3193 (_x2 : p 0 2) (_x10 : p 1 4) (_x6 : ¬ p 0 6) (_x14 : ¬ p 2 3) (_x3 : ¬ p 0 3) (_x15 : p 2 4) (_x12 : ¬ p 1 6) (_x1 : p 0 1) (_x25 : p 4 7) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 1 5 := fun t => c828 h _x2 _x1 t _x27 _x25 _x15
  have h1 : ¬ p 2 5 := fun t => c816 h _x2 _x1 _x10 _x25 _x27 t
  exact c457 h _x6 _x3 _x14 h1 h0 _x12
theorem c3194 (_x17 : ¬ p 2 6) (_x21 : p 3 6) (_x15 : p 2 4) (_x4 : p 0 4) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 2 3 := fun t => c2584 h _x15 t _x21 _x26 _x27 _x25
  have h1 : ¬ p 0 3 := fun t => c1984 h _x4 t _x21 _x26 _x27 _x25
  have h2 : p 0 1 := Classical.byContradiction (fun t => c3189 h t _x4 _x25 _x26 _x27)
  have h3 : ¬ p 1 6 := fun t => c1456 h _x4 h2 t _x26 _x27 _x25
  have h4 : ¬ p 3 5 := fun t => c3137 h t _x4 _x25 _x26 _x27
  have h5 : ¬ p 4 6 := fun t => c3041 h t _x25 _x27 _x26
  have h6 : ¬ p 0 6 := fun t => c3190 h t _x17 _x21 _x15 _x4 _x25 _x26 _x27
  have h7 : ¬ p 1 3 := fun t => c3191 h t _x17 h0 _x21 _x4 _x25 _x26 _x27
  have h8 : p 1 4 := Classical.byContradiction (fun t => c3192 h t h7 h6 h0 h1 _x15 h2 h4 h5 _x25 _x27)
  have h9 : ¬ p 0 2 := fun t => c3193 h t h8 h6 h0 h1 _x15 h3 h2 _x25 _x27
  have h10 : p 1 5 := Classical.byContradiction (fun t => c439 h h1 h9 _x17 h3 t h4)
  have h11 : p 0 5 := Classical.byContradiction (fun t => c437 h t h9 _x17 h3 h7 h4)
  have h12 : p 2 5 := Classical.byContradiction (fun t => c433 h h6 h9 t h4 h7 h3)
  have h13 : ¬ p 3 7 := fun t => c2538 h h10 h8 _x25 t _x21 _x26
  have h14 : p 1 7 := Classical.byContradiction (fun t => c3122 h _x15 t h8 h11 h1 h2 h13 _x25 _x26 _x27)
  exact c834 h h11 h2 h14 _x25 _x15 h12
theorem c3195 (_x21 : p 3 6) (_x15 : p 2 4) (_x4 : p 0 4) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 1 := Classical.byContradiction (fun t => c3189 h t _x4 _x25 _x26 _x27)
  have h1 : ¬ p 1 6 := fun t => c1456 h _x4 h0 t _x26 _x27 _x25
  have h2 : ¬ p 3 5 := fun t => c3137 h t _x4 _x25 _x26 _x27
  have h3 : ¬ p 2 3 := fun t => c2584 h _x15 t _x21 _x26 _x27 _x25
  have h4 : p 2 6 := Classical.byContradiction (fun t => c3194 h t _x21 _x15 _x4 _x25 _x26 _x27)
  have h5 : ¬ p 0 2 := fun t => c1912 h _x4 t h4 _x26 _x27 _x25
  have h6 : ¬ p 1 5 := fun t => c706 h _x4 h0 t _x26 h4 _x15
  have h7 : p 1 7 := Classical.byContradiction (fun t => c2991 h h4 h3 _x15 h2 _x4 t h6 _x25 _x26 _x27)
  have h8 : p 0 6 := Classical.byContradiction (fun t => c425 h t h5 h3 h2 h6 h1)
  exact c934 h h8 h0 h7 _x25 _x15 h4
theorem c3196 (_x14 : ¬ p 2 3) (_x11 : ¬ p 1 5) (_x2 : ¬ p 0 2) (_x17 : p 2 6) (_x21 : ¬ p 3 6) (_x15 : p 2 4) (_x12 : ¬ p 1 6) (_x20 : ¬ p 3 5) (_x25 : p 4 7) (_x27 : p 5 7) : False := by
  have h0 : p 0 5 := Classical.byContradiction (fun t => c427 h t _x2 _x14 _x21 _x12 _x11)
  have h1 : p 0 6 := Classical.byContradiction (fun t => c425 h t _x2 _x14 _x20 _x11 _x12)
  exact c1956 h h1 h0 _x27 _x25 _x15 _x17
theorem c3197 (_x6 : p 0 6) (_x17 : p 2 6) (_x15 : p 2 4) (_x4 : p 0 4) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 3 5 := fun t => c3137 h t _x4 _x25 _x26 _x27
  have h1 : p 0 1 := Classical.byContradiction (fun t => c3189 h t _x4 _x25 _x26 _x27)
  have h2 : ¬ p 1 6 := fun t => c1456 h _x4 h1 t _x26 _x27 _x25
  have h3 : ¬ p 3 6 := fun t => c3195 h t _x15 _x4 _x25 _x26 _x27
  have h4 : ¬ p 0 2 := fun t => c1912 h _x4 t _x17 _x26 _x27 _x25
  have h5 : ¬ p 1 5 := fun t => c706 h _x4 h1 t _x26 _x17 _x15
  have h6 : p 2 3 := Classical.byContradiction (fun t => c3196 h t h5 h4 _x17 h3 _x15 h2 h0 _x25 _x27)
  have h7 : ¬ p 3 4 := fun t => c2572 h _x17 h6 t _x25 _x27 _x26
  have h8 : ¬ p 0 7 := fun t => c1922 h t _x4 _x15 _x17 _x26 _x27
  have h9 : ¬ p 1 4 := fun t => c1444 h _x6 h1 t _x25 _x27 _x26
  have h10 : ¬ p 0 5 := fun t => c1956 h _x6 t _x27 _x25 _x15 _x17
  have h11 : ¬ p 3 7 := fun t => c1812 h _x6 _x4 _x25 t h6 _x17
  exact c1287 h h8 h10 h5 h9 h7 h11
theorem c3198 (_x17 : p 2 6) (_x15 : p 2 4) (_x4 : p 0 4) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 3 6 := fun t => c3195 h t _x15 _x4 _x25 _x26 _x27
  have h1 : p 0 1 := Classical.byContradiction (fun t => c3189 h t _x4 _x25 _x26 _x27)
  have h2 : ¬ p 1 6 := fun t => c1456 h _x4 h1 t _x26 _x27 _x25
  have h3 : ¬ p 3 5 := fun t => c3137 h t _x4 _x25 _x26 _x27
  have h4 : ¬ p 0 2 := fun t => c1912 h _x4 t _x17 _x26 _x27 _x25
  have h5 : ¬ p 1 5 := fun t => c706 h _x4 h1 t _x26 _x17 _x15
  have h6 : ¬ p 0 7 := fun t => c1922 h t _x4 _x15 _x17 _x26 _x27
  have h7 : p 2 3 := Classical.byContradiction (fun t => c3196 h t h5 h4 _x17 h0 _x15 h2 h3 _x25 _x27)
  have h8 : ¬ p 0 6 := fun t => c3197 h t _x17 _x15 _x4 _x25 _x26 _x27
  have h9 : p 1 2 := Classical.byContradiction (fun t => c413 h h8 h4 t h5 h3 h0)
  have h10 : p 3 7 := Classical.byContradiction (fun t => c1431 h h6 h8 h2 h5 h3 t)
  exact c244 h _x4 h1 h9 h7 h10 _x25
theorem c3199 (_x22 : p 3 7) (_x11 : ¬ p 1 5) (_x6 : ¬ p 0 6) (_x14 : p 2 3) (_x17 : ¬ p 2 6) (_x15 : p 2 4) (_x1 : p 0 1) (_x20 : ¬ p 3 5) (_x4 : p 0 4) (_x25 : p 4 7) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 5 := fun t => c1720 h t _x4 _x15 _x14 _x22 _x27
  have h1 : ¬ p 1 7 := fun t => c282 h _x4 _x1 t _x22 _x14 _x15
  have h2 : ¬ p 1 2 := fun t => c244 h _x4 _x1 t _x14 _x22 _x25
  have h3 : p 2 7 := Classical.byContradiction (fun t => c1031 h _x6 h0 _x11 h1 t _x17)
  have h4 : p 1 3 := Classical.byContradiction (fun t => c477 h _x6 h0 _x20 t h2 _x17)
  exact c256 h _x4 _x1 h4 _x14 h3 _x25
theorem c3200 (_x8 : ¬ p 1 2) (_x9 : ¬ p 1 3) (_x11 : ¬ p 1 5) (_x6 : ¬ p 0 6) (_x14 : p 2 3) (_x17 : ¬ p 2 6) (_x15 : p 2 4) (_x20 : ¬ p 3 5) (_x25 : p 4 7) (_x27 : p 5 7) : False := by
  have h0 : p 0 5 := Classical.byContradiction (fun t => c477 h _x6 t _x20 _x9 _x8 _x17)
  have h1 : p 0 3 := Classical.byContradiction (fun t => c461 h _x6 t _x20 _x11 _x8 _x17)
  exact c1684 h h0 h1 _x14 _x15 _x25 _x27
theorem c3201 (_x11 : ¬ p 1 5) (_x6 : ¬ p 0 6) (_x14 : p 2 3) (_x17 : ¬ p 2 6) (_x15 : p 2 4) (_x12 : ¬ p 1 6) (_x1 : p 0 1) (_x20 : ¬ p 3 5) (_x4 : p 0 4) (_x25 : p 4 7) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 3 7 := fun t => c3199 h t _x11 _x6 _x14 _x17 _x15 _x1 _x20 _x4 _x25 _x27
  have h1 : p 0 7 := Classical.byContradiction (fun t => c1431 h t _x6 _x12 _x11 _x20 h0)
  have h2 : p 2 7 := Classical.byContradiction (fun t => c2403 h _x12 _x11 _x20 h0 t _x17)
  have h3 : ¬ p 1 3 := fun t => c254 h h1 _x1 t _x14 _x15 _x25
  have h4 : p 1 2 := Classical.byContradiction (fun t => c3200 h t h3 _x11 _x6 _x14 _x17 _x15 _x20 _x25 _x27)
  have h5 : ¬ p 4 5 := fun t => c804 h _x4 _x1 h4 h2 _x27 t
  have h6 : ¬ p 0 5 := fun t => c796 h t _x1 h4 _x15 _x25 _x27
  have h7 : ¬ p 3 4 := fun t => c242 h h1 _x1 h4 _x14 t _x25
  exact c1175 h _x6 h6 h5 h7 h3 _x12
theorem c3202 (_x6 : ¬ p 0 6) (_x14 : p 2 3) (_x17 : ¬ p 2 6) (_x21 : ¬ p 3 6) (_x15 : p 2 4) (_x12 : ¬ p 1 6) (_x1 : p 0 1) (_x20 : ¬ p 3 5) (_x4 : p 0 4) (_x25 : p 4 7) (_x27 : p 5 7) : False := by
  have h0 : p 1 5 := Classical.byContradiction (fun t => c3201 h t _x6 _x14 _x17 _x15 _x12 _x1 _x20 _x4 _x25 _x27)
  have h1 : ¬ p 2 7 := fun t => c826 h _x4 _x1 h0 _x27 t _x15
  have h2 : ¬ p 0 2 := fun t => c828 h t _x1 h0 _x27 _x25 _x15
  have h3 : ¬ p 1 3 := fun t => c2212 h h0 t _x14 _x15 _x25 _x27
  have h4 : p 1 7 := Classical.byContradiction (fun t => c639 h _x6 h2 h1 t h3 _x21)
  have h5 : p 2 5 := Classical.byContradiction (fun t => c433 h _x6 h2 t _x20 h3 _x12)
  exact c838 h _x4 _x1 h4 _x27 h5 _x15
theorem c3203 (_x9 : ¬ p 1 3) (_x18 : ¬ p 2 7) (_x2 : ¬ p 0 2) (_x10 : ¬ p 1 4) (_x17 : ¬ p 2 6) (_x15 : p 2 4) (_x20 : ¬ p 3 5) (_x4 : p 0 4) (_x24 : ¬ p 4 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 3 := Classical.byContradiction (fun t => c203 h t _x2 _x17 _x24 _x10 _x9)
  have h1 : p 2 5 := Classical.byContradiction (fun t => c2111 h _x10 _x9 _x20 t _x17 _x24)
  have h2 : p 3 7 := Classical.byContradiction (fun t => c2321 h _x10 _x9 t _x18 _x17 _x24)
  exact c1716 h _x4 h0 h2 _x27 h1 _x15
theorem c3204 (_x14 : p 2 3) (_x15 : p 2 4) (_x4 : p 0 4) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 2 6 := fun t => c3198 h t _x15 _x4 _x25 _x26 _x27
  have h1 : ¬ p 3 6 := fun t => c3195 h t _x15 _x4 _x25 _x26 _x27
  have h2 : p 0 1 := Classical.byContradiction (fun t => c3189 h t _x4 _x25 _x26 _x27)
  have h3 : ¬ p 1 6 := fun t => c1456 h _x4 h2 t _x26 _x27 _x25
  have h4 : ¬ p 3 5 := fun t => c3137 h t _x4 _x25 _x26 _x27
  have h5 : ¬ p 4 6 := fun t => c3041 h t _x25 _x27 _x26
  have h6 : p 0 6 := Classical.byContradiction (fun t => c3202 h t _x14 h0 h1 _x15 h3 h2 h4 _x4 _x25 _x27)
  have h7 : ¬ p 1 4 := fun t => c1444 h h6 h2 t _x25 _x27 _x26
  have h8 : ¬ p 0 2 := fun t => c1900 h h6 t _x15 _x25 _x27 _x26
  have h9 : ¬ p 2 7 := fun t => c1924 h h6 _x4 _x15 t _x27 _x26
  have h10 : p 1 3 := Classical.byContradiction (fun t => c3203 h t h9 h8 h7 h0 _x15 h4 _x4 h5 _x27)
  have h11 : ¬ p 3 7 := fun t => c1372 h h6 h2 h10 t _x27 _x26
  have h12 : ¬ p 1 5 := fun t => c2212 h t h10 _x14 _x15 _x25 _x27
  exact c2403 h h3 h12 h4 h11 h9 h0
theorem c3205 (_x6 : p 0 6) (_x15 : p 2 4) (_x4 : p 0 4) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 2 3 := fun t => c3204 h t _x15 _x4 _x25 _x26 _x27
  have h1 : ¬ p 2 6 := fun t => c3198 h t _x15 _x4 _x25 _x26 _x27
  have h2 : ¬ p 3 6 := fun t => c3195 h t _x15 _x4 _x25 _x26 _x27
  have h3 : p 0 1 := Classical.byContradiction (fun t => c3189 h t _x4 _x25 _x26 _x27)
  have h4 : ¬ p 1 6 := fun t => c1456 h _x4 h3 t _x26 _x27 _x25
  have h5 : ¬ p 3 5 := fun t => c3137 h t _x4 _x25 _x26 _x27
  have h6 : ¬ p 4 6 := fun t => c3041 h t _x25 _x27 _x26
  have h7 : ¬ p 1 4 := fun t => c1444 h _x6 h3 t _x25 _x27 _x26
  have h8 : ¬ p 2 7 := fun t => c1924 h _x6 _x4 _x15 t _x27 _x26
  have h9 : p 4 5 := Classical.byContradiction (fun t => c2143 h h4 h7 t h5 h0 h1)
  have h10 : p 1 7 := Classical.byContradiction (fun t => c2335 h t h7 h6 h2 h0 h8)
  exact c1458 h _x6 h3 h10 _x25 h9 _x26
theorem c3206 (_x10 : ¬ p 1 4) (_x18 : ¬ p 2 7) (_x6 : ¬ p 0 6) (_x14 : ¬ p 2 3) (_x17 : ¬ p 2 6) (_x21 : ¬ p 3 6) (_x15 : p 2 4) (_x12 : ¬ p 1 6) (_x1 : p 0 1) (_x20 : ¬ p 3 5) (_x4 : p 0 4) (_x24 : ¬ p 4 6) (_x25 : p 4 7) (_x27 : p 5 7) : False := by
  have h0 : p 4 5 := Classical.byContradiction (fun t => c2143 h _x12 _x10 t _x20 _x14 _x17)
  have h1 : p 1 5 := Classical.byContradiction (fun t => c2145 h t _x10 _x24 _x17 _x14 _x20)
  have h2 : p 1 7 := Classical.byContradiction (fun t => c2335 h t _x10 _x24 _x21 _x14 _x18)
  have h3 : ¬ p 0 2 := fun t => c828 h t _x1 h1 _x27 _x25 _x15
  have h4 : ¬ p 2 5 := fun t => c838 h _x4 _x1 h2 _x27 t _x15
  have h5 : p 1 3 := Classical.byContradiction (fun t => c3203 h t _x18 h3 _x10 _x17 _x15 _x20 _x4 _x24 _x27)
  have h6 : p 3 4 := Classical.byContradiction (fun t => c185 h _x6 h3 _x14 t _x10 _x12)
  have h7 : p 0 7 := Classical.byContradiction (fun t => c1891 h t _x6 _x21 _x20 h4 _x18)
  exact c1178 h h7 _x1 h5 h6 h0 _x27
theorem c3207 (_x23 : p 4 5) (_x7 : p 0 7) (_x16 : ¬ p 2 5) (_x13 : p 1 7) (_x10 : p 1 4) (_x6 : ¬ p 0 6) (_x14 : ¬ p 2 3) (_x15 : p 2 4) (_x12 : ¬ p 1 6) (_x1 : p 0 1) (_x20 : ¬ p 3 5) (_x24 : ¬ p 4 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 2 := fun t => c840 h t _x1 _x13 _x27 _x23 _x15
  have h1 : ¬ p 1 2 := fun t => c794 h _x7 _x1 t _x15 _x23 _x27
  have h2 : p 1 5 := Classical.byContradiction (fun t => c425 h _x6 h0 _x14 _x20 t _x12)
  have h3 : p 3 4 := Classical.byContradiction (fun t => c1537 h _x6 h0 _x16 _x20 t _x24)
  have h4 : p 0 3 := Classical.byContradiction (fun t => c463 h _x6 t _x20 _x16 h1 _x12)
  exact c1238 h _x7 h4 h3 _x10 h2 _x27
theorem c3208 (_x13 : p 1 7) (_x18 : ¬ p 2 7) (_x6 : ¬ p 0 6) (_x14 : ¬ p 2 3) (_x17 : ¬ p 2 6) (_x21 : ¬ p 3 6) (_x15 : p 2 4) (_x12 : ¬ p 1 6) (_x1 : p 0 1) (_x20 : ¬ p 3 5) (_x4 : p 0 4) (_x24 : ¬ p 4 6) (_x25 : p 4 7) (_x27 : p 5 7) : False := by
  have h0 : p 1 4 := Classical.byContradiction (fun t => c3206 h t _x18 _x6 _x14 _x17 _x21 _x15 _x12 _x1 _x20 _x4 _x24 _x25 _x27)
  have h1 : ¬ p 2 5 := fun t => c838 h _x4 _x1 _x13 _x27 t _x15
  have h2 : p 0 7 := Classical.byContradiction (fun t => c1891 h t _x6 _x21 _x20 h1 _x18)
  have h3 : ¬ p 4 5 := fun t => c3207 h t h2 h1 _x13 h0 _x6 _x14 _x15 _x12 _x1 _x20 _x24 _x27
  have h4 : p 0 2 := Classical.byContradiction (fun t => c1517 h _x6 t _x14 _x20 h3 _x24)
  have h5 : p 1 3 := Classical.byContradiction (fun t => c2093 h _x12 t _x14 h1 h3 _x24)
  have h6 : p 3 7 := Classical.byContradiction (fun t => c2635 h _x18 _x17 _x24 h3 _x20 t)
  exact c264 h h4 _x1 h5 h6 _x25 _x15
theorem c3209 (_x18 : ¬ p 2 7) (_x6 : ¬ p 0 6) (_x27 : p 5 7) (_x14 : ¬ p 2 3) (_x17 : ¬ p 2 6) (_x21 : ¬ p 3 6) (_x15 : p 2 4) (_x12 : ¬ p 1 6) (_x1 : p 0 1) (_x20 : ¬ p 3 5) (_x4 : p 0 4) (_x24 : ¬ p 4 6) (_x25 : p 4 7) : False := by
  have h0 : ¬ p 1 7 := fun t => c3208 h t _x18 _x6 _x14 _x17 _x21 _x15 _x12 _x1 _x20 _x4 _x24 _x25 _x27
  have h1 : p 2 5 := Classical.byContradiction (fun t => c2419 h h0 _x12 _x21 _x20 t _x18)
  have h2 : p 0 3 := Classical.byContradiction (fun t => c651 h _x6 t _x14 _x18 h0 _x12)
  have h3 : p 1 5 := Classical.byContradiction (fun t => c2401 h h0 t _x20 _x21 _x17 _x18)
  have h4 : p 3 4 := Classical.byContradiction (fun t => c2351 h h0 _x12 _x24 t _x14 _x18)
  exact c40 h h2 _x1 h3 h1 _x15 h4
theorem c3210 (_x6 : ¬ p 0 6) (_x14 : ¬ p 2 3) (_x27 : p 5 7) (_x25 : p 4 7) (_x17 : ¬ p 2 6) (_x21 : ¬ p 3 6) (_x15 : p 2 4) (_x12 : ¬ p 1 6) (_x1 : p 0 1) (_x20 : ¬ p 3 5) (_x4 : p 0 4) (_x24 : ¬ p 4 6) : False := by
  have h0 : p 2 7 := Classical.byContradiction (fun t => c3209 h t _x6 _x27 _x14 _x17 _x21 _x15 _x12 _x1 _x20 _x4 _x24 _x25)
  have h1 : ¬ p 1 5 := fun t => c826 h _x4 _x1 t _x27 h0 _x15
  have h2 : p 1 4 := Classical.byContradiction (fun t => c2145 h h1 t _x24 _x17 _x14 _x20)
  have h3 : p 0 2 := Classical.byContradiction (fun t => c425 h _x6 t _x14 _x20 h1 _x12)
  have h4 : ¬ p 4 5 := fun t => c812 h h3 _x1 h2 t _x27 h0
  have h5 : p 0 3 := Classical.byContradiction (fun t => c3193 h h3 h2 _x6 _x14 t _x15 _x12 _x1 _x25 _x27)
  have h6 : p 1 2 := Classical.byContradiction (fun t => c2045 h _x12 t _x14 _x20 h4 _x24)
  have h7 : p 3 4 := Classical.byContradiction (fun t => c2159 h _x12 h1 h4 t _x14 _x17)
  exact c252 h h5 _x1 h6 h0 _x25 h7
theorem c3211 (_x15 : p 2 4) (_x4 : p 0 4) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 1 := Classical.byContradiction (fun t => c3189 h t _x4 _x25 _x26 _x27)
  have h1 : ¬ p 1 6 := fun t => c1456 h _x4 h0 t _x26 _x27 _x25
  have h2 : ¬ p 3 5 := fun t => c3137 h t _x4 _x25 _x26 _x27
  have h3 : ¬ p 4 6 := fun t => c3041 h t _x25 _x27 _x26
  have h4 : ¬ p 3 6 := fun t => c3195 h t _x15 _x4 _x25 _x26 _x27
  have h5 : ¬ p 2 6 := fun t => c3198 h t _x15 _x4 _x25 _x26 _x27
  have h6 : ¬ p 2 3 := fun t => c3204 h t _x15 _x4 _x25 _x26 _x27
  have h7 : ¬ p 0 6 := fun t => c3205 h t _x15 _x4 _x25 _x26 _x27
  exact c3210 h h7 h6 _x27 _x25 h5 h4 _x15 h1 h0 h2 _x4 h3
theorem c3212 (_x16 : ¬ p 2 5) (_x6 : ¬ p 0 6) (_x11 : p 1 5) (_x15 : ¬ p 2 4) (_x12 : ¬ p 1 6) (_x20 : ¬ p 3 5) (_x4 : p 0 4) (_x24 : ¬ p 4 6) (_x25 : p 4 7) (_x27 : p 5 7) : False := by
  have h0 : p 0 3 := Classical.byContradiction (fun t => c1581 h _x6 t _x20 _x16 _x15 _x24)
  have h1 : p 1 3 := Classical.byContradiction (fun t => c2109 h _x12 t _x20 _x16 _x15 _x24)
  exact c1232 h _x4 h0 h1 _x11 _x27 _x25
theorem c3213 (_x3 : p 0 3) (_x23 : p 4 5) (_x18 : ¬ p 2 7) (_x11 : p 1 5) (_x15 : ¬ p 2 4) (_x12 : ¬ p 1 6) (_x1 : p 0 1) (_x4 : p 0 4) (_x24 : ¬ p 4 6) (_x25 : p 4 7) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 1 3 := fun t => c1232 h _x4 _x3 t _x11 _x27 _x25
  have h1 : ¬ p 3 7 := fun t => c1208 h _x3 _x1 _x11 _x23 _x25 t
  exact c2319 h _x12 h0 h1 _x18 _x15 _x24
theorem c3214 (_x21 : ¬ p 3 6) (_x6 : ¬ p 0 6) (_x14 : ¬ p 2 3) (_x15 : ¬ p 2 4) (_x12 : ¬ p 1 6) (_x1 : p 0 1) (_x20 : ¬ p 3 5) (_x4 : p 0 4) (_x24 : ¬ p 4 6) (_x25 : p 4 7) (_x27 : p 5 7) : False := by
  have h0 : p 1 5 := Classical.byContradiction (fun t => c2153 h _x12 t _x20 _x14 _x15 _x24)
  have h1 : p 2 5 := Classical.byContradiction (fun t => c3212 h t _x6 h0 _x15 _x12 _x20 _x4 _x24 _x25 _x27)
  have h2 : ¬ p 2 7 := fun t => c820 h _x4 _x1 h0 h1 t _x25
  have h3 : ¬ p 1 2 := fun t => c800 h _x4 _x1 t h1 _x27 _x25
  have h4 : p 0 5 := Classical.byContradiction (fun t => c1625 h _x6 t _x20 _x14 _x15 _x24)
  have h5 : p 4 5 := Classical.byContradiction (fun t => c2057 h _x12 h3 _x15 t _x20 _x21)
  have h6 : ¬ p 0 3 := fun t => c3213 h t h5 h2 h0 _x15 _x12 _x1 _x4 _x24 _x25 _x27
  have h7 : p 1 7 := Classical.byContradiction (fun t => c651 h _x6 h6 _x14 h2 t _x12)
  have h8 : p 1 3 := Classical.byContradiction (fun t => c205 h _x6 h6 t h3 _x15 _x24)
  have h9 : p 3 4 := Classical.byContradiction (fun t => c223 h _x6 h6 t _x15 h3 _x12)
  have h10 : p 0 7 := Classical.byContradiction (fun t => c653 h t h6 _x21 _x12 h3 h2)
  exact c1296 h h10 h4 h5 h9 h8 h7
end A5.SixCert
