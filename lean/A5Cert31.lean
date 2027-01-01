import A5Cert30
namespace A5.SixCert
variable {p : I → I → Prop} (h : NoHex p)
include h
theorem c6249 (_x19 : ¬ p 3 4) (_x15 : p 2 4) (_x8 : ¬ p 1 2) (_x13 : ¬ p 1 7) (_x14 : ¬ p 2 3) (_x24 : ¬ p 4 6) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 3 := Classical.byContradiction (fun t => c6248 h t _x24 _x12 _x27)
  have h1 : ¬ p 0 2 := fun t => c5541 h h0 t
  have h2 : p 0 4 := Classical.byContradiction (fun t => c6152 h t _x24 _x12 _x27)
  have h3 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h4 : p 0 1 := Classical.byContradiction (fun t => c167 h h1 t _x12 _x24 _x19 _x14)
  have h5 : p 2 7 := Classical.byContradiction (fun t => c2351 h _x13 _x12 _x24 _x19 _x14 t)
  have h6 : p 1 5 := Classical.byContradiction (fun t => c2043 h t _x8 _x14 _x19 _x24 h3)
  exact c826 h h2 h4 h6 _x27 h5 _x15
theorem c6250 (_x20 : ¬ p 3 5) (_x22 : p 3 7) (_x8 : ¬ p 1 2) (_x14 : ¬ p 2 3) (_x24 : ¬ p 4 6) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 3 := Classical.byContradiction (fun t => c6248 h t _x24 _x12 _x27)
  have h1 : ¬ p 0 2 := fun t => c5541 h h0 t
  have h2 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h3 : p 1 4 := Classical.byContradiction (fun t => c2047 h t _x8 _x14 _x20 h2 _x24)
  have h4 : p 4 5 := Classical.byContradiction (fun t => c2045 h _x12 _x8 _x14 _x20 t _x24)
  have h5 : p 0 1 := Classical.byContradiction (fun t => c407 h h1 t _x12 h2 _x20 _x14)
  exact c1196 h h0 h5 h3 h4 _x27 _x22
theorem c6251 (_x15 : p 2 4) (_x8 : ¬ p 1 2) (_x13 : ¬ p 1 7) (_x14 : ¬ p 2 3) (_x7 : p 0 7) (_x24 : ¬ p 4 6) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 3 := Classical.byContradiction (fun t => c6248 h t _x24 _x12 _x27)
  have h1 : ¬ p 0 2 := fun t => c5541 h h0 t
  have h2 : p 0 4 := Classical.byContradiction (fun t => c6152 h t _x24 _x12 _x27)
  have h3 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h4 : p 3 4 := Classical.byContradiction (fun t => c6249 h t _x15 _x8 _x13 _x14 _x24 _x12 _x27)
  have h5 : ¬ p 2 5 := fun t => c1694 h _x7 h0 h4 _x15 t _x27
  have h6 : p 4 7 := Classical.byContradiction (fun t => c2429 h _x13 _x8 h5 h3 _x24 t)
  have h7 : p 3 7 := Classical.byContradiction (fun t => c2421 h _x13 _x12 h3 h5 _x14 t)
  have h8 : p 3 5 := Classical.byContradiction (fun t => c6250 h t h7 _x8 _x14 _x24 _x12 _x27)
  have h9 : ¬ p 2 7 := fun t => c1708 h h2 h0 h8 _x27 t _x15
  have h10 : p 4 5 := Classical.byContradiction (fun t => c2491 h _x13 _x12 _x24 t h5 h9)
  have h11 : p 1 4 := Classical.byContradiction (fun t => c2461 h _x13 t _x24 h3 h5 h9)
  have h12 : ¬ p 1 3 := fun t => c1226 h _x7 h0 t h11 h10 _x27
  have h13 : ¬ p 1 5 := fun t => c1260 h h2 h0 h7 _x27 t h11
  have h14 : p 3 6 := Classical.byContradiction (fun t => c2389 h _x13 h12 t h3 h5 h9)
  have h15 : p 0 6 := Classical.byContradiction (fun t => c421 h t h1 _x14 h12 h13 h3)
  exact c2012 h h15 h2 h6 _x27 h8 h14
theorem c6252 (_x18 : ¬ p 2 7) (_x8 : ¬ p 1 2) (_x13 : ¬ p 1 7) (_x14 : ¬ p 2 3) (_x7 : p 0 7) (_x24 : ¬ p 4 6) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 2 4 := fun t => c6251 h t _x8 _x13 _x14 _x7 _x24 _x12 _x27
  have h1 : p 3 7 := Classical.byContradiction (fun t => c2349 h _x13 _x12 _x24 h0 _x14 t)
  have h2 : p 3 5 := Classical.byContradiction (fun t => c6250 h t h1 _x8 _x14 _x24 _x12 _x27)
  have h3 : p 0 4 := Classical.byContradiction (fun t => c6152 h t _x24 _x12 _x27)
  have h4 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h5 : p 4 5 := Classical.byContradiction (fun t => c2495 h _x13 _x12 h4 t h0 _x18)
  have h6 : p 3 4 := Classical.byContradiction (fun t => c2351 h _x13 _x12 _x24 t _x14 _x18)
  have h7 : p 1 5 := Classical.byContradiction (fun t => c2479 h _x13 t h4 _x24 h0 _x18)
  have h8 : ¬ p 1 3 := fun t => c1278 h _x7 h3 h5 h7 t h1
  have h9 : ¬ p 0 1 := fun t => c1206 h _x7 t h7 h5 h6 h1
  have h10 : p 0 6 := Classical.byContradiction (fun t => c133 h t h9 h8 _x14 h0 _x24)
  have h11 : p 4 7 := Classical.byContradiction (fun t => c2307 h _x12 h8 _x14 _x18 t _x24)
  have h12 : p 3 6 := Classical.byContradiction (fun t => c2317 h _x13 h8 t _x24 h0 _x18)
  exact c2012 h h10 h3 h11 _x27 h2 h12
theorem c6253 (_x11 : p 1 5) (_x25 : p 4 7) (_x16 : ¬ p 2 5) (_x22 : p 3 7) (_x14 : ¬ p 2 3) (_x3 : p 0 3) (_x4 : p 0 4) (_x24 : ¬ p 4 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h1 : ¬ p 1 3 := fun t => c1232 h _x4 _x3 t _x11 _x27 _x25
  have h2 : ¬ p 1 4 := fun t => c1260 h _x4 _x3 _x22 _x27 _x11 t
  exact c2095 h h2 h1 _x14 _x16 h0 _x24
theorem c6254 (_x23 : p 4 5) (_x18 : p 2 7) (_x22 : p 3 7) (_x15 : ¬ p 2 4) (_x8 : ¬ p 1 2) (_x13 : ¬ p 1 7) (_x14 : ¬ p 2 3) (_x7 : p 0 7) (_x3 : p 0 3) (_x4 : p 0 4) (_x24 : ¬ p 4 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h1 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h2 : ¬ p 2 5 := fun t => c1712 h _x4 _x3 _x22 _x18 t _x23
  have h3 : p 4 7 := Classical.byContradiction (fun t => c2429 h _x13 _x8 h2 h1 _x24 t)
  have h4 : ¬ p 1 5 := fun t => c6253 h t h3 h2 _x22 _x14 _x3 _x4 _x24 _x27
  have h5 : p 0 1 := Classical.byContradiction (fun t => c707 h h0 t h4 h1 _x24 _x15)
  have h6 : p 1 3 := Classical.byContradiction (fun t => c2091 h h4 t _x14 _x15 _x24 h1)
  have h7 : ¬ p 3 4 := fun t => c1178 h _x7 h5 h6 t _x23 _x27
  exact c2043 h h4 _x8 _x14 h7 _x24 h1
theorem c6255 (_x8 : ¬ p 1 2) (_x13 : ¬ p 1 7) (_x14 : ¬ p 2 3) (_x7 : p 0 7) (_x24 : ¬ p 4 6) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 3 := Classical.byContradiction (fun t => c6248 h t _x24 _x12 _x27)
  have h1 : ¬ p 0 2 := fun t => c5541 h h0 t
  have h2 : p 0 4 := Classical.byContradiction (fun t => c6152 h t _x24 _x12 _x27)
  have h3 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h4 : ¬ p 2 4 := fun t => c6251 h t _x8 _x13 _x14 _x7 _x24 _x12 _x27
  have h5 : p 3 7 := Classical.byContradiction (fun t => c2349 h _x13 _x12 _x24 h4 _x14 t)
  have h6 : p 3 5 := Classical.byContradiction (fun t => c6250 h t h5 _x8 _x14 _x24 _x12 _x27)
  have h7 : p 2 7 := Classical.byContradiction (fun t => c6252 h t _x8 _x13 _x14 _x7 _x24 _x12 _x27)
  have h8 : ¬ p 4 5 := fun t => c6254 h t h7 h5 h4 _x8 _x13 _x14 _x7 h0 h2 _x24 _x27
  have h9 : p 3 4 := Classical.byContradiction (fun t => c2041 h _x12 _x8 _x14 t h8 h3)
  have h10 : p 0 1 := Classical.byContradiction (fun t => c719 h h1 t _x12 h3 h8 h4)
  have h11 : p 1 3 := Classical.byContradiction (fun t => c2089 h _x12 t _x14 h4 h8 h3)
  have h12 : ¬ p 2 5 := fun t => c1730 h _x7 h2 h9 h6 t h7
  have h13 : ¬ p 4 7 := fun t => c1184 h h2 h10 h11 h6 _x27 t
  exact c2429 h _x13 _x8 h12 h3 _x24 h13
theorem c6256 (_x18 : p 2 7) (_x22 : p 3 7) (_x15 : ¬ p 2 4) (_x8 : p 1 2) (_x14 : ¬ p 2 3) (_x24 : ¬ p 4 6) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 3 := Classical.byContradiction (fun t => c6248 h t _x24 _x12 _x27)
  have h1 : ¬ p 0 2 := fun t => c5541 h h0 t
  have h2 : p 0 4 := Classical.byContradiction (fun t => c6152 h t _x24 _x12 _x27)
  have h3 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h4 : ¬ p 1 4 := fun t => c348 h h2 h0 _x22 _x18 _x8 t
  have h5 : p 0 5 := Classical.byContradiction (fun t => c735 h t h1 _x15 h4 _x12 h3)
  have h6 : p 3 5 := Classical.byContradiction (fun t => c2125 h _x12 h4 _x15 _x14 t h3)
  have h7 : ¬ p 1 5 := fun t => c588 h h5 h0 _x22 _x18 _x8 t
  have h8 : ¬ p 0 1 := fun t => c492 h h0 t _x8 _x18 _x27 h6
  exact c707 h h1 h8 h7 h3 _x24 _x15
theorem c6257 (_x15 : ¬ p 2 4) (_x13 : ¬ p 1 7) (_x14 : ¬ p 2 3) (_x7 : p 0 7) (_x24 : ¬ p 4 6) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : p 1 2 := Classical.byContradiction (fun t => c6255 h t _x13 _x14 _x7 _x24 _x12 _x27)
  have h1 : p 0 3 := Classical.byContradiction (fun t => c6248 h t _x24 _x12 _x27)
  have h2 : ¬ p 0 2 := fun t => c5541 h h1 t
  have h3 : p 0 4 := Classical.byContradiction (fun t => c6152 h t _x24 _x12 _x27)
  have h4 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h5 : p 3 7 := Classical.byContradiction (fun t => c2349 h _x13 _x12 _x24 _x15 _x14 t)
  have h6 : ¬ p 2 7 := fun t => c6256 h t h5 _x15 h0 _x14 _x24 _x12 _x27
  have h7 : p 3 5 := Classical.byContradiction (fun t => c2423 h _x13 _x12 h4 t _x14 h6)
  have h8 : p 3 4 := Classical.byContradiction (fun t => c2351 h _x13 _x12 _x24 t _x14 h6)
  have h9 : p 1 5 := Classical.byContradiction (fun t => c2479 h _x13 t h4 _x24 _x15 h6)
  have h10 : ¬ p 1 4 := fun t => c1260 h h3 h1 h5 _x27 h9 t
  have h11 : ¬ p 1 3 := fun t => c1270 h _x7 h3 h8 t h9 _x27
  have h12 : p 0 6 := Classical.byContradiction (fun t => c951 h t h2 h6 _x13 h10 _x24)
  have h13 : p 3 6 := Classical.byContradiction (fun t => c2335 h _x13 h10 _x24 t _x14 h6)
  have h14 : p 4 7 := Classical.byContradiction (fun t => c2307 h _x12 h11 _x14 h6 t _x24)
  exact c2012 h h12 h3 h14 _x27 h7 h13
theorem c6258 (_x18 : ¬ p 2 7) (_x11 : ¬ p 1 5) (_x15 : p 2 4) (_x8 : p 1 2) (_x13 : ¬ p 1 7) (_x14 : ¬ p 2 3) (_x24 : ¬ p 4 6) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 3 := Classical.byContradiction (fun t => c6248 h t _x24 _x12 _x27)
  have h1 : ¬ p 0 2 := fun t => c5541 h h0 t
  have h2 : p 0 4 := Classical.byContradiction (fun t => c6152 h t _x24 _x12 _x27)
  have h3 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h4 : p 0 5 := Classical.byContradiction (fun t => c1025 h t h1 _x18 _x13 _x12 h3)
  have h5 : p 3 5 := Classical.byContradiction (fun t => c2423 h _x13 _x12 h3 t _x14 _x18)
  have h6 : p 3 6 := Classical.byContradiction (fun t => c2407 h _x13 _x11 h3 t _x14 _x18)
  have h7 : p 0 6 := Classical.byContradiction (fun t => c1023 h t h1 _x18 _x13 _x11 h3)
  have h8 : ¬ p 1 3 := fun t => c114 h h4 h2 _x15 _x8 t h5
  have h9 : ¬ p 4 7 := fun t => c2012 h h7 h2 t _x27 h5 h6
  exact c2307 h _x12 h8 _x14 _x18 h9 _x24
theorem c6259 (_x13 : ¬ p 1 7) (_x14 : ¬ p 2 3) (_x7 : p 0 7) (_x24 : ¬ p 4 6) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 3 := Classical.byContradiction (fun t => c6248 h t _x24 _x12 _x27)
  have h1 : ¬ p 0 2 := fun t => c5541 h h0 t
  have h2 : p 0 4 := Classical.byContradiction (fun t => c6152 h t _x24 _x12 _x27)
  have h3 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h4 : p 1 2 := Classical.byContradiction (fun t => c6255 h t _x13 _x14 _x7 _x24 _x12 _x27)
  have h5 : p 2 4 := Classical.byContradiction (fun t => c6257 h t _x13 _x14 _x7 _x24 _x12 _x27)
  have h6 : ¬ p 1 5 := fun t => c886 h _x7 h2 h5 h4 t _x27
  have h7 : p 2 7 := Classical.byContradiction (fun t => c6258 h t h6 h5 h4 _x13 _x14 _x24 _x12 _x27)
  have h8 : ¬ p 3 5 := fun t => c1708 h h2 h0 t _x27 h7 h5
  have h9 : p 0 1 := Classical.byContradiction (fun t => c407 h h1 t _x12 h3 h8 _x14)
  have h10 : ¬ p 4 5 := fun t => c794 h _x7 h9 h4 h5 t _x27
  have h11 : p 3 7 := Classical.byContradiction (fun t => c2563 h _x13 _x12 _x24 h10 h8 t)
  have h12 : ¬ p 1 3 := fun t => c354 h _x7 h2 h5 h4 t h11
  have h13 : ¬ p 4 7 := fun t => c248 h h0 h9 h4 h5 t h11
  exact c2501 h _x13 h12 h8 h3 _x24 h13
theorem c6260 (_x15 : p 2 4) (_x8 : p 1 2) (_x13 : p 1 7) (_x14 : ¬ p 2 3) (_x7 : p 0 7) (_x3 : p 0 3) (_x4 : p 0 4) (_x24 : ¬ p 4 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h1 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h2 : ¬ p 3 4 := fun t => c344 h _x7 _x3 t _x15 _x8 _x13
  have h3 : ¬ p 0 5 := fun t => c888 h t _x4 _x15 _x8 _x13 _x27
  exact c1515 h h3 h0 _x14 h2 _x24 h1
theorem c6261 (_x5 : ¬ p 0 5) (_x15 : ¬ p 2 4) (_x14 : ¬ p 2 3) (_x7 : p 0 7) (_x24 : ¬ p 4 6) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 3 := Classical.byContradiction (fun t => c6248 h t _x24 _x12 _x27)
  have h1 : ¬ p 0 2 := fun t => c5541 h h0 t
  have h2 : p 0 4 := Classical.byContradiction (fun t => c6152 h t _x24 _x12 _x27)
  have h3 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h4 : p 1 3 := Classical.byContradiction (fun t => c423 h _x5 h1 _x14 t _x12 h3)
  have h5 : p 3 4 := Classical.byContradiction (fun t => c1515 h _x5 h1 _x14 t _x24 h3)
  have h6 : p 1 5 := Classical.byContradiction (fun t => c739 h _x5 h1 _x15 _x24 _x12 t)
  exact c1270 h _x7 h2 h5 h4 h6 _x27
theorem c6262 (_x19 : p 3 4) (_x8 : p 1 2) (_x14 : ¬ p 2 3) (_x7 : p 0 7) (_x24 : ¬ p 4 6) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 4 := Classical.byContradiction (fun t => c6152 h t _x24 _x12 _x27)
  have h1 : p 0 3 := Classical.byContradiction (fun t => c6248 h t _x24 _x12 _x27)
  have h2 : p 1 7 := Classical.byContradiction (fun t => c6259 h t _x14 _x7 _x24 _x12 _x27)
  have h3 : ¬ p 2 4 := fun t => c6260 h t _x8 h2 _x14 _x7 h1 h0 _x24 _x27
  have h4 : p 0 5 := Classical.byContradiction (fun t => c6261 h t h3 _x14 _x7 _x24 _x12 _x27)
  have h5 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h6 : ¬ p 1 4 := fun t => c1240 h h4 h1 _x19 t h2 _x27
  have h7 : ¬ p 1 3 := fun t => c1272 h h4 h0 _x19 t h2 _x27
  have h8 : p 3 5 := Classical.byContradiction (fun t => c2125 h _x12 h6 h3 _x14 t h5)
  have h9 : p 2 5 := Classical.byContradiction (fun t => c2095 h h6 h7 _x14 t h5 _x24)
  exact c584 h _x7 h1 h8 h9 _x8 h2
theorem c6263 (_x9 : ¬ p 1 3) (_x19 : ¬ p 3 4) (_x15 : ¬ p 2 4) (_x8 : p 1 2) (_x13 : p 1 7) (_x14 : ¬ p 2 3) (_x7 : p 0 7) (_x4 : p 0 4) (_x12 : ¬ p 1 6) (_x26 : ¬ p 5 6) : False := by
  have h0 : p 4 5 := Classical.byContradiction (fun t => c2089 h _x12 _x9 _x14 _x15 t _x26)
  have h1 : p 2 5 := Classical.byContradiction (fun t => c2101 h _x12 _x9 _x19 _x15 t _x26)
  exact c896 h _x7 _x4 h0 h1 _x8 _x13
theorem c6264 (_x8 : p 1 2) (_x14 : ¬ p 2 3) (_x7 : p 0 7) (_x24 : ¬ p 4 6) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : p 1 7 := Classical.byContradiction (fun t => c6259 h t _x14 _x7 _x24 _x12 _x27)
  have h1 : p 0 3 := Classical.byContradiction (fun t => c6248 h t _x24 _x12 _x27)
  have h2 : p 0 4 := Classical.byContradiction (fun t => c6152 h t _x24 _x12 _x27)
  have h3 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h4 : ¬ p 2 4 := fun t => c6260 h t _x8 h0 _x14 _x7 h1 h2 _x24 _x27
  have h5 : p 0 5 := Classical.byContradiction (fun t => c6261 h t h4 _x14 _x7 _x24 _x12 _x27)
  have h6 : ¬ p 3 4 := fun t => c6262 h t _x8 _x14 _x7 _x24 _x12 _x27
  have h7 : p 1 3 := Classical.byContradiction (fun t => c6263 h t h6 h4 _x8 h0 _x14 _x7 h2 _x12 h3)
  have h8 : ¬ p 2 5 := fun t => c566 h _x7 h1 h7 _x8 t _x27
  have h9 : ¬ p 2 7 := fun t => c568 h h5 h1 h7 _x8 t _x27
  have h10 : p 1 4 := Classical.byContradiction (fun t => c2133 h _x12 t h6 _x14 h8 h3)
  have h11 : p 3 7 := Classical.byContradiction (fun t => c2623 h h9 h8 h3 _x24 h6 t)
  exact c1264 h h5 h2 h10 h7 h11 _x27
theorem c6265 (_x19 : ¬ p 3 4) (_x15 : ¬ p 2 4) (_x8 : ¬ p 1 2) (_x13 : p 1 7) (_x14 : ¬ p 2 3) (_x3 : p 0 3) (_x4 : p 0 4) (_x24 : ¬ p 4 6) (_x12 : ¬ p 1 6) (_x26 : ¬ p 5 6) : False := by
  have h0 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h1 : p 3 5 := Classical.byContradiction (fun t => c2053 h _x12 _x8 _x15 _x19 t _x26)
  have h2 : p 0 1 := Classical.byContradiction (fun t => c167 h h0 t _x12 _x24 _x19 _x14)
  have h3 : p 4 5 := Classical.byContradiction (fun t => c2041 h _x12 _x8 _x14 _x19 t _x26)
  have h4 : ¬ p 4 7 := fun t => c1220 h _x3 h2 _x13 t h3 h1
  have h5 : ¬ p 3 7 := fun t => c1216 h _x4 h2 _x13 t h1 h3
  exact c2283 h _x12 _x8 _x14 h5 h4 _x24
theorem c6266 (_x15 : ¬ p 2 4) (_x14 : ¬ p 2 3) (_x7 : p 0 7) (_x24 : ¬ p 4 6) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 1 2 := fun t => c6264 h t _x14 _x7 _x24 _x12 _x27
  have h1 : p 1 7 := Classical.byContradiction (fun t => c6259 h t _x14 _x7 _x24 _x12 _x27)
  have h2 : p 0 3 := Classical.byContradiction (fun t => c6248 h t _x24 _x12 _x27)
  have h3 : p 0 4 := Classical.byContradiction (fun t => c6152 h t _x24 _x12 _x27)
  have h4 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h5 : p 0 5 := Classical.byContradiction (fun t => c6261 h t _x15 _x14 _x7 _x24 _x12 _x27)
  have h6 : p 3 4 := Classical.byContradiction (fun t => c6265 h t _x15 h0 h1 _x14 h2 h3 _x24 _x12 h4)
  have h7 : ¬ p 1 4 := fun t => c1240 h h5 h2 h6 t h1 _x27
  have h8 : ¬ p 1 3 := fun t => c1272 h h5 h3 h6 t h1 _x27
  have h9 : p 3 5 := Classical.byContradiction (fun t => c2047 h h7 h0 _x14 t h4 _x24)
  have h10 : p 1 5 := Classical.byContradiction (fun t => c2091 h t h8 _x14 _x15 _x24 h4)
  exact c1274 h _x7 h3 h6 h9 h10 h1
theorem c6267 (_x20 : p 3 5) (_x16 : ¬ p 2 5) (_x19 : p 3 4) (_x13 : p 1 7) (_x3 : p 0 3) (_x4 : p 0 4) (_x24 : ¬ p 4 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h1 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h2 : ¬ p 1 4 := fun t => c1252 h _x4 _x3 _x20 _x27 _x13 t
  have h3 : ¬ p 0 1 := fun t => c1222 h _x4 t _x13 _x27 _x20 _x19
  exact c695 h h0 h3 h2 _x24 h1 _x16
theorem c6268 (_x19 : p 3 4) (_x14 : ¬ p 2 3) (_x7 : p 0 7) (_x24 : ¬ p 4 6) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : p 2 4 := Classical.byContradiction (fun t => c6266 h t _x14 _x7 _x24 _x12 _x27)
  have h1 : ¬ p 1 2 := fun t => c6264 h t _x14 _x7 _x24 _x12 _x27
  have h2 : p 1 7 := Classical.byContradiction (fun t => c6259 h t _x14 _x7 _x24 _x12 _x27)
  have h3 : p 0 3 := Classical.byContradiction (fun t => c6248 h t _x24 _x12 _x27)
  have h4 : ¬ p 0 2 := fun t => c5541 h h3 t
  have h5 : p 0 4 := Classical.byContradiction (fun t => c6152 h t _x24 _x12 _x27)
  have h6 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h7 : ¬ p 2 5 := fun t => c1694 h _x7 h3 _x19 h0 t _x27
  have h8 : ¬ p 3 5 := fun t => c6267 h t h7 _x19 h2 h3 h5 _x24 _x27
  have h9 : p 4 5 := Classical.byContradiction (fun t => c2045 h _x12 h1 _x14 h8 t _x24)
  have h10 : p 0 1 := Classical.byContradiction (fun t => c407 h h4 t _x12 h6 h8 _x14)
  exact c1224 h h3 h10 h2 _x27 h9 _x19
theorem c6269 (_x14 : ¬ p 2 3) (_x7 : p 0 7) (_x24 : ¬ p 4 6) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 3 := Classical.byContradiction (fun t => c6248 h t _x24 _x12 _x27)
  have h1 : ¬ p 0 2 := fun t => c5541 h h0 t
  have h2 : p 0 4 := Classical.byContradiction (fun t => c6152 h t _x24 _x12 _x27)
  have h3 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h4 : p 1 7 := Classical.byContradiction (fun t => c6259 h t _x14 _x7 _x24 _x12 _x27)
  have h5 : ¬ p 1 2 := fun t => c6264 h t _x14 _x7 _x24 _x12 _x27
  have h6 : p 2 4 := Classical.byContradiction (fun t => c6266 h t _x14 _x7 _x24 _x12 _x27)
  have h7 : ¬ p 3 4 := fun t => c6268 h t _x14 _x7 _x24 _x12 _x27
  have h8 : p 0 1 := Classical.byContradiction (fun t => c167 h h1 t _x12 _x24 h7 _x14)
  have h9 : p 4 5 := Classical.byContradiction (fun t => c2041 h _x12 h5 _x14 h7 t h3)
  have h10 : ¬ p 2 5 := fun t => c838 h h2 h8 h4 _x27 t h6
  have h11 : ¬ p 1 3 := fun t => c1236 h h2 h0 t h4 _x27 h9
  exact c2075 h h11 h5 h10 h3 _x24 h7
theorem c6270 (_x1 : p 0 1) (_x20 : ¬ p 3 5) (_x10 : ¬ p 1 4) (_x15 : p 2 4) (_x13 : p 1 7) (_x14 : p 2 3) (_x3 : p 0 3) (_x4 : p 0 4) (_x12 : ¬ p 1 6) (_x26 : ¬ p 5 6) : False := by
  have h0 : ¬ p 4 7 := fun t => c286 h _x3 _x1 _x13 t _x15 _x14
  have h1 : ¬ p 3 7 := fun t => c282 h _x4 _x1 _x13 t _x14 _x15
  exact c2535 h _x12 _x10 h0 h1 _x20 _x26
theorem c6271 (_x19 : ¬ p 3 4) (_x11 : ¬ p 1 5) (_x1 : ¬ p 0 1) (_x9 : ¬ p 1 3) (_x20 : ¬ p 3 5) (_x10 : ¬ p 1 4) (_x15 : p 2 4) (_x14 : p 2 3) (_x24 : ¬ p 4 6) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h1 : p 0 3 := Classical.byContradiction (fun t => c6248 h t _x24 _x12 _x27)
  have h2 : ¬ p 0 2 := fun t => c5541 h h1 t
  have h3 : p 2 6 := Classical.byContradiction (fun t => c379 h h2 _x1 _x9 _x20 h0 t)
  have h4 : p 0 5 := Classical.byContradiction (fun t => c1097 h t _x1 _x12 _x24 _x19 _x20)
  have h5 : p 0 6 := Classical.byContradiction (fun t => c1069 h t _x1 _x10 _x19 _x20 h0)
  have h6 : ¬ p 3 7 := fun t => c1884 h h5 h4 _x27 t _x14 h3
  exact c5347 h _x11 _x10 h5 _x15 h3 _x9 h0 h6 h4 _x27 h1
theorem c6272 (_x15 : p 2 4) (_x13 : p 1 7) (_x7 : p 0 7) (_x24 : ¬ p 4 6) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : p 2 3 := Classical.byContradiction (fun t => c6269 h t _x7 _x24 _x12 _x27)
  have h1 : p 0 3 := Classical.byContradiction (fun t => c6248 h t _x24 _x12 _x27)
  have h2 : ¬ p 0 2 := fun t => c5541 h h1 t
  have h3 : p 0 4 := Classical.byContradiction (fun t => c6152 h t _x24 _x12 _x27)
  have h4 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h5 : ¬ p 1 4 := fun t => c338 h _x7 h1 h0 _x15 t _x13
  have h6 : ¬ p 3 5 := fun t => c1718 h _x7 h3 _x15 h0 t _x27
  have h7 : ¬ p 1 3 := fun t => c356 h _x7 h3 _x15 h0 t _x13
  have h8 : ¬ p 0 1 := fun t => c6270 h t h6 h5 _x15 _x13 h0 h1 h3 _x12 h4
  have h9 : p 2 5 := Classical.byContradiction (fun t => c695 h h2 h8 h5 _x24 h4 t)
  have h10 : ¬ p 1 5 := fun t => c890 h _x7 h3 _x15 h9 t _x13
  have h11 : p 3 4 := Classical.byContradiction (fun t => c6271 h t h10 h8 h7 h6 h5 _x15 h0 _x24 _x12 _x27)
  exact c1726 h _x7 h3 h11 h0 h9 _x27
theorem c6273 (_x1 : ¬ p 0 1) (_x13 : p 1 7) (_x7 : p 0 7) (_x24 : ¬ p 4 6) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 2 4 := fun t => c6272 h t _x13 _x7 _x24 _x12 _x27
  have h1 : p 2 3 := Classical.byContradiction (fun t => c6269 h t _x7 _x24 _x12 _x27)
  have h2 : p 0 3 := Classical.byContradiction (fun t => c6248 h t _x24 _x12 _x27)
  have h3 : ¬ p 0 2 := fun t => c5541 h h2 t
  have h4 : p 0 4 := Classical.byContradiction (fun t => c6152 h t _x24 _x12 _x27)
  have h5 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h6 : p 1 5 := Classical.byContradiction (fun t => c707 h h3 _x1 t h5 _x24 h0)
  have h7 : p 4 5 := Classical.byContradiction (fun t => c719 h h3 _x1 _x12 h5 t h0)
  have h8 : ¬ p 1 2 := fun t => c574 h _x7 h2 h1 t h6 _x27
  have h9 : ¬ p 2 5 := fun t => c578 h _x7 h2 h1 t h6 _x13
  have h10 : ¬ p 1 3 := fun t => c1236 h h4 h2 t _x13 _x27 h7
  have h11 : ¬ p 3 4 := fun t => c1242 h _x7 h2 t h7 h6 _x13
  exact c2075 h h10 h8 h9 h5 _x24 h11
theorem c6274 (_x11 : p 1 5) (_x23 : ¬ p 4 5) (_x9 : p 1 3) (_x1 : p 0 1) (_x7 : p 0 7) (_x24 : ¬ p 4 6) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : p 2 3 := Classical.byContradiction (fun t => c6269 h t _x7 _x24 _x12 _x27)
  have h1 : p 0 3 := Classical.byContradiction (fun t => c6248 h t _x24 _x12 _x27)
  have h2 : p 0 4 := Classical.byContradiction (fun t => c6152 h t _x24 _x12 _x27)
  have h3 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h4 : ¬ p 1 2 := fun t => c574 h _x7 h1 h0 t _x11 _x27
  have h5 : ¬ p 2 7 := fun t => c514 h h1 _x1 _x11 _x27 t h0
  have h6 : ¬ p 4 7 := fun t => c1232 h h2 h1 _x9 _x11 _x27 t
  exact c2441 h _x12 h4 h5 h6 _x23 h3
theorem c6275 (_x19 : ¬ p 3 4) (_x13 : p 1 7) (_x7 : p 0 7) (_x24 : ¬ p 4 6) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 3 := Classical.byContradiction (fun t => c6248 h t _x24 _x12 _x27)
  have h1 : p 2 3 := Classical.byContradiction (fun t => c6269 h t _x7 _x24 _x12 _x27)
  have h2 : p 0 1 := Classical.byContradiction (fun t => c6273 h t _x13 _x7 _x24 _x12 _x27)
  have h3 : ¬ p 2 5 := fun t => c526 h h0 h2 _x13 _x27 t h1
  have h4 : ¬ p 2 4 := fun t => c6272 h t _x13 _x7 _x24 _x12 _x27
  have h5 : ¬ p 0 2 := fun t => c5541 h h0 t
  have h6 : p 0 4 := Classical.byContradiction (fun t => c6152 h t _x24 _x12 _x27)
  have h7 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h8 : p 1 3 := Classical.byContradiction (fun t => c2101 h _x12 t _x19 h4 h3 h7)
  have h9 : ¬ p 4 5 := fun t => c1236 h h6 h0 h8 _x13 _x27 t
  have h10 : ¬ p 1 5 := fun t => c6274 h t h9 h8 h2 _x7 _x24 _x12 _x27
  have h11 : p 0 5 := Classical.byContradiction (fun t => c739 h t h5 h4 _x24 _x12 h10)
  have h12 : p 3 6 := Classical.byContradiction (fun t => c2151 h _x12 h10 h3 h4 _x19 t)
  have h13 : p 0 6 := Classical.byContradiction (fun t => c737 h t h5 h4 h9 h10 _x12)
  exact c1426 h h13 h11 _x27 _x13 h8 h12
theorem c6276 (_x13 : p 1 7) (_x7 : p 0 7) (_x24 : ¬ p 4 6) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : p 2 3 := Classical.byContradiction (fun t => c6269 h t _x7 _x24 _x12 _x27)
  have h1 : p 0 3 := Classical.byContradiction (fun t => c6248 h t _x24 _x12 _x27)
  have h2 : ¬ p 0 2 := fun t => c5541 h h1 t
  have h3 : p 0 4 := Classical.byContradiction (fun t => c6152 h t _x24 _x12 _x27)
  have h4 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h5 : ¬ p 2 4 := fun t => c6272 h t _x13 _x7 _x24 _x12 _x27
  have h6 : p 0 1 := Classical.byContradiction (fun t => c6273 h t _x13 _x7 _x24 _x12 _x27)
  have h7 : p 3 4 := Classical.byContradiction (fun t => c6275 h t _x13 _x7 _x24 _x12 _x27)
  have h8 : ¬ p 1 2 := fun t => c360 h _x7 h3 h7 h0 t _x13
  have h9 : ¬ p 3 5 := fun t => c1222 h h3 h6 _x13 _x27 t h7
  have h10 : ¬ p 2 7 := fun t => c278 h h3 h6 _x13 t h0 h7
  have h11 : ¬ p 4 5 := fun t => c1224 h h1 h6 _x13 _x27 t h7
  have h12 : p 4 7 := Classical.byContradiction (fun t => c2441 h _x12 h8 h10 t h11 h4)
  have h13 : p 0 5 := Classical.byContradiction (fun t => c729 h t h2 h8 _x12 _x24 h11)
  have h14 : p 1 3 := Classical.byContradiction (fun t => c2063 h t h8 h5 _x24 h4 h9)
  exact c1180 h h13 h6 h14 h7 h12 _x27
theorem c6277 (_x19 : p 3 4) (_x1 : p 0 1) (_x15 : ¬ p 2 4) (_x7 : p 0 7) (_x24 : ¬ p 4 6) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 1 7 := fun t => c6276 h t _x7 _x24 _x12 _x27
  have h1 : p 2 3 := Classical.byContradiction (fun t => c6269 h t _x7 _x24 _x12 _x27)
  have h2 : p 0 3 := Classical.byContradiction (fun t => c6248 h t _x24 _x12 _x27)
  have h3 : ¬ p 0 2 := fun t => c5541 h h2 t
  have h4 : p 0 4 := Classical.byContradiction (fun t => c6152 h t _x24 _x12 _x27)
  have h5 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h6 : ¬ p 2 5 := fun t => c1726 h _x7 h4 _x19 h1 t _x27
  have h7 : p 4 7 := Classical.byContradiction (fun t => c2493 h h0 _x12 h5 h6 _x15 t)
  have h8 : ¬ p 1 5 := fun t => c1212 h h2 _x1 t _x27 h7 _x19
  have h9 : p 0 5 := Classical.byContradiction (fun t => c739 h t h3 _x15 _x24 _x12 h8)
  have h10 : p 2 7 := Classical.byContradiction (fun t => c2479 h h0 h8 h5 _x24 _x15 t)
  exact c1728 h h9 h4 _x19 h1 h10 _x27
theorem c6278 (_x25 : p 4 7) (_x1 : p 0 1) (_x15 : ¬ p 2 4) (_x7 : p 0 7) (_x24 : ¬ p 4 6) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 3 4 := fun t => c6277 h t _x1 _x15 _x7 _x24 _x12 _x27
  have h1 : ¬ p 1 7 := fun t => c6276 h t _x7 _x24 _x12 _x27
  have h2 : p 2 3 := Classical.byContradiction (fun t => c6269 h t _x7 _x24 _x12 _x27)
  have h3 : p 0 3 := Classical.byContradiction (fun t => c6248 h t _x24 _x12 _x27)
  have h4 : p 0 4 := Classical.byContradiction (fun t => c6152 h t _x24 _x12 _x27)
  have h5 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h6 : ¬ p 2 5 := fun t => c1688 h h4 h3 h2 t _x27 _x25
  have h7 : p 1 3 := Classical.byContradiction (fun t => c2101 h _x12 t h0 _x15 h6 h5)
  have h8 : ¬ p 2 7 := fun t => c256 h h4 _x1 h7 h2 t _x25
  have h9 : ¬ p 3 5 := fun t => c1184 h h4 _x1 h7 t _x27 _x25
  have h10 : ¬ p 1 5 := fun t => c1232 h h4 h3 h7 t _x27 _x25
  exact c2275 h h1 h10 h9 h0 _x15 h8
theorem c6279 (_x1 : p 0 1) (_x15 : ¬ p 2 4) (_x7 : p 0 7) (_x24 : ¬ p 4 6) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 1 7 := fun t => c6276 h t _x7 _x24 _x12 _x27
  have h1 : p 2 3 := Classical.byContradiction (fun t => c6269 h t _x7 _x24 _x12 _x27)
  have h2 : p 0 3 := Classical.byContradiction (fun t => c6248 h t _x24 _x12 _x27)
  have h3 : ¬ p 0 2 := fun t => c5541 h h2 t
  have h4 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h5 : ¬ p 3 4 := fun t => c6277 h t _x1 _x15 _x7 _x24 _x12 _x27
  have h6 : ¬ p 4 7 := fun t => c6278 h t _x1 _x15 _x7 _x24 _x12 _x27
  have h7 : p 2 5 := Classical.byContradiction (fun t => c2493 h h0 _x12 h4 t _x15 h6)
  have h8 : p 3 5 := Classical.byContradiction (fun t => c2565 h h0 _x12 h4 t h5 h6)
  have h9 : p 0 6 := Classical.byContradiction (fun t => c943 h t h3 _x15 h6 h0 _x12)
  have h10 : ¬ p 1 3 := fun t => c494 h _x7 _x1 t h1 h7 _x27
  have h11 : ¬ p 3 6 := fun t => c1890 h _x7 h9 t h1 h7 _x27
  have h12 : ¬ p 2 6 := fun t => c1886 h _x7 h9 t h1 h8 _x27
  exact c2313 h h0 h10 h11 h12 _x15 h6
theorem c6280 (_x15 : ¬ p 2 4) (_x7 : p 0 7) (_x24 : ¬ p 4 6) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : p 2 3 := Classical.byContradiction (fun t => c6269 h t _x7 _x24 _x12 _x27)
  have h1 : p 0 3 := Classical.byContradiction (fun t => c6248 h t _x24 _x12 _x27)
  have h2 : ¬ p 0 2 := fun t => c5541 h h1 t
  have h3 : p 0 4 := Classical.byContradiction (fun t => c6152 h t _x24 _x12 _x27)
  have h4 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h5 : ¬ p 0 1 := fun t => c6279 h t _x15 _x7 _x24 _x12 _x27
  have h6 : p 1 5 := Classical.byContradiction (fun t => c707 h h2 h5 t h4 _x24 _x15)
  have h7 : p 4 5 := Classical.byContradiction (fun t => c719 h h2 h5 _x12 h4 t _x15)
  have h8 : ¬ p 2 7 := fun t => c1692 h h3 h1 h0 t _x27 h7
  have h9 : p 4 7 := Classical.byContradiction (fun t => c927 h h2 h5 _x12 _x24 t h8)
  have h10 : ¬ p 2 5 := fun t => c1688 h h3 h1 h0 t _x27 h9
  have h11 : ¬ p 1 3 := fun t => c1232 h h3 h1 t h6 _x27 h9
  have h12 : p 1 4 := Classical.byContradiction (fun t => c695 h h2 h5 t _x24 h4 h10)
  have h13 : p 3 7 := Classical.byContradiction (fun t => c2391 h _x12 h11 t h8 h10 h4)
  exact c1260 h h3 h1 h13 _x27 h6 h12
theorem c6281 (_x7 : p 0 7) (_x24 : ¬ p 4 6) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 3 := Classical.byContradiction (fun t => c6248 h t _x24 _x12 _x27)
  have h1 : ¬ p 0 2 := fun t => c5541 h h0 t
  have h2 : p 0 4 := Classical.byContradiction (fun t => c6152 h t _x24 _x12 _x27)
  have h3 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h4 : p 2 3 := Classical.byContradiction (fun t => c6269 h t _x7 _x24 _x12 _x27)
  have h5 : ¬ p 1 7 := fun t => c6276 h t _x7 _x24 _x12 _x27
  have h6 : p 2 4 := Classical.byContradiction (fun t => c6280 h t _x7 _x24 _x12 _x27)
  have h7 : ¬ p 4 5 := fun t => c1682 h _x7 h0 h4 h6 t _x27
  have h8 : ¬ p 3 5 := fun t => c1718 h _x7 h2 h6 h4 t _x27
  have h9 : p 3 7 := Classical.byContradiction (fun t => c2563 h h5 _x12 _x24 h7 h8 t)
  have h10 : ¬ p 0 5 := fun t => c1720 h t h2 h6 h4 h9 _x27
  have h11 : ¬ p 2 5 := fun t => c1716 h h2 h0 h9 _x27 t h6
  have h12 : p 2 7 := Classical.byContradiction (fun t => c1025 h h10 h1 t h5 _x12 h3)
  have h13 : p 1 2 := Classical.byContradiction (fun t => c729 h h10 h1 t _x12 _x24 h7)
  have h14 : p 0 1 := Classical.byContradiction (fun t => c715 h h1 t _x12 _x24 h7 h11)
  have h15 : ¬ p 3 4 := fun t => c250 h h2 h14 h13 h12 h9 t
  have h16 : ¬ p 4 7 := fun t => c244 h h2 h14 h13 h4 h9 t
  exact c2565 h h5 _x12 h3 h8 h15 h16
theorem c6282 (_x23 : ¬ p 4 5) (_x13 : ¬ p 1 7) (_x22 : ¬ p 3 7) (_x8 : p 1 2) (_x25 : ¬ p 4 7) (_x15 : p 2 4) (_x7 : ¬ p 0 7) (_x4 : p 0 4) (_x24 : ¬ p 4 6) (_x12 : ¬ p 1 6) (_x26 : ¬ p 5 6) : False := by
  have h0 : p 0 5 := Classical.byContradiction (fun t => c1489 h _x7 t _x23 _x24 _x12 _x13)
  exact c6183 h _x23 _x13 _x15 h0 _x25 _x22 _x8 _x4 _x24 _x12 _x26
theorem c6283 (_x25 : ¬ p 4 7) (_x14 : p 2 3) (_x1 : p 0 1) (_x15 : p 2 4) (_x24 : ¬ p 4 6) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 7 := fun t => c6281 h t _x24 _x12 _x27
  have h1 : p 0 3 := Classical.byContradiction (fun t => c6248 h t _x24 _x12 _x27)
  have h2 : ¬ p 0 2 := fun t => c5541 h h1 t
  have h3 : p 0 4 := Classical.byContradiction (fun t => c6152 h t _x24 _x12 _x27)
  have h4 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h5 : p 1 2 := Classical.byContradiction (fun t => c937 h h0 h2 t _x12 _x24 _x25)
  have h6 : p 2 5 := Classical.byContradiction (fun t => c1901 h h0 h2 t h4 _x24 _x25)
  have h7 : ¬ p 3 7 := fun t => c488 h h1 _x1 h5 h6 _x27 t
  have h8 : ¬ p 1 7 := fun t => c526 h h1 _x1 t _x27 h6 _x14
  have h9 : p 4 5 := Classical.byContradiction (fun t => c6282 h t h8 h7 h5 _x25 _x15 h0 h3 _x24 _x12 h4)
  have h10 : ¬ p 1 5 := fun t => c96 h h3 h1 _x14 h5 t h9
  have h11 : ¬ p 3 4 := fun t => c12 h h1 _x1 h5 h6 h9 t
  exact c2551 h h8 h10 h4 _x24 h11 h7
theorem c6284 (_x14 : p 2 3) (_x1 : p 0 1) (_x15 : p 2 4) (_x24 : ¬ p 4 6) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 7 := fun t => c6281 h t _x24 _x12 _x27
  have h1 : p 0 3 := Classical.byContradiction (fun t => c6248 h t _x24 _x12 _x27)
  have h2 : ¬ p 0 2 := fun t => c5541 h h1 t
  have h3 : p 0 4 := Classical.byContradiction (fun t => c6152 h t _x24 _x12 _x27)
  have h4 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h5 : p 4 7 := Classical.byContradiction (fun t => c6283 h t _x14 _x1 _x15 _x24 _x12 _x27)
  have h6 : ¬ p 2 5 := fun t => c1688 h h3 h1 _x14 t _x27 h5
  have h7 : ¬ p 1 7 := fun t => c286 h h1 _x1 t h5 _x15 _x14
  exact c1013 h h0 h2 h6 h4 _x12 h7
theorem c6285 (_x23 : p 4 5) (_x16 : ¬ p 2 5) (_x25 : p 4 7) (_x1 : p 0 1) (_x15 : p 2 4) (_x24 : ¬ p 4 6) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h1 : p 0 3 := Classical.byContradiction (fun t => c6248 h t _x24 _x12 _x27)
  have h2 : ¬ p 0 2 := fun t => c5541 h h1 t
  have h3 : ¬ p 0 7 := fun t => c6281 h t _x24 _x12 _x27
  have h4 : p 1 7 := Classical.byContradiction (fun t => c1013 h h3 h2 _x16 h0 _x12 t)
  have h5 : ¬ p 2 3 := fun t => c6284 h t _x1 _x15 _x24 _x12 _x27
  have h6 : p 0 4 := Classical.byContradiction (fun t => c6152 h t _x24 _x12 _x27)
  have h7 : ¬ p 1 3 := fun t => c1236 h h6 h1 t h4 _x27 _x23
  have h8 : ¬ p 3 4 := fun t => c1224 h h1 _x1 h4 _x27 _x23 t
  have h9 : ¬ p 3 5 := fun t => c1220 h h1 _x1 h4 _x25 _x23 t
  have h10 : p 0 5 := Classical.byContradiction (fun t => c423 h t h2 h5 h7 _x12 h0)
  have h11 : p 1 2 := Classical.byContradiction (fun t => c2065 h _x12 t _x16 h9 h8 _x24)
  exact c888 h h10 h6 _x15 h11 h4 _x27
theorem c6286 (_x16 : ¬ p 2 5) (_x25 : p 4 7) (_x1 : p 0 1) (_x15 : p 2 4) (_x24 : ¬ p 4 6) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 2 3 := fun t => c6284 h t _x1 _x15 _x24 _x12 _x27
  have h1 : ¬ p 0 7 := fun t => c6281 h t _x24 _x12 _x27
  have h2 : p 0 3 := Classical.byContradiction (fun t => c6248 h t _x24 _x12 _x27)
  have h3 : ¬ p 0 2 := fun t => c5541 h h2 t
  have h4 : p 0 4 := Classical.byContradiction (fun t => c6152 h t _x24 _x12 _x27)
  have h5 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h6 : p 1 7 := Classical.byContradiction (fun t => c1013 h h1 h3 _x16 h5 _x12 t)
  have h7 : ¬ p 4 5 := fun t => c6285 h t _x16 _x25 _x1 _x15 _x24 _x12 _x27
  have h8 : p 1 3 := Classical.byContradiction (fun t => c2093 h _x12 t h0 _x16 h7 _x24)
  have h9 : ¬ p 2 7 := fun t => c332 h h4 h2 h8 h6 t _x15
  have h10 : ¬ p 3 5 := fun t => c1184 h h4 _x1 h8 t _x27 _x25
  have h11 : p 0 6 := Classical.byContradiction (fun t => c1963 h h1 t _x24 h7 _x16 h9)
  have h12 : p 1 2 := Classical.byContradiction (fun t => c2045 h _x12 t h0 h10 h7 _x24)
  have h13 : ¬ p 2 6 := fun t => c970 h h11 h4 _x25 h6 h12 t
  have h14 : ¬ p 3 7 := fun t => c248 h h2 _x1 h12 _x15 _x25 t
  exact c2635 h h9 h13 _x24 h7 h10 h14
theorem c6287 (_x25 : p 4 7) (_x1 : p 0 1) (_x15 : p 2 4) (_x24 : ¬ p 4 6) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 2 3 := fun t => c6284 h t _x1 _x15 _x24 _x12 _x27
  have h1 : ¬ p 0 7 := fun t => c6281 h t _x24 _x12 _x27
  have h2 : p 0 3 := Classical.byContradiction (fun t => c6248 h t _x24 _x12 _x27)
  have h3 : ¬ p 0 2 := fun t => c5541 h h2 t
  have h4 : p 0 4 := Classical.byContradiction (fun t => c6152 h t _x24 _x12 _x27)
  have h5 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h6 : p 2 5 := Classical.byContradiction (fun t => c6286 h t _x25 _x1 _x15 _x24 _x12 _x27)
  have h7 : ¬ p 1 2 := fun t => c800 h h4 _x1 t h6 _x27 _x25
  have h8 : ¬ p 3 7 := fun t => c1716 h h4 h2 t _x27 h6 _x15
  have h9 : ¬ p 1 7 := fun t => c838 h h4 _x1 t _x27 h6 _x15
  have h10 : p 3 4 := Classical.byContradiction (fun t => c6249 h t _x15 h7 h9 h0 _x24 _x12 _x27)
  have h11 : p 3 6 := Classical.byContradiction (fun t => c625 h h1 h3 h7 _x12 t h8)
  have h12 : ¬ p 1 5 := fun t => c40 h h2 _x1 t h6 _x15 h10
  have h13 : ¬ p 2 6 := fun t => c2628 h t h6 _x27 _x25 h10 h11
  exact c1021 h h1 h3 h13 h5 h12 h9
theorem c6288 (_x1 : p 0 1) (_x15 : p 2 4) (_x24 : ¬ p 4 6) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 7 := fun t => c6281 h t _x24 _x12 _x27
  have h1 : p 0 3 := Classical.byContradiction (fun t => c6248 h t _x24 _x12 _x27)
  have h2 : ¬ p 0 2 := fun t => c5541 h h1 t
  have h3 : p 0 4 := Classical.byContradiction (fun t => c6152 h t _x24 _x12 _x27)
  have h4 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h5 : ¬ p 2 3 := fun t => c6284 h t _x1 _x15 _x24 _x12 _x27
  have h6 : ¬ p 4 7 := fun t => c6287 h t _x1 _x15 _x24 _x12 _x27
  have h7 : p 1 2 := Classical.byContradiction (fun t => c937 h h0 h2 t _x12 _x24 h6)
  have h8 : p 2 5 := Classical.byContradiction (fun t => c1901 h h0 h2 t h4 _x24 h6)
  have h9 : p 3 6 := Classical.byContradiction (fun t => c1753 h h0 h2 h5 t _x24 h6)
  have h10 : ¬ p 3 7 := fun t => c488 h h1 _x1 h7 h8 _x27 t
  have h11 : ¬ p 1 7 := fun t => c838 h h3 _x1 t _x27 h8 _x15
  have h12 : p 0 6 := Classical.byContradiction (fun t => c631 h t h2 h5 h10 h11 _x12)
  have h13 : ¬ p 1 3 := fun t => c234 h h12 h3 _x15 h7 t h9
  have h14 : ¬ p 3 5 := fun t => c1602 h h12 h3 _x15 h8 t h9
  exact c2501 h h11 h13 h14 h4 _x24 h6
theorem c6289 (_x14 : ¬ p 2 3) (_x15 : p 2 4) (_x24 : ¬ p 4 6) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 1 := fun t => c6288 h t _x15 _x24 _x12 _x27
  have h1 : ¬ p 0 7 := fun t => c6281 h t _x24 _x12 _x27
  have h2 : p 0 3 := Classical.byContradiction (fun t => c6248 h t _x24 _x12 _x27)
  have h3 : ¬ p 0 2 := fun t => c5541 h h2 t
  have h4 : p 0 4 := Classical.byContradiction (fun t => c6152 h t _x24 _x12 _x27)
  have h5 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h6 : p 3 5 := Classical.byContradiction (fun t => c407 h h3 h0 _x12 h5 t _x14)
  have h7 : p 3 4 := Classical.byContradiction (fun t => c167 h h3 h0 _x12 _x24 t _x14)
  have h8 : ¬ p 2 7 := fun t => c1708 h h4 h2 h6 _x27 t _x15
  have h9 : p 2 5 := Classical.byContradiction (fun t => c997 h h1 h0 _x12 h5 t h8)
  have h10 : p 4 7 := Classical.byContradiction (fun t => c927 h h3 h0 _x12 _x24 t h8)
  have h11 : p 3 6 := Classical.byContradiction (fun t => c613 h h1 h0 _x12 t _x14 h8)
  have h12 : ¬ p 3 7 := fun t => c1716 h h4 h2 t _x27 h9 _x15
  have h13 : ¬ p 2 6 := fun t => c2628 h t h9 _x27 h10 h7 h11
  exact c609 h h1 h0 _x12 h13 _x14 h12
theorem c6290 (_x16 : ¬ p 2 5) (_x15 : p 2 4) (_x24 : ¬ p 4 6) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : p 2 3 := Classical.byContradiction (fun t => c6289 h t _x15 _x24 _x12 _x27)
  have h1 : ¬ p 0 1 := fun t => c6288 h t _x15 _x24 _x12 _x27
  have h2 : ¬ p 0 7 := fun t => c6281 h t _x24 _x12 _x27
  have h3 : p 0 3 := Classical.byContradiction (fun t => c6248 h t _x24 _x12 _x27)
  have h4 : ¬ p 0 2 := fun t => c5541 h h3 t
  have h5 : p 0 4 := Classical.byContradiction (fun t => c6152 h t _x24 _x12 _x27)
  have h6 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h7 : p 4 5 := Classical.byContradiction (fun t => c715 h h4 h1 _x12 _x24 t _x16)
  have h8 : p 2 7 := Classical.byContradiction (fun t => c997 h h2 h1 _x12 h6 _x16 t)
  exact c1692 h h5 h3 h0 h8 _x27 h7
theorem c6291 (_x15 : p 2 4) (_x24 : ¬ p 4 6) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 7 := fun t => c6281 h t _x24 _x12 _x27
  have h1 : p 0 3 := Classical.byContradiction (fun t => c6248 h t _x24 _x12 _x27)
  have h2 : ¬ p 0 2 := fun t => c5541 h h1 t
  have h3 : p 0 4 := Classical.byContradiction (fun t => c6152 h t _x24 _x12 _x27)
  have h4 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h5 : ¬ p 0 1 := fun t => c6288 h t _x15 _x24 _x12 _x27
  have h6 : p 2 3 := Classical.byContradiction (fun t => c6289 h t _x15 _x24 _x12 _x27)
  have h7 : p 2 5 := Classical.byContradiction (fun t => c6290 h t _x15 _x24 _x12 _x27)
  have h8 : ¬ p 3 7 := fun t => c1716 h h3 h1 t _x27 h7 _x15
  have h9 : ¬ p 4 7 := fun t => c1688 h h3 h1 h6 h7 _x27 t
  have h10 : p 3 5 := Classical.byContradiction (fun t => c1381 h h0 h5 _x12 h4 t h8)
  have h11 : p 2 7 := Classical.byContradiction (fun t => c927 h h2 h5 _x12 _x24 h9 t)
  exact c1708 h h3 h1 h10 _x27 h11 _x15
theorem c6292 (_x1 : ¬ p 0 1) (_x24 : ¬ p 4 6) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 3 := Classical.byContradiction (fun t => c6248 h t _x24 _x12 _x27)
  have h1 : ¬ p 0 2 := fun t => c5541 h h0 t
  have h2 : ¬ p 0 7 := fun t => c6281 h t _x24 _x12 _x27
  have h3 : ¬ p 2 4 := fun t => c6291 h t _x24 _x12 _x27
  have h4 : p 1 7 := Classical.byContradiction (fun t => c941 h h2 h1 h3 _x24 _x12 t)
  have h5 : p 0 4 := Classical.byContradiction (fun t => c6152 h t _x24 _x12 _x27)
  have h6 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h7 : p 1 5 := Classical.byContradiction (fun t => c707 h h1 _x1 t h6 _x24 h3)
  have h8 : p 4 5 := Classical.byContradiction (fun t => c719 h h1 _x1 _x12 h6 t h3)
  have h9 : p 2 7 := Classical.byContradiction (fun t => c925 h h2 _x1 _x12 _x24 h3 t)
  have h10 : ¬ p 3 7 := fun t => c1256 h h5 h0 t h4 h7 h8
  have h11 : ¬ p 1 3 := fun t => c1236 h h5 h0 t h4 _x27 h8
  have h12 : ¬ p 2 3 := fun t => c1692 h h5 h0 t h9 _x27 h8
  have h13 : p 1 4 := Classical.byContradiction (fun t => c309 h h2 h1 h3 t h11 h10)
  have h14 : p 3 4 := Classical.byContradiction (fun t => c1309 h h2 _x1 _x12 _x24 t h10)
  have h15 : p 3 6 := Classical.byContradiction (fun t => c1757 h h2 h1 h3 _x24 t h10)
  have h16 : p 0 5 := Classical.byContradiction (fun t => c423 h t h1 h12 h11 _x12 h6)
  have h17 : p 0 6 := Classical.byContradiction (fun t => c133 h t _x1 h11 h12 h3 _x24)
  exact c1168 h h17 h16 h7 h13 h14 h15
theorem c6293 (_x22 : ¬ p 3 7) (_x18 : p 2 7) (_x14 : ¬ p 2 3) (_x1 : p 0 1) (_x13 : p 1 7) (_x15 : ¬ p 2 4) (_x7 : ¬ p 0 7) (_x3 : p 0 3) (_x24 : ¬ p 4 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h1 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h2 : p 3 6 := Classical.byContradiction (fun t => c1757 h _x7 h0 _x15 _x24 t _x22)
  have h3 : p 0 6 := Classical.byContradiction (fun t => c1821 h _x7 t _x24 _x15 _x14 _x22)
  have h4 : ¬ p 2 6 := fun t => c620 h _x3 _x1 _x13 _x18 t h2
  have h5 : ¬ p 3 5 := fun t => c1390 h h3 _x1 _x13 _x27 t h2
  exact c1837 h _x7 h0 h4 h1 h5 _x22
theorem c6294 (_x18 : p 2 7) (_x14 : ¬ p 2 3) (_x24 : ¬ p 4 6) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 1 := Classical.byContradiction (fun t => c6292 h t _x24 _x12 _x27)
  have h1 : p 0 3 := Classical.byContradiction (fun t => c6248 h t _x24 _x12 _x27)
  have h2 : ¬ p 0 2 := fun t => c5541 h h1 t
  have h3 : ¬ p 0 7 := fun t => c6281 h t _x24 _x12 _x27
  have h4 : ¬ p 2 4 := fun t => c6291 h t _x24 _x12 _x27
  have h5 : p 1 7 := Classical.byContradiction (fun t => c941 h h3 h2 h4 _x24 _x12 t)
  have h6 : p 0 4 := Classical.byContradiction (fun t => c6152 h t _x24 _x12 _x27)
  have h7 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h8 : p 3 7 := Classical.byContradiction (fun t => c6293 h t _x18 _x14 h0 h5 h4 h3 h1 _x24 _x27)
  have h9 : ¬ p 1 2 := fun t => c6256 h _x18 h8 h4 t _x14 _x24 _x12 _x27
  have h10 : p 3 5 := Classical.byContradiction (fun t => c6250 h t h8 h9 _x14 _x24 _x12 _x27)
  have h11 : p 3 4 := Classical.byContradiction (fun t => c6265 h t h4 h9 h5 _x14 h1 h6 _x24 _x12 h7)
  have h12 : p 4 7 := Classical.byContradiction (fun t => c937 h h3 h2 h9 _x12 _x24 t)
  have h13 : ¬ p 2 5 := fun t => c1704 h h6 h1 h10 t _x18 h12
  exact c6267 h h10 h13 h11 h5 h1 h6 _x24 _x27
theorem c6295 (_x20 : p 3 5) (_x22 : p 3 7) (_x14 : ¬ p 2 3) (_x24 : ¬ p 4 6) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 1 := Classical.byContradiction (fun t => c6292 h t _x24 _x12 _x27)
  have h1 : p 0 3 := Classical.byContradiction (fun t => c6248 h t _x24 _x12 _x27)
  have h2 : ¬ p 0 2 := fun t => c5541 h h1 t
  have h3 : ¬ p 0 7 := fun t => c6281 h t _x24 _x12 _x27
  have h4 : ¬ p 2 4 := fun t => c6291 h t _x24 _x12 _x27
  have h5 : p 1 7 := Classical.byContradiction (fun t => c941 h h3 h2 h4 _x24 _x12 t)
  have h6 : p 0 4 := Classical.byContradiction (fun t => c6152 h t _x24 _x12 _x27)
  have h7 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h8 : ¬ p 1 4 := fun t => c1252 h h6 h1 _x20 _x27 h5 t
  have h9 : ¬ p 3 4 := fun t => c1222 h h6 h0 h5 _x27 _x20 t
  have h10 : p 1 2 := Classical.byContradiction (fun t => c6265 h h9 h4 t h5 _x14 h1 h6 _x24 _x12 h7)
  have h11 : p 2 5 := Classical.byContradiction (fun t => c2133 h _x12 h8 h9 _x14 t h7)
  exact c488 h h1 h0 h10 h11 _x27 _x22
theorem c6296 (_x22 : p 3 7) (_x14 : ¬ p 2 3) (_x24 : ¬ p 4 6) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 2 4 := fun t => c6291 h t _x24 _x12 _x27
  have h1 : p 0 3 := Classical.byContradiction (fun t => c6248 h t _x24 _x12 _x27)
  have h2 : p 0 4 := Classical.byContradiction (fun t => c6152 h t _x24 _x12 _x27)
  have h3 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h4 : ¬ p 3 5 := fun t => c6295 h t _x22 _x14 _x24 _x12 _x27
  have h5 : p 1 4 := Classical.byContradiction (fun t => c2125 h _x12 t h0 _x14 h4 h3)
  have h6 : p 1 5 := Classical.byContradiction (fun t => c2153 h _x12 t h4 _x14 h0 _x24)
  exact c1260 h h2 h1 _x22 _x27 h6 h5
theorem c6297 (_x14 : ¬ p 2 3) (_x24 : ¬ p 4 6) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 3 := Classical.byContradiction (fun t => c6248 h t _x24 _x12 _x27)
  have h1 : ¬ p 0 2 := fun t => c5541 h h0 t
  have h2 : ¬ p 0 7 := fun t => c6281 h t _x24 _x12 _x27
  have h3 : ¬ p 2 4 := fun t => c6291 h t _x24 _x12 _x27
  have h4 : p 1 7 := Classical.byContradiction (fun t => c941 h h2 h1 h3 _x24 _x12 t)
  have h5 : p 0 4 := Classical.byContradiction (fun t => c6152 h t _x24 _x12 _x27)
  have h6 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h7 : ¬ p 2 7 := fun t => c6294 h t _x14 _x24 _x12 _x27
  have h8 : p 0 5 := Classical.byContradiction (fun t => c1951 h h2 t h6 _x24 h3 h7)
  have h9 : ¬ p 3 7 := fun t => c6296 h t _x14 _x24 _x12 _x27
  have h10 : p 1 3 := Classical.byContradiction (fun t => c2319 h _x12 t h9 h7 h3 _x24)
  have h11 : p 3 6 := Classical.byContradiction (fun t => c1757 h h2 h1 h3 _x24 t h9)
  have h12 : p 3 4 := Classical.byContradiction (fun t => c6085 h t h7 h10 _x14 h4 h11 h1 h9 _x24 _x27)
  exact c1272 h h8 h5 h12 h10 h4 _x27
theorem c6298 (_x19 : p 3 4) (_x22 : ¬ p 3 7) (_x1 : p 0 1) (_x13 : p 1 7) (_x15 : ¬ p 2 4) (_x7 : ¬ p 0 7) (_x3 : p 0 3) (_x4 : p 0 4) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h1 : ¬ p 3 5 := fun t => c1222 h _x4 _x1 _x13 _x27 t _x19
  have h2 : ¬ p 4 5 := fun t => c1224 h _x3 _x1 _x13 _x27 t _x19
  exact c1649 h _x7 h0 _x15 h2 h1 _x22
theorem c6299 (_x22 : ¬ p 3 7) (_x24 : ¬ p 4 6) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 3 := Classical.byContradiction (fun t => c6248 h t _x24 _x12 _x27)
  have h1 : p 0 4 := Classical.byContradiction (fun t => c6152 h t _x24 _x12 _x27)
  have h2 : p 2 3 := Classical.byContradiction (fun t => c6297 h t _x24 _x12 _x27)
  have h3 : ¬ p 0 2 := fun t => c5541 h h0 t
  have h4 : ¬ p 0 7 := fun t => c6281 h t _x24 _x12 _x27
  have h5 : ¬ p 2 4 := fun t => c6291 h t _x24 _x12 _x27
  have h6 : p 1 7 := Classical.byContradiction (fun t => c941 h h4 h3 h5 _x24 _x12 t)
  have h7 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h8 : p 0 1 := Classical.byContradiction (fun t => c6292 h t _x24 _x12 _x27)
  have h9 : ¬ p 2 5 := fun t => c526 h h0 h8 h6 _x27 t h2
  have h10 : p 4 7 := Classical.byContradiction (fun t => c1901 h h4 h3 h9 h7 _x24 t)
  have h11 : ¬ p 1 2 := fun t => c336 h h1 h0 h2 t h6 h10
  have h12 : ¬ p 3 4 := fun t => c6298 h t _x22 h8 h6 h5 h4 h0 h1 _x27
  have h13 : p 0 5 := Classical.byContradiction (fun t => c2023 h h4 t h7 _x24 h12 _x22)
  have h14 : p 2 7 := Classical.byContradiction (fun t => c2297 h _x12 h11 t _x22 h12 _x24)
  have h15 : p 1 3 := Classical.byContradiction (fun t => c2101 h _x12 t h12 h5 h9 h7)
  exact c496 h h13 h8 h15 h2 h14 _x27
theorem c6300 (_x19 : ¬ p 3 4) (_x24 : ¬ p 4 6) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 3 := Classical.byContradiction (fun t => c6248 h t _x24 _x12 _x27)
  have h1 : p 0 4 := Classical.byContradiction (fun t => c6152 h t _x24 _x12 _x27)
  have h2 : p 2 3 := Classical.byContradiction (fun t => c6297 h t _x24 _x12 _x27)
  have h3 : ¬ p 0 2 := fun t => c5541 h h0 t
  have h4 : ¬ p 0 7 := fun t => c6281 h t _x24 _x12 _x27
  have h5 : ¬ p 2 4 := fun t => c6291 h t _x24 _x12 _x27
  have h6 : p 1 7 := Classical.byContradiction (fun t => c941 h h4 h3 h5 _x24 _x12 t)
  have h7 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h8 : p 0 1 := Classical.byContradiction (fun t => c6292 h t _x24 _x12 _x27)
  have h9 : ¬ p 2 5 := fun t => c526 h h0 h8 h6 _x27 t h2
  have h10 : p 4 7 := Classical.byContradiction (fun t => c1901 h h4 h3 h9 h7 _x24 t)
  have h11 : ¬ p 1 2 := fun t => c336 h h1 h0 h2 t h6 h10
  have h12 : p 3 5 := Classical.byContradiction (fun t => c2065 h _x12 h11 h9 t _x19 _x24)
  have h13 : p 1 3 := Classical.byContradiction (fun t => c2101 h _x12 t _x19 h5 h9 h7)
  exact c1184 h h1 h8 h13 h12 _x27 h10
theorem c6301 (_x24 : ¬ p 4 6) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h1 : p 0 4 := Classical.byContradiction (fun t => c6152 h t _x24 _x12 _x27)
  have h2 : p 0 3 := Classical.byContradiction (fun t => c6248 h t _x24 _x12 _x27)
  have h3 : ¬ p 0 2 := fun t => c5541 h h2 t
  have h4 : ¬ p 0 7 := fun t => c6281 h t _x24 _x12 _x27
  have h5 : ¬ p 2 4 := fun t => c6291 h t _x24 _x12 _x27
  have h6 : p 1 7 := Classical.byContradiction (fun t => c941 h h4 h3 h5 _x24 _x12 t)
  have h7 : p 0 1 := Classical.byContradiction (fun t => c6292 h t _x24 _x12 _x27)
  have h8 : p 2 3 := Classical.byContradiction (fun t => c6297 h t _x24 _x12 _x27)
  have h9 : ¬ p 2 5 := fun t => c526 h h2 h7 h6 _x27 t h8
  have h10 : p 4 7 := Classical.byContradiction (fun t => c1901 h h4 h3 h9 h0 _x24 t)
  have h11 : ¬ p 1 2 := fun t => c336 h h1 h2 h8 t h6 h10
  have h12 : p 3 7 := Classical.byContradiction (fun t => c6299 h t _x24 _x12 _x27)
  have h13 : p 3 4 := Classical.byContradiction (fun t => c6300 h t _x24 _x12 _x27)
  have h14 : ¬ p 3 5 := fun t => c1222 h h1 h7 h6 _x27 t h13
  have h15 : ¬ p 2 7 := fun t => c278 h h1 h7 h6 t h8 h13
  have h16 : ¬ p 1 5 := fun t => c1210 h h1 h7 t _x27 h12 h13
  have h17 : p 3 6 := Classical.byContradiction (fun t => c2061 h h16 h11 h5 _x24 t h14)
  have h18 : p 0 6 := Classical.byContradiction (fun t => c1047 h h4 t _x12 h16 h9 h15)
  exact c1318 h h18 h7 h6 h10 h13 h17
theorem c6302 (_x13 : p 1 7) (_x11 : ¬ p 1 5) (_x22 : p 3 7) (_x20 : ¬ p 3 5) (_x8 : ¬ p 1 2) (_x16 : ¬ p 2 5) (_x1 : p 0 1) (_x19 : p 3 4) (_x4 : p 0 4) (_x24 : p 4 6) (_x12 : ¬ p 1 6) : False := by
  have h0 : ¬ p 0 6 := fun t => c1314 h t _x1 _x13 _x22 _x19 _x24
  have h1 : ¬ p 3 6 := fun t => c1316 h _x4 _x1 _x13 _x22 t _x24
  have h2 : p 0 3 := Classical.byContradiction (fun t => c463 h h0 t _x20 _x16 _x8 _x12)
  have h3 : p 0 2 := Classical.byContradiction (fun t => c413 h h0 t _x8 _x11 _x20 h1)
  exact c5541 h h2 h3
theorem c6303 (_x21 : ¬ p 3 6) (_x3 : p 0 3) (_x11 : ¬ p 1 5) (_x22 : p 3 7) (_x20 : ¬ p 3 5) (_x8 : ¬ p 1 2) (_x15 : ¬ p 2 4) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h1 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h2 : p 4 5 := Classical.byContradiction (fun t => c2057 h _x12 _x8 _x15 t _x20 _x21)
  have h3 : p 0 6 := Classical.byContradiction (fun t => c413 h t h0 _x8 _x11 _x20 _x21)
  exact c1990 h h3 _x3 _x22 _x27 h2 h1
theorem c6304 (_x3 : p 0 3) (_x13 : ¬ p 1 7) (_x11 : ¬ p 1 5) (_x22 : p 3 7) (_x20 : ¬ p 3 5) (_x8 : ¬ p 1 2) (_x16 : ¬ p 2 5) (_x1 : p 0 1) (_x4 : p 0 4) (_x15 : ¬ p 2 4) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h1 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h2 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h3 : p 0 7 := Classical.byContradiction (fun t => c1013 h t h2 _x16 h1 _x12 _x13)
  have h4 : p 3 6 := Classical.byContradiction (fun t => c6303 h t _x3 _x11 _x22 _x20 _x8 _x15 _x12 _x27)
  have h5 : ¬ p 0 5 := fun t => c2004 h t _x4 h0 h4 _x22 _x27
  have h6 : ¬ p 1 4 := fun t => c1302 h h3 _x1 t h0 h4 _x22
  exact c735 h h5 h2 _x15 h6 _x12 h1
theorem c6305 (_x22 : p 3 7) (_x25 : p 4 7) (_x20 : ¬ p 3 5) (_x8 : ¬ p 1 2) (_x16 : ¬ p 2 5) (_x1 : p 0 1) (_x19 : p 3 4) (_x4 : p 0 4) (_x15 : ¬ p 2 4) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h1 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h2 : ¬ p 1 5 := fun t => c1210 h _x4 _x1 t _x27 _x22 _x19
  have h3 : ¬ p 1 7 := fun t => c6302 h t h2 _x22 _x20 _x8 _x16 _x1 _x19 _x4 h0 _x12
  have h4 : ¬ p 0 3 := fun t => c6304 h t h3 h2 _x22 _x20 _x8 _x16 _x1 _x4 _x15 _x12 _x27
  have h5 : p 0 7 := Classical.byContradiction (fun t => c583 h t h4 _x20 _x16 _x8 h3)
  have h6 : p 0 2 := Classical.byContradiction (fun t => c419 h h4 t _x8 _x12 h1 _x20)
  have h7 : p 0 6 := Classical.byContradiction (fun t => c463 h t h4 _x20 _x16 _x8 _x12)
  have h8 : ¬ p 2 6 := fun t => c1766 h h5 h6 t h0 _x19 _x22
  have h9 : ¬ p 1 3 := fun t => c5619 h _x25 _x22 t h1 h6
  have h10 : ¬ p 2 7 := fun t => c1770 h h7 h6 t _x22 _x19 h0
  exact c2381 h h3 h9 _x20 h1 h8 h10
theorem c6306 (_x3 : ¬ p 0 3) (_x18 : p 2 7) (_x25 : p 4 7) (_x20 : ¬ p 3 5) (_x8 : ¬ p 1 2) (_x16 : ¬ p 2 5) (_x19 : p 3 4) (_x15 : ¬ p 2 4) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h1 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h2 : p 0 2 := Classical.byContradiction (fun t => c419 h _x3 t _x8 _x12 h1 _x20)
  have h3 : p 0 6 := Classical.byContradiction (fun t => c463 h t _x3 _x20 _x16 _x8 _x12)
  have h4 : ¬ p 4 5 := fun t => c1918 h h3 h2 _x18 _x27 t h0
  have h5 : ¬ p 3 6 := fun t => c1774 h h3 h2 _x18 _x25 _x19 t
  exact c2057 h _x12 _x8 _x15 h4 _x20 h5
theorem c6307 (_x25 : p 4 7) (_x20 : ¬ p 3 5) (_x8 : ¬ p 1 2) (_x16 : ¬ p 2 5) (_x1 : p 0 1) (_x19 : p 3 4) (_x4 : p 0 4) (_x15 : ¬ p 2 4) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h1 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h2 : ¬ p 3 7 := fun t => c6305 h t _x25 _x20 _x8 _x16 _x1 _x19 _x4 _x15 _x12 _x27
  have h3 : p 2 7 := Classical.byContradiction (fun t => c2369 h _x12 _x8 t h2 _x20 h1)
  have h4 : p 0 3 := Classical.byContradiction (fun t => c6306 h t h3 _x25 _x20 _x8 _x16 _x19 _x15 _x12 _x27)
  have h5 : ¬ p 0 2 := fun t => c5541 h h4 t
  have h6 : ¬ p 1 5 := fun t => c1212 h h4 _x1 t _x27 _x25 _x19
  have h7 : p 0 7 := Classical.byContradiction (fun t => c533 h t h5 _x8 h6 _x20 h2)
  have h8 : ¬ p 2 6 := fun t => c1782 h h7 h4 _x19 h0 t h3
  have h9 : p 1 7 := Classical.byContradiction (fun t => c2415 h t _x12 h8 _x16 _x20 h2)
  have h10 : ¬ p 2 3 := fun t => c278 h _x4 _x1 h9 h3 t _x19
  have h11 : ¬ p 3 6 := fun t => c1320 h h4 _x1 h9 _x25 h0 t
  have h12 : ¬ p 4 5 := fun t => c1224 h h4 _x1 h9 _x27 t _x19
  exact c2157 h _x12 h6 h12 _x15 h10 h11
theorem c6308 (_x22 : ¬ p 3 7) (_x25 : ¬ p 4 7) (_x20 : ¬ p 3 5) (_x8 : ¬ p 1 2) (_x15 : ¬ p 2 4) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h1 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h2 : p 1 5 := Classical.byContradiction (fun t => c2181 h t _x8 _x15 _x25 _x22 _x20)
  have h3 : p 2 7 := Classical.byContradiction (fun t => c2369 h _x12 _x8 t _x22 _x20 h1)
  have h4 : p 1 4 := Classical.byContradiction (fun t => c2535 h _x12 t _x25 _x22 _x20 h1)
  have h5 : p 2 6 := Classical.byContradiction (fun t => c2607 h t _x15 _x25 _x22 _x20 h1)
  exact c2460 h h2 h4 h0 h5 h3 _x27
theorem c6309 (_x20 : ¬ p 3 5) (_x8 : ¬ p 1 2) (_x16 : ¬ p 2 5) (_x1 : p 0 1) (_x19 : p 3 4) (_x4 : p 0 4) (_x15 : ¬ p 2 4) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h1 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h2 : ¬ p 4 7 := fun t => c6307 h t _x20 _x8 _x16 _x1 _x19 _x4 _x15 _x12 _x27
  have h3 : p 1 7 := Classical.byContradiction (fun t => c2493 h t _x12 h1 _x16 _x15 h2)
  have h4 : p 3 7 := Classical.byContradiction (fun t => c6308 h t h2 _x20 _x8 _x15 _x12 _x27)
  have h5 : ¬ p 1 5 := fun t => c1210 h _x4 _x1 t _x27 h4 _x19
  exact c6302 h h3 h5 h4 _x20 _x8 _x16 _x1 _x19 _x4 h0 _x12
theorem c6310 (_x2 : ¬ p 0 2) (_x11 : ¬ p 1 5) (_x9 : ¬ p 1 3) (_x25 : p 4 7) (_x20 : p 3 5) (_x16 : ¬ p 2 5) (_x1 : p 0 1) (_x15 : ¬ p 2 4) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h1 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h2 : p 0 3 := Classical.byContradiction (fun t => c435 h t _x2 _x16 h1 _x12 _x9)
  have h3 : ¬ p 0 6 := fun t => c1976 h t h2 _x20 _x27 _x25 h0
  have h4 : ¬ p 1 4 := fun t => c1200 h h2 _x1 t _x25 _x27 _x20
  exact c733 h h3 _x2 _x15 h4 _x11 h1
theorem c6311 (_x22 : p 3 7) (_x8 : ¬ p 1 2) (_x16 : ¬ p 2 5) (_x1 : p 0 1) (_x19 : p 3 4) (_x4 : p 0 4) (_x15 : ¬ p 2 4) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : p 3 5 := Classical.byContradiction (fun t => c6309 h t _x8 _x16 _x1 _x19 _x4 _x15 _x12 _x27)
  have h1 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h2 : ¬ p 1 7 := fun t => c1222 h _x4 _x1 t _x27 h0 _x19
  have h3 : p 4 7 := Classical.byContradiction (fun t => c2493 h h2 _x12 h1 _x16 _x15 t)
  have h4 : ¬ p 1 3 := fun t => c1184 h _x4 _x1 t h0 _x27 h3
  have h5 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h6 : ¬ p 1 5 := fun t => c1210 h _x4 _x1 t _x27 _x22 _x19
  have h7 : p 0 2 := Classical.byContradiction (fun t => c6310 h t h6 h4 h3 h0 _x16 _x1 _x15 _x12 _x27)
  have h8 : ¬ p 0 3 := fun t => c5541 h t h7
  have h9 : ¬ p 2 3 := fun t => c1640 h _x4 h7 t h0 _x27 h3
  have h10 : p 0 6 := Classical.byContradiction (fun t => c457 h t h8 h9 _x16 h6 _x12)
  have h11 : p 0 5 := Classical.byContradiction (fun t => c455 h t h8 h9 _x8 _x12 h1)
  exact c2016 h h10 h11 h0 _x22 h3 h5
theorem c6312 (_x8 : ¬ p 1 2) (_x16 : ¬ p 2 5) (_x1 : p 0 1) (_x19 : p 3 4) (_x4 : p 0 4) (_x15 : ¬ p 2 4) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h1 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h2 : p 3 5 := Classical.byContradiction (fun t => c6309 h t _x8 _x16 _x1 _x19 _x4 _x15 _x12 _x27)
  have h3 : ¬ p 1 7 := fun t => c1222 h _x4 _x1 t _x27 h2 _x19
  have h4 : p 4 7 := Classical.byContradiction (fun t => c2493 h h3 _x12 h1 _x16 _x15 t)
  have h5 : ¬ p 1 3 := fun t => c1184 h _x4 _x1 t h2 _x27 h4
  have h6 : ¬ p 3 7 := fun t => c6311 h t _x8 _x16 _x1 _x19 _x4 _x15 _x12 _x27
  have h7 : p 2 3 := Classical.byContradiction (fun t => c2421 h h3 _x12 h1 _x16 t h6)
  have h8 : p 3 6 := Classical.byContradiction (fun t => c2357 h h3 _x8 _x16 h1 t h6)
  have h9 : p 2 7 := Classical.byContradiction (fun t => c2391 h _x12 h5 h6 t _x16 h1)
  have h10 : ¬ p 0 6 := fun t => c1810 h t _x4 h4 h9 h7 h8
  have h11 : ¬ p 0 7 := fun t => c2002 h t _x4 h0 h8 h2 _x27
  exact c1055 h h11 h10 h1 _x16 _x8 h3
theorem c6313 (_x22 : ¬ p 3 7) (_x20 : p 3 5) (_x16 : ¬ p 2 5) (_x1 : p 0 1) (_x19 : p 3 4) (_x4 : p 0 4) (_x15 : ¬ p 2 4) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h1 : ¬ p 1 7 := fun t => c1222 h _x4 _x1 t _x27 _x20 _x19
  have h2 : p 4 7 := Classical.byContradiction (fun t => c2493 h h1 _x12 h0 _x16 _x15 t)
  have h3 : ¬ p 1 3 := fun t => c1184 h _x4 _x1 t _x20 _x27 h2
  have h4 : p 1 2 := Classical.byContradiction (fun t => c6312 h t _x16 _x1 _x19 _x4 _x15 _x12 _x27)
  have h5 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h6 : p 2 3 := Classical.byContradiction (fun t => c2421 h h1 _x12 h0 _x16 t _x22)
  have h7 : p 2 7 := Classical.byContradiction (fun t => c2391 h _x12 h3 _x22 t _x16 h0)
  have h8 : ¬ p 3 6 := fun t => c124 h _x4 _x1 h4 h6 t h5
  have h9 : ¬ p 0 2 := fun t => c1640 h _x4 t h6 _x20 _x27 h2
  have h10 : ¬ p 4 5 := fun t => c4 h _x4 _x1 h4 h6 _x20 t
  have h11 : ¬ p 0 3 := fun t => c252 h t _x1 h4 h7 h2 _x19
  exact c1531 h h11 h9 _x15 h10 h0 h8
theorem c6314 (_x20 : p 3 5) (_x16 : ¬ p 2 5) (_x1 : p 0 1) (_x19 : p 3 4) (_x4 : p 0 4) (_x15 : ¬ p 2 4) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : p 1 2 := Classical.byContradiction (fun t => c6312 h t _x16 _x1 _x19 _x4 _x15 _x12 _x27)
  have h1 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h2 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h3 : ¬ p 1 7 := fun t => c1222 h _x4 _x1 t _x27 _x20 _x19
  have h4 : p 4 7 := Classical.byContradiction (fun t => c2493 h h3 _x12 h2 _x16 _x15 t)
  have h5 : ¬ p 1 3 := fun t => c1184 h _x4 _x1 t _x20 _x27 h4
  have h6 : p 3 7 := Classical.byContradiction (fun t => c6313 h t _x20 _x16 _x1 _x19 _x4 _x15 _x12 _x27)
  have h7 : ¬ p 2 3 := fun t => c244 h _x4 _x1 h0 t h6 h4
  have h8 : ¬ p 2 7 := fun t => c250 h _x4 _x1 h0 t h6 _x19
  have h9 : ¬ p 1 5 := fun t => c1210 h _x4 _x1 t _x27 h6 _x19
  have h10 : p 4 5 := Classical.byContradiction (fun t => c2089 h _x12 h5 h7 _x15 t h2)
  have h11 : p 3 6 := Classical.byContradiction (fun t => c2389 h h3 h5 t h2 _x16 h8)
  have h12 : p 0 2 := Classical.byContradiction (fun t => c6310 h t h9 h5 h4 _x20 _x16 _x1 _x15 _x12 _x27)
  have h13 : ¬ p 0 6 := fun t => c2000 h t _x4 h10 _x27 h6 h11
  have h14 : ¬ p 2 6 := fun t => c1552 h _x4 h12 t h11 _x20 h10
  have h15 : ¬ p 0 7 := fun t => c2002 h t _x4 h1 h11 _x20 _x27
  exact c667 h h15 h13 h14 h7 h5 h3
theorem c6315 (_x14 : ¬ p 2 3) (_x22 : p 3 7) (_x16 : ¬ p 2 5) (_x1 : p 0 1) (_x19 : p 3 4) (_x4 : p 0 4) (_x15 : ¬ p 2 4) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 1 5 := fun t => c1210 h _x4 _x1 t _x27 _x22 _x19
  have h1 : p 1 2 := Classical.byContradiction (fun t => c6312 h t _x16 _x1 _x19 _x4 _x15 _x12 _x27)
  have h2 : ¬ p 2 7 := fun t => c250 h _x4 _x1 h1 t _x22 _x19
  have h3 : ¬ p 3 5 := fun t => c6314 h t _x16 _x1 _x19 _x4 _x15 _x12 _x27
  have h4 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h5 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h6 : p 1 4 := Classical.byContradiction (fun t => c2125 h _x12 t _x15 _x14 h3 h5)
  have h7 : p 1 7 := Classical.byContradiction (fun t => c2423 h t _x12 h5 h3 _x14 h2)
  have h8 : ¬ p 0 5 := fun t => c1192 h t _x1 h6 _x19 _x22 _x27
  have h9 : ¬ p 0 2 := fun t => c298 h _x4 t h1 h7 _x22 _x19
  have h10 : ¬ p 3 6 := fun t => c1316 h _x4 _x1 h7 _x22 t h4
  exact c427 h h8 h9 _x14 h10 _x12 h0
theorem c6316 (_x22 : p 3 7) (_x16 : ¬ p 2 5) (_x1 : p 0 1) (_x19 : p 3 4) (_x4 : p 0 4) (_x15 : ¬ p 2 4) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 3 5 := fun t => c6314 h t _x16 _x1 _x19 _x4 _x15 _x12 _x27
  have h1 : p 1 2 := Classical.byContradiction (fun t => c6312 h t _x16 _x1 _x19 _x4 _x15 _x12 _x27)
  have h2 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h3 : ¬ p 2 7 := fun t => c250 h _x4 _x1 h1 t _x22 _x19
  have h4 : p 2 3 := Classical.byContradiction (fun t => c6315 h t _x22 _x16 _x1 _x19 _x4 _x15 _x12 _x27)
  have h5 : ¬ p 3 6 := fun t => c124 h _x4 _x1 h1 h4 t h2
  have h6 : ¬ p 0 6 := fun t => c122 h t _x1 h1 h4 _x19 h2
  have h7 : p 1 7 := Classical.byContradiction (fun t => c2419 h t _x12 h5 h0 _x16 h3)
  have h8 : p 0 7 := Classical.byContradiction (fun t => c1891 h t h6 h5 h0 _x16 h3)
  exact c360 h h8 _x4 _x19 h4 h1 h7
theorem c6317 (_x14 : p 2 3) (_x16 : ¬ p 2 5) (_x1 : p 0 1) (_x19 : p 3 4) (_x4 : p 0 4) (_x15 : ¬ p 2 4) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 3 7 := fun t => c6316 h t _x16 _x1 _x19 _x4 _x15 _x12 _x27
  have h1 : ¬ p 3 5 := fun t => c6314 h t _x16 _x1 _x19 _x4 _x15 _x12 _x27
  have h2 : p 1 2 := Classical.byContradiction (fun t => c6312 h t _x16 _x1 _x19 _x4 _x15 _x12 _x27)
  have h3 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h4 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h5 : ¬ p 3 6 := fun t => c124 h _x4 _x1 h2 _x14 t h3
  have h6 : ¬ p 0 6 := fun t => c122 h t _x1 h2 _x14 _x19 h3
  have h7 : p 4 7 := Classical.byContradiction (fun t => c2609 h _x16 _x15 t h0 h5 h4)
  have h8 : ¬ p 0 7 := fun t => c242 h t _x1 h2 _x14 _x19 h7
  have h9 : ¬ p 1 5 := fun t => c2164 h t h2 _x14 _x19 h7 _x27
  exact c1431 h h8 h6 _x12 h9 h1 h0
theorem c6318 (_x11 : ¬ p 1 5) (_x6 : ¬ p 0 6) (_x25 : p 4 7) (_x21 : ¬ p 3 6) (_x14 : ¬ p 2 3) (_x22 : ¬ p 3 7) (_x8 : p 1 2) (_x16 : ¬ p 2 5) (_x1 : p 0 1) (_x19 : p 3 4) (_x12 : ¬ p 1 6) : False := by
  have h0 : p 2 7 := Classical.byContradiction (fun t => c2399 h _x12 _x11 _x16 t _x22 _x21)
  have h1 : p 0 3 := Classical.byContradiction (fun t => c457 h _x6 t _x14 _x16 _x11 _x12)
  exact c252 h h1 _x1 _x8 h0 _x25 _x19
theorem c6319 (_x6 : ¬ p 0 6) (_x25 : p 4 7) (_x21 : ¬ p 3 6) (_x14 : ¬ p 2 3) (_x22 : ¬ p 3 7) (_x8 : p 1 2) (_x16 : ¬ p 2 5) (_x1 : p 0 1) (_x19 : p 3 4) (_x4 : p 0 4) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h1 : p 0 7 := Classical.byContradiction (fun t => c1893 h t _x6 h0 _x16 _x14 _x22)
  have h2 : p 1 5 := Classical.byContradiction (fun t => c6318 h t _x6 _x25 _x21 _x14 _x22 _x8 _x16 _x1 _x19 _x12)
  have h3 : ¬ p 0 2 := fun t => c848 h _x4 t _x8 h2 _x27 _x25
  have h4 : ¬ p 0 3 := fun t => c1212 h t _x1 h2 _x27 _x25 _x19
  have h5 : ¬ p 1 3 := fun t => c1270 h h1 _x4 _x19 t h2 _x27
  exact c435 h h4 h3 _x16 h0 _x12 h5
theorem c6320 (_x21 : ¬ p 3 6) (_x16 : ¬ p 2 5) (_x1 : p 0 1) (_x19 : p 3 4) (_x4 : p 0 4) (_x15 : ¬ p 2 4) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 2 3 := fun t => c6317 h t _x16 _x1 _x19 _x4 _x15 _x12 _x27
  have h1 : ¬ p 3 7 := fun t => c6316 h t _x16 _x1 _x19 _x4 _x15 _x12 _x27
  have h2 : p 1 2 := Classical.byContradiction (fun t => c6312 h t _x16 _x1 _x19 _x4 _x15 _x12 _x27)
  have h3 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h4 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h5 : p 4 7 := Classical.byContradiction (fun t => c2609 h _x16 _x15 t h1 _x21 h4)
  have h6 : p 0 6 := Classical.byContradiction (fun t => c6319 h t h5 _x21 h0 h1 h2 _x16 _x1 _x19 _x4 _x12 _x27)
  have h7 : ¬ p 1 5 := fun t => c1448 h h6 _x1 t _x27 h5 h3
  have h8 : ¬ p 2 7 := fun t => c916 h h6 _x1 h2 t h5 h3
  exact c2399 h _x12 h7 _x16 h8 h1 _x21
theorem c6321 (_x16 : ¬ p 2 5) (_x1 : p 0 1) (_x19 : p 3 4) (_x4 : p 0 4) (_x15 : ¬ p 2 4) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h1 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h2 : p 1 2 := Classical.byContradiction (fun t => c6312 h t _x16 _x1 _x19 _x4 _x15 _x12 _x27)
  have h3 : ¬ p 3 5 := fun t => c6314 h t _x16 _x1 _x19 _x4 _x15 _x12 _x27
  have h4 : ¬ p 3 7 := fun t => c6316 h t _x16 _x1 _x19 _x4 _x15 _x12 _x27
  have h5 : ¬ p 2 3 := fun t => c6317 h t _x16 _x1 _x19 _x4 _x15 _x12 _x27
  have h6 : p 1 7 := Classical.byContradiction (fun t => c2421 h t _x12 h1 _x16 h5 h4)
  have h7 : p 3 6 := Classical.byContradiction (fun t => c6320 h t _x16 _x1 _x19 _x4 _x15 _x12 _x27)
  have h8 : ¬ p 2 6 := fun t => c130 h _x4 _x1 h2 t h7 _x19
  have h9 : p 4 7 := Classical.byContradiction (fun t => c2607 h h8 _x15 t h4 h3 h1)
  have h10 : ¬ p 0 6 := fun t => c1318 h t _x1 h6 h9 _x19 h7
  have h11 : ¬ p 0 3 := fun t => c1320 h t _x1 h6 h9 h0 h7
  have h12 : p 0 7 := Classical.byContradiction (fun t => c1893 h t h10 h1 _x16 h5 h4)
  have h13 : p 1 5 := Classical.byContradiction (fun t => c457 h h10 h11 h5 _x16 t _x12)
  have h14 : p 2 7 := Classical.byContradiction (fun t => c1863 h h10 h11 h4 t _x16 h1)
  have h15 : p 4 5 := Classical.byContradiction (fun t => c1561 h h10 h11 h5 _x15 t h1)
  exact c894 h h12 _x4 h15 h13 h2 h14
theorem c6322 (_x22 : ¬ p 3 7) (_x8 : p 1 2) (_x1 : p 0 1) (_x19 : p 3 4) (_x4 : p 0 4) (_x15 : ¬ p 2 4) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : p 2 5 := Classical.byContradiction (fun t => c6321 h t _x1 _x19 _x4 _x15 _x12 _x27)
  have h1 : ¬ p 3 5 := fun t => c10 h _x4 _x1 _x8 h0 t _x19
  have h2 : ¬ p 4 7 := fun t => c800 h _x4 _x1 _x8 h0 _x27 t
  have h3 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h4 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h5 : p 1 4 := Classical.byContradiction (fun t => c2535 h _x12 t h2 _x22 h1 h4)
  have h6 : p 2 6 := Classical.byContradiction (fun t => c2607 h t _x15 h2 _x22 h1 h4)
  have h7 : ¬ p 0 7 := fun t => c878 h t _x4 h5 _x8 h0 _x27
  have h8 : ¬ p 1 7 := fun t => c2458 h t h5 h3 h6 h0 _x27
  have h9 : ¬ p 0 3 := fun t => c132 h t _x1 _x8 h6 h3 _x19
  exact c1397 h h7 h9 h1 h4 _x12 h8
theorem c6323 (_x8 : p 1 2) (_x1 : p 0 1) (_x19 : p 3 4) (_x4 : p 0 4) (_x15 : ¬ p 2 4) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : p 2 5 := Classical.byContradiction (fun t => c6321 h t _x1 _x19 _x4 _x15 _x12 _x27)
  have h1 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h2 : ¬ p 3 5 := fun t => c10 h _x4 _x1 _x8 h0 t _x19
  have h3 : p 3 7 := Classical.byContradiction (fun t => c6322 h t _x8 _x1 _x19 _x4 _x15 _x12 _x27)
  have h4 : ¬ p 0 2 := fun t => c1666 h _x4 t h0 _x27 h3 _x19
  have h5 : ¬ p 1 5 := fun t => c1210 h _x4 _x1 t _x27 h3 _x19
  have h6 : ¬ p 2 6 := fun t => c2626 h t h0 _x27 h3 _x19 h1
  have h7 : ¬ p 0 3 := fun t => c488 h t _x1 _x8 h0 _x27 h3
  exact c439 h h7 h4 h6 _x12 h5 h2
theorem c6324 (_x3 : ¬ p 0 3) (_x22 : p 3 7) (_x1 : p 0 1) (_x19 : p 3 4) (_x4 : p 0 4) (_x15 : ¬ p 2 4) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h1 : p 2 5 := Classical.byContradiction (fun t => c6321 h t _x1 _x19 _x4 _x15 _x12 _x27)
  have h2 : ¬ p 2 6 := fun t => c2626 h t h1 _x27 _x22 _x19 h0
  have h3 : ¬ p 1 5 := fun t => c1210 h _x4 _x1 t _x27 _x22 _x19
  have h4 : ¬ p 0 2 := fun t => c1666 h _x4 t h1 _x27 _x22 _x19
  have h5 : ¬ p 1 2 := fun t => c6323 h t _x1 _x19 _x4 _x15 _x12 _x27
  have h6 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h7 : p 3 5 := Classical.byContradiction (fun t => c419 h _x3 h4 h5 _x12 h6 t)
  have h8 : p 1 3 := Classical.byContradiction (fun t => c443 h _x3 h4 h2 h6 h3 t)
  have h9 : ¬ p 1 7 := fun t => c1222 h _x4 _x1 t _x27 h7 _x19
  have h10 : ¬ p 4 7 := fun t => c1184 h _x4 _x1 h8 h7 _x27 t
  exact c2477 h h9 h3 h6 h2 _x15 h10
theorem c6325 (_x20 : p 3 5) (_x3 : p 0 3) (_x17 : ¬ p 2 6) (_x11 : ¬ p 1 5) (_x2 : ¬ p 0 2) (_x16 : p 2 5) (_x1 : p 0 1) (_x19 : p 3 4) (_x4 : p 0 4) (_x15 : ¬ p 2 4) (_x24 : p 4 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h1 : ¬ p 1 7 := fun t => c1222 h _x4 _x1 t _x27 _x20 _x19
  have h2 : p 4 7 := Classical.byContradiction (fun t => c2477 h h1 _x11 h0 _x17 _x15 t)
  have h3 : p 0 7 := Classical.byContradiction (fun t => c1021 h t _x2 _x17 h0 _x11 h1)
  have h4 : ¬ p 1 3 := fun t => c1184 h _x4 _x1 t _x20 _x27 h2
  have h5 : ¬ p 2 7 := fun t => c1704 h _x4 _x3 _x20 _x16 t h2
  have h6 : ¬ p 0 6 := fun t => c1976 h t _x3 _x20 _x27 h2 _x24
  have h7 : ¬ p 3 6 := fun t => c2002 h h3 _x4 _x24 t _x20 _x27
  exact c639 h h6 _x2 h5 h1 h4 h7
theorem c6326 (_x22 : p 3 7) (_x1 : p 0 1) (_x19 : p 3 4) (_x4 : p 0 4) (_x15 : ¬ p 2 4) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 1 2 := fun t => c6323 h t _x1 _x19 _x4 _x15 _x12 _x27
  have h1 : p 2 5 := Classical.byContradiction (fun t => c6321 h t _x1 _x19 _x4 _x15 _x12 _x27)
  have h2 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h3 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h4 : ¬ p 0 2 := fun t => c1666 h _x4 t h1 _x27 _x22 _x19
  have h5 : ¬ p 1 5 := fun t => c1210 h _x4 _x1 t _x27 _x22 _x19
  have h6 : ¬ p 2 6 := fun t => c2626 h t h1 _x27 _x22 _x19 h2
  have h7 : p 0 3 := Classical.byContradiction (fun t => c6324 h t _x22 _x1 _x19 _x4 _x15 _x12 _x27)
  have h8 : ¬ p 3 5 := fun t => c6325 h t h7 h6 h5 h4 h1 _x1 _x19 _x4 _x15 h2 _x27
  have h9 : p 3 6 := Classical.byContradiction (fun t => c6303 h t h7 h5 _x22 h8 h0 _x15 _x12 _x27)
  have h10 : ¬ p 0 5 := fun t => c2004 h t _x4 h2 h9 _x22 _x27
  have h11 : ¬ p 1 7 := fun t => c1316 h _x4 _x1 t _x22 h9 h2
  have h12 : p 1 4 := Classical.byContradiction (fun t => c735 h h10 h4 _x15 t _x12 h3)
  have h13 : p 0 7 := Classical.byContradiction (fun t => c1039 h t h10 h3 h6 h0 h11)
  exact c1302 h h13 _x1 h12 h2 h9 _x22
theorem c6327 (_x20 : ¬ p 3 5) (_x3 : p 0 3) (_x1 : p 0 1) (_x19 : p 3 4) (_x4 : p 0 4) (_x15 : ¬ p 2 4) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h1 : ¬ p 3 7 := fun t => c6326 h t _x1 _x19 _x4 _x15 _x12 _x27
  have h2 : ¬ p 1 2 := fun t => c6323 h t _x1 _x19 _x4 _x15 _x12 _x27
  have h3 : p 2 5 := Classical.byContradiction (fun t => c6321 h t _x1 _x19 _x4 _x15 _x12 _x27)
  have h4 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h5 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h6 : p 2 7 := Classical.byContradiction (fun t => c2369 h _x12 h2 t h1 _x20 h5)
  have h7 : p 4 7 := Classical.byContradiction (fun t => c6308 h h1 t _x20 h2 _x15 _x12 _x27)
  have h8 : ¬ p 0 5 := fun t => c1700 h t _x3 _x19 h7 h6 h3
  have h9 : ¬ p 2 3 := fun t => c1688 h _x4 _x3 t h3 _x27 h7
  have h10 : ¬ p 1 5 := fun t => c820 h _x4 _x1 t h3 h6 h7
  have h11 : p 0 7 := Classical.byContradiction (fun t => c589 h t h8 h10 h2 h9 h1)
  have h12 : p 1 7 := Classical.byContradiction (fun t => c537 h h8 h0 h2 t h1 _x20)
  have h13 : p 3 6 := Classical.byContradiction (fun t => c417 h h8 h0 h2 _x12 t _x20)
  have h14 : p 1 3 := Classical.byContradiction (fun t => c423 h h8 h0 h9 t _x12 h5)
  exact c1352 h h11 _x4 h4 h13 h14 h12
theorem c6328 (_x3 : p 0 3) (_x1 : p 0 1) (_x19 : p 3 4) (_x4 : p 0 4) (_x15 : ¬ p 2 4) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 3 7 := fun t => c6326 h t _x1 _x19 _x4 _x15 _x12 _x27
  have h1 : ¬ p 1 2 := fun t => c6323 h t _x1 _x19 _x4 _x15 _x12 _x27
  have h2 : p 2 5 := Classical.byContradiction (fun t => c6321 h t _x1 _x19 _x4 _x15 _x12 _x27)
  have h3 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h4 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h5 : p 3 5 := Classical.byContradiction (fun t => c6327 h t _x3 _x1 _x19 _x4 _x15 _x12 _x27)
  have h6 : ¬ p 2 6 := fun t => c1584 h _x4 _x3 h5 h2 t h3
  have h7 : p 1 5 := Classical.byContradiction (fun t => c6325 h h5 _x3 h6 t h4 h2 _x1 _x19 _x4 _x15 h3 _x27)
  have h8 : ¬ p 3 6 := fun t => c1084 h _x4 _x1 h7 h5 t h3
  have h9 : ¬ p 4 7 := fun t => c1212 h _x3 _x1 h7 _x27 t _x19
  exact c2287 h _x12 h1 _x15 h9 h0 h8
theorem c6329 (_x11 : p 1 5) (_x13 : ¬ p 1 7) (_x20 : p 3 5) (_x3 : ¬ p 0 3) (_x22 : ¬ p 3 7) (_x8 : ¬ p 1 2) (_x16 : p 2 5) (_x1 : p 0 1) (_x19 : p 3 4) (_x4 : p 0 4) (_x24 : p 4 6) : False := by
  have h0 : ¬ p 2 6 := fun t => c700 h _x4 _x1 _x11 _x16 t _x24
  have h1 : ¬ p 0 6 := fun t => c1082 h t _x1 _x11 _x20 _x19 _x24
  exact c657 h h1 _x3 _x22 _x13 _x8 h0
theorem c6330 (_x20 : p 3 5) (_x3 : ¬ p 0 3) (_x22 : ¬ p 3 7) (_x8 : ¬ p 1 2) (_x16 : p 2 5) (_x1 : p 0 1) (_x19 : p 3 4) (_x4 : p 0 4) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h1 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h2 : ¬ p 1 7 := fun t => c1222 h _x4 _x1 t _x27 _x20 _x19
  have h3 : ¬ p 1 5 := fun t => c6329 h t h2 _x20 _x3 _x22 _x8 _x16 _x1 _x19 _x4 h0
  have h4 : p 0 6 := Classical.byContradiction (fun t => c1407 h t _x3 _x22 h2 h3 h1)
  have h5 : ¬ p 2 6 := fun t => c1610 h h4 _x4 _x19 _x20 _x16 t
  have h6 : ¬ p 0 2 := fun t => c1538 h h4 t _x16 _x20 _x19 h0
  exact c635 h _x3 h6 h5 _x12 h2 _x22
theorem c6331 (_x1 : p 0 1) (_x19 : p 3 4) (_x4 : p 0 4) (_x15 : ¬ p 2 4) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h1 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h2 : p 2 5 := Classical.byContradiction (fun t => c6321 h t _x1 _x19 _x4 _x15 _x12 _x27)
  have h3 : ¬ p 1 2 := fun t => c6323 h t _x1 _x19 _x4 _x15 _x12 _x27
  have h4 : ¬ p 3 7 := fun t => c6326 h t _x1 _x19 _x4 _x15 _x12 _x27
  have h5 : ¬ p 0 3 := fun t => c6328 h t _x1 _x19 _x4 _x15 _x12 _x27
  have h6 : ¬ p 3 5 := fun t => c6330 h t h5 h4 h3 h2 _x1 _x19 _x4 _x12 _x27
  have h7 : p 0 2 := Classical.byContradiction (fun t => c419 h h5 t h3 _x12 h1 h6)
  have h8 : p 2 7 := Classical.byContradiction (fun t => c2369 h _x12 h3 t h4 h6 h1)
  have h9 : p 4 7 := Classical.byContradiction (fun t => c6308 h h4 t h6 h3 _x15 _x12 _x27)
  have h10 : ¬ p 1 4 := fun t => c816 h h7 _x1 t h9 _x27 h2
  have h11 : ¬ p 1 5 := fun t => c820 h _x4 _x1 t h2 h8 h9
  have h12 : ¬ p 0 6 := fun t => c1904 h t h7 h2 _x27 h9 h0
  have h13 : p 2 3 := Classical.byContradiction (fun t => c2125 h _x12 h10 _x15 t h6 h1)
  have h14 : p 0 7 := Classical.byContradiction (fun t => c1431 h t h12 _x12 h11 h6 h4)
  exact c1726 h h14 _x4 _x19 h13 h2 _x27
theorem c6332 (_x16 : p 2 5) (_x11 : ¬ p 1 5) (_x7 : p 0 7) (_x3 : ¬ p 0 3) (_x1 : ¬ p 0 1) (_x19 : p 3 4) (_x4 : p 0 4) (_x24 : p 4 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h1 : ¬ p 2 6 := fun t => c1930 h _x7 _x4 _x24 t _x16 _x27
  have h2 : ¬ p 2 3 := fun t => c1726 h _x7 _x4 _x19 t _x16 _x27
  exact c393 h _x3 _x1 _x11 h0 h1 h2
theorem c6333 (_x11 : ¬ p 1 5) (_x7 : p 0 7) (_x3 : ¬ p 0 3) (_x22 : ¬ p 3 7) (_x1 : ¬ p 0 1) (_x19 : p 3 4) (_x4 : p 0 4) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h1 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h2 : ¬ p 2 5 := fun t => c6332 h t _x11 _x7 _x3 _x1 _x19 _x4 h0 _x27
  have h3 : p 2 3 := Classical.byContradiction (fun t => c405 h _x3 _x1 _x12 h1 h2 t)
  have h4 : p 2 7 := Classical.byContradiction (fun t => c507 h _x3 _x1 _x11 h2 t _x22)
  have h5 : ¬ p 3 6 := fun t => c1808 h _x7 _x4 h0 t h3 h4
  have h6 : ¬ p 0 5 := fun t => c1728 h t _x4 _x19 h3 h4 _x27
  have h7 : p 1 2 := Classical.byContradiction (fun t => c367 h _x3 _x1 t h2 h1 h5)
  have h8 : p 1 7 := Classical.byContradiction (fun t => c1409 h h6 _x3 _x22 t _x12 h1)
  exact c360 h _x7 _x4 _x19 h3 h7 h8
theorem c6334 (_x16 : ¬ p 2 5) (_x9 : ¬ p 1 3) (_x11 : p 1 5) (_x20 : ¬ p 3 5) (_x3 : ¬ p 0 3) (_x22 : ¬ p 3 7) (_x1 : ¬ p 0 1) (_x19 : p 3 4) (_x15 : ¬ p 2 4) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h1 : p 2 3 := Classical.byContradiction (fun t => c405 h _x3 _x1 _x12 h0 _x16 t)
  have h2 : p 1 4 := Classical.byContradiction (fun t => c27 h _x3 _x1 t _x15 _x16 _x20)
  have h3 : p 2 7 := Classical.byContradiction (fun t => c2391 h _x12 _x9 _x22 t _x16 h0)
  exact c2256 h _x11 h2 _x19 h1 h3 _x27
theorem c6335 (_x20 : ¬ p 3 5) (_x3 : ¬ p 0 3) (_x22 : ¬ p 3 7) (_x19 : p 3 4) (_x4 : p 0 4) (_x15 : ¬ p 2 4) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 1 := fun t => c6331 h t _x19 _x4 _x15 _x12 _x27
  have h1 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h2 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h3 : p 0 7 := Classical.byContradiction (fun t => c1381 h t h0 _x12 h2 _x20 _x22)
  have h4 : p 1 5 := Classical.byContradiction (fun t => c6333 h t h3 _x3 _x22 h0 _x19 _x4 _x12 _x27)
  have h5 : ¬ p 1 3 := fun t => c1270 h h3 _x4 _x19 t h4 _x27
  have h6 : p 2 5 := Classical.byContradiction (fun t => c6334 h t h5 h4 _x20 _x3 _x22 h0 _x19 _x15 _x12 _x27)
  have h7 : ¬ p 2 6 := fun t => c1930 h h3 _x4 h1 t h6 _x27
  have h8 : ¬ p 2 3 := fun t => c1726 h h3 _x4 _x19 t h6 _x27
  have h9 : p 0 5 := Classical.byContradiction (fun t => c397 h t h0 _x12 h7 h8 _x20)
  have h10 : p 1 2 := Classical.byContradiction (fun t => c371 h _x3 h0 t h7 h2 _x20)
  have h11 : p 4 7 := Classical.byContradiction (fun t => c2607 h h7 _x15 t _x22 _x20 h2)
  have h12 : p 1 4 := Classical.byContradiction (fun t => c2115 h t h5 _x20 h2 h7 _x15)
  exact c906 h h3 h9 h6 h10 h12 h11
theorem c6336 (_x7 : p 0 7) (_x16 : p 2 5) (_x11 : p 1 5) (_x20 : p 3 5) (_x1 : ¬ p 0 1) (_x19 : p 3 4) (_x4 : p 0 4) (_x24 : p 4 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 2 7 := fun t => c1730 h _x7 _x4 _x19 _x20 _x16 t
  have h1 : ¬ p 3 6 := fun t => c2002 h _x7 _x4 _x24 t _x20 _x27
  have h2 : ¬ p 0 6 := fun t => c2034 h _x7 t _x24 _x19 _x20 _x27
  have h3 : ¬ p 1 7 := fun t => c1274 h _x7 _x4 _x19 _x20 _x11 t
  have h4 : ¬ p 2 3 := fun t => c1726 h _x7 _x4 _x19 t _x16 _x27
  exact c617 h h2 _x1 h3 h0 h4 h1
theorem c6337 (_x14 : ¬ p 2 3) (_x16 : p 2 5) (_x11 : p 1 5) (_x20 : p 3 5) (_x22 : ¬ p 3 7) (_x19 : p 3 4) (_x4 : p 0 4) (_x15 : ¬ p 2 4) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h1 : ¬ p 0 1 := fun t => c6331 h t _x19 _x4 _x15 _x12 _x27
  have h2 : ¬ p 0 7 := fun t => c6336 h t _x16 _x11 _x20 h1 _x19 _x4 h0 _x27
  have h3 : p 2 6 := Classical.byContradiction (fun t => c609 h h2 h1 _x12 t _x14 _x22)
  have h4 : p 1 4 := Classical.byContradiction (fun t => c265 h h2 h1 t _x15 _x14 _x22)
  have h5 : ¬ p 1 7 := fun t => c2458 h t h4 h0 h3 _x16 _x27
  have h6 : ¬ p 1 2 := fun t => c2082 h _x11 t h3 h0 _x19 _x20
  have h7 : ¬ p 0 6 := fun t => c1610 h t _x4 _x19 _x20 _x16 h3
  have h8 : ¬ p 3 6 := fun t => c2140 h _x11 h4 _x19 t h3 _x16
  exact c671 h h2 h7 h8 _x14 h6 h5
theorem c6338 (_x5 : p 0 5) (_x14 : p 2 3) (_x16 : p 2 5) (_x11 : p 1 5) (_x3 : ¬ p 0 3) (_x22 : ¬ p 3 7) (_x19 : p 3 4) (_x4 : p 0 4) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h1 : ¬ p 2 7 := fun t => c1728 h _x5 _x4 _x19 _x14 t _x27
  have h2 : ¬ p 1 2 := fun t => c120 h _x5 _x4 _x19 _x14 t _x11
  have h3 : ¬ p 0 6 := fun t => c1622 h t _x5 _x16 _x14 _x19 h0
  exact c659 h h3 _x3 _x22 h1 h2 _x12
theorem c6339 (_x16 : p 2 5) (_x11 : p 1 5) (_x3 : ¬ p 0 3) (_x22 : ¬ p 3 7) (_x19 : p 3 4) (_x4 : p 0 4) (_x15 : ¬ p 2 4) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : p 3 5 := Classical.byContradiction (fun t => c6335 h t _x3 _x22 _x19 _x4 _x15 _x12 _x27)
  have h1 : ¬ p 0 1 := fun t => c6331 h t _x19 _x4 _x15 _x12 _x27
  have h2 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h3 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h4 : ¬ p 0 7 := fun t => c6336 h t _x16 _x11 h0 h1 _x19 _x4 h2 _x27
  have h5 : p 2 3 := Classical.byContradiction (fun t => c6337 h t _x16 _x11 h0 _x22 _x19 _x4 _x15 _x12 _x27)
  have h6 : ¬ p 0 5 := fun t => c6338 h t h5 _x16 _x11 _x3 _x22 _x19 _x4 _x12 _x27
  have h7 : p 1 7 := Classical.byContradiction (fun t => c1409 h h6 _x3 _x22 t _x12 h3)
  have h8 : p 1 3 := Classical.byContradiction (fun t => c1421 h h4 h6 h3 _x12 t _x22)
  have h9 : ¬ p 1 4 := fun t => c2254 h h7 t _x19 h5 _x16 _x27
  have h10 : ¬ p 0 2 := fun t => c78 h _x4 t _x16 _x11 h8 _x19
  exact c735 h h6 h10 _x15 h9 _x12 h3
theorem c6340 (_x13 : p 1 7) (_x14 : p 2 3) (_x16 : ¬ p 2 5) (_x11 : p 1 5) (_x20 : p 3 5) (_x19 : p 3 4) (_x4 : p 0 4) (_x15 : ¬ p 2 4) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 1 := fun t => c6331 h t _x19 _x4 _x15 _x12 _x27
  have h1 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h2 : ¬ p 0 7 := fun t => c1274 h t _x4 _x19 _x20 _x11 _x13
  have h3 : p 2 7 := Classical.byContradiction (fun t => c997 h h2 h0 _x12 h1 _x16 t)
  have h4 : ¬ p 0 2 := fun t => c1678 h _x4 t h3 _x27 _x20 _x19
  have h5 : ¬ p 4 5 := fun t => c2280 h _x13 _x11 t _x19 _x14 h3
  exact c719 h h4 h0 _x12 h1 h5 _x15
theorem c6341 (_x11 : p 1 5) (_x3 : ¬ p 0 3) (_x22 : ¬ p 3 7) (_x19 : p 3 4) (_x4 : p 0 4) (_x15 : ¬ p 2 4) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : p 3 5 := Classical.byContradiction (fun t => c6335 h t _x3 _x22 _x19 _x4 _x15 _x12 _x27)
  have h1 : ¬ p 0 1 := fun t => c6331 h t _x19 _x4 _x15 _x12 _x27
  have h2 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h3 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h4 : ¬ p 2 5 := fun t => c6339 h t _x11 _x3 _x22 _x19 _x4 _x15 _x12 _x27
  have h5 : p 2 3 := Classical.byContradiction (fun t => c405 h _x3 h1 _x12 h3 h4 t)
  have h6 : ¬ p 1 7 := fun t => c6340 h t h5 h4 _x11 h0 _x19 _x4 _x15 _x12 _x27
  have h7 : p 4 7 := Classical.byContradiction (fun t => c2493 h h6 _x12 h3 h4 _x15 t)
  have h8 : p 0 5 := Classical.byContradiction (fun t => c1409 h t _x3 _x22 h6 _x12 h3)
  have h9 : ¬ p 2 6 := fun t => c2576 h t h5 h0 _x27 h7 h2
  have h10 : ¬ p 2 7 := fun t => c1728 h h8 _x4 _x19 h5 t _x27
  exact c611 h _x3 h1 _x12 h9 h10 _x22
theorem c6342 (_x16 : ¬ p 2 5) (_x3 : ¬ p 0 3) (_x22 : ¬ p 3 7) (_x19 : p 3 4) (_x4 : p 0 4) (_x15 : ¬ p 2 4) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h1 : ¬ p 1 5 := fun t => c6341 h t _x3 _x22 _x19 _x4 _x15 _x12 _x27
  have h2 : ¬ p 0 1 := fun t => c6331 h t _x19 _x4 _x15 _x12 _x27
  have h3 : ¬ p 0 7 := fun t => c6333 h h1 t _x3 _x22 h2 _x19 _x4 _x12 _x27
  have h4 : p 3 6 := Classical.byContradiction (fun t => c1373 h h3 h2 h1 h0 t _x22)
  have h5 : p 3 5 := Classical.byContradiction (fun t => c6335 h t _x3 _x22 _x19 _x4 _x15 _x12 _x27)
  have h6 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h7 : p 2 3 := Classical.byContradiction (fun t => c405 h _x3 h2 _x12 h0 _x16 t)
  have h8 : p 2 7 := Classical.byContradiction (fun t => c507 h _x3 h2 h1 _x16 t _x22)
  have h9 : ¬ p 4 5 := fun t => c2578 h h8 h7 h4 h6 t _x27
  have h10 : ¬ p 0 2 := fun t => c1678 h _x4 t h8 _x27 h5 _x19
  exact c719 h h10 h2 _x12 h0 h9 _x15
theorem c6343 (_x14 : p 2 3) (_x23 : p 4 5) (_x16 : p 2 5) (_x7 : ¬ p 0 7) (_x11 : ¬ p 1 5) (_x20 : p 3 5) (_x3 : ¬ p 0 3) (_x22 : ¬ p 3 7) (_x1 : ¬ p 0 1) (_x4 : p 0 4) (_x15 : ¬ p 2 4) (_x24 : p 4 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h1 : p 3 6 := Classical.byContradiction (fun t => c1373 h _x7 _x1 _x11 h0 t _x22)
  have h2 : ¬ p 2 7 := fun t => c2578 h t _x14 h1 _x24 _x23 _x27
  have h3 : ¬ p 0 6 := fun t => c1614 h t _x4 _x23 _x16 _x14 h1
  have h4 : p 1 4 := Classical.byContradiction (fun t => c267 h _x3 _x1 t _x15 h2 _x22)
  have h5 : p 1 2 := Classical.byContradiction (fun t => c1053 h _x7 h3 h0 _x11 t h2)
  exact c2068 h h4 h5 _x16 _x20 h1 _x24
theorem c6344 (_x3 : ¬ p 0 3) (_x22 : ¬ p 3 7) (_x19 : p 3 4) (_x4 : p 0 4) (_x15 : ¬ p 2 4) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 1 := fun t => c6331 h t _x19 _x4 _x15 _x12 _x27
  have h1 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h2 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h3 : p 3 5 := Classical.byContradiction (fun t => c6335 h t _x3 _x22 _x19 _x4 _x15 _x12 _x27)
  have h4 : ¬ p 1 5 := fun t => c6341 h t _x3 _x22 _x19 _x4 _x15 _x12 _x27
  have h5 : ¬ p 0 7 := fun t => c6333 h h4 t _x3 _x22 h0 _x19 _x4 _x12 _x27
  have h6 : p 3 6 := Classical.byContradiction (fun t => c1373 h h5 h0 h4 h2 t _x22)
  have h7 : p 2 5 := Classical.byContradiction (fun t => c6342 h t _x3 _x22 _x19 _x4 _x15 _x12 _x27)
  have h8 : ¬ p 0 2 := fun t => c1540 h _x4 t h7 h3 h6 h1
  have h9 : p 4 5 := Classical.byContradiction (fun t => c719 h h8 h0 _x12 h2 t _x15)
  have h10 : ¬ p 2 3 := fun t => c6343 h t h9 h7 h5 h4 h3 _x3 _x22 h0 _x4 _x15 h1 _x27
  have h11 : p 2 6 := Classical.byContradiction (fun t => c393 h _x3 h0 h4 h2 t h10)
  have h12 : p 1 4 := Classical.byContradiction (fun t => c265 h h5 h0 t _x15 h10 _x22)
  have h13 : ¬ p 1 7 := fun t => c2458 h t h12 h1 h11 h7 _x27
  have h14 : ¬ p 0 5 := fun t => c1612 h t _x4 _x19 h6 h11 h7
  exact c1409 h h14 _x3 _x22 h13 _x12 h2
theorem c6345 (_x14 : ¬ p 2 3) (_x17 : ¬ p 2 6) (_x11 : ¬ p 1 5) (_x20 : p 3 5) (_x2 : ¬ p 0 2) (_x22 : ¬ p 3 7) (_x1 : ¬ p 0 1) (_x4 : p 0 4) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h1 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h2 : p 0 7 := Classical.byContradiction (fun t => c609 h t _x1 _x12 _x17 _x14 _x22)
  have h3 : p 3 6 := Classical.byContradiction (fun t => c395 h _x2 _x1 _x11 h1 t _x14)
  exact c2002 h h2 _x4 h0 h3 _x20 _x27
theorem c6346 (_x16 : p 2 5) (_x11 : ¬ p 1 5) (_x20 : p 3 5) (_x23 : p 4 5) (_x3 : p 0 3) (_x22 : ¬ p 3 7) (_x1 : ¬ p 0 1) (_x19 : p 3 4) (_x4 : p 0 4) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h1 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h2 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h3 : ¬ p 2 6 := fun t => c1584 h _x4 _x3 _x20 _x16 t h1
  have h4 : p 2 3 := Classical.byContradiction (fun t => c6345 h t h3 _x11 _x20 h0 _x22 _x1 _x4 _x12 _x27)
  have h5 : ¬ p 0 7 := fun t => c1726 h t _x4 _x19 h4 _x16 _x27
  have h6 : ¬ p 2 7 := fun t => c1692 h _x4 _x3 h4 t _x27 _x23
  exact c989 h h5 _x1 _x11 h2 h3 h6
theorem c6347 (_x18 : ¬ p 2 7) (_x16 : ¬ p 2 5) (_x11 : ¬ p 1 5) (_x20 : p 3 5) (_x22 : ¬ p 3 7) (_x1 : ¬ p 0 1) (_x4 : p 0 4) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h1 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h2 : p 0 7 := Classical.byContradiction (fun t => c997 h t _x1 _x12 h1 _x16 _x18)
  have h3 : p 3 6 := Classical.byContradiction (fun t => c2399 h _x12 _x11 _x16 _x18 _x22 t)
  exact c2002 h h2 _x4 h0 h3 _x20 _x27
theorem c6348 (_x11 : ¬ p 1 5) (_x20 : p 3 5) (_x23 : p 4 5) (_x3 : p 0 3) (_x22 : ¬ p 3 7) (_x1 : ¬ p 0 1) (_x19 : p 3 4) (_x4 : p 0 4) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h1 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h2 : ¬ p 2 5 := fun t => c6346 h t _x11 _x20 _x23 _x3 _x22 _x1 _x19 _x4 _x12 _x27
  have h3 : p 2 7 := Classical.byContradiction (fun t => c6347 h t h2 _x11 _x20 _x22 _x1 _x4 _x12 _x27)
  have h4 : ¬ p 2 6 := fun t => c2634 h h3 t h1 _x19 _x20 _x27
  have h5 : ¬ p 2 3 := fun t => c1692 h _x4 _x3 t h3 _x27 _x23
  exact c6345 h h5 h4 _x11 _x20 h0 _x22 _x1 _x4 _x12 _x27
theorem c6349 (_x14 : ¬ p 2 3) (_x16 : ¬ p 2 5) (_x20 : p 3 5) (_x22 : ¬ p 3 7) (_x19 : p 3 4) (_x4 : p 0 4) (_x15 : ¬ p 2 4) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 1 := fun t => c6331 h t _x19 _x4 _x15 _x12 _x27
  have h1 : p 0 3 := Classical.byContradiction (fun t => c6344 h t _x22 _x19 _x4 _x15 _x12 _x27)
  have h2 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h3 : ¬ p 0 2 := fun t => c5541 h h1 t
  have h4 : p 4 5 := Classical.byContradiction (fun t => c719 h h3 h0 _x12 h2 t _x15)
  have h5 : p 1 5 := Classical.byContradiction (fun t => c6348 h t _x20 h4 h1 _x22 h0 _x19 _x4 _x12 _x27)
  have h6 : p 1 7 := Classical.byContradiction (fun t => c2421 h t _x12 h2 _x16 _x14 _x22)
  have h7 : ¬ p 1 4 := fun t => c1252 h _x4 h1 _x20 _x27 h6 t
  have h8 : ¬ p 0 7 := fun t => c1274 h t _x4 _x19 _x20 h5 h6
  exact c265 h h8 h0 h7 _x15 _x14 _x22
theorem c6350 (_x16 : ¬ p 2 5) (_x20 : p 3 5) (_x22 : ¬ p 3 7) (_x19 : p 3 4) (_x4 : p 0 4) (_x15 : ¬ p 2 4) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h1 : ¬ p 0 1 := fun t => c6331 h t _x19 _x4 _x15 _x12 _x27
  have h2 : p 0 3 := Classical.byContradiction (fun t => c6344 h t _x22 _x19 _x4 _x15 _x12 _x27)
  have h3 : ¬ p 0 2 := fun t => c5541 h h2 t
  have h4 : p 4 5 := Classical.byContradiction (fun t => c719 h h3 h1 _x12 h0 t _x15)
  have h5 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h6 : p 2 3 := Classical.byContradiction (fun t => c6349 h t _x16 _x20 _x22 _x19 _x4 _x15 _x12 _x27)
  have h7 : ¬ p 2 7 := fun t => c1692 h _x4 h2 h6 t _x27 h4
  have h8 : p 0 7 := Classical.byContradiction (fun t => c997 h t h1 _x12 h0 _x16 h7)
  have h9 : p 3 6 := Classical.byContradiction (fun t => c615 h h3 h1 _x12 t _x22 h7)
  exact c2002 h h8 _x4 h5 h9 _x20 _x27
theorem c6351 (_x20 : p 3 5) (_x22 : ¬ p 3 7) (_x19 : p 3 4) (_x4 : p 0 4) (_x15 : ¬ p 2 4) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h1 : ¬ p 0 1 := fun t => c6331 h t _x19 _x4 _x15 _x12 _x27
  have h2 : p 0 3 := Classical.byContradiction (fun t => c6344 h t _x22 _x19 _x4 _x15 _x12 _x27)
  have h3 : ¬ p 0 2 := fun t => c5541 h h2 t
  have h4 : p 4 5 := Classical.byContradiction (fun t => c719 h h3 h1 _x12 h0 t _x15)
  have h5 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h6 : p 1 5 := Classical.byContradiction (fun t => c6348 h t _x20 h4 h2 _x22 h1 _x19 _x4 _x12 _x27)
  have h7 : p 2 5 := Classical.byContradiction (fun t => c6350 h t _x20 _x22 _x19 _x4 _x15 _x12 _x27)
  have h8 : ¬ p 0 7 := fun t => c6336 h t h7 h6 _x20 h1 _x19 _x4 h5 _x27
  have h9 : p 2 3 := Classical.byContradiction (fun t => c6337 h t h7 h6 _x20 _x22 _x19 _x4 _x15 _x12 _x27)
  have h10 : ¬ p 2 6 := fun t => c1584 h _x4 h2 _x20 h7 t h5
  have h11 : p 4 7 := Classical.byContradiction (fun t => c921 h h8 h1 _x12 h10 _x15 t)
  exact c1688 h _x4 h2 h9 h7 _x27 h11
theorem c6352 (_x22 : ¬ p 3 7) (_x19 : p 3 4) (_x4 : p 0 4) (_x15 : ¬ p 2 4) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 1 := fun t => c6331 h t _x19 _x4 _x15 _x12 _x27
  have h1 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h2 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h3 : p 0 3 := Classical.byContradiction (fun t => c6344 h t _x22 _x19 _x4 _x15 _x12 _x27)
  have h4 : ¬ p 0 2 := fun t => c5541 h h3 t
  have h5 : p 4 5 := Classical.byContradiction (fun t => c719 h h4 h0 _x12 h2 t _x15)
  have h6 : ¬ p 3 5 := fun t => c6351 h t _x22 _x19 _x4 _x15 _x12 _x27
  have h7 : p 0 7 := Classical.byContradiction (fun t => c1381 h t h0 _x12 h2 h6 _x22)
  have h8 : p 2 3 := Classical.byContradiction (fun t => c407 h h4 h0 _x12 h2 h6 t)
  have h9 : ¬ p 3 6 := fun t => c1978 h h7 h3 t h1 h5 _x27
  have h10 : ¬ p 2 7 := fun t => c1692 h _x4 h3 h8 t _x27 h5
  exact c615 h h4 h0 _x12 h9 _x22 h10
theorem c6353 (_x20 : ¬ p 3 5) (_x3 : p 0 3) (_x19 : p 3 4) (_x4 : p 0 4) (_x15 : ¬ p 2 4) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h1 : p 3 7 := Classical.byContradiction (fun t => c6352 h t _x19 _x4 _x15 _x12 _x27)
  have h2 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h3 : ¬ p 0 1 := fun t => c6331 h t _x19 _x4 _x15 _x12 _x27
  have h4 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h5 : p 4 5 := Classical.byContradiction (fun t => c719 h h4 h3 _x12 h2 t _x15)
  have h6 : ¬ p 0 6 := fun t => c1990 h t _x3 h1 _x27 h5 h0
  have h7 : p 2 3 := Classical.byContradiction (fun t => c407 h h4 h3 _x12 h2 _x20 t)
  have h8 : ¬ p 2 6 := fun t => c2590 h t h7 h1 _x27 h5 h0
  have h9 : ¬ p 2 7 := fun t => c1692 h _x4 _x3 h7 t _x27 h5
  have h10 : p 1 3 := Classical.byContradiction (fun t => c379 h h4 h3 t _x20 h2 h8)
  have h11 : ¬ p 1 7 := fun t => c1236 h _x4 _x3 h10 t _x27 h5
  have h12 : p 0 5 := Classical.byContradiction (fun t => c1025 h t h4 h9 h11 _x12 h2)
  have h13 : p 2 5 := Classical.byContradiction (fun t => c1001 h h6 h3 h11 h9 t h2)
  have h14 : p 4 7 := Classical.byContradiction (fun t => c933 h h6 h3 h11 t _x15 h8)
  exact c1740 h h12 _x4 h14 h1 h7 h13
theorem c6354 (_x16 : p 2 5) (_x14 : p 2 3) (_x3 : p 0 3) (_x19 : p 3 4) (_x4 : p 0 4) (_x15 : ¬ p 2 4) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h1 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h2 : ¬ p 0 1 := fun t => c6331 h t _x19 _x4 _x15 _x12 _x27
  have h3 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h4 : p 4 5 := Classical.byContradiction (fun t => c719 h h3 h2 _x12 h1 t _x15)
  have h5 : p 3 7 := Classical.byContradiction (fun t => c6352 h t _x19 _x4 _x15 _x12 _x27)
  have h6 : ¬ p 2 6 := fun t => c2590 h t _x14 h5 _x27 h4 h0
  have h7 : ¬ p 0 7 := fun t => c1726 h t _x4 _x19 _x14 _x16 _x27
  have h8 : ¬ p 4 7 := fun t => c1688 h _x4 _x3 _x14 _x16 _x27 t
  exact c921 h h7 h2 _x12 h6 _x15 h8
theorem c6355 (_x14 : p 2 3) (_x3 : p 0 3) (_x19 : p 3 4) (_x4 : p 0 4) (_x15 : ¬ p 2 4) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : p 3 5 := Classical.byContradiction (fun t => c6353 h t _x3 _x19 _x4 _x15 _x12 _x27)
  have h1 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h2 : p 3 7 := Classical.byContradiction (fun t => c6352 h t _x19 _x4 _x15 _x12 _x27)
  have h3 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h4 : ¬ p 0 1 := fun t => c6331 h t _x19 _x4 _x15 _x12 _x27
  have h5 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h6 : p 4 5 := Classical.byContradiction (fun t => c719 h h5 h4 _x12 h3 t _x15)
  have h7 : ¬ p 0 6 := fun t => c1990 h t _x3 h2 _x27 h6 h1
  have h8 : ¬ p 2 7 := fun t => c1692 h _x4 _x3 _x14 t _x27 h6
  have h9 : ¬ p 2 5 := fun t => c6354 h t _x14 _x3 _x19 _x4 _x15 _x12 _x27
  have h10 : p 1 4 := Classical.byContradiction (fun t => c685 h h7 h4 t _x15 h9 h3)
  have h11 : p 0 7 := Classical.byContradiction (fun t => c997 h t h4 _x12 h3 h9 h8)
  have h12 : p 1 7 := Classical.byContradiction (fun t => c1001 h h7 h4 t h8 h9 h3)
  exact c1250 h h11 _x3 h0 h6 h10 h12
theorem c6356 (_x16 : ¬ p 2 5) (_x14 : ¬ p 2 3) (_x20 : p 3 5) (_x6 : ¬ p 0 6) (_x3 : p 0 3) (_x1 : ¬ p 0 1) (_x4 : p 0 4) (_x15 : ¬ p 2 4) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h1 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h2 : p 1 4 := Classical.byContradiction (fun t => c685 h _x6 _x1 t _x15 _x16 h1)
  have h3 : p 1 3 := Classical.byContradiction (fun t => c373 h _x6 _x1 t _x14 _x16 h1)
  have h4 : ¬ p 0 7 := fun t => c1262 h t _x4 h2 h3 _x20 _x27
  have h5 : ¬ p 1 7 := fun t => c1252 h _x4 _x3 _x20 _x27 t h2
  exact c1013 h h4 h0 _x16 h1 _x12 h5
theorem c6357 (_x7 : ¬ p 0 7) (_x3 : p 0 3) (_x19 : p 3 4) (_x4 : p 0 4) (_x15 : ¬ p 2 4) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : p 3 7 := Classical.byContradiction (fun t => c6352 h t _x19 _x4 _x15 _x12 _x27)
  have h1 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h2 : ¬ p 0 1 := fun t => c6331 h t _x19 _x4 _x15 _x12 _x27
  have h3 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h4 : p 4 5 := Classical.byContradiction (fun t => c719 h h3 h2 _x12 h1 t _x15)
  have h5 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h6 : ¬ p 0 6 := fun t => c1990 h t _x3 h0 _x27 h4 h5
  have h7 : p 3 5 := Classical.byContradiction (fun t => c6353 h t _x3 _x19 _x4 _x15 _x12 _x27)
  have h8 : ¬ p 2 3 := fun t => c6355 h t _x3 _x19 _x4 _x15 _x12 _x27
  have h9 : p 2 5 := Classical.byContradiction (fun t => c6356 h t h8 h7 h6 _x3 h2 _x4 _x15 _x12 _x27)
  have h10 : ¬ p 2 7 := fun t => c1712 h _x4 _x3 h0 t h9 h4
  have h11 : ¬ p 2 6 := fun t => c1584 h _x4 _x3 h7 h9 t h5
  have h12 : p 1 4 := Classical.byContradiction (fun t => c975 h _x7 h6 _x12 t _x15 h10)
  have h13 : p 1 5 := Classical.byContradiction (fun t => c989 h _x7 h2 t h1 h11 h10)
  exact c1260 h _x4 _x3 h0 _x27 h13 h12
theorem c6358 (_x3 : p 0 3) (_x19 : p 3 4) (_x4 : p 0 4) (_x15 : ¬ p 2 4) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : p 3 7 := Classical.byContradiction (fun t => c6352 h t _x19 _x4 _x15 _x12 _x27)
  have h1 : ¬ p 0 1 := fun t => c6331 h t _x19 _x4 _x15 _x12 _x27
  have h2 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h3 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h4 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h5 : p 4 5 := Classical.byContradiction (fun t => c719 h h4 h1 _x12 h3 t _x15)
  have h6 : ¬ p 0 6 := fun t => c1990 h t _x3 h0 _x27 h5 h2
  have h7 : p 3 5 := Classical.byContradiction (fun t => c6353 h t _x3 _x19 _x4 _x15 _x12 _x27)
  have h8 : ¬ p 2 3 := fun t => c6355 h t _x3 _x19 _x4 _x15 _x12 _x27
  have h9 : p 2 5 := Classical.byContradiction (fun t => c6356 h t h8 h7 h6 _x3 h1 _x4 _x15 _x12 _x27)
  have h10 : p 0 7 := Classical.byContradiction (fun t => c6357 h t _x3 _x19 _x4 _x15 _x12 _x27)
  have h11 : ¬ p 3 6 := fun t => c2002 h h10 _x4 h2 t h7 _x27
  have h12 : ¬ p 1 5 := fun t => c6336 h h10 h9 t h7 h1 _x19 _x4 h2 _x27
  exact c395 h h4 h1 h12 h3 h11 h8
theorem c6359 (_x11 : ¬ p 1 5) (_x7 : p 0 7) (_x3 : ¬ p 0 3) (_x22 : p 3 7) (_x1 : ¬ p 0 1) (_x19 : p 3 4) (_x4 : p 0 4) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h1 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h2 : ¬ p 2 5 := fun t => c6332 h t _x11 _x7 _x3 _x1 _x19 _x4 h0 _x27
  have h3 : p 2 3 := Classical.byContradiction (fun t => c405 h _x3 _x1 _x12 h1 h2 t)
  have h4 : ¬ p 2 6 := fun t => c1806 h _x7 _x4 h0 t h3 _x22
  have h5 : p 3 5 := Classical.byContradiction (fun t => c399 h _x3 _x1 _x12 h4 h2 t)
  have h6 : p 3 6 := Classical.byContradiction (fun t => c387 h _x3 _x1 _x11 h2 h4 t)
  exact c2002 h _x7 _x4 h0 h6 h5 _x27
theorem c6360 (_x14 : p 2 3) (_x6 : ¬ p 0 6) (_x7 : p 0 7) (_x19 : p 3 4) (_x4 : p 0 4) (_x15 : ¬ p 2 4) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 1 := fun t => c6331 h t _x19 _x4 _x15 _x12 _x27
  have h1 : p 3 7 := Classical.byContradiction (fun t => c6352 h t _x19 _x4 _x15 _x12 _x27)
  have h2 : ¬ p 0 3 := fun t => c6358 h t _x19 _x4 _x15 _x12 _x27
  have h3 : p 1 5 := Classical.byContradiction (fun t => c6359 h t _x7 h2 h1 h0 _x19 _x4 _x12 _x27)
  have h4 : ¬ p 1 3 := fun t => c1270 h _x7 _x4 _x19 t h3 _x27
  have h5 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h6 : ¬ p 2 6 := fun t => c1806 h _x7 _x4 h5 t _x14 h1
  have h7 : ¬ p 2 5 := fun t => c1726 h _x7 _x4 _x19 _x14 t _x27
  have h8 : p 3 5 := Classical.byContradiction (fun t => c399 h h2 h0 _x12 h6 h7 t)
  have h9 : p 1 4 := Classical.byContradiction (fun t => c209 h _x6 h2 h4 t _x15 h6)
  exact c1266 h _x7 _x4 h9 h3 h8 h1
theorem c6361 (_x6 : ¬ p 0 6) (_x7 : p 0 7) (_x19 : p 3 4) (_x4 : p 0 4) (_x15 : ¬ p 2 4) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 1 := fun t => c6331 h t _x19 _x4 _x15 _x12 _x27
  have h1 : p 3 7 := Classical.byContradiction (fun t => c6352 h t _x19 _x4 _x15 _x12 _x27)
  have h2 : ¬ p 0 3 := fun t => c6358 h t _x19 _x4 _x15 _x12 _x27
  have h3 : p 1 5 := Classical.byContradiction (fun t => c6359 h t _x7 h2 h1 h0 _x19 _x4 _x12 _x27)
  have h4 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h5 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h6 : ¬ p 2 3 := fun t => c6360 h t _x6 _x7 _x19 _x4 _x15 _x12 _x27
  have h7 : p 2 5 := Classical.byContradiction (fun t => c405 h h2 h0 _x12 h5 t h6)
  have h8 : p 1 4 := Classical.byContradiction (fun t => c217 h _x6 h2 h6 _x15 t _x12)
  have h9 : ¬ p 2 6 := fun t => c1930 h _x7 _x4 h4 t h7 _x27
  have h10 : ¬ p 3 5 := fun t => c6336 h _x7 h7 h3 t h0 _x19 _x4 h4 _x27
  have h11 : ¬ p 1 2 := fun t => c878 h _x7 _x4 h8 t h7 _x27
  exact c371 h h2 h0 h11 h9 h5 h10
theorem c6362 (_x7 : p 0 7) (_x19 : p 3 4) (_x4 : p 0 4) (_x15 : ¬ p 2 4) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 3 := fun t => c6358 h t _x19 _x4 _x15 _x12 _x27
  have h1 : p 3 7 := Classical.byContradiction (fun t => c6352 h t _x19 _x4 _x15 _x12 _x27)
  have h2 : ¬ p 0 1 := fun t => c6331 h t _x19 _x4 _x15 _x12 _x27
  have h3 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h4 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h5 : p 1 5 := Classical.byContradiction (fun t => c6359 h t _x7 h0 h1 h2 _x19 _x4 _x12 _x27)
  have h6 : ¬ p 1 3 := fun t => c1270 h _x7 _x4 _x19 t h5 _x27
  have h7 : p 0 6 := Classical.byContradiction (fun t => c6361 h t _x7 _x19 _x4 _x15 _x12 _x27)
  have h8 : ¬ p 1 4 := fun t => c1506 h _x7 h7 h3 t h5 _x27
  have h9 : ¬ p 0 5 := fun t => c2026 h h7 t _x27 h1 _x19 h3
  have h10 : ¬ p 3 5 := fun t => c2034 h _x7 h7 h3 _x19 t _x27
  have h11 : p 2 6 := Classical.byContradiction (fun t => c2115 h h8 h6 h10 h4 t _x15)
  have h12 : p 2 3 := Classical.byContradiction (fun t => c25 h h9 h2 h8 _x15 t h10)
  exact c1806 h _x7 _x4 h3 h11 h12 h1
theorem c6363 (_x17 : p 2 6) (_x13 : p 1 7) (_x20 : ¬ p 3 5) (_x14 : p 2 3) (_x3 : ¬ p 0 3) (_x22 : p 3 7) (_x1 : ¬ p 0 1) (_x19 : p 3 4) (_x15 : ¬ p 2 4) (_x24 : p 4 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 2 5 := fun t => c2626 h _x17 t _x27 _x22 _x19 _x24
  have h1 : ¬ p 1 4 := fun t => c2334 h _x13 t _x24 _x17 _x14 _x22
  exact c27 h _x3 _x1 h1 _x15 h0 _x20
theorem c6364 (_x20 : ¬ p 3 5) (_x14 : p 2 3) (_x11 : p 1 5) (_x19 : p 3 4) (_x4 : p 0 4) (_x15 : ¬ p 2 4) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 7 := fun t => c6362 h t _x19 _x4 _x15 _x12 _x27
  have h1 : ¬ p 0 3 := fun t => c6358 h t _x19 _x4 _x15 _x12 _x27
  have h2 : p 3 7 := Classical.byContradiction (fun t => c6352 h t _x19 _x4 _x15 _x12 _x27)
  have h3 : ¬ p 0 1 := fun t => c6331 h t _x19 _x4 _x15 _x12 _x27
  have h4 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h5 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h6 : p 1 7 := Classical.byContradiction (fun t => c1397 h h0 h1 _x20 h5 _x12 t)
  have h7 : ¬ p 0 5 := fun t => c1276 h t _x4 _x19 h2 h6 _x11
  have h8 : ¬ p 2 6 := fun t => c6363 h t h6 _x20 _x14 h1 h2 h3 _x19 _x15 h4 _x27
  have h9 : p 2 5 := Classical.byContradiction (fun t => c399 h h1 h3 _x12 h8 t _x20)
  have h10 : p 1 4 := Classical.byContradiction (fun t => c687 h h7 h3 t _x15 h8 h5)
  exact c2254 h h6 h10 _x19 _x14 h9 _x27
theorem c6365 (_x17 : ¬ p 2 6) (_x14 : p 2 3) (_x11 : p 1 5) (_x19 : p 3 4) (_x4 : p 0 4) (_x15 : ¬ p 2 4) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : p 3 5 := Classical.byContradiction (fun t => c6364 h t _x14 _x11 _x19 _x4 _x15 _x12 _x27)
  have h1 : ¬ p 0 7 := fun t => c6362 h t _x19 _x4 _x15 _x12 _x27
  have h2 : ¬ p 0 3 := fun t => c6358 h t _x19 _x4 _x15 _x12 _x27
  have h3 : p 3 7 := Classical.byContradiction (fun t => c6352 h t _x19 _x4 _x15 _x12 _x27)
  have h4 : ¬ p 0 1 := fun t => c6331 h t _x19 _x4 _x15 _x12 _x27
  have h5 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h6 : p 4 7 := Classical.byContradiction (fun t => c921 h h1 h4 _x12 _x17 _x15 t)
  have h7 : ¬ p 1 2 := fun t => c2164 h _x11 t _x14 _x19 h6 _x27
  have h8 : ¬ p 0 2 := fun t => c1640 h _x4 t _x14 h0 _x27 h6
  have h9 : p 1 3 := Classical.byContradiction (fun t => c6223 h _x17 h6 t h1 h0 _x14 h7 h2 _x4 _x12 h5)
  have h10 : p 4 5 := Classical.byContradiction (fun t => c719 h h8 h4 _x12 h5 t _x15)
  have h11 : ¬ p 0 5 := fun t => c1284 h t _x4 h6 h3 h9 _x11
  have h12 : ¬ p 2 7 := fun t => c2218 h _x11 h9 _x14 t h6 h10
  exact c1037 h h1 h11 h5 _x12 h7 h12
theorem c6366 (_x14 : p 2 3) (_x11 : p 1 5) (_x19 : p 3 4) (_x4 : p 0 4) (_x15 : ¬ p 2 4) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 7 := fun t => c6362 h t _x19 _x4 _x15 _x12 _x27
  have h1 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h2 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h3 : p 3 5 := Classical.byContradiction (fun t => c6364 h t _x14 _x11 _x19 _x4 _x15 _x12 _x27)
  have h4 : p 2 6 := Classical.byContradiction (fun t => c6365 h t _x14 _x11 _x19 _x4 _x15 _x12 _x27)
  have h5 : ¬ p 0 5 := fun t => c1618 h t _x4 h1 h4 _x14 h3
  have h6 : ¬ p 1 2 := fun t => c2082 h _x11 t h4 h1 _x19 h3
  have h7 : ¬ p 2 7 := fun t => c2634 h t h4 h1 _x19 h3 _x27
  exact c1037 h h0 h5 h2 _x12 h6 h7
theorem c6367 (_x11 : p 1 5) (_x19 : p 3 4) (_x4 : p 0 4) (_x15 : ¬ p 2 4) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 7 := fun t => c6362 h t _x19 _x4 _x15 _x12 _x27
  have h1 : ¬ p 0 3 := fun t => c6358 h t _x19 _x4 _x15 _x12 _x27
  have h2 : p 3 7 := Classical.byContradiction (fun t => c6352 h t _x19 _x4 _x15 _x12 _x27)
  have h3 : ¬ p 0 1 := fun t => c6331 h t _x19 _x4 _x15 _x12 _x27
  have h4 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h5 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h6 : ¬ p 2 3 := fun t => c6366 h t _x11 _x19 _x4 _x15 _x12 _x27
  have h7 : p 2 5 := Classical.byContradiction (fun t => c405 h h1 h3 _x12 h5 t h6)
  have h8 : ¬ p 0 2 := fun t => c1666 h _x4 t h7 _x27 h2 _x19
  have h9 : ¬ p 2 6 := fun t => c2626 h t h7 _x27 h2 _x19 h4
  have h10 : p 4 5 := Classical.byContradiction (fun t => c719 h h8 h3 _x12 h5 t _x15)
  have h11 : p 1 7 := Classical.byContradiction (fun t => c649 h h0 h1 h6 h9 _x12 t)
  have h12 : ¬ p 3 6 := fun t => c2546 h h11 _x11 h10 h4 t h2
  have h13 : ¬ p 1 2 := fun t => c2190 h h11 t h7 h10 _x19 h2
  have h14 : ¬ p 0 5 := fun t => c1276 h t _x4 _x19 h2 h11 _x11
  exact c363 h h14 h3 h13 h6 h12 h5
theorem c6368 (_x14 : ¬ p 2 3) (_x11 : ¬ p 1 5) (_x3 : ¬ p 0 3) (_x22 : p 3 7) (_x1 : ¬ p 0 1) (_x19 : p 3 4) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h1 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h2 : p 2 6 := Classical.byContradiction (fun t => c393 h _x3 _x1 _x11 h1 t _x14)
  have h3 : p 2 5 := Classical.byContradiction (fun t => c405 h _x3 _x1 _x12 h1 t _x14)
  exact c2626 h h2 h3 _x27 _x22 _x19 h0
theorem c6369 (_x17 : p 2 6) (_x14 : p 2 3) (_x7 : ¬ p 0 7) (_x3 : ¬ p 0 3) (_x22 : p 3 7) (_x1 : ¬ p 0 1) (_x19 : p 3 4) (_x15 : ¬ p 2 4) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h1 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h2 : ¬ p 2 5 := fun t => c2626 h _x17 t _x27 _x22 _x19 h0
  have h3 : p 2 7 := Classical.byContradiction (fun t => c997 h _x7 _x1 _x12 h1 h2 t)
  have h4 : ¬ p 3 5 := fun t => c2634 h h3 _x17 h0 _x19 t _x27
  have h5 : p 1 7 := Classical.byContradiction (fun t => c1397 h _x7 _x3 h4 h1 _x12 t)
  exact c6363 h _x17 h5 h4 _x14 _x3 _x22 _x1 _x19 _x15 h0 _x27
theorem c6370 (_x19 : p 3 4) (_x4 : p 0 4) (_x15 : ¬ p 2 4) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h1 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h2 : ¬ p 0 1 := fun t => c6331 h t _x19 _x4 _x15 _x12 _x27
  have h3 : p 3 7 := Classical.byContradiction (fun t => c6352 h t _x19 _x4 _x15 _x12 _x27)
  have h4 : ¬ p 0 3 := fun t => c6358 h t _x19 _x4 _x15 _x12 _x27
  have h5 : ¬ p 0 7 := fun t => c6362 h t _x19 _x4 _x15 _x12 _x27
  have h6 : ¬ p 1 5 := fun t => c6367 h t _x19 _x4 _x15 _x12 _x27
  have h7 : p 2 3 := Classical.byContradiction (fun t => c6368 h t h6 h4 h3 h2 _x19 _x12 _x27)
  have h8 : ¬ p 2 6 := fun t => c6369 h t h7 h5 h4 h3 h2 _x19 _x15 _x12 _x27
  have h9 : p 2 7 := Classical.byContradiction (fun t => c989 h h5 h2 h6 h1 h8 t)
  have h10 : ¬ p 0 5 := fun t => c1728 h t _x4 _x19 h7 h9 _x27
  have h11 : p 1 4 := Classical.byContradiction (fun t => c687 h h10 h2 t _x15 h8 h1)
  have h12 : p 4 5 := Classical.byContradiction (fun t => c709 h h10 h2 _x12 h8 _x15 t)
  have h13 : ¬ p 1 3 := fun t => c2220 h h11 t h7 h9 _x27 h12
  have h14 : ¬ p 0 2 := fun t => c1644 h _x4 t h7 h3 _x27 h12
  have h15 : ¬ p 3 6 := fun t => c2578 h h9 h7 t h0 h12 _x27
  exact c441 h h10 h14 h8 h15 h13 h6
theorem c6371 (_x3 : ¬ p 0 3) (_x11 : ¬ p 1 5) (_x17 : ¬ p 2 6) (_x14 : p 2 3) (_x4 : p 0 4) (_x15 : ¬ p 2 4) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 3 4 := fun t => c6370 h t _x4 _x15 _x12 _x27
  have h1 : p 3 5 := Classical.byContradiction (fun t => c2155 h _x12 _x11 t h0 _x15 _x17)
  have h2 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h3 : p 1 3 := Classical.byContradiction (fun t => c2103 h _x11 t h0 _x15 _x17 h2)
  have h4 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h5 : p 0 1 := Classical.byContradiction (fun t => c159 h _x3 t _x12 _x17 _x15 h0)
  have h6 : p 0 5 := Classical.byContradiction (fun t => c1575 h t _x3 h0 _x15 _x17 h2)
  have h7 : ¬ p 4 7 := fun t => c1184 h _x4 h5 h3 h1 _x27 t
  have h8 : ¬ p 2 7 := fun t => c496 h h6 h5 h3 _x14 t _x27
  have h9 : p 1 7 := Classical.byContradiction (fun t => c2477 h t _x11 h2 _x17 _x15 h7)
  have h10 : p 4 5 := Classical.byContradiction (fun t => c2475 h _x12 _x11 t h7 h8 _x17)
  have h11 : p 0 6 := Classical.byContradiction (fun t => c1783 h t _x3 h0 h7 h8 _x17)
  exact c1462 h h11 h5 h9 _x27 h10 h4
theorem c6372 (_x1 : p 0 1) (_x11 : ¬ p 1 5) (_x17 : ¬ p 2 6) (_x14 : p 2 3) (_x4 : p 0 4) (_x15 : ¬ p 2 4) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 3 := Classical.byContradiction (fun t => c6371 h t _x11 _x17 _x14 _x4 _x15 _x12 _x27)
  have h1 : ¬ p 0 2 := fun t => c5541 h h0 t
  have h2 : ¬ p 3 4 := fun t => c6370 h t _x4 _x15 _x12 _x27
  have h3 : p 3 5 := Classical.byContradiction (fun t => c2155 h _x12 _x11 t h2 _x15 _x17)
  have h4 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h5 : p 1 3 := Classical.byContradiction (fun t => c2103 h _x11 t h2 _x15 _x17 h4)
  have h6 : ¬ p 4 7 := fun t => c1184 h _x4 _x1 h5 h3 _x27 t
  have h7 : p 1 7 := Classical.byContradiction (fun t => c2477 h t _x11 h4 _x17 _x15 h6)
  have h8 : ¬ p 1 4 := fun t => c1252 h _x4 h0 h3 _x27 h7 t
  have h9 : ¬ p 2 5 := fun t => c526 h h0 _x1 h7 _x27 t _x14
  have h10 : ¬ p 4 5 := fun t => c1236 h _x4 h0 h5 h7 _x27 t
  have h11 : p 0 6 := Classical.byContradiction (fun t => c745 h t h1 h9 h10 h8 _x12)
  have h12 : p 3 6 := Classical.byContradiction (fun t => c2139 h _x11 h8 h2 t _x17 h9)
  exact c1390 h h11 _x1 h7 _x27 h3 h12
theorem c6373 (_x11 : ¬ p 1 5) (_x17 : ¬ p 2 6) (_x14 : p 2 3) (_x4 : p 0 4) (_x15 : ¬ p 2 4) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 3 4 := fun t => c6370 h t _x4 _x15 _x12 _x27
  have h1 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h2 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h3 : p 1 3 := Classical.byContradiction (fun t => c2103 h _x11 t h0 _x15 _x17 h2)
  have h4 : p 3 5 := Classical.byContradiction (fun t => c2155 h _x12 _x11 t h0 _x15 _x17)
  have h5 : p 0 3 := Classical.byContradiction (fun t => c6371 h t _x11 _x17 _x14 _x4 _x15 _x12 _x27)
  have h6 : ¬ p 0 2 := fun t => c5541 h h5 t
  have h7 : ¬ p 0 1 := fun t => c6372 h t _x11 _x17 _x14 _x4 _x15 _x12 _x27
  have h8 : p 3 6 := Classical.byContradiction (fun t => c163 h h6 h7 _x12 t h0 _x15)
  have h9 : p 4 5 := Classical.byContradiction (fun t => c719 h h6 h7 _x12 h2 t _x15)
  have h10 : ¬ p 0 7 := fun t => c2002 h t _x4 h1 h8 h4 _x27
  have h11 : ¬ p 1 7 := fun t => c2506 h t h3 h8 h1 h9 _x27
  exact c1021 h h10 h6 _x17 h2 _x11 h11
theorem c6374 (_x1 : ¬ p 0 1) (_x3 : p 0 3) (_x11 : p 1 5) (_x14 : p 2 3) (_x4 : p 0 4) (_x15 : ¬ p 2 4) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h1 : ¬ p 3 4 := fun t => c6370 h t _x4 _x15 _x12 _x27
  have h2 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h3 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h4 : p 3 6 := Classical.byContradiction (fun t => c163 h h0 _x1 _x12 t h1 _x15)
  have h5 : p 4 5 := Classical.byContradiction (fun t => c719 h h0 _x1 _x12 h3 t _x15)
  have h6 : ¬ p 1 2 := fun t => c2050 h _x11 t _x14 h4 h2 h5
  have h7 : ¬ p 0 7 := fun t => c1978 h t _x3 h4 h2 h5 _x27
  have h8 : ¬ p 2 7 := fun t => c1692 h _x4 _x3 _x14 t _x27 h5
  have h9 : p 3 7 := Classical.byContradiction (fun t => c245 h h7 _x1 h6 _x15 h1 t)
  have h10 : p 0 5 := Classical.byContradiction (fun t => c1037 h h7 t h3 _x12 h6 h8)
  exact c2004 h h10 _x4 h2 h4 h9 _x27
theorem c6375 (_x23 : p 4 5) (_x18 : ¬ p 2 7) (_x1 : p 0 1) (_x3 : p 0 3) (_x11 : p 1 5) (_x14 : p 2 3) (_x19 : ¬ p 3 4) (_x4 : p 0 4) (_x15 : ¬ p 2 4) (_x24 : p 4 6) (_x12 : ¬ p 1 6) (_x26 : ¬ p 5 6) : False := by
  have h0 : ¬ p 1 2 := fun t => c96 h _x4 _x3 _x14 t _x11 _x23
  have h1 : ¬ p 3 6 := fun t => c1088 h _x3 _x1 _x11 _x23 _x24 t
  have h2 : p 3 5 := Classical.byContradiction (fun t => c2053 h _x12 h0 _x15 _x19 t _x26)
  have h3 : p 4 7 := Classical.byContradiction (fun t => c2301 h _x12 h0 _x18 t _x19 h1)
  have h4 : p 1 7 := Classical.byContradiction (fun t => c2347 h t _x12 h1 _x19 _x15 _x18)
  exact c1248 h _x4 _x3 h2 _x11 h4 h3
theorem c6376 (_x3 : p 0 3) (_x17 : ¬ p 2 6) (_x14 : p 2 3) (_x4 : p 0 4) (_x15 : ¬ p 2 4) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : p 1 5 := Classical.byContradiction (fun t => c6373 h t _x17 _x14 _x4 _x15 _x12 _x27)
  have h1 : ¬ p 3 4 := fun t => c6370 h t _x4 _x15 _x12 _x27
  have h2 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h3 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h4 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h5 : p 0 1 := Classical.byContradiction (fun t => c6374 h t _x3 h0 _x14 _x4 _x15 _x12 _x27)
  have h6 : ¬ p 2 7 := fun t => c514 h _x3 h5 h0 _x27 t _x14
  have h7 : ¬ p 4 5 := fun t => c6375 h t h6 h5 _x3 h0 _x14 h1 _x4 _x15 h2 _x12 h3
  have h8 : p 1 7 := Classical.byContradiction (fun t => c2495 h t _x12 h3 h7 _x15 h6)
  have h9 : p 3 7 := Classical.byContradiction (fun t => c2639 h h6 _x17 h3 h7 h1 t)
  have h10 : ¬ p 2 5 := fun t => c526 h _x3 h5 h8 _x27 t _x14
  have h11 : ¬ p 3 6 := fun t => c1316 h _x4 h5 h8 h9 t h2
  have h12 : p 1 3 := Classical.byContradiction (fun t => c2101 h _x12 t h1 _x15 h10 h3)
  have h13 : p 4 7 := Classical.byContradiction (fun t => c2621 h h6 h10 h3 h11 h1 t)
  have h14 : p 0 5 := Classical.byContradiction (fun t => c1527 h t h4 _x15 h1 h11 h3)
  exact c1284 h h14 _x4 h13 h9 h12 h0
theorem c6377 (_x23 : ¬ p 4 5) (_x3 : ¬ p 0 3) (_x11 : p 1 5) (_x17 : ¬ p 2 6) (_x14 : p 2 3) (_x19 : ¬ p 3 4) (_x15 : ¬ p 2 4) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h1 : p 0 5 := Classical.byContradiction (fun t => c1575 h t _x3 _x19 _x15 _x17 h0)
  have h2 : p 0 1 := Classical.byContradiction (fun t => c159 h _x3 t _x12 _x17 _x15 _x19)
  have h3 : p 0 2 := Classical.byContradiction (fun t => c1559 h _x3 t _x17 h0 _x23 _x19)
  have h4 : ¬ p 3 7 := fun t => c516 h h3 h2 _x11 _x27 t _x14
  have h5 : p 1 7 := Classical.byContradiction (fun t => c2343 h t _x12 _x17 _x15 _x19 h4)
  have h6 : ¬ p 3 5 := fun t => c528 h h3 h2 h5 _x27 t _x14
  have h7 : ¬ p 1 3 := fun t => c544 h h1 h3 _x14 t h5 _x27
  exact c2113 h _x12 h7 h6 _x23 _x15 _x17
theorem c6378 (_x13 : p 1 7) (_x17 : ¬ p 2 6) (_x14 : p 2 3) (_x4 : p 0 4) (_x15 : ¬ p 2 4) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 3 4 := fun t => c6370 h t _x4 _x15 _x12 _x27
  have h1 : p 1 5 := Classical.byContradiction (fun t => c6373 h t _x17 _x14 _x4 _x15 _x12 _x27)
  have h2 : ¬ p 0 3 := fun t => c6376 h t _x17 _x14 _x4 _x15 _x12 _x27
  have h3 : p 4 5 := Classical.byContradiction (fun t => c6377 h t h2 h1 _x17 _x14 h0 _x15 _x12 _x27)
  have h4 : p 0 1 := Classical.byContradiction (fun t => c159 h h2 t _x12 _x17 _x15 h0)
  have h5 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h6 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h7 : ¬ p 0 6 := fun t => c1462 h t h4 _x13 _x27 h3 h5
  have h8 : p 2 5 := Classical.byContradiction (fun t => c1573 h h7 h2 h0 _x15 t h6)
  have h9 : p 1 2 := Classical.byContradiction (fun t => c223 h h7 h2 h0 _x15 t _x12)
  have h10 : ¬ p 1 3 := fun t => c16 h _x4 h4 t _x14 h8 h3
  have h11 : ¬ p 0 2 := fun t => c852 h _x4 t h9 _x13 _x27 h3
  exact c193 h h7 h11 _x15 h0 h10 _x12
theorem c6379 (_x17 : ¬ p 2 6) (_x14 : p 2 3) (_x4 : p 0 4) (_x15 : ¬ p 2 4) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 3 4 := fun t => c6370 h t _x4 _x15 _x12 _x27
  have h1 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h2 : p 1 5 := Classical.byContradiction (fun t => c6373 h t _x17 _x14 _x4 _x15 _x12 _x27)
  have h3 : ¬ p 0 3 := fun t => c6376 h t _x17 _x14 _x4 _x15 _x12 _x27
  have h4 : p 0 1 := Classical.byContradiction (fun t => c159 h h3 t _x12 _x17 _x15 h0)
  have h5 : p 4 5 := Classical.byContradiction (fun t => c6377 h t h3 h2 _x17 _x14 h0 _x15 _x12 _x27)
  have h6 : ¬ p 1 7 := fun t => c6378 h t _x17 _x14 _x4 _x15 _x12 _x27
  have h7 : p 3 7 := Classical.byContradiction (fun t => c2343 h h6 _x12 _x17 _x15 h0 t)
  have h8 : ¬ p 0 2 := fun t => c516 h t h4 h2 _x27 h7 _x14
  have h9 : ¬ p 1 3 := fun t => c1188 h _x4 h4 t h7 _x27 h5
  have h10 : p 1 4 := Classical.byContradiction (fun t => c199 h h3 h8 _x17 _x12 t h0)
  have h11 : p 2 5 := Classical.byContradiction (fun t => c2101 h _x12 h9 h0 _x15 t h1)
  have h12 : p 4 7 := Classical.byContradiction (fun t => c315 h h3 h8 _x15 t h6 h9)
  exact c2268 h h2 h10 h12 h7 _x14 h11
theorem c6380 (_x22 : ¬ p 3 7) (_x1 : p 0 1) (_x14 : p 2 3) (_x4 : p 0 4) (_x15 : ¬ p 2 4) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : p 2 6 := Classical.byContradiction (fun t => c6379 h t _x14 _x4 _x15 _x12 _x27)
  have h1 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h2 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h3 : ¬ p 3 4 := fun t => c6370 h t _x4 _x15 _x12 _x27
  have h4 : ¬ p 1 3 := fun t => c136 h _x4 _x1 t _x14 h0 h1
  have h5 : p 2 5 := Classical.byContradiction (fun t => c2101 h _x12 h4 h3 _x15 t h2)
  have h6 : ¬ p 0 7 := fun t => c1930 h t _x4 h1 h0 h5 _x27
  have h7 : ¬ p 1 5 := fun t => c700 h _x4 _x1 t h5 h0 h1
  have h8 : p 0 5 := Classical.byContradiction (fun t => c1421 h h6 t h2 _x12 h4 _x22)
  have h9 : p 0 6 := Classical.byContradiction (fun t => c1437 h h6 t h2 h7 h4 _x22)
  have h10 : ¬ p 2 7 := fun t => c1932 h h8 _x4 h1 h0 t _x27
  have h11 : ¬ p 3 6 := fun t => c1620 h h8 _x4 h1 t _x14 h5
  have h12 : ¬ p 4 7 := fun t => c1940 h h9 _x4 t _x27 h5 h0
  exact c3628 h _x12 _x15 h9 _x1 h3 h5 h11 h10 h4 h12 _x27
theorem c6381 (_x1 : p 0 1) (_x3 : ¬ p 0 3) (_x14 : p 2 3) (_x4 : p 0 4) (_x15 : ¬ p 2 4) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : p 2 6 := Classical.byContradiction (fun t => c6379 h t _x14 _x4 _x15 _x12 _x27)
  have h1 : ¬ p 3 4 := fun t => c6370 h t _x4 _x15 _x12 _x27
  have h2 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h3 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h4 : ¬ p 1 3 := fun t => c136 h _x4 _x1 t _x14 h0 h2
  have h5 : p 2 5 := Classical.byContradiction (fun t => c2101 h _x12 h4 h1 _x15 t h3)
  have h6 : ¬ p 1 5 := fun t => c700 h _x4 _x1 t h5 h0 h2
  have h7 : ¬ p 0 7 := fun t => c1930 h t _x4 h2 h0 h5 _x27
  have h8 : p 3 7 := Classical.byContradiction (fun t => c6380 h t _x1 _x14 _x4 _x15 _x12 _x27)
  have h9 : ¬ p 4 5 := fun t => c2590 h h0 _x14 h8 _x27 t h2
  have h10 : p 0 2 := Classical.byContradiction (fun t => c75 h _x3 t _x15 h9 h6 h4)
  have h11 : p 4 7 := Classical.byContradiction (fun t => c1229 h h7 _x3 h4 h6 h9 t)
  have h12 : p 1 7 := Classical.byContradiction (fun t => c1241 h h7 _x3 h1 h9 h6 t)
  exact c936 h h10 _x1 h12 h11 h2 h0
theorem c6382 (_x9 : ¬ p 1 3) (_x3 : ¬ p 0 3) (_x14 : p 2 3) (_x4 : p 0 4) (_x15 : ¬ p 2 4) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h1 : p 2 6 := Classical.byContradiction (fun t => c6379 h t _x14 _x4 _x15 _x12 _x27)
  have h2 : ¬ p 3 4 := fun t => c6370 h t _x4 _x15 _x12 _x27
  have h3 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h4 : ¬ p 0 1 := fun t => c6381 h t _x3 _x14 _x4 _x15 _x12 _x27
  have h5 : p 4 5 := Classical.byContradiction (fun t => c1103 h _x3 h4 _x12 h3 t h2)
  have h6 : ¬ p 3 7 := fun t => c2590 h h1 _x14 t _x27 h5 h0
  have h7 : p 2 5 := Classical.byContradiction (fun t => c2101 h _x12 _x9 h2 _x15 t h3)
  have h8 : ¬ p 0 7 := fun t => c1930 h t _x4 h0 h1 h7 _x27
  have h9 : p 3 5 := Classical.byContradiction (fun t => c1381 h h8 h4 _x12 h3 t h6)
  have h10 : p 0 5 := Classical.byContradiction (fun t => c1421 h h8 t h3 _x12 _x9 h6)
  exact c1618 h h10 _x4 h0 h1 _x14 h9
theorem c6383 (_x3 : ¬ p 0 3) (_x14 : p 2 3) (_x4 : p 0 4) (_x15 : ¬ p 2 4) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : p 2 6 := Classical.byContradiction (fun t => c6379 h t _x14 _x4 _x15 _x12 _x27)
  have h1 : ¬ p 3 4 := fun t => c6370 h t _x4 _x15 _x12 _x27
  have h2 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h3 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h4 : ¬ p 0 1 := fun t => c6381 h t _x3 _x14 _x4 _x15 _x12 _x27
  have h5 : p 4 5 := Classical.byContradiction (fun t => c1103 h _x3 h4 _x12 h3 t h1)
  have h6 : ¬ p 3 7 := fun t => c2590 h h0 _x14 t _x27 h5 h2
  have h7 : p 1 3 := Classical.byContradiction (fun t => c6382 h t _x3 _x14 _x4 _x15 _x12 _x27)
  have h8 : ¬ p 1 5 := fun t => c2098 h t h7 _x14 h0 h2 h5
  have h9 : p 2 5 := Classical.byContradiction (fun t => c39 h _x3 h4 h8 t _x15 h1)
  have h10 : ¬ p 0 7 := fun t => c1930 h t _x4 h2 h0 h9 _x27
  have h11 : p 3 5 := Classical.byContradiction (fun t => c1381 h h10 h4 _x12 h3 t h6)
  exact c6343 h _x14 h5 h9 h10 h8 h11 _x3 h6 h4 _x4 _x15 h2 _x27
theorem c6384 (_x1 : ¬ p 0 1) (_x14 : p 2 3) (_x4 : p 0 4) (_x15 : ¬ p 2 4) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 3 := Classical.byContradiction (fun t => c6383 h t _x14 _x4 _x15 _x12 _x27)
  have h1 : ¬ p 0 2 := fun t => c5541 h h0 t
  have h2 : p 2 6 := Classical.byContradiction (fun t => c6379 h t _x14 _x4 _x15 _x12 _x27)
  have h3 : ¬ p 3 4 := fun t => c6370 h t _x4 _x15 _x12 _x27
  have h4 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h5 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h6 : p 4 5 := Classical.byContradiction (fun t => c719 h h1 _x1 _x12 h5 t _x15)
  have h7 : p 3 6 := Classical.byContradiction (fun t => c163 h h1 _x1 _x12 t h3 _x15)
  have h8 : ¬ p 3 7 := fun t => c2590 h h2 _x14 t _x27 h6 h4
  have h9 : ¬ p 0 5 := fun t => c1570 h t h0 _x14 h2 h4 h6
  have h10 : ¬ p 2 5 := fun t => c1592 h _x4 h0 h7 h2 t h6
  have h11 : ¬ p 0 7 := fun t => c1978 h t h0 h7 h4 h6 _x27
  exact c1743 h h11 h9 h10 _x15 h3 h8
theorem c6385 (_x14 : p 2 3) (_x4 : p 0 4) (_x15 : ¬ p 2 4) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 3 4 := fun t => c6370 h t _x4 _x15 _x12 _x27
  have h1 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h2 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h3 : p 2 6 := Classical.byContradiction (fun t => c6379 h t _x14 _x4 _x15 _x12 _x27)
  have h4 : p 0 3 := Classical.byContradiction (fun t => c6383 h t _x14 _x4 _x15 _x12 _x27)
  have h5 : ¬ p 0 2 := fun t => c5541 h h4 t
  have h6 : p 0 1 := Classical.byContradiction (fun t => c6384 h t _x14 _x4 _x15 _x12 _x27)
  have h7 : ¬ p 1 3 := fun t => c136 h _x4 h6 t _x14 h3 h1
  have h8 : p 3 7 := Classical.byContradiction (fun t => c6380 h t h6 _x14 _x4 _x15 _x12 _x27)
  have h9 : p 2 5 := Classical.byContradiction (fun t => c2101 h _x12 h7 h0 _x15 t h2)
  have h10 : p 0 6 := Classical.byContradiction (fun t => c193 h t h5 _x15 h0 h7 _x12)
  exact c1868 h h10 h4 h8 _x27 h9 h3
theorem c6386 (_x3 : p 0 3) (_x22 : p 3 7) (_x11 : ¬ p 1 5) (_x16 : p 2 5) (_x17 : p 2 6) (_x14 : ¬ p 2 3) (_x4 : p 0 4) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h1 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h2 : ¬ p 0 6 := fun t => c1868 h t _x3 _x22 _x27 _x16 _x17
  have h3 : ¬ p 3 5 := fun t => c1584 h _x4 _x3 t _x16 _x17 h0
  exact c425 h h2 h1 _x14 h3 _x11 _x12
theorem c6387 (_x6 : ¬ p 0 6) (_x2 : ¬ p 0 2) (_x11 : ¬ p 1 5) (_x16 : p 2 5) (_x17 : p 2 6) (_x14 : ¬ p 2 3) (_x19 : ¬ p 3 4) (_x15 : ¬ p 2 4) (_x24 : p 4 6) (_x12 : ¬ p 1 6) (_x26 : ¬ p 5 6) : False := by
  have h0 : p 1 4 := Classical.byContradiction (fun t => c185 h _x6 _x2 _x14 _x19 t _x12)
  have h1 : p 1 3 := Classical.byContradiction (fun t => c421 h _x6 _x2 _x14 t _x11 _x26)
  have h2 : p 3 5 := Classical.byContradiction (fun t => c1525 h _x6 _x2 _x15 _x19 t _x26)
  exact c2112 h h0 h1 h2 _x16 _x17 _x24
theorem c6388 (_x2 : ¬ p 0 2) (_x3 : ¬ p 0 3) (_x16 : p 2 5) (_x1 : p 0 1) (_x17 : p 2 6) (_x4 : p 0 4) (_x15 : ¬ p 2 4) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h1 : ¬ p 1 5 := fun t => c700 h _x4 _x1 t _x16 _x17 h0
  have h2 : ¬ p 2 3 := fun t => c6385 h t _x4 _x15 _x12 _x27
  have h3 : ¬ p 3 4 := fun t => c6370 h t _x4 _x15 _x12 _x27
  have h4 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h5 : p 0 6 := Classical.byContradiction (fun t => c6387 h t _x2 h1 _x16 _x17 h2 h3 _x15 h0 _x12 h4)
  have h6 : ¬ p 4 7 := fun t => c1940 h h5 _x4 t _x27 _x16 _x17
  have h7 : ¬ p 1 7 := fun t => c1006 h h5 _x1 t _x27 _x16 _x17
  have h8 : p 3 5 := Classical.byContradiction (fun t => c2565 h h7 _x12 h4 t h3 h6)
  have h9 : p 1 3 := Classical.byContradiction (fun t => c315 h _x3 _x2 _x15 h6 h7 t)
  exact c378 h h5 _x1 h9 h8 _x16 _x17
theorem c6389 (_x6 : p 0 6) (_x22 : p 3 7) (_x16 : p 2 5) (_x1 : p 0 1) (_x17 : p 2 6) (_x4 : p 0 4) (_x15 : ¬ p 2 4) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 2 3 := fun t => c6385 h t _x4 _x15 _x12 _x27
  have h1 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h2 : ¬ p 1 5 := fun t => c700 h _x4 _x1 t _x16 _x17 h1
  have h3 : ¬ p 0 3 := fun t => c6386 h t _x22 h2 _x16 _x17 h0 _x4 _x12 _x27
  have h4 : p 0 2 := Classical.byContradiction (fun t => c6388 h t h3 _x16 _x1 _x17 _x4 _x15 _x12 _x27)
  have h5 : ¬ p 4 7 := fun t => c1940 h _x6 _x4 t _x27 _x16 _x17
  have h6 : ¬ p 1 7 := fun t => c1006 h _x6 _x1 t _x27 _x16 _x17
  have h7 : ¬ p 3 6 := fun t => c1832 h _x6 h4 _x16 _x27 _x22 t
  exact c2345 h h6 _x12 h7 h0 _x15 h5
theorem c6390 (_x22 : p 3 7) (_x16 : p 2 5) (_x1 : p 0 1) (_x17 : p 2 6) (_x4 : p 0 4) (_x15 : ¬ p 2 4) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h1 : ¬ p 0 7 := fun t => c1930 h t _x4 h0 _x17 _x16 _x27
  have h2 : ¬ p 1 5 := fun t => c700 h _x4 _x1 t _x16 _x17 h0
  have h3 : ¬ p 2 3 := fun t => c6385 h t _x4 _x15 _x12 _x27
  have h4 : ¬ p 3 4 := fun t => c6370 h t _x4 _x15 _x12 _x27
  have h5 : ¬ p 0 3 := fun t => c6386 h t _x22 h2 _x16 _x17 h3 _x4 _x12 _x27
  have h6 : p 0 2 := Classical.byContradiction (fun t => c6388 h t h5 _x16 _x1 _x17 _x4 _x15 _x12 _x27)
  have h7 : ¬ p 1 3 := fun t => c504 h h6 _x1 t _x22 _x27 _x16
  have h8 : ¬ p 0 6 := fun t => c6389 h t _x22 _x16 _x1 _x17 _x4 _x15 _x12 _x27
  have h9 : p 1 2 := Classical.byContradiction (fun t => c223 h h8 h5 h4 _x15 t _x12)
  have h10 : p 4 7 := Classical.byContradiction (fun t => c1357 h h1 h8 _x12 h7 h4 t)
  exact c800 h _x4 _x1 h9 _x16 _x27 h10
theorem c6391 (_x6 : ¬ p 0 6) (_x3 : ¬ p 0 3) (_x22 : ¬ p 3 7) (_x11 : ¬ p 1 5) (_x17 : p 2 6) (_x19 : ¬ p 3 4) (_x15 : ¬ p 2 4) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h1 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h2 : p 1 2 := Classical.byContradiction (fun t => c223 h _x6 _x3 _x19 _x15 t _x12)
  have h3 : p 4 5 := Classical.byContradiction (fun t => c1121 h _x6 _x3 _x19 t _x11 _x12)
  have h4 : p 1 7 := Classical.byContradiction (fun t => c1407 h _x6 _x3 _x22 t _x11 h1)
  exact c2434 h h4 h2 _x17 h0 h3 _x27
theorem c6392 (_x3 : ¬ p 0 3) (_x16 : p 2 5) (_x1 : p 0 1) (_x17 : p 2 6) (_x4 : p 0 4) (_x15 : ¬ p 2 4) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 3 7 := fun t => c6390 h t _x16 _x1 _x17 _x4 _x15 _x12 _x27
  have h1 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h2 : ¬ p 0 7 := fun t => c1930 h t _x4 h1 _x17 _x16 _x27
  have h3 : ¬ p 1 5 := fun t => c700 h _x4 _x1 t _x16 _x17 h1
  have h4 : ¬ p 2 3 := fun t => c6385 h t _x4 _x15 _x12 _x27
  have h5 : ¬ p 3 4 := fun t => c6370 h t _x4 _x15 _x12 _x27
  have h6 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h7 : p 0 6 := Classical.byContradiction (fun t => c6391 h t _x3 h0 h3 _x17 h5 _x15 _x12 _x27)
  have h8 : ¬ p 4 7 := fun t => c1940 h h7 _x4 t _x27 _x16 _x17
  have h9 : ¬ p 1 7 := fun t => c1006 h h7 _x1 t _x27 _x16 _x17
  have h10 : p 3 5 := Classical.byContradiction (fun t => c2565 h h9 _x12 h6 t h5 h8)
  have h11 : p 3 6 := Classical.byContradiction (fun t => c2345 h h9 _x12 t h4 _x15 h8)
  have h12 : p 4 5 := Classical.byContradiction (fun t => c2277 h h9 h3 t _x15 h4 h0)
  have h13 : p 1 4 := Classical.byContradiction (fun t => c337 h h2 _x3 h4 _x15 t h9)
  exact c1074 h h7 _x1 h13 h12 h10 h11
theorem c6393 (_x16 : p 2 5) (_x1 : p 0 1) (_x17 : p 2 6) (_x4 : p 0 4) (_x15 : ¬ p 2 4) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 2 3 := fun t => c6385 h t _x4 _x15 _x12 _x27
  have h1 : ¬ p 3 4 := fun t => c6370 h t _x4 _x15 _x12 _x27
  have h2 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h3 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h4 : ¬ p 1 5 := fun t => c700 h _x4 _x1 t _x16 _x17 h2
  have h5 : ¬ p 0 7 := fun t => c1930 h t _x4 h2 _x17 _x16 _x27
  have h6 : p 0 3 := Classical.byContradiction (fun t => c6392 h t _x16 _x1 _x17 _x4 _x15 _x12 _x27)
  have h7 : ¬ p 0 2 := fun t => c5541 h h6 t
  have h8 : ¬ p 3 5 := fun t => c1584 h _x4 h6 t _x16 _x17 h2
  have h9 : p 0 6 := Classical.byContradiction (fun t => c6387 h t h7 h4 _x16 _x17 h0 h1 _x15 h2 _x12 h3)
  have h10 : p 1 7 := Classical.byContradiction (fun t => c545 h h5 h7 h0 h8 h4 t)
  exact c1006 h h9 _x1 h10 _x27 _x16 _x17
theorem c6394 (_x8 : ¬ p 1 2) (_x6 : p 0 6) (_x9 : p 1 3) (_x1 : p 0 1) (_x14 : ¬ p 2 3) (_x19 : ¬ p 3 4) (_x15 : ¬ p 2 4) (_x24 : p 4 6) (_x12 : ¬ p 1 6) (_x26 : ¬ p 5 6) : False := by
  have h0 : p 3 5 := Classical.byContradiction (fun t => c2053 h _x12 _x8 _x15 _x19 t _x26)
  have h1 : p 4 5 := Classical.byContradiction (fun t => c2041 h _x12 _x8 _x14 _x19 t _x26)
  exact c1062 h _x6 _x1 _x9 h0 h1 _x24
theorem c6395 (_x20 : p 3 5) (_x21 : p 3 6) (_x6 : p 0 6) (_x2 : ¬ p 0 2) (_x16 : ¬ p 2 5) (_x1 : p 0 1) (_x4 : p 0 4) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h1 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h2 : ¬ p 0 7 := fun t => c2002 h t _x4 h0 _x21 _x20 _x27
  have h3 : ¬ p 1 7 := fun t => c1390 h _x6 _x1 t _x27 _x20 _x21
  exact c1013 h h2 _x2 _x16 h1 _x12 h3
theorem c6396 (_x13 : ¬ p 1 7) (_x20 : ¬ p 3 5) (_x11 : ¬ p 1 5) (_x3 : ¬ p 0 3) (_x2 : ¬ p 0 2) (_x10 : p 1 4) (_x9 : p 1 3) (_x16 : ¬ p 2 5) (_x17 : p 2 6) (_x19 : ¬ p 3 4) (_x15 : ¬ p 2 4) (_x24 : p 4 6) : False := by
  have h0 : p 3 7 := Classical.byContradiction (fun t => c2271 h _x13 _x11 _x16 _x15 _x19 t)
  have h1 : p 2 7 := Classical.byContradiction (fun t => c559 h _x3 _x2 t _x13 _x11 _x20)
  exact c2322 h _x10 _x9 h0 h1 _x17 _x24
theorem c6397 (_x11 : ¬ p 1 5) (_x6 : p 0 6) (_x2 : ¬ p 0 2) (_x1 : p 0 1) (_x17 : p 2 6) (_x4 : p 0 4) (_x15 : ¬ p 2 4) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h1 : ¬ p 3 4 := fun t => c6370 h t _x4 _x15 _x12 _x27
  have h2 : ¬ p 2 5 := fun t => c6393 h t _x1 _x17 _x4 _x15 _x12 _x27
  have h3 : p 1 3 := Classical.byContradiction (fun t => c2101 h _x12 t h1 _x15 h2 h0)
  have h4 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h5 : ¬ p 2 3 := fun t => c6385 h t _x4 _x15 _x12 _x27
  have h6 : p 1 2 := Classical.byContradiction (fun t => c6394 h t _x6 h3 _x1 h5 h1 _x15 h4 _x12 h0)
  have h7 : ¬ p 0 3 := fun t => c208 h _x4 t h3 h6 _x17 h4
  have h8 : p 1 4 := Classical.byContradiction (fun t => c2133 h _x12 t h1 h5 h2 h0)
  have h9 : p 3 6 := Classical.byContradiction (fun t => c2151 h _x12 _x11 h2 _x15 h1 t)
  have h10 : ¬ p 3 5 := fun t => c6395 h t h9 _x6 _x2 h2 _x1 _x4 _x12 _x27
  have h11 : p 1 7 := Classical.byContradiction (fun t => c6396 h t h10 _x11 h7 _x2 h8 h3 h2 _x17 h1 _x15 h4)
  have h12 : ¬ p 2 7 := fun t => c932 h _x4 _x1 h11 t _x17 h4
  have h13 : ¬ p 4 5 := fun t => c2434 h h11 h6 _x17 h4 t _x27
  have h14 : ¬ p 0 5 := fun t => c1042 h _x6 t _x27 h11 h6 _x17
  have h15 : ¬ p 3 7 := fun t => c1316 h _x4 _x1 h11 t h9 h4
  exact c1669 h h14 _x2 h12 h15 h1 h13
theorem c6398 (_x6 : p 0 6) (_x2 : ¬ p 0 2) (_x1 : p 0 1) (_x17 : p 2 6) (_x4 : p 0 4) (_x15 : ¬ p 2 4) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 3 4 := fun t => c6370 h t _x4 _x15 _x12 _x27
  have h1 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h2 : ¬ p 2 3 := fun t => c6385 h t _x4 _x15 _x12 _x27
  have h3 : ¬ p 2 5 := fun t => c6393 h t _x1 _x17 _x4 _x15 _x12 _x27
  have h4 : p 1 4 := Classical.byContradiction (fun t => c2133 h _x12 t h0 h2 h3 h1)
  have h5 : p 1 3 := Classical.byContradiction (fun t => c2101 h _x12 t h0 _x15 h3 h1)
  have h6 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h7 : p 1 2 := Classical.byContradiction (fun t => c6394 h t _x6 h5 _x1 h2 h0 _x15 h6 _x12 h1)
  have h8 : ¬ p 0 3 := fun t => c208 h _x4 t h5 h7 _x17 h6
  have h9 : p 1 5 := Classical.byContradiction (fun t => c6397 h t _x6 _x2 _x1 _x17 _x4 _x15 _x12 _x27)
  have h10 : ¬ p 4 7 := fun t => c2436 h h9 h7 _x17 h6 t _x27
  have h11 : ¬ p 0 5 := fun t => c780 h t _x4 h6 _x17 h7 h9
  have h12 : ¬ p 2 7 := fun t => c2460 h h9 h4 h6 _x17 t _x27
  exact c1699 h h11 h8 h0 h10 h12 h3
theorem c6399 (_x2 : ¬ p 0 2) (_x1 : p 0 1) (_x17 : p 2 6) (_x4 : p 0 4) (_x15 : ¬ p 2 4) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 3 4 := fun t => c6370 h t _x4 _x15 _x12 _x27
  have h1 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h2 : ¬ p 2 3 := fun t => c6385 h t _x4 _x15 _x12 _x27
  have h3 : ¬ p 2 5 := fun t => c6393 h t _x1 _x17 _x4 _x15 _x12 _x27
  have h4 : p 1 4 := Classical.byContradiction (fun t => c2133 h _x12 t h0 h2 h3 h1)
  have h5 : p 1 3 := Classical.byContradiction (fun t => c2101 h _x12 t h0 _x15 h3 h1)
  have h6 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h7 : ¬ p 0 6 := fun t => c6398 h t _x2 _x1 _x17 _x4 _x15 _x12 _x27
  have h8 : p 0 3 := Classical.byContradiction (fun t => c1573 h h7 t h0 _x15 h3 h1)
  have h9 : p 4 5 := Classical.byContradiction (fun t => c1513 h h7 _x2 h2 h0 t h1)
  have h10 : ¬ p 1 2 := fun t => c208 h _x4 h8 h5 t _x17 h6
  have h11 : ¬ p 3 7 := fun t => c1188 h _x4 _x1 h5 t _x27 h9
  have h12 : ¬ p 0 7 := fun t => c1226 h t h8 h5 h4 h9 _x27
  exact c661 h h12 h7 _x12 h10 h2 h11
theorem c6400 (_x1 : p 0 1) (_x17 : p 2 6) (_x4 : p 0 4) (_x15 : ¬ p 2 4) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 2 3 := fun t => c6385 h t _x4 _x15 _x12 _x27
  have h1 : ¬ p 3 4 := fun t => c6370 h t _x4 _x15 _x12 _x27
  have h2 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h3 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h4 : ¬ p 2 5 := fun t => c6393 h t _x1 _x17 _x4 _x15 _x12 _x27
  have h5 : p 1 3 := Classical.byContradiction (fun t => c2101 h _x12 t h1 _x15 h4 h3)
  have h6 : p 1 4 := Classical.byContradiction (fun t => c2133 h _x12 t h1 h0 h4 h3)
  have h7 : p 0 2 := Classical.byContradiction (fun t => c6399 h t _x1 _x17 _x4 _x15 _x12 _x27)
  have h8 : ¬ p 0 3 := fun t => c5541 h t h7
  have h9 : ¬ p 3 6 := fun t => c202 h _x4 h7 _x17 t h5 h6
  have h10 : p 0 6 := Classical.byContradiction (fun t => c1573 h t h8 h1 _x15 h4 h3)
  have h11 : p 1 5 := Classical.byContradiction (fun t => c2151 h _x12 t h4 _x15 h1 h9)
  have h12 : ¬ p 4 5 := fun t => c704 h h7 _x1 h11 t h2 _x17
  have h13 : ¬ p 2 7 := fun t => c2460 h h11 h6 h2 _x17 t _x27
  have h14 : ¬ p 4 7 := fun t => c1448 h h10 _x1 h11 _x27 t h2
  exact c2581 h h13 h0 h9 h3 h12 h14
theorem c6401 (_x16 : ¬ p 2 5) (_x1 : ¬ p 0 1) (_x4 : p 0 4) (_x15 : ¬ p 2 4) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 2 3 := fun t => c6385 h t _x4 _x15 _x12 _x27
  have h1 : ¬ p 3 4 := fun t => c6370 h t _x4 _x15 _x12 _x27
  have h2 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h3 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h4 : p 0 3 := Classical.byContradiction (fun t => c405 h t _x1 _x12 h3 _x16 h0)
  have h5 : p 1 4 := Classical.byContradiction (fun t => c2133 h _x12 t h1 h0 _x16 h3)
  have h6 : ¬ p 0 2 := fun t => c5541 h h4 t
  have h7 : p 3 5 := Classical.byContradiction (fun t => c407 h h6 _x1 _x12 h3 t h0)
  have h8 : p 4 5 := Classical.byContradiction (fun t => c719 h h6 _x1 _x12 h3 t _x15)
  have h9 : p 3 6 := Classical.byContradiction (fun t => c163 h h6 _x1 _x12 t h1 _x15)
  have h10 : ¬ p 0 7 := fun t => c2002 h t _x4 h2 h9 h7 _x27
  have h11 : p 0 6 := Classical.byContradiction (fun t => c6356 h _x16 h0 h7 t h4 _x1 _x4 _x15 _x12 _x27)
  have h12 : ¬ p 3 7 := fun t => c1990 h h11 h4 t _x27 h8 h2
  have h13 : ¬ p 1 5 := fun t => c1146 h h11 _x4 h5 t h7 h9
  exact c505 h h10 _x1 h13 _x16 h0 h12
theorem c6402 (_x25 : ¬ p 4 7) (_x7 : ¬ p 0 7) (_x16 : p 2 5) (_x1 : ¬ p 0 1) (_x14 : ¬ p 2 3) (_x19 : ¬ p 3 4) (_x15 : ¬ p 2 4) (_x24 : p 4 6) (_x12 : ¬ p 1 6) (_x26 : ¬ p 5 6) : False := by
  have h0 : p 1 2 := Classical.byContradiction (fun t => c241 h _x7 _x1 t _x14 _x19 _x25)
  have h1 : p 3 6 := Classical.byContradiction (fun t => c1305 h _x7 _x1 _x12 t _x19 _x25)
  have h2 : p 4 5 := Classical.byContradiction (fun t => c1453 h _x7 _x1 _x12 _x26 t _x25)
  have h3 : p 1 3 := Classical.byContradiction (fun t => c253 h _x7 _x1 t _x14 _x15 _x25)
  exact c2072 h h3 h0 _x16 h2 _x24 h1
theorem c6403 (_x21 : p 3 6) (_x23 : p 4 5) (_x7 : ¬ p 0 7) (_x16 : p 2 5) (_x1 : ¬ p 0 1) (_x17 : p 2 6) (_x14 : ¬ p 2 3) (_x19 : ¬ p 3 4) (_x15 : ¬ p 2 4) (_x24 : p 4 6) (_x12 : ¬ p 1 6) (_x26 : ¬ p 5 6) : False := by
  have h0 : p 4 7 := Classical.byContradiction (fun t => c6402 h t _x7 _x16 _x1 _x14 _x19 _x15 _x24 _x12 _x26)
  have h1 : ¬ p 3 7 := fun t => c2620 h _x17 _x16 _x23 h0 t _x21
  have h2 : p 1 4 := Classical.byContradiction (fun t => c265 h _x7 _x1 t _x15 _x14 h1)
  have h3 : p 1 2 := Classical.byContradiction (fun t => c245 h _x7 _x1 t _x15 _x19 h1)
  have h4 : p 3 5 := Classical.byContradiction (fun t => c1381 h _x7 _x1 _x12 _x26 t h1)
  exact c2068 h h2 h3 _x16 h4 _x21 _x24
theorem c6404 (_x21 : ¬ p 3 6) (_x17 : p 2 6) (_x4 : p 0 4) (_x15 : ¬ p 2 4) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 1 := fun t => c6400 h t _x17 _x4 _x15 _x12 _x27
  have h1 : p 2 5 := Classical.byContradiction (fun t => c6401 h t h0 _x4 _x15 _x12 _x27)
  have h2 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h3 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h4 : ¬ p 3 4 := fun t => c6370 h t _x4 _x15 _x12 _x27
  have h5 : ¬ p 2 3 := fun t => c6385 h t _x4 _x15 _x12 _x27
  have h6 : ¬ p 0 7 := fun t => c1930 h t _x4 h3 _x17 h1 _x27
  have h7 : p 4 7 := Classical.byContradiction (fun t => c6402 h t h6 h1 h0 h5 h4 _x15 h3 _x12 h2)
  have h8 : ¬ p 0 6 := fun t => c1940 h t _x4 h7 _x27 h1 _x17
  have h9 : p 0 2 := Classical.byContradiction (fun t => c163 h t h0 _x12 _x21 h4 _x15)
  have h10 : p 2 7 := Classical.byContradiction (fun t => c613 h h6 h0 _x12 _x21 h5 t)
  have h11 : p 1 4 := Classical.byContradiction (fun t => c145 h h8 h0 t _x15 h5 _x21)
  have h12 : ¬ p 0 3 := fun t => c5541 h t h9
  have h13 : ¬ p 1 7 := fun t => c868 h _x4 h9 h1 _x27 t h11
  have h14 : ¬ p 1 5 := fun t => c2460 h t h11 h3 _x17 h10 _x27
  exact c1405 h h6 h12 _x21 h2 h14 h13
theorem c6405 (_x17 : p 2 6) (_x4 : p 0 4) (_x15 : ¬ p 2 4) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 2 3 := fun t => c6385 h t _x4 _x15 _x12 _x27
  have h1 : ¬ p 3 4 := fun t => c6370 h t _x4 _x15 _x12 _x27
  have h2 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h3 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h4 : ¬ p 0 1 := fun t => c6400 h t _x17 _x4 _x15 _x12 _x27
  have h5 : p 2 5 := Classical.byContradiction (fun t => c6401 h t h4 _x4 _x15 _x12 _x27)
  have h6 : ¬ p 0 7 := fun t => c1930 h t _x4 h2 _x17 h5 _x27
  have h7 : p 4 7 := Classical.byContradiction (fun t => c6402 h t h6 h5 h4 h0 h1 _x15 h2 _x12 h3)
  have h8 : ¬ p 0 6 := fun t => c1940 h t _x4 h7 _x27 h5 _x17
  have h9 : p 3 6 := Classical.byContradiction (fun t => c6404 h t _x17 _x4 _x15 _x12 _x27)
  have h10 : ¬ p 4 5 := fun t => c6403 h h9 t h6 h5 h4 _x17 h0 h1 _x15 h2 _x12 h3
  have h11 : p 0 2 := Classical.byContradiction (fun t => c719 h t h4 _x12 h3 h10 _x15)
  have h12 : p 0 3 := Classical.byContradiction (fun t => c1561 h h8 t h0 _x15 h10 h3)
  exact c5541 h h12 h11
theorem c6406 (_x1 : ¬ p 0 1) (_x4 : p 0 4) (_x15 : ¬ p 2 4) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 2 6 := fun t => c6405 h t _x4 _x15 _x12 _x27
  have h1 : ¬ p 2 3 := fun t => c6385 h t _x4 _x15 _x12 _x27
  have h2 : ¬ p 3 4 := fun t => c6370 h t _x4 _x15 _x12 _x27
  have h3 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h4 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h5 : p 0 3 := Classical.byContradiction (fun t => c159 h t _x1 _x12 h0 _x15 h2)
  have h6 : p 2 5 := Classical.byContradiction (fun t => c6401 h t _x1 _x4 _x15 _x12 _x27)
  have h7 : ¬ p 0 2 := fun t => c5541 h h5 t
  have h8 : p 3 5 := Classical.byContradiction (fun t => c407 h h7 _x1 _x12 h4 t h1)
  have h9 : p 4 5 := Classical.byContradiction (fun t => c719 h h7 _x1 _x12 h4 t _x15)
  have h10 : p 3 6 := Classical.byContradiction (fun t => c163 h h7 _x1 _x12 t h2 _x15)
  have h11 : ¬ p 0 7 := fun t => c2002 h t _x4 h3 h10 h8 _x27
  have h12 : p 3 7 := Classical.byContradiction (fun t => c609 h h11 _x1 _x12 h0 h1 t)
  have h13 : ¬ p 0 6 := fun t => c1990 h t h5 h12 _x27 h9 h3
  have h14 : ¬ p 0 5 := fun t => c2004 h t _x4 h3 h10 h12 _x27
  have h15 : ¬ p 2 7 := fun t => c1712 h _x4 h5 h12 t h6 h9
  have h16 : p 1 4 := Classical.byContradiction (fun t => c149 h h13 _x1 t h2 h1 h0)
  have h17 : p 1 2 := Classical.byContradiction (fun t => c1037 h h11 h14 h4 _x12 t h15)
  exact c2068 h h16 h17 h6 h8 h10 h3
theorem c6407 (_x6 : ¬ p 0 6) (_x7 : ¬ p 0 7) (_x21 : p 3 6) (_x23 : p 4 5) (_x16 : p 2 5) (_x4 : p 0 4) (_x15 : ¬ p 2 4) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 1 := Classical.byContradiction (fun t => c6406 h t _x4 _x15 _x12 _x27)
  have h1 : ¬ p 2 6 := fun t => c6405 h t _x4 _x15 _x12 _x27
  have h2 : ¬ p 2 3 := fun t => c6385 h t _x4 _x15 _x12 _x27
  have h3 : ¬ p 3 4 := fun t => c6370 h t _x4 _x15 _x12 _x27
  have h4 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h5 : p 3 7 := Classical.byContradiction (fun t => c1815 h _x7 _x6 h1 _x15 h3 t)
  have h6 : ¬ p 1 3 := fun t => c1188 h _x4 h0 t h5 _x27 _x23
  have h7 : ¬ p 2 7 := fun t => c2618 h t _x16 _x23 h4 _x21 h5
  exact c663 h _x7 _x6 _x12 h6 h2 h7
theorem c6408 (_x6 : p 0 6) (_x21 : p 3 6) (_x23 : p 4 5) (_x4 : p 0 4) (_x15 : ¬ p 2 4) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 1 := Classical.byContradiction (fun t => c6406 h t _x4 _x15 _x12 _x27)
  have h1 : ¬ p 2 6 := fun t => c6405 h t _x4 _x15 _x12 _x27
  have h2 : ¬ p 3 4 := fun t => c6370 h t _x4 _x15 _x12 _x27
  have h3 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h4 : ¬ p 1 7 := fun t => c1462 h _x6 h0 t _x27 _x23 h3
  have h5 : ¬ p 3 7 := fun t => c2000 h _x6 _x4 _x23 _x27 t _x21
  exact c2343 h h4 _x12 h1 _x15 h2 h5
theorem c6409 (_x21 : p 3 6) (_x23 : p 4 5) (_x16 : p 2 5) (_x4 : p 0 4) (_x15 : ¬ p 2 4) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 2 3 := fun t => c6385 h t _x4 _x15 _x12 _x27
  have h1 : ¬ p 3 4 := fun t => c6370 h t _x4 _x15 _x12 _x27
  have h2 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h3 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h4 : ¬ p 0 6 := fun t => c6408 h t _x21 _x23 _x4 _x15 _x12 _x27
  have h5 : p 0 7 := Classical.byContradiction (fun t => c6407 h h4 t _x21 _x23 _x16 _x4 _x15 _x12 _x27)
  have h6 : ¬ p 3 5 := fun t => c2002 h h5 _x4 h2 _x21 t _x27
  have h7 : p 1 2 := Classical.byContradiction (fun t => c2053 h _x12 t _x15 h1 h6 h3)
  have h8 : p 1 4 := Classical.byContradiction (fun t => c2125 h _x12 t _x15 h0 h6 h3)
  exact c878 h h5 _x4 h8 h7 _x16 _x27
theorem c6410 (_x10 : p 1 4) (_x6 : ¬ p 0 6) (_x7 : p 0 7) (_x23 : p 4 5) (_x16 : p 2 5) (_x4 : p 0 4) (_x15 : ¬ p 2 4) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 3 6 := fun t => c6409 h t _x23 _x16 _x4 _x15 _x12 _x27
  have h1 : p 0 1 := Classical.byContradiction (fun t => c6406 h t _x4 _x15 _x12 _x27)
  have h2 : ¬ p 3 4 := fun t => c6370 h t _x4 _x15 _x12 _x27
  have h3 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h4 : ¬ p 2 7 := fun t => c810 h _x7 h1 _x10 _x23 _x16 t
  have h5 : ¬ p 1 2 := fun t => c878 h _x7 _x4 _x10 t _x16 _x27
  have h6 : p 1 7 := Classical.byContradiction (fun t => c2347 h t _x12 h0 h2 _x15 h4)
  have h7 : p 3 5 := Classical.byContradiction (fun t => c2053 h _x12 h5 _x15 h2 t h3)
  have h8 : p 0 3 := Classical.byContradiction (fun t => c223 h _x6 t h2 _x15 h5 _x12)
  exact c1252 h _x4 h8 h7 _x27 h6 _x10
theorem c6411 (_x6 : ¬ p 0 6) (_x7 : p 0 7) (_x23 : p 4 5) (_x16 : p 2 5) (_x4 : p 0 4) (_x15 : ¬ p 2 4) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 2 3 := fun t => c6385 h t _x4 _x15 _x12 _x27
  have h1 : ¬ p 3 4 := fun t => c6370 h t _x4 _x15 _x12 _x27
  have h2 : ¬ p 1 4 := fun t => c6410 h t _x6 _x7 _x23 _x16 _x4 _x15 _x12 _x27
  have h3 : p 0 3 := Classical.byContradiction (fun t => c217 h _x6 t h0 _x15 h2 _x12)
  have h4 : p 0 2 := Classical.byContradiction (fun t => c185 h _x6 t h0 h1 h2 _x12)
  exact c5541 h h3 h4
theorem c6412 (_x7 : p 0 7) (_x23 : p 4 5) (_x16 : p 2 5) (_x4 : p 0 4) (_x15 : ¬ p 2 4) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 3 6 := fun t => c6409 h t _x23 _x16 _x4 _x15 _x12 _x27
  have h1 : p 0 1 := Classical.byContradiction (fun t => c6406 h t _x4 _x15 _x12 _x27)
  have h2 : ¬ p 3 4 := fun t => c6370 h t _x4 _x15 _x12 _x27
  have h3 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h4 : p 0 6 := Classical.byContradiction (fun t => c6411 h t _x7 _x23 _x16 _x4 _x15 _x12 _x27)
  have h5 : ¬ p 2 7 := fun t => c1964 h _x7 h4 h3 _x23 _x16 t
  have h6 : ¬ p 1 7 := fun t => c1462 h h4 h1 t _x27 _x23 h3
  exact c2347 h h6 _x12 h0 h2 _x15 h5
theorem c6413 (_x6 : p 0 6) (_x23 : p 4 5) (_x16 : p 2 5) (_x4 : p 0 4) (_x15 : ¬ p 2 4) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 7 := fun t => c6412 h t _x23 _x16 _x4 _x15 _x12 _x27
  have h1 : ¬ p 3 6 := fun t => c6409 h t _x23 _x16 _x4 _x15 _x12 _x27
  have h2 : p 0 1 := Classical.byContradiction (fun t => c6406 h t _x4 _x15 _x12 _x27)
  have h3 : ¬ p 2 6 := fun t => c6405 h t _x4 _x15 _x12 _x27
  have h4 : ¬ p 2 3 := fun t => c6385 h t _x4 _x15 _x12 _x27
  have h5 : ¬ p 3 4 := fun t => c6370 h t _x4 _x15 _x12 _x27
  have h6 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h7 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h8 : ¬ p 1 2 := fun t => c678 h _x6 h2 t _x16 _x23 h6
  have h9 : ¬ p 1 7 := fun t => c1462 h _x6 h2 t _x27 _x23 h6
  have h10 : p 3 5 := Classical.byContradiction (fun t => c2053 h _x12 h8 _x15 h5 t h7)
  have h11 : p 0 2 := Classical.byContradiction (fun t => c629 h h0 t h4 h1 _x12 h9)
  have h12 : p 3 7 := Classical.byContradiction (fun t => c2343 h h9 _x12 h3 _x15 h5 t)
  have h13 : p 2 7 := Classical.byContradiction (fun t => c2347 h h9 _x12 h1 h5 _x15 t)
  exact c1672 h _x4 h11 h13 h12 h10 _x23
theorem c6414 (_x23 : p 4 5) (_x16 : p 2 5) (_x4 : p 0 4) (_x15 : ¬ p 2 4) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 1 := Classical.byContradiction (fun t => c6406 h t _x4 _x15 _x12 _x27)
  have h1 : ¬ p 2 6 := fun t => c6405 h t _x4 _x15 _x12 _x27
  have h2 : ¬ p 3 4 := fun t => c6370 h t _x4 _x15 _x12 _x27
  have h3 : ¬ p 3 6 := fun t => c6409 h t _x23 _x16 _x4 _x15 _x12 _x27
  have h4 : ¬ p 0 7 := fun t => c6412 h t _x23 _x16 _x4 _x15 _x12 _x27
  have h5 : ¬ p 0 6 := fun t => c6413 h t _x23 _x16 _x4 _x15 _x12 _x27
  have h6 : p 2 7 := Classical.byContradiction (fun t => c1819 h h4 h5 h3 h2 _x15 t)
  have h7 : p 3 7 := Classical.byContradiction (fun t => c1815 h h4 h5 h1 _x15 h2 t)
  have h8 : ¬ p 0 3 := fun t => c1712 h _x4 t h7 h6 _x16 _x23
  have h9 : ¬ p 1 2 := fun t => c804 h _x4 h0 t h6 _x27 _x23
  exact c223 h h5 h8 h2 _x15 h9 _x12
theorem c6415 (_x16 : p 2 5) (_x4 : p 0 4) (_x15 : ¬ p 2 4) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 1 := Classical.byContradiction (fun t => c6406 h t _x4 _x15 _x12 _x27)
  have h1 : ¬ p 2 6 := fun t => c6405 h t _x4 _x15 _x12 _x27
  have h2 : ¬ p 2 3 := fun t => c6385 h t _x4 _x15 _x12 _x27
  have h3 : ¬ p 3 4 := fun t => c6370 h t _x4 _x15 _x12 _x27
  have h4 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h5 : ¬ p 4 5 := fun t => c6414 h t _x16 _x4 _x15 _x12 _x27
  have h6 : p 1 2 := Classical.byContradiction (fun t => c2041 h _x12 t h2 h3 h5 h4)
  have h7 : p 1 3 := Classical.byContradiction (fun t => c2089 h _x12 t h2 _x15 h5 h4)
  have h8 : ¬ p 4 7 := fun t => c800 h _x4 h0 h6 _x16 _x27 t
  have h9 : p 3 7 := Classical.byContradiction (fun t => c2585 h h1 h2 t h8 h5 h4)
  have h10 : ¬ p 0 2 := fun t => c504 h t h0 h7 h9 _x27 _x16
  have h11 : ¬ p 0 3 := fun t => c488 h t h0 h6 _x16 _x27 h9
  exact c1559 h h11 h10 h1 h4 h5 h3
theorem c6416 (_x22 : p 3 7) (_x11 : p 1 5) (_x10 : p 1 4) (_x9 : p 1 3) (_x17 : ¬ p 2 6) (_x19 : ¬ p 3 4) (_x4 : p 0 4) (_x15 : ¬ p 2 4) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h1 : ¬ p 0 3 := fun t => c1260 h _x4 t _x22 _x27 _x11 _x10
  have h2 : ¬ p 0 5 := fun t => c1264 h t _x4 _x10 _x9 _x22 _x27
  exact c1575 h h2 h1 _x19 _x15 _x17 h0
theorem c6417 (_x23 : ¬ p 4 5) (_x4 : p 0 4) (_x15 : ¬ p 2 4) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 3 4 := fun t => c6370 h t _x4 _x15 _x12 _x27
  have h1 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h2 : ¬ p 2 3 := fun t => c6385 h t _x4 _x15 _x12 _x27
  have h3 : ¬ p 2 5 := fun t => c6415 h t _x4 _x15 _x12 _x27
  have h4 : p 1 4 := Classical.byContradiction (fun t => c2133 h _x12 t h0 h2 h3 h1)
  have h5 : p 1 3 := Classical.byContradiction (fun t => c2101 h _x12 t h0 _x15 h3 h1)
  have h6 : p 0 1 := Classical.byContradiction (fun t => c6406 h t _x4 _x15 _x12 _x27)
  have h7 : ¬ p 2 6 := fun t => c6405 h t _x4 _x15 _x12 _x27
  have h8 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h9 : p 1 2 := Classical.byContradiction (fun t => c2041 h _x12 t h2 h0 _x23 h1)
  have h10 : p 1 5 := Classical.byContradiction (fun t => c2159 h _x12 t _x23 h0 h2 h7)
  have h11 : ¬ p 3 7 := fun t => c6416 h t h10 h4 h5 h7 h0 _x4 _x15 _x27
  have h12 : p 4 7 := Classical.byContradiction (fun t => c2585 h h7 h2 h11 t _x23 h1)
  have h13 : ¬ p 3 5 := fun t => c1184 h _x4 h6 h5 t _x27 h12
  have h14 : ¬ p 0 6 := fun t => c1448 h t h6 h10 _x27 h12 h8
  have h15 : ¬ p 0 2 := fun t => c848 h _x4 t h9 h10 _x27 h12
  exact c1525 h h14 h15 _x15 h0 h13 h1
theorem c6418 (_x4 : p 0 4) (_x15 : ¬ p 2 4) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h1 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h2 : ¬ p 3 4 := fun t => c6370 h t _x4 _x15 _x12 _x27
  have h3 : ¬ p 2 6 := fun t => c6405 h t _x4 _x15 _x12 _x27
  have h4 : p 0 1 := Classical.byContradiction (fun t => c6406 h t _x4 _x15 _x12 _x27)
  have h5 : ¬ p 2 5 := fun t => c6415 h t _x4 _x15 _x12 _x27
  have h6 : p 1 3 := Classical.byContradiction (fun t => c2101 h _x12 t h2 _x15 h5 h1)
  have h7 : p 4 5 := Classical.byContradiction (fun t => c6417 h t _x4 _x15 _x12 _x27)
  have h8 : ¬ p 3 7 := fun t => c1188 h _x4 h4 h6 t _x27 h7
  have h9 : p 1 7 := Classical.byContradiction (fun t => c2343 h t _x12 h3 _x15 h2 h8)
  have h10 : ¬ p 0 3 := fun t => c1236 h _x4 t h6 h9 _x27 h7
  have h11 : ¬ p 0 6 := fun t => c1462 h t h4 h9 _x27 h7 h0
  exact c1573 h h11 h10 h2 _x15 h5 h1
theorem c6419 (_x16 : ¬ p 2 5) (_x21 : ¬ p 3 6) (_x19 : ¬ p 3 4) (_x4 : ¬ p 0 4) (_x15 : ¬ p 2 4) (_x26 : ¬ p 5 6) : False := by
  have h0 : p 0 3 := Classical.byContradiction (fun t => c1595 h _x4 t _x21 _x26 _x16 _x15)
  have h1 : p 0 2 := Classical.byContradiction (fun t => c1545 h _x4 t _x16 _x26 _x21 _x19)
  exact c5541 h h0 h1
theorem c6420 (_x1 : p 0 1) (_x9 : p 1 3) (_x13 : p 1 7) (_x22 : ¬ p 3 7) (_x17 : ¬ p 2 6) (_x23 : p 4 5) (_x19 : ¬ p 3 4) (_x4 : ¬ p 0 4) (_x15 : ¬ p 2 4) (_x24 : p 4 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h1 : ¬ p 3 6 := fun t => c2506 h _x13 _x9 t _x24 _x23 _x27
  have h2 : p 2 5 := Classical.byContradiction (fun t => c6419 h t h1 _x19 _x4 _x15 h0)
  have h3 : p 0 7 := Classical.byContradiction (fun t => c1797 h t _x4 _x15 _x17 h1 _x22)
  have h4 : ¬ p 0 6 := fun t => c1462 h t _x1 _x13 _x27 _x23 _x24
  have h5 : p 2 7 := Classical.byContradiction (fun t => c1803 h h4 _x4 _x19 _x22 t _x17)
  have h6 : ¬ p 2 3 := fun t => c494 h h3 _x1 _x9 t h2 _x27
  have h7 : ¬ p 3 5 := fun t => c498 h h3 _x1 _x9 t h2 h5
  exact c1597 h h4 _x4 _x15 h6 h7 h0
theorem c6421 (_x9 : p 1 3) (_x22 : ¬ p 3 7) (_x17 : ¬ p 2 6) (_x23 : p 4 5) (_x19 : ¬ p 3 4) (_x15 : ¬ p 2 4) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : p 1 7 := Classical.byContradiction (fun t => c2343 h t _x12 _x17 _x15 _x19 _x22)
  have h1 : ¬ p 0 4 := fun t => c6418 h t _x15 _x12 _x27
  have h2 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h3 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h4 : ¬ p 3 6 := fun t => c2506 h h0 _x9 t h2 _x23 _x27
  have h5 : p 0 7 := Classical.byContradiction (fun t => c1797 h t h1 _x15 _x17 h4 _x22)
  have h6 : p 2 5 := Classical.byContradiction (fun t => c6419 h t h4 _x19 h1 _x15 h3)
  have h7 : ¬ p 0 1 := fun t => c6420 h t _x9 h0 _x22 _x17 _x23 _x19 h1 _x15 h2 _x27
  have h8 : p 4 7 := Classical.byContradiction (fun t => c1307 h h1 h7 _x12 h4 _x22 t)
  have h9 : p 0 3 := Classical.byContradiction (fun t => c159 h t h7 _x12 _x17 _x15 _x19)
  have h10 : p 2 3 := Classical.byContradiction (fun t => c157 h h1 h7 _x12 _x17 t _x19)
  exact c1686 h h5 h9 h10 h6 _x23 h8
theorem c6422 (_x9 : ¬ p 1 3) (_x17 : ¬ p 2 6) (_x19 : ¬ p 3 4) (_x4 : ¬ p 0 4) (_x15 : ¬ p 2 4) (_x12 : ¬ p 1 6) : False := by
  have h0 : p 0 3 := Classical.byContradiction (fun t => c211 h _x4 t _x9 _x12 _x17 _x15)
  have h1 : p 0 2 := Classical.byContradiction (fun t => c197 h _x4 t _x17 _x12 _x9 _x19)
  exact c5541 h h0 h1
theorem c6423 (_x21 : ¬ p 3 6) (_x16 : p 2 5) (_x3 : p 0 3) (_x22 : p 3 7) (_x19 : ¬ p 3 4) (_x15 : ¬ p 2 4) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h1 : ¬ p 0 4 := fun t => c6418 h t _x15 _x12 _x27
  have h2 : p 0 1 := Classical.byContradiction (fun t => c163 h h0 t _x12 _x21 _x19 _x15)
  have h3 : p 1 2 := Classical.byContradiction (fun t => c177 h h1 h0 t _x12 _x21 _x19)
  exact c488 h _x3 h2 h3 _x16 _x27 _x22
theorem c6424 (_x21 : p 3 6) (_x3 : p 0 3) (_x9 : p 1 3) (_x17 : ¬ p 2 6) (_x23 : p 4 5) (_x15 : ¬ p 2 4) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 4 := fun t => c6418 h t _x15 _x12 _x27
  have h1 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h2 : ¬ p 1 7 := fun t => c2506 h t _x9 _x21 h1 _x23 _x27
  have h3 : ¬ p 0 7 := fun t => c1978 h t _x3 _x21 h1 _x23 _x27
  exact c961 h h3 h0 _x15 _x17 _x12 h2
theorem c6425 (_x3 : p 0 3) (_x17 : ¬ p 2 6) (_x23 : p 4 5) (_x19 : ¬ p 3 4) (_x15 : ¬ p 2 4) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 4 := fun t => c6418 h t _x15 _x12 _x27
  have h1 : p 1 3 := Classical.byContradiction (fun t => c6422 h t _x17 _x19 h0 _x15 _x12)
  have h2 : p 3 7 := Classical.byContradiction (fun t => c6421 h h1 t _x17 _x23 _x19 _x15 _x12 _x27)
  have h3 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h4 : ¬ p 3 6 := fun t => c6424 h t _x3 h1 _x17 _x23 _x15 _x12 _x27
  have h5 : p 2 5 := Classical.byContradiction (fun t => c6419 h t h4 _x19 h0 _x15 h3)
  exact c6423 h h4 h5 _x3 h2 _x19 _x15 _x12 _x27
theorem c6426 (_x17 : ¬ p 2 6) (_x23 : p 4 5) (_x19 : ¬ p 3 4) (_x15 : ¬ p 2 4) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 4 := fun t => c6418 h t _x15 _x12 _x27
  have h1 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h2 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h3 : p 1 3 := Classical.byContradiction (fun t => c6422 h t _x17 _x19 h0 _x15 _x12)
  have h4 : p 3 7 := Classical.byContradiction (fun t => c6421 h h3 t _x17 _x23 _x19 _x15 _x12 _x27)
  have h5 : ¬ p 0 3 := fun t => c6425 h t _x17 _x23 _x19 _x15 _x12 _x27
  have h6 : p 0 1 := Classical.byContradiction (fun t => c159 h h5 t _x12 _x17 _x15 _x19)
  have h7 : p 0 5 := Classical.byContradiction (fun t => c1575 h t h5 _x19 _x15 _x17 h2)
  have h8 : p 3 5 := Classical.byContradiction (fun t => c1587 h h0 h5 t h2 _x17 _x15)
  have h9 : ¬ p 3 6 := fun t => c1066 h h7 h6 h3 t h1 _x23
  have h10 : ¬ p 4 7 := fun t => c1186 h h7 h6 h3 h4 t _x23
  have h11 : p 2 5 := Classical.byContradiction (fun t => c6419 h t h9 _x19 h0 _x15 h2)
  have h12 : p 1 2 := Classical.byContradiction (fun t => c225 h h0 h5 h9 _x12 t _x15)
  have h13 : p 0 7 := Classical.byContradiction (fun t => c1785 h t h5 h9 _x17 _x15 h10)
  exact c486 h h13 h6 h12 h11 h8 h4
theorem c6427 (_x21 : ¬ p 3 6) (_x3 : ¬ p 0 3) (_x14 : ¬ p 2 3) (_x17 : p 2 6) (_x23 : p 4 5) (_x4 : ¬ p 0 4) (_x15 : ¬ p 2 4) (_x24 : p 4 6) (_x12 : ¬ p 1 6) (_x26 : ¬ p 5 6) : False := by
  have h0 : p 1 2 := Classical.byContradiction (fun t => c225 h _x4 _x3 _x21 _x12 t _x15)
  have h1 : p 0 1 := Classical.byContradiction (fun t => c161 h _x4 t _x12 _x21 _x14 _x15)
  have h2 : p 0 5 := Classical.byContradiction (fun t => c1599 h t _x4 _x15 _x14 _x21 _x26)
  exact c682 h h2 h1 h0 _x17 _x24 _x23
theorem c6428 (_x16 : p 2 5) (_x21 : p 3 6) (_x3 : ¬ p 0 3) (_x22 : p 3 7) (_x9 : p 1 3) (_x17 : p 2 6) (_x23 : p 4 5) (_x4 : ¬ p 0 4) (_x24 : p 4 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 2 3 := fun t => c2590 h _x17 t _x22 _x27 _x23 _x24
  have h1 : ¬ p 1 2 := fun t => c2072 h _x9 t _x16 _x23 _x24 _x21
  have h2 : ¬ p 1 7 := fun t => c2386 h t _x9 _x21 _x17 _x16 _x27
  have h3 : ¬ p 4 7 := fun t => c2620 h _x17 _x16 _x23 t _x22 _x21
  exact c335 h _x4 _x3 h0 h1 h2 h3
theorem c6429 (_x3 : ¬ p 0 3) (_x22 : p 3 7) (_x9 : p 1 3) (_x23 : p 4 5) (_x19 : ¬ p 3 4) (_x15 : ¬ p 2 4) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h1 : p 2 6 := Classical.byContradiction (fun t => c6426 h t _x23 _x19 _x15 _x12 _x27)
  have h2 : ¬ p 2 3 := fun t => c2590 h h1 t _x22 _x27 _x23 h0
  have h3 : ¬ p 0 4 := fun t => c6418 h t _x15 _x12 _x27
  have h4 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h5 : p 3 6 := Classical.byContradiction (fun t => c6427 h t _x3 h2 h1 _x23 h3 _x15 h0 _x12 h4)
  have h6 : ¬ p 2 5 := fun t => c6428 h t h5 _x3 _x22 _x9 h1 _x23 h3 h0 _x27
  have h7 : ¬ p 1 7 := fun t => c2506 h t _x9 h5 h0 _x23 _x27
  have h8 : p 0 1 := Classical.byContradiction (fun t => c717 h h3 t _x12 h4 h6 _x15)
  have h9 : p 0 6 := Classical.byContradiction (fun t => c1605 h t h3 _x19 h2 h6 h4)
  have h10 : p 1 4 := Classical.byContradiction (fun t => c2133 h _x12 t _x19 h2 h6 h4)
  have h11 : p 4 7 := Classical.byContradiction (fun t => c2493 h h7 _x12 h4 h6 _x15 t)
  exact c1304 h h9 h8 h10 h11 _x22 h5
theorem c6430 (_x22 : p 3 7) (_x9 : p 1 3) (_x23 : p 4 5) (_x19 : ¬ p 3 4) (_x15 : ¬ p 2 4) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : p 2 6 := Classical.byContradiction (fun t => c6426 h t _x23 _x19 _x15 _x12 _x27)
  have h1 : ¬ p 0 4 := fun t => c6418 h t _x15 _x12 _x27
  have h2 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h3 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h4 : ¬ p 2 3 := fun t => c2590 h h0 t _x22 _x27 _x23 h2
  have h5 : p 0 3 := Classical.byContradiction (fun t => c6429 h t _x22 _x9 _x23 _x19 _x15 _x12 _x27)
  have h6 : ¬ p 0 2 := fun t => c5541 h h5 t
  have h7 : ¬ p 0 6 := fun t => c1990 h t h5 _x22 _x27 _x23 h2
  have h8 : p 3 5 := Classical.byContradiction (fun t => c1525 h h7 h6 _x15 _x19 t h3)
  have h9 : p 1 2 := Classical.byContradiction (fun t => c239 h h7 h1 _x19 h4 t _x12)
  exact c2084 h _x9 h9 h0 h2 _x23 h8
theorem c6431 (_x6 : ¬ p 0 6) (_x14 : ¬ p 2 3) (_x22 : ¬ p 3 7) (_x17 : p 2 6) (_x23 : p 4 5) (_x19 : ¬ p 3 4) (_x4 : ¬ p 0 4) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h1 : p 1 7 := Classical.byContradiction (fun t => c1347 h _x6 _x4 _x19 _x22 t _x12)
  have h2 : p 1 2 := Classical.byContradiction (fun t => c239 h _x6 _x4 _x19 _x14 t _x12)
  exact c2434 h h1 h2 _x17 h0 _x23 _x27
theorem c6432 (_x13 : ¬ p 1 7) (_x11 : ¬ p 1 5) (_x6 : p 0 6) (_x14 : ¬ p 2 3) (_x2 : ¬ p 0 2) (_x22 : ¬ p 3 7) (_x17 : p 2 6) (_x23 : p 4 5) (_x19 : ¬ p 3 4) (_x4 : ¬ p 0 4) (_x15 : ¬ p 2 4) : False := by
  have h0 : p 2 5 := Classical.byContradiction (fun t => c2271 h _x13 _x11 t _x15 _x19 _x22)
  have h1 : p 0 1 := Classical.byContradiction (fun t => c283 h _x2 t _x13 _x22 _x19 _x15)
  have h2 : p 1 4 := Classical.byContradiction (fun t => c307 h _x4 _x2 _x14 _x22 _x13 t)
  exact c690 h _x6 h1 h2 _x23 h0 _x17
theorem c6433 (_x14 : ¬ p 2 3) (_x3 : p 0 3) (_x9 : p 1 3) (_x23 : p 4 5) (_x19 : ¬ p 3 4) (_x15 : ¬ p 2 4) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h1 : ¬ p 3 7 := fun t => c6430 h t _x9 _x23 _x19 _x15 _x12 _x27
  have h2 : p 2 6 := Classical.byContradiction (fun t => c6426 h t _x23 _x19 _x15 _x12 _x27)
  have h3 : ¬ p 0 4 := fun t => c6418 h t _x15 _x12 _x27
  have h4 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h5 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h6 : p 0 6 := Classical.byContradiction (fun t => c6431 h t _x14 h1 h2 _x23 _x19 h3 _x12 _x27)
  have h7 : ¬ p 1 5 := fun t => c1110 h h6 _x3 _x9 t _x23 h4
  have h8 : p 1 7 := Classical.byContradiction (fun t => c6432 h t h7 h6 _x14 h0 h1 h2 _x23 _x19 h3 _x15)
  have h9 : ¬ p 1 2 := fun t => c2434 h h8 t h2 h4 _x23 _x27
  have h10 : ¬ p 3 6 := fun t => c2506 h h8 _x9 t h4 _x23 _x27
  exact c2055 h h7 h9 _x15 _x19 h10 h5
theorem c6434 (_x3 : p 0 3) (_x9 : p 1 3) (_x23 : p 4 5) (_x19 : ¬ p 3 4) (_x15 : ¬ p 2 4) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 3 7 := fun t => c6430 h t _x9 _x23 _x19 _x15 _x12 _x27
  have h1 : p 2 6 := Classical.byContradiction (fun t => c6426 h t _x23 _x19 _x15 _x12 _x27)
  have h2 : ¬ p 0 4 := fun t => c6418 h t _x15 _x12 _x27
  have h3 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h4 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h5 : p 2 3 := Classical.byContradiction (fun t => c6433 h t _x3 _x9 _x23 _x19 _x15 _x12 _x27)
  have h6 : ¬ p 0 5 := fun t => c1570 h t _x3 h5 h1 h3 _x23
  have h7 : ¬ p 1 5 := fun t => c2098 h t _x9 h5 h1 h3 _x23
  have h8 : p 1 2 := Classical.byContradiction (fun t => c767 h h6 h2 _x15 t _x12 h4)
  have h9 : p 1 7 := Classical.byContradiction (fun t => c1275 h h6 h2 _x19 h0 t h7)
  exact c2434 h h9 h8 h1 h3 _x23 _x27
theorem c6435 (_x8 : p 1 2) (_x11 : ¬ p 1 5) (_x9 : p 1 3) (_x23 : p 4 5) (_x19 : ¬ p 3 4) (_x15 : ¬ p 2 4) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : p 2 6 := Classical.byContradiction (fun t => c6426 h t _x23 _x19 _x15 _x12 _x27)
  have h1 : ¬ p 3 7 := fun t => c6430 h t _x9 _x23 _x19 _x15 _x12 _x27
  have h2 : ¬ p 0 3 := fun t => c6434 h t _x9 _x23 _x19 _x15 _x12 _x27
  have h3 : p 0 6 := Classical.byContradiction (fun t => c6391 h t h2 h1 _x11 h0 _x19 _x15 _x12 _x27)
  have h4 : ¬ p 0 4 := fun t => c6418 h t _x15 _x12 _x27
  have h5 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h6 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h7 : ¬ p 1 7 := fun t => c2434 h t _x8 h0 h5 _x23 _x27
  have h8 : ¬ p 3 5 := fun t => c2084 h _x9 _x8 h0 h5 _x23 t
  have h9 : p 2 5 := Classical.byContradiction (fun t => c2271 h h7 _x11 t _x15 _x19 h1)
  have h10 : p 1 4 := Classical.byContradiction (fun t => c1131 h h4 h2 h8 h6 _x12 t)
  have h11 : p 0 1 := Classical.byContradiction (fun t => c1101 h h4 t _x12 h6 h8 _x19)
  exact c690 h h3 h11 h10 _x23 h9 h0
theorem c6436 (_x11 : ¬ p 1 5) (_x9 : p 1 3) (_x23 : p 4 5) (_x19 : ¬ p 3 4) (_x15 : ¬ p 2 4) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 3 := fun t => c6434 h t _x9 _x23 _x19 _x15 _x12 _x27
  have h1 : ¬ p 3 7 := fun t => c6430 h t _x9 _x23 _x19 _x15 _x12 _x27
  have h2 : ¬ p 0 4 := fun t => c6418 h t _x15 _x12 _x27
  have h3 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h4 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h5 : ¬ p 1 2 := fun t => c6435 h t _x11 _x9 _x23 _x19 _x15 _x12 _x27
  have h6 : p 3 6 := Classical.byContradiction (fun t => c2055 h _x11 h5 _x15 _x19 t h4)
  have h7 : p 1 7 := Classical.byContradiction (fun t => c345 h h2 h0 h1 t h5 _x15)
  exact c2506 h h7 _x9 h6 h3 _x23 _x27
theorem c6437 (_x9 : p 1 3) (_x23 : p 4 5) (_x19 : ¬ p 3 4) (_x15 : ¬ p 2 4) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : p 2 6 := Classical.byContradiction (fun t => c6426 h t _x23 _x19 _x15 _x12 _x27)
  have h1 : ¬ p 0 4 := fun t => c6418 h t _x15 _x12 _x27
  have h2 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h3 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h4 : ¬ p 3 7 := fun t => c6430 h t _x9 _x23 _x19 _x15 _x12 _x27
  have h5 : ¬ p 0 3 := fun t => c6434 h t _x9 _x23 _x19 _x15 _x12 _x27
  have h6 : p 1 5 := Classical.byContradiction (fun t => c6436 h t _x9 _x23 _x19 _x15 _x12 _x27)
  have h7 : ¬ p 2 3 := fun t => c2098 h h6 _x9 t h0 h2 _x23
  have h8 : p 0 6 := Classical.byContradiction (fun t => c6431 h t h7 h4 h0 _x23 _x19 h1 _x12 _x27)
  have h9 : p 3 6 := Classical.byContradiction (fun t => c6427 h t h5 h7 h0 _x23 h1 _x15 h2 _x12 h3)
  have h10 : ¬ p 0 7 := fun t => c1434 h t h8 h9 _x9 h6 _x27
  have h11 : ¬ p 1 7 := fun t => c2506 h t _x9 h9 h2 _x23 _x27
  have h12 : p 3 5 := Classical.byContradiction (fun t => c1397 h h10 h5 t h3 _x12 h11)
  have h13 : p 0 1 := Classical.byContradiction (fun t => c281 h h1 t h11 h4 h7 _x15)
  exact c1062 h h8 h13 _x9 h12 _x23 h2
theorem c6438 (_x13 : ¬ p 1 7) (_x6 : p 0 6) (_x14 : ¬ p 2 3) (_x22 : ¬ p 3 7) (_x16 : p 2 5) (_x9 : ¬ p 1 3) (_x17 : p 2 6) (_x23 : p 4 5) (_x19 : ¬ p 3 4) (_x4 : ¬ p 0 4) (_x15 : ¬ p 2 4) (_x24 : p 4 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 7 := Classical.byContradiction (fun t => c355 h t _x4 _x15 _x14 _x9 _x13)
  have h1 : p 0 1 := Classical.byContradiction (fun t => c281 h _x4 t _x13 _x22 _x14 _x15)
  have h2 : ¬ p 0 2 := fun t => c1906 h h0 t _x17 _x24 _x23 _x27
  have h3 : ¬ p 1 2 := fun t => c678 h _x6 h1 t _x16 _x23 _x24
  exact c297 h _x4 h2 h3 _x13 _x22 _x19
theorem c6439 (_x14 : ¬ p 2 3) (_x22 : ¬ p 3 7) (_x23 : p 4 5) (_x19 : ¬ p 3 4) (_x15 : ¬ p 2 4) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h1 : ¬ p 1 3 := fun t => c6437 h t _x23 _x19 _x15 _x12 _x27
  have h2 : p 2 5 := Classical.byContradiction (fun t => c2101 h _x12 h1 _x19 _x15 t h0)
  have h3 : p 2 6 := Classical.byContradiction (fun t => c6426 h t _x23 _x19 _x15 _x12 _x27)
  have h4 : ¬ p 0 4 := fun t => c6418 h t _x15 _x12 _x27
  have h5 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h6 : p 0 6 := Classical.byContradiction (fun t => c235 h t h4 _x15 _x14 h1 _x12)
  have h7 : p 1 7 := Classical.byContradiction (fun t => c6438 h t h6 _x14 _x22 h2 h1 h3 _x23 _x19 h4 _x15 h5 _x27)
  have h8 : ¬ p 1 2 := fun t => c2434 h h7 t h3 h5 _x23 _x27
  have h9 : ¬ p 0 1 := fun t => c1462 h h6 t h7 _x27 _x23 h5
  have h10 : p 3 5 := Classical.byContradiction (fun t => c2053 h _x12 h8 _x15 _x19 t h0)
  have h11 : p 0 7 := Classical.byContradiction (fun t => c353 h t h4 _x15 h8 h1 _x22)
  have h12 : p 4 7 := Classical.byContradiction (fun t => c243 h h4 h9 h8 _x14 _x22 t)
  have h13 : p 3 6 := Classical.byContradiction (fun t => c161 h h4 h9 _x12 t _x14 _x15)
  exact c2032 h h11 h6 h13 h10 _x23 h12
theorem c6440 (_x8 : ¬ p 1 2) (_x22 : ¬ p 3 7) (_x23 : p 4 5) (_x19 : ¬ p 3 4) (_x15 : ¬ p 2 4) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : p 2 6 := Classical.byContradiction (fun t => c6426 h t _x23 _x19 _x15 _x12 _x27)
  have h1 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h2 : ¬ p 0 4 := fun t => c6418 h t _x15 _x12 _x27
  have h3 : ¬ p 1 3 := fun t => c6437 h t _x23 _x19 _x15 _x12 _x27
  have h4 : p 0 5 := Classical.byContradiction (fun t => c1151 h t h2 _x19 h3 _x12 h1)
  have h5 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h6 : p 2 3 := Classical.byContradiction (fun t => c6439 h t _x22 _x23 _x19 _x15 _x12 _x27)
  have h7 : ¬ p 0 3 := fun t => c1570 h h4 t h6 h0 h5 _x23
  have h8 : p 3 5 := Classical.byContradiction (fun t => c2053 h _x12 _x8 _x15 _x19 t h1)
  have h9 : p 0 6 := Classical.byContradiction (fun t => c223 h t h7 _x19 _x15 _x8 _x12)
  have h10 : p 0 7 := Classical.byContradiction (fun t => c353 h t h2 _x15 _x8 h3 _x22)
  exact c1886 h h10 h9 h0 h6 h8 _x27
theorem c6441 (_x22 : ¬ p 3 7) (_x23 : p 4 5) (_x19 : ¬ p 3 4) (_x15 : ¬ p 2 4) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h1 : ¬ p 0 4 := fun t => c6418 h t _x15 _x12 _x27
  have h2 : ¬ p 1 3 := fun t => c6437 h t _x23 _x19 _x15 _x12 _x27
  have h3 : p 0 5 := Classical.byContradiction (fun t => c1151 h t h1 _x19 h2 _x12 h0)
  have h4 : p 2 6 := Classical.byContradiction (fun t => c6426 h t _x23 _x19 _x15 _x12 _x27)
  have h5 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h6 : p 2 3 := Classical.byContradiction (fun t => c6439 h t _x22 _x23 _x19 _x15 _x12 _x27)
  have h7 : ¬ p 0 3 := fun t => c1570 h h3 t h6 h4 h5 _x23
  have h8 : p 1 2 := Classical.byContradiction (fun t => c6440 h t _x22 _x23 _x19 _x15 _x12 _x27)
  have h9 : ¬ p 1 7 := fun t => c2434 h t h8 h4 h5 _x23 _x27
  have h10 : ¬ p 0 1 := fun t => c682 h h3 t h8 h4 h5 _x23
  have h11 : p 0 6 := Classical.byContradiction (fun t => c1347 h t h1 _x19 _x22 h9 _x12)
  have h12 : p 2 7 := Classical.byContradiction (fun t => c331 h h1 h7 h2 h9 t _x15)
  have h13 : p 0 2 := Classical.byContradiction (fun t => c283 h t h10 h9 _x22 _x19 _x15)
  exact c1918 h h11 h13 h12 _x27 _x23 h5
theorem c6442 (_x23 : p 4 5) (_x19 : ¬ p 3 4) (_x15 : ¬ p 2 4) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 4 := fun t => c6418 h t _x15 _x12 _x27
  have h1 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h2 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h3 : p 2 6 := Classical.byContradiction (fun t => c6426 h t _x23 _x19 _x15 _x12 _x27)
  have h4 : ¬ p 1 3 := fun t => c6437 h t _x23 _x19 _x15 _x12 _x27
  have h5 : p 0 5 := Classical.byContradiction (fun t => c1151 h t h0 _x19 h4 _x12 h2)
  have h6 : p 2 5 := Classical.byContradiction (fun t => c2101 h _x12 h4 _x19 _x15 t h2)
  have h7 : p 3 7 := Classical.byContradiction (fun t => c6441 h t _x23 _x19 _x15 _x12 _x27)
  have h8 : ¬ p 2 3 := fun t => c2590 h h3 t h7 _x27 _x23 h1
  have h9 : p 0 6 := Classical.byContradiction (fun t => c235 h t h0 _x15 h8 h4 _x12)
  have h10 : ¬ p 0 3 := fun t => c1990 h h9 t h7 _x27 _x23 h1
  have h11 : p 3 6 := Classical.byContradiction (fun t => c6427 h t h10 h8 h3 _x23 h0 _x15 h1 _x12 h2)
  have h12 : ¬ p 2 7 := fun t => c1872 h h9 h5 h6 t h7 h11
  have h13 : ¬ p 4 7 := fun t => c2020 h h9 h5 _x23 t h7 h11
  have h14 : ¬ p 0 2 := fun t => c1836 h h5 t h3 h11 h7 _x27
  have h15 : ¬ p 0 7 := fun t => c2018 h t h5 _x23 h1 h11 h7
  have h16 : p 1 7 := Classical.byContradiction (fun t => c331 h h0 h10 h4 t h12 _x15)
  have h17 : p 1 2 := Classical.byContradiction (fun t => c289 h h15 h14 t h4 _x19 h13)
  exact c2434 h h16 h17 h3 h1 _x23 _x27
theorem c6443 (_x6 : p 0 6) (_x13 : p 1 7) (_x9 : p 1 3) (_x14 : ¬ p 2 3) (_x22 : p 3 7) (_x17 : p 2 6) (_x23 : ¬ p 4 5) (_x19 : ¬ p 3 4) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h1 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h2 : p 1 2 := Classical.byContradiction (fun t => c2041 h _x12 t _x14 _x19 _x23 h1)
  have h3 : ¬ p 4 7 := fun t => c2296 h _x9 h2 _x17 h0 t _x22
  have h4 : ¬ p 0 3 := fun t => c658 h _x6 t _x22 _x13 h2 _x17
  have h5 : ¬ p 0 7 := fun t => c666 h t _x6 _x17 h2 _x9 _x22
  have h6 : p 0 1 := Classical.byContradiction (fun t => c1103 h h4 t _x12 h1 _x23 _x19)
  have h7 : p 2 5 := Classical.byContradiction (fun t => c1685 h h5 h4 _x14 t _x23 h3)
  exact c1006 h _x6 h6 _x13 _x27 h7 _x17
theorem c6444 (_x6 : ¬ p 0 6) (_x14 : ¬ p 2 3) (_x23 : ¬ p 4 5) (_x19 : ¬ p 3 4) (_x15 : ¬ p 2 4) (_x26 : ¬ p 5 6) : False := by
  have h0 : p 0 3 := Classical.byContradiction (fun t => c1561 h _x6 t _x14 _x15 _x23 _x26)
  have h1 : p 0 2 := Classical.byContradiction (fun t => c1513 h _x6 t _x14 _x19 _x23 _x26)
  exact c5541 h h0 h1
theorem c6445 (_x14 : ¬ p 2 3) (_x22 : p 3 7) (_x17 : p 2 6) (_x19 : ¬ p 3 4) (_x15 : ¬ p 2 4) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 5 := fun t => c6442 h t _x19 _x15 _x12 _x27
  have h1 : ¬ p 0 4 := fun t => c6418 h t _x15 _x12 _x27
  have h2 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h3 : p 1 2 := Classical.byContradiction (fun t => c2041 h _x12 t _x14 _x19 h0 h2)
  have h4 : p 1 3 := Classical.byContradiction (fun t => c2089 h _x12 t _x14 _x15 h0 h2)
  have h5 : p 0 6 := Classical.byContradiction (fun t => c6444 h t _x14 h0 _x19 _x15 h2)
  have h6 : ¬ p 0 7 := fun t => c666 h t h5 _x17 h3 h4 _x22
  have h7 : ¬ p 1 7 := fun t => c6443 h h5 t h4 _x14 _x22 _x17 h0 _x19 _x12 _x27
  exact c1469 h h6 h1 h0 h2 _x12 h7
theorem c6446 (_x6 : p 0 6) (_x7 : p 0 7) (_x9 : p 1 3) (_x14 : p 2 3) (_x22 : p 3 7) (_x17 : p 2 6) (_x15 : ¬ p 2 4) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 4 := fun t => c6418 h t _x15 _x12 _x27
  have h1 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h2 : ¬ p 0 5 := fun t => c1884 h _x6 t _x27 _x22 _x14 _x17
  have h3 : ¬ p 1 2 := fun t => c666 h _x7 _x6 _x17 t _x9 _x22
  exact c767 h h2 h0 _x15 h3 _x12 h1
theorem c6447 (_x8 : ¬ p 1 2) (_x6 : ¬ p 0 6) (_x10 : ¬ p 1 4) (_x9 : p 1 3) (_x22 : p 3 7) (_x23 : ¬ p 4 5) (_x4 : ¬ p 0 4) (_x15 : ¬ p 2 4) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h1 : p 0 1 := Classical.byContradiction (fun t => c673 h _x6 t _x8 _x15 _x23 h0)
  have h2 : p 0 2 := Classical.byContradiction (fun t => c721 h _x6 t _x8 _x10 _x23 h0)
  have h3 : p 2 5 := Classical.byContradiction (fun t => c757 h _x6 _x4 _x10 _x8 t h0)
  exact c504 h h2 h1 _x9 _x22 _x27 h3
theorem c6448 (_x13 : ¬ p 1 7) (_x9 : p 1 3) (_x14 : p 2 3) (_x22 : p 3 7) (_x17 : p 2 6) (_x23 : ¬ p 4 5) (_x15 : ¬ p 2 4) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 4 := fun t => c6418 h t _x15 _x12 _x27
  have h1 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h2 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h3 : p 0 7 := Classical.byContradiction (fun t => c1469 h t h0 _x23 h2 _x12 _x13)
  have h4 : p 2 7 := Classical.byContradiction (fun t => c2495 h _x13 _x12 h2 _x23 _x15 t)
  have h5 : ¬ p 1 4 := fun t => c2322 h t _x9 _x22 h4 _x17 h1
  have h6 : ¬ p 0 6 := fun t => c6446 h t h3 _x9 _x14 _x22 _x17 _x15 _x12 _x27
  have h7 : p 1 2 := Classical.byContradiction (fun t => c6447 h t h6 h5 _x9 _x22 _x23 h0 _x15 _x27)
  have h8 : ¬ p 4 7 := fun t => c2296 h _x9 h7 _x17 h1 t _x22
  have h9 : p 0 1 := Classical.byContradiction (fun t => c1457 h h6 t _x13 h8 _x23 h2)
  have h10 : p 2 5 := Classical.byContradiction (fun t => c2493 h _x13 _x12 h2 t _x15 h8)
  have h11 : p 0 2 := Classical.byContradiction (fun t => c943 h h6 t _x15 h8 _x13 _x12)
  exact c504 h h11 h9 _x9 _x22 _x27 h10
end A5.SixCert
