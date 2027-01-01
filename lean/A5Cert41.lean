import A5Cert40
namespace A5.SixCert
variable {p : I → I → Prop} (h : NoHex p)
include h
theorem c8283 (_x1 : p 0 1) (_x12 : p 1 6) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 2 7 := fun t => c8238 h t _x12 _x11 _x15
  have h2 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h3 : p 0 3 := Classical.byContradiction (fun t => c8258 h t _x1 _x12 _x11 _x15)
  have h4 : ¬ p 0 2 := fun t => c5541 h h3 t
  have h5 : p 4 6 := Classical.byContradiction (fun t => c8277 h t _x1 _x12 _x11 _x15)
  have h6 : ¬ p 2 5 := fun t => c698 h h2 _x1 _x11 t _x15 h5
  have h7 : ¬ p 3 4 := fun t => c8279 h t _x1 _x12 _x11 _x15
  have h8 : p 4 7 := Classical.byContradiction (fun t => c8281 h t _x1 _x12 _x11 _x15)
  have h9 : ¬ p 3 7 := fun t => c1312 h h3 _x1 _x12 h5 h8 t
  have h10 : p 0 4 := Classical.byContradiction (fun t => c1665 h t h4 h6 h0 h9 h7)
  have h11 : ¬ p 0 5 := fun t => c8282 h t _x1 _x12 _x11 _x15
  have h12 : ¬ p 2 6 := fun t => c8269 h t h11 h8 _x1 _x12 _x11 _x15
  have h13 : p 4 5 := Classical.byContradiction (fun t => c1669 h h11 h4 h1 h9 h7 t)
  have h14 : p 3 6 := Classical.byContradiction (fun t => c1835 h h11 h4 h12 t h9 h0)
  exact c1136 h h10 h3 h14 _x12 _x11 h13
theorem c8284 (_x4 : p 0 4) (_x3 : p 0 3) (_x25 : p 4 7) (_x19 : ¬ p 3 4) (_x24 : p 4 6) (_x12 : p 1 6) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h2 : ¬ p 0 1 := fun t => c8283 h t _x12 _x11 _x15
  have h3 : ¬ p 2 7 := fun t => c8238 h t _x12 _x11 _x15
  have h4 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h5 : ¬ p 3 5 := fun t => c1128 h _x4 _x3 t _x11 _x12 _x24
  have h6 : p 1 3 := Classical.byContradiction (fun t => c499 h h1 h2 t h5 h0 h3)
  have h7 : ¬ p 4 5 := fun t => c1110 h h4 _x3 h6 _x11 t _x24
  have h8 : ¬ p 2 3 := fun t => c236 h h4 _x4 _x15 t h6 _x12
  have h9 : ¬ p 0 7 := fun t => c1322 h t _x3 h6 _x12 _x24 _x25
  exact c1633 h h9 h1 h8 _x19 h7 h0
theorem c8285 (_x3 : p 0 3) (_x25 : p 4 7) (_x19 : ¬ p 3 4) (_x24 : p 4 6) (_x12 : p 1 6) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 2 7 := fun t => c8238 h t _x12 _x11 _x15
  have h2 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h3 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h4 : ¬ p 0 4 := fun t => c8284 h t _x3 _x25 _x19 _x24 _x12 _x11 _x15
  have h5 : p 3 5 := Classical.byContradiction (fun t => c1677 h h4 h3 h1 h0 t _x19)
  have h6 : ¬ p 3 7 := fun t => c2544 h _x12 _x11 h5 t _x25 _x24
  have h7 : ¬ p 2 5 := fun t => c1582 h h2 _x3 h5 t _x15 _x24
  exact c1665 h h4 h3 h7 h0 h6 _x19
theorem c8286 (_x2 : ¬ p 0 2) (_x4 : ¬ p 0 4) (_x25 : p 4 7) (_x19 : ¬ p 3 4) (_x24 : p 4 6) (_x12 : p 1 6) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 0 3 := fun t => c8285 h t _x25 _x19 _x24 _x12 _x11 _x15
  have h2 : ¬ p 0 1 := fun t => c8283 h t _x12 _x11 _x15
  have h3 : ¬ p 2 7 := fun t => c8238 h t _x12 _x11 _x15
  have h4 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h5 : p 4 5 := Classical.byContradiction (fun t => c1679 h h1 _x2 h3 h0 t _x19)
  have h6 : p 3 5 := Classical.byContradiction (fun t => c1677 h _x4 _x2 h3 h0 t _x19)
  have h7 : ¬ p 0 7 := fun t => c1504 h t h4 _x12 _x11 h5 _x25
  have h8 : ¬ p 3 7 := fun t => c2544 h _x12 _x11 h6 t _x25 _x24
  have h9 : ¬ p 2 3 := fun t => c2154 h _x12 _x11 h6 t _x15 _x24
  have h10 : p 2 5 := Classical.byContradiction (fun t => c1725 h h7 _x4 _x19 h9 t h0)
  have h11 : p 1 4 := Classical.byContradiction (fun t => c271 h _x2 h2 t _x19 h8 h3)
  have h12 : p 0 5 := Classical.byContradiction (fun t => c1727 h t _x4 _x19 h9 h3 h0)
  exact c788 h h4 h12 h10 _x15 h11 _x12
theorem c8287 (_x2 : p 0 2) (_x3 : ¬ p 0 3) (_x25 : p 4 7) (_x19 : ¬ p 3 4) (_x12 : p 1 6) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 0 1 := fun t => c8283 h t _x12 _x11 _x15
  have h2 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h3 : ¬ p 4 5 := fun t => c738 h h2 _x2 _x15 t _x11 _x12
  have h4 : ¬ p 1 7 := fun t => c944 h h2 _x2 _x15 _x25 t _x12
  exact c1223 h _x3 h1 h4 h0 h3 _x19
theorem c8288 (_x13 : ¬ p 1 7) (_x16 : ¬ p 2 5) (_x4 : p 0 4) (_x23 : p 4 5) (_x2 : ¬ p 0 2) (_x3 : ¬ p 0 3) (_x1 : ¬ p 0 1) (_x18 : ¬ p 2 7) (_x12 : p 1 6) (_x6 : p 0 6) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 3 5 := Classical.byContradiction (fun t => c519 h _x3 _x1 _x13 _x18 _x16 t)
  have h2 : p 1 3 := Classical.byContradiction (fun t => c555 h _x3 _x2 _x16 h0 _x13 t)
  exact c1160 h _x6 _x4 _x23 h1 h2 _x12
theorem c8289 (_x25 : p 4 7) (_x19 : ¬ p 3 4) (_x24 : p 4 6) (_x12 : p 1 6) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 0 1 := fun t => c8283 h t _x12 _x11 _x15
  have h2 : ¬ p 2 7 := fun t => c8238 h t _x12 _x11 _x15
  have h3 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h4 : ¬ p 0 3 := fun t => c8285 h t _x25 _x19 _x24 _x12 _x11 _x15
  have h5 : ¬ p 0 2 := fun t => c8287 h t h4 _x25 _x19 _x12 _x11 _x15
  have h6 : p 4 5 := Classical.byContradiction (fun t => c1679 h h4 h5 h2 h0 t _x19)
  have h7 : p 0 4 := Classical.byContradiction (fun t => c8286 h h5 t _x25 _x19 _x24 _x12 _x11 _x15)
  have h8 : ¬ p 0 7 := fun t => c1504 h t h3 _x12 _x11 h6 _x25
  have h9 : ¬ p 2 5 := fun t => c770 h h3 h7 _x15 t _x11 _x12
  have h10 : p 1 7 := Classical.byContradiction (fun t => c8288 h t h9 h7 h6 h5 h4 h1 h2 _x12 h3)
  have h11 : ¬ p 5 6 := fun t => c1480 h h3 h7 _x25 h10 _x11 t
  have h12 : p 3 6 := Classical.byContradiction (fun t => c1847 h h4 h5 h2 h0 h11 t)
  have h13 : ¬ p 2 3 := fun t => c2158 h _x12 _x11 h6 _x15 t h12
  have h14 : ¬ p 1 3 := fun t => c1354 h h3 h7 _x25 h10 t h12
  exact c493 h h8 h1 h14 h13 h9 h0
theorem c8290 (_x3 : ¬ p 0 3) (_x19 : ¬ p 3 4) (_x24 : p 4 6) (_x12 : p 1 6) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 4 7 := fun t => c8289 h t _x19 _x24 _x12 _x11 _x15
  have h2 : ¬ p 0 1 := fun t => c8283 h t _x12 _x11 _x15
  have h3 : ¬ p 2 7 := fun t => c8238 h t _x12 _x11 _x15
  have h4 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h5 : p 1 2 := Classical.byContradiction (fun t => c251 h _x3 h2 t h3 h1 _x19)
  have h6 : ¬ p 0 5 := fun t => c782 h h4 t _x11 h5 _x15 _x24
  have h7 : p 1 3 := Classical.byContradiction (fun t => c1179 h h6 h2 t _x19 h1 h0)
  have h8 : p 2 5 := Classical.byContradiction (fun t => c1699 h h6 _x3 _x19 h1 h3 t)
  have h9 : ¬ p 3 6 := fun t => c2122 h _x11 h7 t _x24 _x15 h8
  have h10 : ¬ p 0 4 := fun t => c770 h h4 t _x15 h8 _x11 _x12
  have h11 : ¬ p 3 5 := fun t => c2110 h _x12 h7 t h8 _x15 _x24
  have h12 : p 5 6 := Classical.byContradiction (fun t => c1983 h h10 _x3 h9 t h0 h1)
  have h13 : p 2 3 := Classical.byContradiction (fun t => c1737 h h6 h10 h1 h3 t h11)
  have h14 : p 0 2 := Classical.byContradiction (fun t => c1677 h h10 t h3 h0 h11 _x19)
  exact c422 h h4 h14 h13 h7 _x11 h12
theorem c8291 (_x19 : ¬ p 3 4) (_x24 : p 4 6) (_x12 : p 1 6) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 0 1 := fun t => c8283 h t _x12 _x11 _x15
  have h2 : ¬ p 2 7 := fun t => c8238 h t _x12 _x11 _x15
  have h3 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h4 : ¬ p 4 7 := fun t => c8289 h t _x19 _x24 _x12 _x11 _x15
  have h5 : p 0 3 := Classical.byContradiction (fun t => c8290 h t _x19 _x24 _x12 _x11 _x15)
  have h6 : ¬ p 0 2 := fun t => c5541 h h5 t
  have h7 : p 1 3 := Classical.byContradiction (fun t => c259 h h6 h1 t _x19 h4 h2)
  have h8 : ¬ p 4 5 := fun t => c1110 h h3 h5 h7 _x11 t _x24
  have h9 : ¬ p 1 2 := fun t => c206 h h3 h5 h7 t _x15 _x24
  have h10 : p 1 4 := Classical.byContradiction (fun t => c811 h h6 h1 t h8 h0 h2)
  have h11 : p 0 5 := Classical.byContradiction (fun t => c801 h t h1 h9 h2 h4 h8)
  have h12 : ¬ p 2 3 := fun t => c218 h h3 h5 t _x15 h10 _x12
  have h13 : ¬ p 2 6 := fun t => c784 h h3 h11 _x11 h10 _x15 t
  have h14 : ¬ p 5 6 := fun t => c1108 h h11 h5 h7 h10 _x24 t
  exact c2571 h h13 h12 _x19 h4 h0 h14
theorem c8292 (_x3 : p 0 3) (_x25 : ¬ p 4 7) (_x24 : p 4 6) (_x12 : p 1 6) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : p 3 4 := Classical.byContradiction (fun t => c8291 h t _x24 _x12 _x11 _x15)
  have h1 : ¬ p 0 1 := fun t => c8283 h t _x12 _x11 _x15
  have h2 : ¬ p 2 7 := fun t => c8238 h t _x12 _x11 _x15
  have h3 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h4 : ¬ p 1 2 := fun t => c224 h h3 _x3 h0 _x15 t _x12
  have h5 : ¬ p 4 5 := fun t => c1122 h h3 _x3 h0 t _x11 _x12
  have h6 : ¬ p 0 5 := fun t => c1124 h t _x3 h0 _x24 _x12 _x11
  exact c801 h h6 h1 h4 h2 _x25 h5
theorem c8293 (_x8 : ¬ p 1 2) (_x5 : ¬ p 0 5) (_x25 : ¬ p 4 7) (_x24 : p 4 6) (_x12 : p 1 6) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 0 3 := fun t => c8292 h t _x25 _x24 _x12 _x11 _x15
  have h2 : p 3 4 := Classical.byContradiction (fun t => c8291 h t _x24 _x12 _x11 _x15)
  have h3 : ¬ p 0 1 := fun t => c8283 h t _x12 _x11 _x15
  have h4 : ¬ p 2 7 := fun t => c8238 h t _x12 _x11 _x15
  have h5 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h6 : p 1 3 := Classical.byContradiction (fun t => c567 h _x5 h1 t _x8 h4 h0)
  have h7 : p 3 5 := Classical.byContradiction (fun t => c491 h h1 h3 _x8 h4 h0 t)
  have h8 : ¬ p 0 4 := fun t => c1154 h h5 t h2 h7 _x11 _x12
  have h9 : ¬ p 2 5 := fun t => c2110 h _x12 h6 h7 t _x15 _x24
  exact c799 h h8 h3 _x8 h9 h0 _x25
theorem c8294 (_x16 : ¬ p 2 5) (_x4 : ¬ p 0 4) (_x25 : ¬ p 4 7) (_x24 : p 4 6) (_x12 : p 1 6) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 0 3 := fun t => c8292 h t _x25 _x24 _x12 _x11 _x15
  have h2 : ¬ p 2 7 := fun t => c8238 h t _x12 _x11 _x15
  have h3 : p 3 5 := Classical.byContradiction (fun t => c1703 h _x4 h1 t _x16 h2 _x25)
  have h4 : p 2 3 := Classical.byContradiction (fun t => c1687 h _x4 h1 t _x16 h0 _x25)
  exact c2154 h _x12 _x11 h3 h4 _x15 _x24
theorem c8295 (_x4 : ¬ p 0 4) (_x9 : p 1 3) (_x5 : ¬ p 0 5) (_x25 : ¬ p 4 7) (_x24 : p 4 6) (_x12 : p 1 6) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : p 3 4 := Classical.byContradiction (fun t => c8291 h t _x24 _x12 _x11 _x15)
  have h1 : ¬ p 2 7 := fun t => c8238 h t _x12 _x11 _x15
  have h2 : p 2 5 := Classical.byContradiction (fun t => c8294 h t _x4 _x25 _x24 _x12 _x11 _x15)
  have h3 : ¬ p 2 3 := fun t => c2150 h _x12 _x11 h2 t h0 _x24
  have h4 : ¬ p 3 5 := fun t => c2110 h _x12 _x9 t h2 _x15 _x24
  exact c1737 h _x5 _x4 _x25 h1 h3 h4
theorem c8296 (_x9 : p 1 3) (_x5 : ¬ p 0 5) (_x25 : ¬ p 4 7) (_x24 : p 4 6) (_x12 : p 1 6) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 1 2 := Classical.byContradiction (fun t => c8293 h t _x5 _x25 _x24 _x12 _x11 _x15)
  have h2 : ¬ p 0 3 := fun t => c8292 h t _x25 _x24 _x12 _x11 _x15
  have h3 : p 3 4 := Classical.byContradiction (fun t => c8291 h t _x24 _x12 _x11 _x15)
  have h4 : ¬ p 2 7 := fun t => c8238 h t _x12 _x11 _x15
  have h5 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h6 : p 0 4 := Classical.byContradiction (fun t => c8295 h t _x9 _x5 _x25 _x24 _x12 _x11 _x15)
  have h7 : ¬ p 2 6 := fun t => c238 h h5 h6 h3 _x9 h1 t
  have h8 : ¬ p 3 6 := fun t => c234 h h5 h6 _x15 h1 _x9 t
  exact c1859 h _x5 h2 h8 h7 h4 h0
theorem c8297 (_x5 : ¬ p 0 5) (_x25 : ¬ p 4 7) (_x24 : p 4 6) (_x12 : p 1 6) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 0 3 := fun t => c8292 h t _x25 _x24 _x12 _x11 _x15
  have h2 : p 3 4 := Classical.byContradiction (fun t => c8291 h t _x24 _x12 _x11 _x15)
  have h3 : ¬ p 0 1 := fun t => c8283 h t _x12 _x11 _x15
  have h4 : ¬ p 2 7 := fun t => c8238 h t _x12 _x11 _x15
  have h5 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h6 : ¬ p 1 3 := fun t => c8296 h t _x5 _x25 _x24 _x12 _x11 _x15
  have h7 : p 1 4 := Classical.byContradiction (fun t => c1227 h _x5 h1 h6 t _x25 h0)
  have h8 : p 2 3 := Classical.byContradiction (fun t => c495 h _x5 h3 h6 t h4 h0)
  have h9 : ¬ p 3 5 := fun t => c2154 h _x12 _x11 t h8 _x15 _x24
  have h10 : ¬ p 0 2 := fun t => c186 h h5 t h8 h2 h7 _x12
  exact c499 h h10 h3 h6 h9 h0 h4
theorem c8298 (_x25 : ¬ p 4 7) (_x24 : p 4 6) (_x12 : p 1 6) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 3 4 := Classical.byContradiction (fun t => c8291 h t _x24 _x12 _x11 _x15)
  have h2 : ¬ p 0 1 := fun t => c8283 h t _x12 _x11 _x15
  have h3 : ¬ p 2 7 := fun t => c8238 h t _x12 _x11 _x15
  have h4 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h5 : ¬ p 0 3 := fun t => c8292 h t _x25 _x24 _x12 _x11 _x15
  have h6 : p 0 5 := Classical.byContradiction (fun t => c8297 h t _x25 _x24 _x12 _x11 _x15)
  have h7 : ¬ p 0 2 := fun t => c740 h h6 t _x15 _x24 _x12 _x11
  have h8 : ¬ p 1 3 := fun t => c1166 h h4 h6 _x11 t h1 _x24
  have h9 : p 1 4 := Classical.byContradiction (fun t => c323 h h5 h7 h3 _x25 t h8)
  have h10 : p 3 5 := Classical.byContradiction (fun t => c499 h h7 h2 h8 t h0 h3)
  exact c1172 h h4 h6 h10 h1 h9 _x12
theorem c8299 (_x5 : p 0 5) (_x24 : p 4 6) (_x12 : p 1 6) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 4 7 := Classical.byContradiction (fun t => c8298 h t _x24 _x12 _x11 _x15)
  have h2 : p 3 4 := Classical.byContradiction (fun t => c8291 h t _x24 _x12 _x11 _x15)
  have h3 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h4 : ¬ p 1 7 := fun t => c1488 h h3 _x5 _x11 t h1 _x24
  have h5 : ¬ p 0 2 := fun t => c740 h _x5 t _x15 _x24 _x12 _x11
  have h6 : ¬ p 0 3 := fun t => c1124 h _x5 t h2 _x24 _x12 _x11
  have h7 : ¬ p 1 3 := fun t => c1166 h h3 _x5 _x11 t h2 _x24
  have h8 : ¬ p 1 2 := fun t => c782 h h3 _x5 _x11 t _x15 _x24
  have h9 : p 2 5 := Classical.byContradiction (fun t => c555 h h6 h5 t h0 h4 h7)
  have h10 : p 3 5 := Classical.byContradiction (fun t => c539 h h6 h5 h8 h4 h0 t)
  have h11 : ¬ p 0 4 := fun t => c770 h h3 t _x15 h9 _x11 _x12
  have h12 : ¬ p 1 4 := fun t => c788 h h3 _x5 h9 _x15 t _x12
  have h13 : ¬ p 3 6 := fun t => c2152 h _x12 _x11 h9 _x15 h2 t
  have h14 : ¬ p 2 6 := fun t => c2156 h _x12 _x11 h10 h2 _x15 t
  exact c201 h h11 h5 h14 h13 h7 h12
theorem c8300 (_x9 : ¬ p 1 3) (_x24 : p 4 6) (_x12 : p 1 6) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 0 5 := fun t => c8299 h t _x24 _x12 _x11 _x15
  have h2 : p 4 7 := Classical.byContradiction (fun t => c8298 h t _x24 _x12 _x11 _x15)
  have h3 : p 3 4 := Classical.byContradiction (fun t => c8291 h t _x24 _x12 _x11 _x15)
  have h4 : ¬ p 0 1 := fun t => c8283 h t _x12 _x11 _x15
  have h5 : ¬ p 2 7 := fun t => c8238 h t _x12 _x11 _x15
  have h6 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h7 : p 2 3 := Classical.byContradiction (fun t => c495 h h1 h4 _x9 t h5 h0)
  have h8 : ¬ p 3 5 := fun t => c2154 h _x12 _x11 t h7 _x15 _x24
  have h9 : ¬ p 2 5 := fun t => c2150 h _x12 _x11 t h7 h3 _x24
  have h10 : p 0 2 := Classical.byContradiction (fun t => c499 h t h4 _x9 h8 h0 h5)
  have h11 : p 3 7 := Classical.byContradiction (fun t => c501 h h1 h4 _x9 t h5 h9)
  exact c1756 h h6 h10 h7 h11 h2 _x24
theorem c8301 (_x22 : p 3 7) (_x26 : ¬ p 5 6) (_x14 : p 2 3) (_x7 : ¬ p 0 7) (_x9 : p 1 3) (_x25 : p 4 7) (_x24 : p 4 6) (_x1 : ¬ p 0 1) (_x12 : p 1 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 1 2 := fun t => c2284 h _x12 t _x14 _x22 _x25 _x24
  have h2 : ¬ p 2 6 := fun t => c2324 h _x12 _x9 _x22 _x25 _x15 t
  exact c985 h _x7 _x1 h1 h2 _x26 h0
theorem c8302 (_x14 : p 2 3) (_x20 : ¬ p 3 5) (_x24 : p 4 6) (_x12 : p 1 6) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : p 3 4 := Classical.byContradiction (fun t => c8291 h t _x24 _x12 _x11 _x15)
  have h1 : p 4 7 := Classical.byContradiction (fun t => c8298 h t _x24 _x12 _x11 _x15)
  have h2 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h3 : p 1 3 := Classical.byContradiction (fun t => c8300 h t _x24 _x12 _x11 _x15)
  have h4 : ¬ p 0 7 := fun t => c1358 h t h2 _x12 h3 h0 h1
  have h5 : ¬ p 0 2 := fun t => c194 h h2 t _x15 h0 h3 _x12
  have h6 : ¬ p 0 5 := fun t => c8299 h t _x24 _x12 _x11 _x15
  have h7 : ¬ p 0 1 := fun t => c8283 h t _x12 _x11 _x15
  have h8 : ¬ p 2 7 := fun t => c8238 h t _x12 _x11 _x15
  have h9 : ¬ p 5 6 := fun t => c2092 h _x11 h3 _x14 _x15 _x24 t
  have h10 : ¬ p 0 4 := fun t => c236 h h2 t _x15 _x14 h3 _x12
  have h11 : ¬ p 3 7 := fun t => c8301 h t h9 _x14 h4 h3 h1 _x24 h7 _x12 _x15
  have h12 : p 1 2 := Classical.byContradiction (fun t => c489 h h6 h7 t h8 h11 _x20)
  have h13 : p 4 5 := Classical.byContradiction (fun t => c1671 h h10 h5 h8 h11 _x20 t)
  have h14 : p 3 6 := Classical.byContradiction (fun t => c1843 h h6 h5 h8 h11 t h9)
  have h15 : p 2 6 := Classical.byContradiction (fun t => c1837 h h4 h5 t h9 _x20 h11)
  exact c2078 h _x11 h12 h15 h14 h0 h13
theorem c8303 (_x17 : p 2 6) (_x13 : p 1 7) (_x14 : ¬ p 2 3) (_x7 : ¬ p 0 7) (_x2 : ¬ p 0 2) (_x9 : p 1 3) (_x25 : p 4 7) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 5 6 := fun t => c2478 h _x13 _x11 t _x17 _x15 _x25
  have h2 : ¬ p 3 6 := fun t => c2314 h _x13 _x9 t _x17 _x15 _x25
  exact c1825 h _x7 _x2 _x14 h2 h1 h0
theorem c8304 (_x20 : ¬ p 3 5) (_x24 : p 4 6) (_x12 : p 1 6) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 3 4 := Classical.byContradiction (fun t => c8291 h t _x24 _x12 _x11 _x15)
  have h2 : p 4 7 := Classical.byContradiction (fun t => c8298 h t _x24 _x12 _x11 _x15)
  have h3 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h4 : p 1 3 := Classical.byContradiction (fun t => c8300 h t _x24 _x12 _x11 _x15)
  have h5 : ¬ p 0 7 := fun t => c1358 h t h3 _x12 h4 h1 h2
  have h6 : ¬ p 0 2 := fun t => c194 h h3 t _x15 h1 h4 _x12
  have h7 : ¬ p 0 5 := fun t => c8299 h t _x24 _x12 _x11 _x15
  have h8 : ¬ p 0 1 := fun t => c8283 h t _x12 _x11 _x15
  have h9 : ¬ p 2 7 := fun t => c8238 h t _x12 _x11 _x15
  have h10 : ¬ p 2 3 := fun t => c8302 h t _x20 _x24 _x12 _x11 _x15
  have h11 : p 1 7 := Classical.byContradiction (fun t => c527 h h6 h8 t h0 _x20 h10)
  have h12 : p 1 2 := Classical.byContradiction (fun t => c481 h h5 h8 t h10 _x20 h0)
  have h13 : ¬ p 0 3 := fun t => c1328 h h3 t h1 h2 h11 _x12
  have h14 : ¬ p 2 6 := fun t => c8303 h t h11 h10 h5 h6 h4 h2 _x11 _x15
  have h15 : p 3 6 := Classical.byContradiction (fun t => c1859 h h7 h13 t h14 h9 h0)
  have h16 : p 5 6 := Classical.byContradiction (fun t => c1853 h h5 h13 _x20 t h14 h9)
  exact c2056 h _x11 h12 _x15 h1 h15 h16
theorem c8305 (_x24 : p 4 6) (_x12 : p 1 6) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 0 1 := fun t => c8283 h t _x12 _x11 _x15
  have h2 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h3 : p 3 4 := Classical.byContradiction (fun t => c8291 h t _x24 _x12 _x11 _x15)
  have h4 : p 4 7 := Classical.byContradiction (fun t => c8298 h t _x24 _x12 _x11 _x15)
  have h5 : ¬ p 0 5 := fun t => c8299 h t _x24 _x12 _x11 _x15
  have h6 : p 1 3 := Classical.byContradiction (fun t => c8300 h t _x24 _x12 _x11 _x15)
  have h7 : ¬ p 0 2 := fun t => c194 h h2 t _x15 h3 h6 _x12
  have h8 : p 3 5 := Classical.byContradiction (fun t => c8304 h t _x24 _x12 _x11 _x15)
  have h9 : ¬ p 3 7 := fun t => c2544 h _x12 _x11 h8 t h4 _x24
  have h10 : ¬ p 0 4 := fun t => c1154 h h2 t h3 h8 _x11 _x12
  have h11 : ¬ p 2 6 := fun t => c2156 h _x12 _x11 h8 h3 _x15 t
  have h12 : ¬ p 2 3 := fun t => c2154 h _x12 _x11 h8 t _x15 _x24
  have h13 : p 1 2 := Classical.byContradiction (fun t => c483 h h5 h1 t h12 h9 h0)
  have h14 : p 4 5 := Classical.byContradiction (fun t => c1643 h h10 h7 h12 h9 h0 t)
  have h15 : p 3 6 := Classical.byContradiction (fun t => c1835 h h5 h7 h11 t h9 h0)
  exact c2058 h _x12 h13 _x15 h14 h8 h15
theorem c8306 (_x17 : ¬ p 2 6) (_x7 : ¬ p 0 7) (_x2 : ¬ p 0 2) (_x9 : p 1 3) (_x19 : p 3 4) (_x24 : ¬ p 4 6) (_x18 : ¬ p 2 7) (_x12 : p 1 6) (_x11 : p 1 5) (_x6 : p 0 6) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 4 5 := Classical.byContradiction (fun t => c1905 h _x7 _x2 _x17 _x24 t h0)
  have h2 : ¬ p 0 3 := fun t => c1122 h _x6 t _x19 h1 _x11 _x12
  have h3 : ¬ p 0 5 := fun t => c1176 h _x6 t h1 _x19 _x9 _x12
  have h4 : p 3 6 := Classical.byContradiction (fun t => c1859 h h3 h2 t _x17 _x18 h0)
  have h5 : p 0 4 := Classical.byContradiction (fun t => c1931 h h3 t _x24 _x17 _x18 h0)
  exact c1158 h _x6 h5 h1 _x11 _x9 h4
theorem c8307 (_x14 : ¬ p 2 3) (_x20 : ¬ p 3 5) (_x17 : p 2 6) (_x7 : ¬ p 0 7) (_x2 : ¬ p 0 2) (_x9 : p 1 3) (_x25 : p 4 7) (_x1 : ¬ p 0 1) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 1 7 := fun t => c8303 h _x17 t _x14 _x7 _x2 _x9 _x25 _x11 _x15
  exact c527 h _x2 _x1 h1 h0 _x20 _x14
theorem c8308 (_x9 : p 1 3) (_x19 : p 3 4) (_x25 : p 4 7) (_x12 : p 1 6) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 4 6 := fun t => c8305 h t _x12 _x11 _x15
  have h2 : ¬ p 0 1 := fun t => c8283 h t _x12 _x11 _x15
  have h3 : ¬ p 2 7 := fun t => c8238 h t _x12 _x11 _x15
  have h4 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h5 : ¬ p 0 2 := fun t => c194 h h4 t _x15 _x19 _x9 _x12
  have h6 : ¬ p 0 7 := fun t => c1358 h t h4 _x12 _x9 _x19 _x25
  have h7 : p 2 6 := Classical.byContradiction (fun t => c8306 h t h6 h5 _x9 _x19 h1 h3 _x12 _x11 h4)
  have h8 : ¬ p 3 5 := fun t => c2156 h _x12 _x11 t _x19 _x15 h7
  have h9 : ¬ p 5 6 := fun t => c2104 h _x11 _x9 _x19 _x15 h7 t
  have h10 : p 2 3 := Classical.byContradiction (fun t => c8307 h t h8 h7 h6 h5 _x9 _x25 h2 _x11 _x15)
  have h11 : p 0 4 := Classical.byContradiction (fun t => c1919 h t h5 h3 h0 h9 h1)
  exact c236 h h4 h11 _x15 h10 _x9 _x12
theorem c8309 (_x20 : ¬ p 3 5) (_x19 : p 3 4) (_x25 : p 4 7) (_x12 : p 1 6) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 1 3 := fun t => c8308 h t _x19 _x25 _x12 _x11 _x15
  have h2 : ¬ p 4 6 := fun t => c8305 h t _x12 _x11 _x15
  have h3 : ¬ p 0 1 := fun t => c8283 h t _x12 _x11 _x15
  have h4 : ¬ p 2 7 := fun t => c8238 h t _x12 _x11 _x15
  have h5 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h6 : p 0 2 := Classical.byContradiction (fun t => c499 h t h3 h1 _x20 h0 h4)
  have h7 : ¬ p 0 3 := fun t => c5541 h t h6
  have h8 : ¬ p 4 5 := fun t => c738 h h5 h6 _x15 t _x11 _x12
  have h9 : ¬ p 1 7 := fun t => c944 h h5 h6 _x15 _x25 t _x12
  have h10 : p 3 6 := Classical.byContradiction (fun t => c2505 h h9 h1 t h2 h8 h0)
  have h11 : p 2 5 := Classical.byContradiction (fun t => c519 h h7 h3 h9 h4 t _x20)
  exact c2152 h _x12 _x11 h11 _x15 _x19 h10
theorem c8310 (_x19 : p 3 4) (_x25 : p 4 7) (_x12 : p 1 6) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 4 6 := fun t => c8305 h t _x12 _x11 _x15
  have h1 : ¬ p 0 1 := fun t => c8283 h t _x12 _x11 _x15
  have h2 : ¬ p 2 7 := fun t => c8238 h t _x12 _x11 _x15
  have h3 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h4 : ¬ p 1 3 := fun t => c8308 h t _x19 _x25 _x12 _x11 _x15
  have h5 : p 3 5 := Classical.byContradiction (fun t => c8309 h t _x19 _x25 _x12 _x11 _x15)
  have h6 : ¬ p 0 4 := fun t => c1154 h h3 t _x19 h5 _x11 _x12
  have h7 : ¬ p 2 6 := fun t => c2156 h _x12 _x11 h5 _x19 _x15 t
  have h8 : p 1 7 := Classical.byContradiction (fun t => c931 h h6 h1 t h2 h7 h0)
  have h9 : p 2 3 := Classical.byContradiction (fun t => c135 h h6 h1 h4 t h7 h0)
  exact c2274 h h8 _x11 h5 h9 _x15 _x25
theorem c8311 (_x17 : ¬ p 2 6) (_x9 : ¬ p 1 3) (_x19 : ¬ p 3 4) (_x25 : p 4 7) (_x24 : ¬ p 4 6) (_x1 : ¬ p 0 1) (_x18 : ¬ p 2 7) (_x12 : p 1 6) (_x15 : p 2 4) : False := by
  have h0 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h1 : p 0 2 := Classical.byContradiction (fun t => c139 h t _x1 _x9 _x19 _x24 _x17)
  have h2 : p 1 7 := Classical.byContradiction (fun t => c2309 h t _x9 _x19 _x24 _x17 _x18)
  exact c944 h h0 h1 _x15 _x25 h2 _x12
theorem c8312 (_x13 : p 1 7) (_x9 : ¬ p 1 3) (_x25 : p 4 7) (_x12 : p 1 6) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 2 7 := fun t => c8238 h t _x12 _x11 _x15
  have h2 : ¬ p 0 1 := fun t => c8283 h t _x12 _x11 _x15
  have h3 : ¬ p 4 6 := fun t => c8305 h t _x12 _x11 _x15
  have h4 : ¬ p 3 4 := fun t => c8310 h t _x25 _x12 _x11 _x15
  have h5 : p 2 6 := Classical.byContradiction (fun t => c8311 h t _x9 h4 _x25 h3 h2 h1 _x12 _x15)
  have h6 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h7 : ¬ p 0 2 := fun t => c944 h h6 t _x15 _x25 _x13 _x12
  have h8 : ¬ p 5 6 := fun t => c2478 h _x13 _x11 t h5 _x15 _x25
  have h9 : p 3 5 := Classical.byContradiction (fun t => c499 h h7 h2 _x9 t h0 h1)
  have h10 : p 2 3 := Classical.byContradiction (fun t => c2569 h h1 t h4 h3 h8 h0)
  exact c2274 h _x13 _x11 h9 h10 _x15 _x25
theorem c8313 (_x2 : ¬ p 0 2) (_x9 : ¬ p 1 3) (_x25 : p 4 7) (_x12 : p 1 6) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 4 6 := fun t => c8305 h t _x12 _x11 _x15
  have h2 : ¬ p 3 4 := fun t => c8310 h t _x25 _x12 _x11 _x15
  have h3 : ¬ p 1 7 := fun t => c8312 h t _x9 _x25 _x12 _x11 _x15
  have h4 : p 5 6 := Classical.byContradiction (fun t => c2497 h h3 _x9 h2 h1 t h0)
  have h5 : ¬ p 2 7 := fun t => c8238 h t _x12 _x11 _x15
  have h6 : ¬ p 0 1 := fun t => c8283 h t _x12 _x11 _x15
  have h7 : p 2 6 := Classical.byContradiction (fun t => c8311 h t _x9 h2 _x25 h1 h6 h5 _x12 _x15)
  have h8 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h9 : p 3 5 := Classical.byContradiction (fun t => c499 h _x2 h6 _x9 t h0 h5)
  have h10 : p 0 4 := Classical.byContradiction (fun t => c317 h t _x2 h5 h3 _x9 h2)
  have h11 : ¬ p 3 7 := fun t => c2608 h h7 _x15 _x25 t h9 h4
  have h12 : ¬ p 2 5 := fun t => c770 h h8 h10 _x15 t _x11 _x12
  exact c503 h _x2 h6 _x9 h11 h0 h12
theorem c8314 (_x2 : p 0 2) (_x25 : p 4 7) (_x12 : p 1 6) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 3 4 := fun t => c8310 h t _x25 _x12 _x11 _x15
  have h1 : ¬ p 0 3 := fun t => c5541 h t _x2
  exact c8287 h _x2 h1 _x25 h0 _x12 _x11 _x15
theorem c8315 (_x3 : ¬ p 0 3) (_x25 : p 4 7) (_x12 : p 1 6) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 0 2 := fun t => c8314 h t _x25 _x12 _x11 _x15
  have h2 : p 1 3 := Classical.byContradiction (fun t => c8313 h h1 t _x25 _x12 _x11 _x15)
  have h3 : ¬ p 3 4 := fun t => c8310 h t _x25 _x12 _x11 _x15
  have h4 : ¬ p 4 6 := fun t => c8305 h t _x12 _x11 _x15
  have h5 : ¬ p 0 1 := fun t => c8283 h t _x12 _x11 _x15
  have h6 : ¬ p 2 7 := fun t => c8238 h t _x12 _x11 _x15
  have h7 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h8 : p 4 5 := Classical.byContradiction (fun t => c1679 h _x3 h1 h6 h0 t h3)
  have h9 : ¬ p 0 7 := fun t => c1504 h t h7 _x12 _x11 h8 _x25
  have h10 : p 5 6 := Classical.byContradiction (fun t => c1969 h h9 _x3 h3 h4 t h0)
  have h11 : p 2 6 := Classical.byContradiction (fun t => c1781 h h9 _x3 h3 h4 t h6)
  have h12 : ¬ p 1 7 := fun t => c2478 h t _x11 h10 h11 _x15 _x25
  have h13 : ¬ p 2 3 := fun t => c2090 h _x12 h2 t _x15 h8 h10
  have h14 : ¬ p 3 5 := fun t => c2114 h _x12 h2 t h8 _x15 h11
  exact c527 h h1 h5 h12 h0 h14 h13
theorem c8316 (_x17 : p 2 6) (_x3 : p 0 3) (_x9 : p 1 3) (_x2 : ¬ p 0 2) (_x19 : ¬ p 3 4) (_x25 : p 4 7) (_x1 : ¬ p 0 1) (_x18 : ¬ p 2 7) (_x12 : p 1 6) (_x15 : p 2 4) : False := by
  have h0 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h1 : ¬ p 3 7 := fun t => c2324 h _x12 _x9 t _x25 _x15 _x17
  have h2 : ¬ p 1 4 := fun t => c210 h h0 _x3 _x9 t _x15 _x17
  exact c271 h _x2 _x1 h2 _x19 h1 _x18
theorem c8317 (_x22 : ¬ p 3 7) (_x20 : p 3 5) (_x17 : ¬ p 2 6) (_x3 : p 0 3) (_x2 : ¬ p 0 2) (_x19 : ¬ p 3 4) (_x25 : p 4 7) (_x24 : ¬ p 4 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 2 5 := Classical.byContradiction (fun t => c2625 h _x17 t h0 _x22 _x19 _x24)
  have h2 : p 0 7 := Classical.byContradiction (fun t => c1765 h t _x2 _x17 _x24 _x19 _x22)
  exact c1702 h h2 _x3 _x20 h1 _x15 _x25
theorem c8318 (_x25 : p 4 7) (_x12 : p 1 6) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 4 6 := fun t => c8305 h t _x12 _x11 _x15
  have h2 : ¬ p 0 1 := fun t => c8283 h t _x12 _x11 _x15
  have h3 : ¬ p 2 7 := fun t => c8238 h t _x12 _x11 _x15
  have h4 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h5 : ¬ p 3 4 := fun t => c8310 h t _x25 _x12 _x11 _x15
  have h6 : ¬ p 0 2 := fun t => c8314 h t _x25 _x12 _x11 _x15
  have h7 : p 1 3 := Classical.byContradiction (fun t => c8313 h h6 t _x25 _x12 _x11 _x15)
  have h8 : p 0 3 := Classical.byContradiction (fun t => c8315 h t _x25 _x12 _x11 _x15)
  have h9 : ¬ p 2 6 := fun t => c8316 h t h8 h7 h6 h5 _x25 h2 h3 _x12 _x15
  have h10 : p 3 5 := Classical.byContradiction (fun t => c2633 h h3 h9 h1 h5 t h0)
  have h11 : p 3 7 := Classical.byContradiction (fun t => c8317 h t h10 h9 h8 h6 h5 _x25 h1 _x15)
  have h12 : ¬ p 0 7 := fun t => c1432 h t h4 _x12 _x11 h10 h11
  have h13 : ¬ p 1 4 := fun t => c1340 h h4 h8 h11 _x25 t _x12
  exact c917 h h12 h2 h13 h1 h9 h3
theorem c8319 (_x17 : ¬ p 2 6) (_x3 : p 0 3) (_x2 : ¬ p 0 2) (_x9 : p 1 3) (_x19 : ¬ p 3 4) (_x25 : ¬ p 4 7) (_x24 : ¬ p 4 6) (_x1 : ¬ p 0 1) (_x18 : ¬ p 2 7) (_x12 : p 1 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h2 : p 3 5 := Classical.byContradiction (fun t => c2633 h _x18 _x17 _x24 _x19 t h0)
  have h3 : p 1 7 := Classical.byContradiction (fun t => c935 h _x2 _x1 t _x25 _x24 _x17)
  have h4 : p 0 5 := Classical.byContradiction (fun t => c1907 h t _x2 _x17 _x24 _x25 h0)
  have h5 : ¬ p 3 7 := fun t => c1420 h h1 h4 h2 t h3 _x12
  have h6 : p 2 5 := Classical.byContradiction (fun t => c2625 h _x17 t h0 h5 _x19 _x24)
  have h7 : p 1 4 := Classical.byContradiction (fun t => c271 h _x2 _x1 t _x19 h5 _x18)
  exact c90 h h4 _x3 _x9 h7 _x15 h6
theorem c8320 (_x3 : p 0 3) (_x2 : ¬ p 0 2) (_x9 : p 1 3) (_x19 : ¬ p 3 4) (_x12 : p 1 6) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 4 7 := fun t => c8318 h t _x12 _x11 _x15
  have h2 : ¬ p 4 6 := fun t => c8305 h t _x12 _x11 _x15
  have h3 : ¬ p 0 1 := fun t => c8283 h t _x12 _x11 _x15
  have h4 : ¬ p 2 7 := fun t => c8238 h t _x12 _x11 _x15
  have h5 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h6 : p 2 6 := Classical.byContradiction (fun t => c8319 h t _x3 _x2 _x9 _x19 h1 h2 h3 h4 _x12 _x15)
  have h7 : ¬ p 1 4 := fun t => c210 h h5 _x3 _x9 t _x15 h6
  have h8 : ¬ p 2 5 := fun t => c450 h h5 _x3 _x9 _x11 t h6
  exact c815 h _x2 h3 h7 h1 h0 h8
theorem c8321 (_x2 : ¬ p 0 2) (_x9 : p 1 3) (_x19 : ¬ p 3 4) (_x12 : p 1 6) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 4 7 := fun t => c8318 h t _x12 _x11 _x15
  have h2 : ¬ p 4 6 := fun t => c8305 h t _x12 _x11 _x15
  have h3 : ¬ p 0 1 := fun t => c8283 h t _x12 _x11 _x15
  have h4 : ¬ p 2 7 := fun t => c8238 h t _x12 _x11 _x15
  have h5 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h6 : ¬ p 0 3 := fun t => c8320 h t _x2 _x9 _x19 _x12 _x11 _x15
  have h7 : p 1 2 := Classical.byContradiction (fun t => c251 h h6 h3 t h4 h1 _x19)
  have h8 : p 3 6 := Classical.byContradiction (fun t => c1775 h h6 _x2 h4 h1 h2 t)
  have h9 : p 4 5 := Classical.byContradiction (fun t => c1679 h h6 _x2 h4 h0 t _x19)
  have h10 : ¬ p 0 4 := fun t => c234 h h5 t _x15 h7 _x9 h8
  have h11 : ¬ p 2 6 := fun t => c2118 h _x11 _x9 h8 t _x15 h9
  have h12 : ¬ p 0 5 := fun t => c792 h h5 t h9 _x15 h7 _x12
  exact c1931 h h12 h10 h2 h11 h4 h0
theorem c8322 (_x17 : ¬ p 2 6) (_x8 : p 1 2) (_x23 : ¬ p 4 5) (_x2 : p 0 2) (_x19 : ¬ p 3 4) (_x24 : ¬ p 4 6) (_x18 : ¬ p 2 7) (_x11 : p 1 5) (_x6 : p 0 6) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 3 5 := Classical.byContradiction (fun t => c2633 h _x18 _x17 _x24 _x19 t h0)
  have h2 : p 3 6 := Classical.byContradiction (fun t => c2629 h _x18 _x17 t _x19 _x23 h0)
  exact c414 h _x6 _x2 _x8 _x11 h1 h2
theorem c8323 (_x21 : p 3 6) (_x17 : p 2 6) (_x2 : p 0 2) (_x9 : p 1 3) (_x19 : ¬ p 3 4) (_x25 : ¬ p 4 7) (_x18 : ¬ p 2 7) (_x11 : p 1 5) (_x6 : p 0 6) : False := by
  have h0 : ¬ p 0 3 := fun t => c5541 h t _x2
  have h1 : ¬ p 2 5 := fun t => c430 h _x6 _x2 t _x11 _x9 _x21
  have h2 : ¬ p 0 5 := fun t => c442 h t _x2 _x17 _x21 _x9 _x11
  exact c1699 h h2 h0 _x19 _x25 _x18 h1
theorem c8324 (_x9 : p 1 3) (_x19 : ¬ p 3 4) (_x12 : p 1 6) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 4 7 := fun t => c8318 h t _x12 _x11 _x15
  have h2 : ¬ p 4 6 := fun t => c8305 h t _x12 _x11 _x15
  have h3 : ¬ p 0 1 := fun t => c8283 h t _x12 _x11 _x15
  have h4 : ¬ p 2 7 := fun t => c8238 h t _x12 _x11 _x15
  have h5 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h6 : p 0 2 := Classical.byContradiction (fun t => c8321 h t _x9 _x19 _x12 _x11 _x15)
  have h7 : ¬ p 0 3 := fun t => c5541 h t h6
  have h8 : ¬ p 4 5 := fun t => c738 h h5 h6 _x15 t _x11 _x12
  have h9 : p 1 2 := Classical.byContradiction (fun t => c251 h h7 h3 t h4 h1 _x19)
  have h10 : p 2 6 := Classical.byContradiction (fun t => c8322 h t h9 h8 h6 _x19 h2 h4 _x11 h5)
  have h11 : ¬ p 3 6 := fun t => c8323 h t h10 h6 _x9 _x19 h1 h4 _x11 h5
  have h12 : p 0 5 := Classical.byContradiction (fun t => c1979 h t h7 h11 h2 h1 h0)
  have h13 : p 2 3 := Classical.byContradiction (fun t => c2577 h h4 t h11 h2 h8 h0)
  exact c472 h h5 h12 _x11 _x9 h13 h10
theorem c8325 (_x19 : ¬ p 3 4) (_x12 : p 1 6) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 4 7 := fun t => c8318 h t _x12 _x11 _x15
  have h2 : ¬ p 4 6 := fun t => c8305 h t _x12 _x11 _x15
  have h3 : ¬ p 0 1 := fun t => c8283 h t _x12 _x11 _x15
  have h4 : ¬ p 2 7 := fun t => c8238 h t _x12 _x11 _x15
  have h5 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h6 : ¬ p 1 3 := fun t => c8324 h t _x19 _x12 _x11 _x15
  have h7 : p 0 5 := Classical.byContradiction (fun t => c1179 h t h3 h6 _x19 h1 h0)
  have h8 : p 0 2 := Classical.byContradiction (fun t => c259 h t h3 h6 _x19 h1 h4)
  have h9 : ¬ p 0 3 := fun t => c5541 h t h8
  have h10 : ¬ p 4 5 := fun t => c738 h h5 h8 _x15 t _x11 _x12
  have h11 : p 1 2 := Classical.byContradiction (fun t => c251 h h9 h3 t h4 h1 _x19)
  have h12 : p 1 7 := Classical.byContradiction (fun t => c1223 h h9 h3 t h0 h10 _x19)
  have h13 : p 0 7 := Classical.byContradiction (fun t => c1177 h t h3 h6 _x19 h10 h0)
  have h14 : p 2 6 := Classical.byContradiction (fun t => c8322 h t h11 h10 h8 _x19 h2 h4 _x11 h5)
  have h15 : p 2 5 := Classical.byContradiction (fun t => c8256 h t h13 h7 h2 h1 h8 h9 _x12 _x11 _x15)
  exact c1052 h h13 h5 h14 h15 _x11 h12
theorem c8326 (_x17 : p 2 6) (_x2 : p 0 2) (_x9 : ¬ p 1 3) (_x12 : p 1 6) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h2 : ¬ p 4 5 := fun t => c738 h h1 _x2 _x15 t _x11 _x12
  have h3 : ¬ p 0 3 := fun t => c5541 h t _x2
  have h4 : p 3 4 := Classical.byContradiction (fun t => c8325 h t _x12 _x11 _x15)
  have h5 : ¬ p 4 7 := fun t => c8318 h t _x12 _x11 _x15
  have h6 : ¬ p 0 1 := fun t => c8283 h t _x12 _x11 _x15
  have h7 : ¬ p 3 5 := fun t => c2156 h _x12 _x11 t h4 _x15 _x17
  have h8 : p 0 4 := Classical.byContradiction (fun t => c1183 h t h6 _x9 h7 h0 h5)
  have h9 : p 0 7 := Classical.byContradiction (fun t => c1181 h t h6 _x9 h7 h2 h5)
  have h10 : p 1 7 := Classical.byContradiction (fun t => c1219 h h3 h6 t h5 h2 h7)
  exact c962 h h9 h8 _x15 _x17 _x12 h10
theorem c8327 (_x20 : ¬ p 3 5) (_x17 : ¬ p 2 6) (_x2 : p 0 2) (_x19 : p 3 4) (_x25 : ¬ p 4 7) (_x24 : ¬ p 4 6) (_x1 : ¬ p 0 1) (_x12 : p 1 6) (_x6 : p 0 6) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 0 3 := fun t => c5541 h t _x2
  have h2 : p 2 3 := Classical.byContradiction (fun t => c2575 h _x17 t _x20 h0 _x25 _x24)
  have h3 : p 1 4 := Classical.byContradiction (fun t => c1199 h h1 _x1 t _x25 h0 _x20)
  exact c186 h _x6 _x2 h2 _x19 h3 _x12
theorem c8328 (_x2 : p 0 2) (_x9 : ¬ p 1 3) (_x12 : p 1 6) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : p 3 4 := Classical.byContradiction (fun t => c8325 h t _x12 _x11 _x15)
  have h1 : ¬ p 4 7 := fun t => c8318 h t _x12 _x11 _x15
  have h2 : ¬ p 4 6 := fun t => c8305 h t _x12 _x11 _x15
  have h3 : ¬ p 0 1 := fun t => c8283 h t _x12 _x11 _x15
  have h4 : ¬ p 2 7 := fun t => c8238 h t _x12 _x11 _x15
  have h5 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h6 : ¬ p 2 6 := fun t => c8326 h t _x2 _x9 _x12 _x11 _x15
  have h7 : p 3 5 := Classical.byContradiction (fun t => c8327 h t h6 _x2 h0 h1 h2 h3 _x12 h5)
  have h8 : ¬ p 0 4 := fun t => c1154 h h5 t h0 h7 _x11 _x12
  have h9 : ¬ p 2 3 := fun t => c426 h h5 _x2 t h7 _x11 _x12
  exact c255 h h8 h3 _x9 h9 h4 h1
theorem c8329 (_x9 : ¬ p 1 3) (_x12 : p 1 6) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 3 4 := Classical.byContradiction (fun t => c8325 h t _x12 _x11 _x15)
  have h2 : ¬ p 4 6 := fun t => c8305 h t _x12 _x11 _x15
  have h3 : ¬ p 0 1 := fun t => c8283 h t _x12 _x11 _x15
  have h4 : ¬ p 2 7 := fun t => c8238 h t _x12 _x11 _x15
  have h5 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h6 : ¬ p 0 2 := fun t => c8328 h t _x9 _x12 _x11 _x15
  have h7 : p 3 5 := Classical.byContradiction (fun t => c499 h h6 h3 _x9 t h0 h4)
  have h8 : ¬ p 0 4 := fun t => c1154 h h5 t h1 h7 _x11 _x12
  have h9 : ¬ p 2 6 := fun t => c2156 h _x12 _x11 h7 h1 _x15 t
  have h10 : p 0 5 := Classical.byContradiction (fun t => c1931 h t h8 h2 h9 h4 h0)
  have h11 : p 1 7 := Classical.byContradiction (fun t => c931 h h8 h3 t h4 h9 h2)
  have h12 : ¬ p 1 4 := fun t => c1172 h h5 h10 h7 h1 t _x12
  have h13 : ¬ p 3 7 := fun t => c1420 h h5 h10 h7 t h11 _x12
  exact c321 h h8 h6 h4 h13 _x9 h12
theorem c8330 (_x17 : ¬ p 2 6) (_x2 : ¬ p 0 2) (_x9 : p 1 3) (_x19 : p 3 4) (_x25 : ¬ p 4 7) (_x24 : ¬ p 4 6) (_x1 : ¬ p 0 1) (_x18 : ¬ p 2 7) (_x12 : p 1 6) (_x11 : p 1 5) (_x6 : p 0 6) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 1 7 := Classical.byContradiction (fun t => c935 h _x2 _x1 t _x25 _x24 _x17)
  have h2 : p 0 7 := Classical.byContradiction (fun t => c8306 h _x17 t _x2 _x9 _x19 _x24 _x18 _x12 _x11 _x6)
  have h3 : p 0 5 := Classical.byContradiction (fun t => c1907 h t _x2 _x17 _x24 _x25 h0)
  have h4 : ¬ p 4 5 := fun t => c1296 h h2 h3 t _x19 _x9 h1
  have h5 : p 1 4 := Classical.byContradiction (fun t => c811 h _x2 _x1 t h4 h0 _x18)
  have h6 : ¬ p 3 5 := fun t => c1172 h _x6 h3 t _x19 h5 _x12
  have h7 : ¬ p 3 7 := fun t => c1288 h h2 h3 _x11 h5 _x19 t
  exact c2635 h _x18 _x17 _x24 h4 h6 h7
theorem c8331 (_x12 : p 1 6) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h2 : ¬ p 2 7 := fun t => c8238 h t _x12 _x11 _x15
  have h3 : ¬ p 0 1 := fun t => c8283 h t _x12 _x11 _x15
  have h4 : ¬ p 4 6 := fun t => c8305 h t _x12 _x11 _x15
  have h5 : ¬ p 4 7 := fun t => c8318 h t _x12 _x11 _x15
  have h6 : p 3 4 := Classical.byContradiction (fun t => c8325 h t _x12 _x11 _x15)
  have h7 : p 1 3 := Classical.byContradiction (fun t => c8329 h t _x12 _x11 _x15)
  have h8 : ¬ p 0 2 := fun t => c194 h h1 t _x15 h6 h7 _x12
  have h9 : p 2 6 := Classical.byContradiction (fun t => c8330 h t h8 h7 h6 h5 h4 h3 h2 _x12 _x11 h1)
  have h10 : ¬ p 3 5 := fun t => c2156 h _x12 _x11 t h6 _x15 h9
  have h11 : ¬ p 5 6 := fun t => c2104 h _x11 h7 h6 _x15 h9 t
  have h12 : p 0 4 := Classical.byContradiction (fun t => c1919 h t h8 h2 h0 h11 h4)
  have h13 : p 2 3 := Classical.byContradiction (fun t => c2573 h h2 t h10 h11 h4 h5)
  exact c236 h h1 h12 _x15 h13 h7 _x12
theorem c8332 (_x24 : ¬ p 4 6) (_x14 : p 2 3) (_x20 : ¬ p 3 5) (_x18 : p 2 7) (_x1 : ¬ p 0 1) (_x17 : p 2 6) (_x9 : p 1 3) (_x19 : p 3 4) (_x12 : ¬ p 1 6) (_x11 : p 1 5) (_x6 : p 0 6) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 0 5 := fun t => c472 h _x6 t _x11 _x9 _x14 _x17
  have h2 : p 4 7 := Classical.byContradiction (fun t => c1451 h h1 _x1 _x12 _x24 t h0)
  have h3 : ¬ p 0 3 := fun t => c1784 h _x6 t _x19 h2 _x18 _x17
  have h4 : ¬ p 4 5 := fun t => c2218 h _x11 _x9 _x14 _x18 h2 t
  exact c1099 h h3 _x1 _x12 _x24 h4 _x20
theorem c8333 (_x20 : ¬ p 3 5) (_x26 : ¬ p 5 6) (_x1 : ¬ p 0 1) (_x17 : p 2 6) (_x2 : ¬ p 0 2) (_x9 : p 1 3) (_x19 : p 3 4) (_x12 : ¬ p 1 6) (_x11 : p 1 5) (_x6 : p 0 6) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 2 7 := Classical.byContradiction (fun t => c999 h _x2 _x1 _x12 _x26 h0 t)
  have h2 : p 2 3 := Classical.byContradiction (fun t => c407 h _x2 _x1 _x12 _x26 _x20 t)
  have h3 : p 4 6 := Classical.byContradiction (fun t => c8332 h t h2 _x20 h1 _x1 _x17 _x9 _x19 _x12 _x11 _x6)
  have h4 : ¬ p 0 7 := fun t => c1824 h t _x6 h3 _x19 h2 h1
  have h5 : ¬ p 2 5 := fun t => c2108 h _x11 _x9 _x19 h3 _x17 t
  have h6 : ¬ p 1 7 := fun t => c2310 h t _x9 _x19 h3 _x17 h1
  exact c1013 h h4 _x2 h5 _x26 _x12 h6
theorem c8334 (_x24 : p 4 6) (_x17 : p 2 6) (_x2 : ¬ p 0 2) (_x9 : p 1 3) (_x19 : p 3 4) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h2 : ¬ p 0 1 := fun t => c138 h h1 t _x9 _x19 _x15 _x17
  have h3 : ¬ p 1 6 := fun t => c8331 h t _x11 _x15
  have h4 : ¬ p 5 6 := fun t => c2104 h _x11 _x9 _x19 _x15 _x17 t
  have h5 : p 2 7 := Classical.byContradiction (fun t => c999 h _x2 h2 h3 h4 h0 t)
  have h6 : p 3 5 := Classical.byContradiction (fun t => c8333 h t h4 h2 _x17 _x2 _x9 _x19 h3 _x11 h1)
  have h7 : ¬ p 1 7 := fun t => c2276 h t _x11 h6 _x19 _x15 h5
  have h8 : ¬ p 2 5 := fun t => c2108 h _x11 _x9 _x19 _x24 _x17 t
  have h9 : ¬ p 1 2 := fun t => c2082 h _x11 t _x17 _x24 _x19 h6
  have h10 : p 0 7 := Classical.byContradiction (fun t => c1013 h t _x2 h8 h4 h3 h7)
  have h11 : ¬ p 3 7 := fun t => c1816 h h10 h1 _x17 _x15 _x19 t
  have h12 : ¬ p 0 3 := fun t => c1782 h h10 t _x19 _x24 _x17 h5
  exact c487 h h12 h2 h9 h8 h0 h11
theorem c8335 (_x17 : p 2 6) (_x2 : ¬ p 0 2) (_x9 : p 1 3) (_x19 : p 3 4) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 1 6 := fun t => c8331 h t _x11 _x15
  have h2 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h3 : ¬ p 0 1 := fun t => c138 h h2 t _x9 _x19 _x15 _x17
  have h4 : ¬ p 5 6 := fun t => c2104 h _x11 _x9 _x19 _x15 _x17 t
  have h5 : p 2 7 := Classical.byContradiction (fun t => c999 h _x2 h3 h1 h4 h0 t)
  have h6 : p 3 5 := Classical.byContradiction (fun t => c8333 h t h4 h3 _x17 _x2 _x9 _x19 h1 _x11 h2)
  have h7 : ¬ p 1 7 := fun t => c2276 h t _x11 h6 _x19 _x15 h5
  have h8 : ¬ p 0 5 := fun t => c1628 h h2 t h6 _x19 _x15 _x17
  have h9 : ¬ p 4 6 := fun t => c8334 h t _x17 _x2 _x9 _x19 _x11 _x15
  have h10 : p 4 7 := Classical.byContradiction (fun t => c1451 h h8 h3 h1 h9 t h0)
  have h11 : p 0 4 := Classical.byContradiction (fun t => c1463 h t h3 h7 h0 h4 h9)
  have h12 : ¬ p 0 3 := fun t => c1784 h h2 t _x19 h10 h5 _x17
  have h13 : ¬ p 3 7 := fun t => c1804 h h2 h11 _x19 t h5 _x17
  exact c1383 h h12 h3 h1 h4 h0 h13
theorem c8336 (_x18 : p 2 7) (_x24 : ¬ p 4 6) (_x20 : p 3 5) (_x1 : ¬ p 0 1) (_x2 : ¬ p 0 2) (_x9 : p 1 3) (_x19 : p 3 4) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 2 6 := fun t => c8335 h t _x2 _x9 _x19 _x11 _x15
  have h2 : ¬ p 1 6 := fun t => c8331 h t _x11 _x15
  have h3 : ¬ p 1 7 := fun t => c2276 h t _x11 _x20 _x19 _x15 _x18
  have h4 : p 0 5 := Classical.byContradiction (fun t => c1019 h t _x2 h1 h2 h3 h0)
  have h5 : p 4 7 := Classical.byContradiction (fun t => c935 h _x2 _x1 h3 t _x24 h1)
  have h6 : ¬ p 0 7 := fun t => c1748 h t h4 _x20 _x19 _x15 _x18
  have h7 : ¬ p 2 5 := fun t => c2228 h _x11 _x9 _x19 h5 _x18 t
  exact c993 h h6 _x1 h2 h1 h7 h0
theorem c8337 (_x24 : ¬ p 4 6) (_x20 : p 3 5) (_x1 : ¬ p 0 1) (_x2 : ¬ p 0 2) (_x9 : p 1 3) (_x19 : p 3 4) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 2 6 := fun t => c8335 h t _x2 _x9 _x19 _x11 _x15
  have h2 : ¬ p 1 6 := fun t => c8331 h t _x11 _x15
  have h3 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h4 : ¬ p 2 7 := fun t => c8336 h t _x24 _x20 _x1 _x2 _x9 _x19 _x11 _x15
  have h5 : p 4 7 := Classical.byContradiction (fun t => c927 h _x2 _x1 h2 _x24 t h4)
  have h6 : p 5 6 := Classical.byContradiction (fun t => c999 h _x2 _x1 h2 t h0 h4)
  have h7 : ¬ p 0 4 := fun t => c1150 h h3 t _x19 _x9 _x11 h6
  have h8 : ¬ p 0 7 := fun t => c2038 h t h3 h6 _x20 _x19 h5
  have h9 : p 1 7 := Classical.byContradiction (fun t => c931 h h7 _x1 t h4 h1 _x24)
  have h10 : p 2 5 := Classical.byContradiction (fun t => c1929 h h8 h7 _x24 h1 t h0)
  exact c2230 h h9 _x9 _x20 h10 _x15 h5
theorem c8338 (_x20 : p 3 5) (_x1 : ¬ p 0 1) (_x2 : ¬ p 0 2) (_x9 : p 1 3) (_x19 : p 3 4) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 2 6 := fun t => c8335 h t _x2 _x9 _x19 _x11 _x15
  have h2 : ¬ p 1 6 := fun t => c8331 h t _x11 _x15
  have h3 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h4 : p 4 6 := Classical.byContradiction (fun t => c8337 h t _x20 _x1 _x2 _x9 _x19 _x11 _x15)
  have h5 : ¬ p 0 5 := fun t => c1166 h h3 t _x11 _x9 _x19 h4
  have h6 : p 2 7 := Classical.byContradiction (fun t => c995 h h5 _x1 h2 h1 t h0)
  have h7 : p 1 7 := Classical.byContradiction (fun t => c1019 h h5 _x2 h1 h2 t h0)
  exact c2276 h h7 _x11 _x20 _x19 _x15 h6
theorem c8339 (_x24 : p 4 6) (_x1 : ¬ p 0 1) (_x2 : ¬ p 0 2) (_x9 : p 1 3) (_x19 : p 3 4) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 3 5 := fun t => c8338 h t _x1 _x2 _x9 _x19 _x11 _x15
  have h2 : ¬ p 2 6 := fun t => c8335 h t _x2 _x9 _x19 _x11 _x15
  have h3 : ¬ p 1 6 := fun t => c8331 h t _x11 _x15
  have h4 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h5 : ¬ p 0 5 := fun t => c1166 h h4 t _x11 _x9 _x19 _x24
  have h6 : p 2 7 := Classical.byContradiction (fun t => c995 h h5 _x1 h3 h2 t h0)
  have h7 : p 1 7 := Classical.byContradiction (fun t => c1019 h h5 _x2 h2 h3 t h0)
  have h8 : ¬ p 3 6 := fun t => c2318 h h7 _x9 t _x24 _x15 h6
  have h9 : ¬ p 0 7 := fun t => c1368 h t h4 _x24 _x19 _x9 h7
  exact c1377 h h9 _x1 h3 h8 h1 h0
theorem c8340 (_x5 : ¬ p 0 5) (_x18 : p 2 7) (_x24 : ¬ p 4 6) (_x20 : ¬ p 3 5) (_x1 : ¬ p 0 1) (_x17 : ¬ p 2 6) (_x2 : ¬ p 0 2) (_x9 : p 1 3) (_x19 : p 3 4) (_x12 : ¬ p 1 6) (_x11 : p 1 5) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 2 3 := Classical.byContradiction (fun t => c397 h _x5 _x1 _x12 _x17 t _x20)
  have h2 : p 4 7 := Classical.byContradiction (fun t => c1907 h _x5 _x2 _x17 _x24 t h0)
  have h3 : ¬ p 4 5 := fun t => c2218 h _x11 _x9 h1 _x18 h2 t
  have h4 : ¬ p 2 5 := fun t => c2228 h _x11 _x9 _x19 h2 _x18 t
  exact c715 h _x2 _x1 _x12 _x24 h3 h4
theorem c8341 (_x25 : p 4 7) (_x4 : ¬ p 0 4) (_x5 : p 0 5) (_x18 : p 2 7) (_x24 : ¬ p 4 6) (_x17 : ¬ p 2 6) (_x9 : p 1 3) (_x19 : p 3 4) (_x11 : p 1 5) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 2 5 := fun t => c2228 h _x11 _x9 _x19 _x25 _x18 t
  have h2 : ¬ p 0 7 := fun t => c1286 h t _x5 _x11 _x9 _x19 _x25
  exact c1929 h h2 _x4 _x24 _x17 h1 h0
theorem c8342 (_x13 : p 1 7) (_x5 : p 0 5) (_x18 : p 2 7) (_x24 : ¬ p 4 6) (_x20 : ¬ p 3 5) (_x1 : ¬ p 0 1) (_x17 : ¬ p 2 6) (_x9 : p 1 3) (_x19 : p 3 4) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 1 6 := fun t => c8331 h t _x11 _x15
  have h2 : ¬ p 0 4 := fun t => c892 h _x5 t _x15 _x18 _x13 _x11
  have h3 : ¬ p 4 7 := fun t => c8341 h t h2 _x5 _x18 _x24 _x17 _x9 _x19 _x11
  have h4 : p 5 6 := Classical.byContradiction (fun t => c1455 h h2 _x1 h1 t h0 h3)
  have h5 : p 2 3 := Classical.byContradiction (fun t => c2575 h _x17 t _x20 h0 h3 _x24)
  have h6 : ¬ p 3 6 := fun t => c2408 h _x13 _x11 h4 t h5 _x18
  have h7 : ¬ p 0 7 := fun t => c592 h t _x5 _x11 _x9 h5 _x18
  exact c1377 h h7 _x1 h1 h6 _x20 h0
theorem c8343 (_x18 : p 2 7) (_x1 : ¬ p 0 1) (_x2 : ¬ p 0 2) (_x9 : p 1 3) (_x19 : p 3 4) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 4 6 := fun t => c8339 h t _x1 _x2 _x9 _x19 _x11 _x15
  have h2 : ¬ p 3 5 := fun t => c8338 h t _x1 _x2 _x9 _x19 _x11 _x15
  have h3 : ¬ p 2 6 := fun t => c8335 h t _x2 _x9 _x19 _x11 _x15
  have h4 : ¬ p 1 6 := fun t => c8331 h t _x11 _x15
  have h5 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h6 : p 0 5 := Classical.byContradiction (fun t => c8340 h t _x18 h1 h2 _x1 h3 _x2 _x9 _x19 h4 _x11)
  have h7 : ¬ p 1 7 := fun t => c8342 h t h6 _x18 h1 h2 _x1 h3 _x9 _x19 _x11 _x15
  have h8 : p 4 7 := Classical.byContradiction (fun t => c935 h _x2 _x1 h7 t h1 h3)
  have h9 : p 5 6 := Classical.byContradiction (fun t => c1007 h _x2 _x1 h7 h0 t h3)
  have h10 : p 0 4 := Classical.byContradiction (fun t => c8341 h h8 t h6 _x18 h1 h3 _x9 _x19 _x11)
  exact c1150 h h5 h10 _x19 _x9 _x11 h9
theorem c8344 (_x1 : ¬ p 0 1) (_x2 : ¬ p 0 2) (_x9 : p 1 3) (_x19 : p 3 4) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 2 6 := fun t => c8335 h t _x2 _x9 _x19 _x11 _x15
  have h2 : ¬ p 1 6 := fun t => c8331 h t _x11 _x15
  have h3 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h4 : ¬ p 3 5 := fun t => c8338 h t _x1 _x2 _x9 _x19 _x11 _x15
  have h5 : ¬ p 4 6 := fun t => c8339 h t _x1 _x2 _x9 _x19 _x11 _x15
  have h6 : ¬ p 2 7 := fun t => c8343 h t _x1 _x2 _x9 _x19 _x11 _x15
  have h7 : p 4 7 := Classical.byContradiction (fun t => c927 h _x2 _x1 h2 h5 t h6)
  have h8 : p 0 5 := Classical.byContradiction (fun t => c995 h t _x1 h2 h1 h6 h0)
  have h9 : ¬ p 0 7 := fun t => c1286 h t h8 _x11 _x9 _x19 h7
  have h10 : p 3 6 := Classical.byContradiction (fun t => c1377 h h9 _x1 h2 t h4 h0)
  have h11 : p 2 5 := Classical.byContradiction (fun t => c993 h h9 _x1 h2 h1 t h0)
  exact c1624 h h3 h8 h11 _x15 _x19 h10
theorem c8345 (_x7 : ¬ p 0 7) (_x24 : ¬ p 4 6) (_x20 : ¬ p 3 5) (_x1 : p 0 1) (_x17 : ¬ p 2 6) (_x2 : ¬ p 0 2) (_x19 : p 3 4) (_x11 : p 1 5) (_x6 : p 0 6) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 4 5 := Classical.byContradiction (fun t => c1905 h _x7 _x2 _x17 _x24 t h0)
  have h2 : p 3 6 := Classical.byContradiction (fun t => c1833 h _x7 _x2 _x17 t _x20 h0)
  exact c1086 h _x6 _x1 _x11 h1 _x19 h2
theorem c8346 (_x5 : p 0 5) (_x18 : ¬ p 2 7) (_x24 : ¬ p 4 6) (_x20 : ¬ p 3 5) (_x2 : ¬ p 0 2) (_x9 : p 1 3) (_x19 : p 3 4) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h2 : ¬ p 2 6 := fun t => c8335 h t _x2 _x9 _x19 _x11 _x15
  have h3 : p 0 1 := Classical.byContradiction (fun t => c8344 h t _x2 _x9 _x19 _x11 _x15)
  have h4 : p 0 7 := Classical.byContradiction (fun t => c8345 h t _x24 _x20 h3 h2 _x2 _x19 _x11 h1)
  have h5 : ¬ p 1 6 := fun t => c8331 h t _x11 _x15
  have h6 : ¬ p 2 5 := fun t => c18 h _x5 h3 _x9 _x19 _x15 t
  have h7 : ¬ p 4 7 := fun t => c1286 h h4 _x5 _x11 _x9 _x19 t
  have h8 : p 2 3 := Classical.byContradiction (fun t => c2575 h h2 t _x20 h0 h7 _x24)
  have h9 : p 3 6 := Classical.byContradiction (fun t => c2613 h _x18 h6 _x20 t _x24 h7)
  have h10 : p 1 4 := Classical.byContradiction (fun t => c2467 h h5 t h7 h0 h6 h2)
  exact c146 h h1 h3 h10 _x15 h8 h9
theorem c8347 (_x18 : ¬ p 2 7) (_x24 : ¬ p 4 6) (_x20 : ¬ p 3 5) (_x2 : ¬ p 0 2) (_x9 : p 1 3) (_x19 : p 3 4) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h2 : ¬ p 2 6 := fun t => c8335 h t _x2 _x9 _x19 _x11 _x15
  have h3 : p 0 1 := Classical.byContradiction (fun t => c8344 h t _x2 _x9 _x19 _x11 _x15)
  have h4 : p 0 7 := Classical.byContradiction (fun t => c8345 h t _x24 _x20 h3 h2 _x2 _x19 _x11 h1)
  have h5 : ¬ p 1 6 := fun t => c8331 h t _x11 _x15
  have h6 : ¬ p 0 5 := fun t => c8346 h t _x18 _x24 _x20 _x2 _x9 _x19 _x11 _x15
  have h7 : p 1 7 := Classical.byContradiction (fun t => c1019 h h6 _x2 h2 h5 t h0)
  have h8 : p 4 7 := Classical.byContradiction (fun t => c1907 h h6 _x2 h2 _x24 t h0)
  have h9 : ¬ p 3 6 := fun t => c1318 h h1 h3 h7 h8 _x19 t
  have h10 : p 1 2 := Classical.byContradiction (fun t => c2373 h h5 t _x18 h0 _x20 h9)
  have h11 : p 0 3 := Classical.byContradiction (fun t => c1859 h h6 t h9 h2 _x18 h0)
  exact c326 h h4 h11 _x9 h10 _x15 h8
theorem c8348 (_x24 : ¬ p 4 6) (_x20 : ¬ p 3 5) (_x2 : ¬ p 0 2) (_x9 : p 1 3) (_x19 : p 3 4) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : p 0 1 := Classical.byContradiction (fun t => c8344 h t _x2 _x9 _x19 _x11 _x15)
  have h1 : ¬ p 2 6 := fun t => c8335 h t _x2 _x9 _x19 _x11 _x15
  have h2 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h3 : p 0 7 := Classical.byContradiction (fun t => c8345 h t _x24 _x20 h0 h1 _x2 _x19 _x11 h2)
  have h4 : p 2 7 := Classical.byContradiction (fun t => c8347 h t _x24 _x20 _x2 _x9 _x19 _x11 _x15)
  exact c258 h h3 h0 _x9 _x19 _x15 h4
theorem c8349 (_x20 : ¬ p 3 5) (_x2 : ¬ p 0 2) (_x9 : p 1 3) (_x19 : p 3 4) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 0 1 := Classical.byContradiction (fun t => c8344 h t _x2 _x9 _x19 _x11 _x15)
  have h2 : ¬ p 2 6 := fun t => c8335 h t _x2 _x9 _x19 _x11 _x15
  have h3 : ¬ p 1 6 := fun t => c8331 h t _x11 _x15
  have h4 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h5 : p 4 6 := Classical.byContradiction (fun t => c8348 h t _x20 _x2 _x9 _x19 _x11 _x15)
  have h6 : ¬ p 0 5 := fun t => c1166 h h4 t _x11 _x9 _x19 h5
  have h7 : ¬ p 2 3 := fun t => c134 h h4 h1 _x9 t _x15 h5
  have h8 : p 1 7 := Classical.byContradiction (fun t => c1019 h h6 _x2 h2 h3 t h0)
  have h9 : ¬ p 3 7 := fun t => c1314 h h4 h1 h8 t _x19 h5
  have h10 : ¬ p 0 7 := fun t => c1368 h t h4 h5 _x19 _x9 h8
  have h11 : p 3 6 := Classical.byContradiction (fun t => c1835 h h6 _x2 h2 t h9 h0)
  have h12 : p 5 6 := Classical.byContradiction (fun t => c1837 h h10 _x2 h2 t _x20 h9)
  have h13 : ¬ p 4 7 := fun t => c1318 h h4 h1 h8 t _x19 h11
  have h14 : ¬ p 0 4 := fun t => c1150 h h4 t _x19 _x9 _x11 h12
  exact c1639 h h14 _x2 h7 _x20 h0 h13
theorem c8350 (_x7 : ¬ p 0 7) (_x2 : ¬ p 0 2) (_x9 : p 1 3) (_x19 : p 3 4) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h2 : p 0 1 := Classical.byContradiction (fun t => c8344 h t _x2 _x9 _x19 _x11 _x15)
  have h3 : p 3 5 := Classical.byContradiction (fun t => c8349 h t _x2 _x9 _x19 _x11 _x15)
  have h4 : ¬ p 4 6 := fun t => c1082 h h1 h2 _x11 h3 _x19 t
  have h5 : ¬ p 2 6 := fun t => c8335 h t _x2 _x9 _x19 _x11 _x15
  have h6 : ¬ p 1 6 := fun t => c8331 h t _x11 _x15
  have h7 : p 4 5 := Classical.byContradiction (fun t => c1905 h _x7 _x2 h5 h4 t h0)
  have h8 : ¬ p 3 6 := fun t => c1086 h h1 h2 _x11 h7 _x19 t
  have h9 : ¬ p 5 6 := fun t => c1058 h h1 h2 _x9 _x19 h7 t
  have h10 : p 2 3 := Classical.byContradiction (fun t => c1825 h _x7 _x2 t h8 h9 h0)
  have h11 : ¬ p 0 5 := fun t => c14 h t h2 _x9 h10 _x15 h7
  have h12 : ¬ p 0 4 := fun t => c42 h t h2 _x11 h3 h10 _x15
  have h13 : p 1 7 := Classical.byContradiction (fun t => c1019 h h11 _x2 h5 h6 t h0)
  have h14 : p 2 7 := Classical.byContradiction (fun t => c1931 h h11 h12 h4 h5 t h0)
  have h15 : p 2 5 := Classical.byContradiction (fun t => c1929 h _x7 h12 h4 h5 t h0)
  have h16 : p 1 4 := Classical.byContradiction (fun t => c1465 h _x7 h12 t h6 h9 h0)
  exact c2258 h h13 h16 _x19 h3 h15 h14
theorem c8351 (_x2 : ¬ p 0 2) (_x9 : p 1 3) (_x19 : p 3 4) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 1 6 := fun t => c8331 h t _x11 _x15
  have h2 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h3 : ¬ p 2 6 := fun t => c8335 h t _x2 _x9 _x19 _x11 _x15
  have h4 : p 0 1 := Classical.byContradiction (fun t => c8344 h t _x2 _x9 _x19 _x11 _x15)
  have h5 : p 3 5 := Classical.byContradiction (fun t => c8349 h t _x2 _x9 _x19 _x11 _x15)
  have h6 : ¬ p 4 6 := fun t => c1082 h h2 h4 _x11 h5 _x19 t
  have h7 : p 0 7 := Classical.byContradiction (fun t => c8350 h t _x2 _x9 _x19 _x11 _x15)
  have h8 : ¬ p 4 7 := fun t => c1202 h h7 h4 _x11 h5 _x19 t
  have h9 : p 0 5 := Classical.byContradiction (fun t => c1907 h t _x2 h3 h6 h8 h0)
  have h10 : ¬ p 2 5 := fun t => c18 h h9 h4 _x9 _x19 _x15 t
  have h11 : ¬ p 1 2 := fun t => c6 h h9 h4 t _x15 _x19 h5
  exact c2431 h h1 h11 h10 h0 h8 h6
theorem c8352 (_x7 : p 0 7) (_x24 : ¬ p 4 6) (_x1 : p 0 1) (_x17 : ¬ p 2 6) (_x9 : p 1 3) (_x19 : p 3 4) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 0 2 := Classical.byContradiction (fun t => c8351 h t _x9 _x19 _x11 _x15)
  have h2 : ¬ p 3 5 := fun t => c44 h h1 _x1 _x11 t _x19 _x15
  have h3 : ¬ p 0 5 := fun t => c74 h t h1 _x15 _x19 _x9 _x11
  have h4 : ¬ p 0 3 := fun t => c5541 h t h1
  have h5 : ¬ p 1 6 := fun t => c8331 h t _x11 _x15
  have h6 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h7 : ¬ p 2 7 := fun t => c258 h _x7 _x1 _x9 _x19 _x15 t
  have h8 : ¬ p 1 7 := fun t => c314 h _x7 h1 _x15 _x19 _x9 t
  have h9 : p 0 4 := Classical.byContradiction (fun t => c1931 h h3 t _x24 _x17 h7 h0)
  have h10 : p 3 6 := Classical.byContradiction (fun t => c1859 h h3 h4 t _x17 h7 h0)
  have h11 : p 2 3 := Classical.byContradiction (fun t => c2413 h h8 h5 _x17 t h2 h0)
  have h12 : ¬ p 2 5 := fun t => c78 h h9 h1 t _x11 _x9 _x19
  have h13 : ¬ p 1 4 := fun t => c190 h h6 h1 _x15 t _x9 h10
  have h14 : ¬ p 4 7 := fun t => c254 h _x7 _x1 _x9 h11 _x15 t
  exact c2467 h h5 h13 h14 h0 h12 _x17
theorem c8353 (_x16 : ¬ p 2 5) (_x7 : ¬ p 0 7) (_x24 : ¬ p 4 6) (_x17 : ¬ p 2 6) (_x5 : ¬ p 0 5) (_x3 : ¬ p 0 3) (_x9 : p 1 3) (_x12 : ¬ p 1 6) (_x6 : p 0 6) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 0 4 := Classical.byContradiction (fun t => c1929 h _x7 t _x24 _x17 _x16 h0)
  have h2 : p 3 6 := Classical.byContradiction (fun t => c1857 h _x7 _x3 t _x17 _x16 h0)
  have h3 : p 4 7 := Classical.byContradiction (fun t => c1941 h _x7 _x5 _x16 _x17 _x24 t)
  have h4 : p 1 7 := Classical.byContradiction (fun t => c1033 h _x7 _x5 _x16 _x17 _x12 t)
  exact c1354 h _x6 h1 h3 h4 _x9 h2
theorem c8354 (_x24 : ¬ p 4 6) (_x1 : p 0 1) (_x17 : ¬ p 2 6) (_x9 : p 1 3) (_x19 : p 3 4) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 0 2 := Classical.byContradiction (fun t => c8351 h t _x9 _x19 _x11 _x15)
  have h2 : ¬ p 3 5 := fun t => c44 h h1 _x1 _x11 t _x19 _x15
  have h3 : ¬ p 0 5 := fun t => c74 h t h1 _x15 _x19 _x9 _x11
  have h4 : ¬ p 0 3 := fun t => c5541 h t h1
  have h5 : ¬ p 1 6 := fun t => c8331 h t _x11 _x15
  have h6 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h7 : ¬ p 0 7 := fun t => c8352 h t _x24 _x1 _x17 _x9 _x19 _x11 _x15
  have h8 : p 2 5 := Classical.byContradiction (fun t => c8353 h t h7 _x24 _x17 h3 h4 _x9 h5 h6)
  have h9 : ¬ p 0 4 := fun t => c78 h t h1 h8 _x11 _x9 _x19
  have h10 : ¬ p 3 6 := fun t => c430 h h6 h1 h8 _x11 _x9 t
  exact c2001 h h7 h9 _x24 h10 h2 h0
theorem c8355 (_x1 : p 0 1) (_x17 : ¬ p 2 6) (_x9 : p 1 3) (_x19 : p 3 4) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : p 0 2 := Classical.byContradiction (fun t => c8351 h t _x9 _x19 _x11 _x15)
  have h1 : ¬ p 0 5 := fun t => c74 h t h0 _x15 _x19 _x9 _x11
  have h2 : ¬ p 0 3 := fun t => c5541 h t h0
  have h3 : ¬ p 1 6 := fun t => c8331 h t _x11 _x15
  have h4 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h5 : p 4 6 := Classical.byContradiction (fun t => c8354 h t _x1 _x17 _x9 _x19 _x11 _x15)
  have h6 : ¬ p 2 3 := fun t => c134 h h4 _x1 _x9 t _x15 h5
  have h7 : ¬ p 1 2 := fun t => c170 h h4 h0 t _x9 _x19 h5
  have h8 : ¬ p 5 6 := fun t => c708 h h0 _x1 _x11 t h5 _x15
  exact c455 h h1 h2 h6 h7 h3 h8
theorem c8356 (_x24 : p 4 6) (_x17 : ¬ p 2 6) (_x9 : p 1 3) (_x19 : p 3 4) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 1 6 := fun t => c8331 h t _x11 _x15
  have h2 : p 0 2 := Classical.byContradiction (fun t => c8351 h t _x9 _x19 _x11 _x15)
  have h3 : ¬ p 0 5 := fun t => c74 h t h2 _x15 _x19 _x9 _x11
  have h4 : ¬ p 0 1 := fun t => c8355 h t _x17 _x9 _x19 _x11 _x15
  have h5 : p 2 7 := Classical.byContradiction (fun t => c995 h h3 h4 h1 _x17 t h0)
  have h6 : ¬ p 0 3 := fun t => c5541 h t h2
  have h7 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h8 : ¬ p 1 2 := fun t => c170 h h7 h2 t _x9 _x19 _x24
  have h9 : ¬ p 3 7 := fun t => c1770 h h7 h2 h5 t _x19 _x24
  have h10 : p 3 6 := Classical.byContradiction (fun t => c1379 h h3 h4 h1 t h9 h0)
  have h11 : p 2 5 := Classical.byContradiction (fun t => c487 h h6 h4 h8 t h0 h9)
  exact c2122 h _x11 _x9 h10 _x24 _x15 h11
theorem c8357 (_x17 : ¬ p 2 6) (_x9 : p 1 3) (_x19 : p 3 4) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 0 2 := Classical.byContradiction (fun t => c8351 h t _x9 _x19 _x11 _x15)
  have h2 : ¬ p 0 5 := fun t => c74 h t h1 _x15 _x19 _x9 _x11
  have h3 : ¬ p 1 6 := fun t => c8331 h t _x11 _x15
  have h4 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h5 : ¬ p 0 1 := fun t => c8355 h t _x17 _x9 _x19 _x11 _x15
  have h6 : p 2 7 := Classical.byContradiction (fun t => c995 h h2 h5 h3 _x17 t h0)
  have h7 : ¬ p 4 6 := fun t => c8356 h t _x17 _x9 _x19 _x11 _x15
  have h8 : p 4 7 := Classical.byContradiction (fun t => c1451 h h2 h5 h3 h7 t h0)
  have h9 : ¬ p 2 5 := fun t => c2228 h _x11 _x9 _x19 h8 h6 t
  have h10 : ¬ p 3 6 := fun t => c1774 h h4 h1 h6 h8 _x19 t
  have h11 : p 1 4 := Classical.byContradiction (fun t => c693 h h2 h5 t h7 _x17 h9)
  have h12 : p 0 7 := Classical.byContradiction (fun t => c993 h t h5 h3 _x17 h9 h0)
  have h13 : p 2 3 := Classical.byContradiction (fun t => c401 h h2 h5 h3 h10 t h9)
  exact c302 h h12 h1 h13 _x9 h11 h8
theorem c8358 (_x9 : p 1 3) (_x19 : p 3 4) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 1 6 := fun t => c8331 h t _x11 _x15
  have h2 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h3 : p 0 2 := Classical.byContradiction (fun t => c8351 h t _x9 _x19 _x11 _x15)
  have h4 : ¬ p 0 3 := fun t => c5541 h t h3
  have h5 : ¬ p 0 5 := fun t => c74 h t h3 _x15 _x19 _x9 _x11
  have h6 : p 2 6 := Classical.byContradiction (fun t => c8357 h t _x9 _x19 _x11 _x15)
  have h7 : ¬ p 0 1 := fun t => c138 h h2 t _x9 _x19 _x15 h6
  have h8 : ¬ p 5 6 := fun t => c2104 h _x11 _x9 _x19 _x15 h6 t
  have h9 : p 3 7 := Classical.byContradiction (fun t => c1383 h h4 h7 h1 h8 h0 t)
  have h10 : ¬ p 0 7 := fun t => c1816 h t h2 h6 _x15 _x19 h9
  have h11 : ¬ p 4 7 := fun t => c5619 h t h9 _x9 h8 h3
  have h12 : p 4 6 := Classical.byContradiction (fun t => c1451 h h5 h7 h1 t h11 h0)
  have h13 : ¬ p 2 5 := fun t => c2108 h _x11 _x9 _x19 h12 h6 t
  have h14 : ¬ p 2 7 := fun t => c1770 h h2 h3 t h9 _x19 h12
  exact c997 h h10 h7 h1 h8 h13 h14
theorem c8359 (_x18 : ¬ p 2 7) (_x16 : ¬ p 2 5) (_x5 : ¬ p 0 5) (_x24 : p 4 6) (_x1 : ¬ p 0 1) (_x17 : p 2 6) (_x3 : ¬ p 0 3) (_x9 : ¬ p 1 3) (_x19 : p 3 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 1 2 := Classical.byContradiction (fun t => c567 h _x5 _x3 _x9 t _x18 h0)
  have h2 : p 3 7 := Classical.byContradiction (fun t => c501 h _x5 _x1 _x9 t _x18 _x16)
  have h3 : p 1 7 := Classical.byContradiction (fun t => c571 h _x5 _x3 _x9 t _x18 _x16)
  exact c2294 h h3 h1 _x17 _x24 _x19 h2
theorem c8360 (_x16 : ¬ p 2 5) (_x5 : ¬ p 0 5) (_x24 : p 4 6) (_x1 : ¬ p 0 1) (_x17 : p 2 6) (_x2 : p 0 2) (_x19 : p 3 4) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 0 3 := fun t => c5541 h t _x2
  have h2 : ¬ p 1 3 := fun t => c8358 h t _x19 _x11 _x15
  have h3 : ¬ p 1 6 := fun t => c8331 h t _x11 _x15
  have h4 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h5 : p 2 7 := Classical.byContradiction (fun t => c8359 h t _x16 _x5 _x24 _x1 _x17 h1 h2 _x19)
  have h6 : ¬ p 3 7 := fun t => c1770 h h4 _x2 h5 t _x19 _x24
  have h7 : p 3 6 := Classical.byContradiction (fun t => c1379 h _x5 _x1 h3 t h6 h0)
  have h8 : p 5 6 := Classical.byContradiction (fun t => c1383 h h1 _x1 h3 t h0 h6)
  have h9 : p 1 2 := Classical.byContradiction (fun t => c487 h h1 _x1 t _x16 h0 h6)
  exact c2056 h _x11 h9 _x15 _x19 h7 h8
theorem c8361 (_x5 : ¬ p 0 5) (_x24 : p 4 6) (_x1 : ¬ p 0 1) (_x17 : p 2 6) (_x2 : p 0 2) (_x19 : p 3 4) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 0 3 := fun t => c5541 h t _x2
  have h2 : ¬ p 1 6 := fun t => c8331 h t _x11 _x15
  have h3 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h4 : p 2 5 := Classical.byContradiction (fun t => c8360 h t _x5 _x24 _x1 _x17 _x2 _x19 _x11 _x15)
  have h5 : ¬ p 3 5 := fun t => c1538 h h3 _x2 h4 t _x19 _x24
  have h6 : ¬ p 1 4 := fun t => c742 h h3 _x2 h4 _x11 t _x24
  have h7 : p 4 7 := Classical.byContradiction (fun t => c1199 h h1 _x1 h6 t h0 h5)
  have h8 : ¬ p 1 7 := fun t => c2470 h t _x11 h4 _x17 _x24 h7
  have h9 : p 3 6 := Classical.byContradiction (fun t => c1403 h _x5 h1 t h2 h8 h0)
  have h10 : ¬ p 4 5 := fun t => c1542 h h3 _x2 h4 t _x19 h9
  have h11 : ¬ p 3 7 := fun t => c1760 h h3 _x2 _x15 h7 t h9
  exact c1253 h _x5 h1 h11 h8 h6 h10
theorem c8362 (_x24 : p 4 6) (_x1 : ¬ p 0 1) (_x17 : p 2 6) (_x2 : p 0 2) (_x19 : p 3 4) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 0 3 := fun t => c5541 h t _x2
  have h2 : ¬ p 1 6 := fun t => c8331 h t _x11 _x15
  have h3 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h4 : p 0 5 := Classical.byContradiction (fun t => c8361 h t _x24 _x1 _x17 _x2 _x19 _x11 _x15)
  have h5 : ¬ p 1 2 := fun t => c782 h h3 h4 _x11 t _x15 _x24
  have h6 : ¬ p 1 4 := fun t => c754 h h4 _x2 _x17 _x24 t _x11
  have h7 : ¬ p 3 5 := fun t => c1628 h h3 h4 t _x19 _x15 _x17
  have h8 : p 2 7 := Classical.byContradiction (fun t => c491 h h1 _x1 h5 t h0 h7)
  have h9 : p 4 7 := Classical.byContradiction (fun t => c1199 h h1 _x1 h6 t h0 h7)
  have h10 : ¬ p 3 7 := fun t => c1770 h h3 _x2 h8 t _x19 _x24
  have h11 : ¬ p 5 6 := fun t => c1916 h h4 _x2 h8 h9 _x24 t
  exact c1383 h h1 _x1 h2 h11 h0 h10
theorem c8363 (_x5 : p 0 5) (_x1 : ¬ p 0 1) (_x17 : p 2 6) (_x2 : p 0 2) (_x19 : p 3 4) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 4 6 := fun t => c8362 h t _x1 _x17 _x2 _x19 _x11 _x15
  have h2 : ¬ p 0 3 := fun t => c5541 h t _x2
  have h3 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h4 : ¬ p 1 4 := fun t => c784 h h3 _x5 _x11 t _x15 _x17
  have h5 : ¬ p 3 5 := fun t => c1628 h h3 _x5 t _x19 _x15 _x17
  have h6 : p 4 7 := Classical.byContradiction (fun t => c1199 h h2 _x1 h4 t h0 h5)
  have h7 : p 5 6 := Classical.byContradiction (fun t => c1079 h h2 _x1 h4 h1 t h5)
  have h8 : ¬ p 1 7 := fun t => c860 h _x5 _x2 _x15 h6 t _x11
  have h9 : ¬ p 0 7 := fun t => c1950 h t _x5 h7 _x17 _x15 h6
  have h10 : ¬ p 3 6 := fun t => c1528 h _x5 _x2 _x15 _x19 t h7
  exact c1333 h h9 h2 h10 h1 h4 h8
theorem c8364 (_x26 : p 5 6) (_x25 : p 4 7) (_x23 : p 4 5) (_x5 : ¬ p 0 5) (_x1 : ¬ p 0 1) (_x2 : p 0 2) (_x9 : ¬ p 1 3) (_x19 : p 3 4) (_x6 : p 0 6) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 2 7 := fun t => c1914 h _x6 _x2 t _x25 _x23 _x26
  have h2 : ¬ p 2 3 := fun t => c1514 h _x6 _x2 t _x19 _x23 _x26
  exact c495 h _x5 _x1 _x9 h2 h1 h0
theorem c8365 (_x1 : ¬ p 0 1) (_x17 : p 2 6) (_x2 : p 0 2) (_x19 : p 3 4) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 0 3 := fun t => c5541 h t _x2
  have h2 : ¬ p 1 3 := fun t => c8358 h t _x19 _x11 _x15
  have h3 : ¬ p 1 6 := fun t => c8331 h t _x11 _x15
  have h4 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h5 : ¬ p 4 6 := fun t => c8362 h t _x1 _x17 _x2 _x19 _x11 _x15
  have h6 : ¬ p 0 5 := fun t => c8363 h t _x1 _x17 _x2 _x19 _x11 _x15
  have h7 : p 4 5 := Classical.byContradiction (fun t => c1113 h h6 h1 h2 h3 h5 t)
  have h8 : p 4 7 := Classical.byContradiction (fun t => c1451 h h6 _x1 h3 h5 t h0)
  have h9 : ¬ p 5 6 := fun t => c8364 h t h8 h7 h6 _x1 _x2 h2 _x19 h4
  have h10 : p 3 7 := Classical.byContradiction (fun t => c1383 h h1 _x1 h3 h9 h0 t)
  have h11 : p 0 7 := Classical.byContradiction (fun t => c1393 h t h1 h2 h3 h9 h0)
  exact c1816 h h11 h4 _x17 _x15 _x19 h10
theorem c8366 (_x24 : ¬ p 4 6) (_x17 : p 2 6) (_x2 : p 0 2) (_x19 : p 3 4) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h2 : p 0 1 := Classical.byContradiction (fun t => c8365 h t _x17 _x2 _x19 _x11 _x15)
  have h3 : ¬ p 4 5 := fun t => c702 h h1 h2 _x11 t _x15 _x17
  have h4 : ¬ p 3 5 := fun t => c44 h _x2 h2 _x11 t _x19 _x15
  have h5 : ¬ p 0 3 := fun t => c5541 h t _x2
  have h6 : ¬ p 1 3 := fun t => c8358 h t _x19 _x11 _x15
  have h7 : ¬ p 1 6 := fun t => c8331 h t _x11 _x15
  have h8 : p 4 7 := Classical.byContradiction (fun t => c2503 h h7 h6 h4 h0 t _x24)
  have h9 : p 3 7 := Classical.byContradiction (fun t => c2517 h h7 h6 t h0 h3 _x24)
  have h10 : p 0 5 := Classical.byContradiction (fun t => c1113 h t h5 h6 h7 _x24 h3)
  have h11 : ¬ p 1 7 := fun t => c860 h h10 _x2 _x15 h8 t _x11
  have h12 : ¬ p 0 7 := fun t => c1816 h t h1 _x17 _x15 _x19 h9
  have h13 : ¬ p 3 6 := fun t => c1760 h h1 _x2 _x15 h8 h9 t
  have h14 : ¬ p 1 4 := fun t => c784 h h1 h10 _x11 t _x15 _x17
  exact c1333 h h12 h5 h13 _x24 h14 h11
theorem c8367 (_x17 : p 2 6) (_x2 : p 0 2) (_x19 : p 3 4) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 0 3 := fun t => c5541 h t _x2
  have h2 : ¬ p 1 3 := fun t => c8358 h t _x19 _x11 _x15
  have h3 : ¬ p 1 6 := fun t => c8331 h t _x11 _x15
  have h4 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h5 : p 0 1 := Classical.byContradiction (fun t => c8365 h t _x17 _x2 _x19 _x11 _x15)
  have h6 : ¬ p 4 5 := fun t => c702 h h4 h5 _x11 t _x15 _x17
  have h7 : p 4 6 := Classical.byContradiction (fun t => c8366 h t _x17 _x2 _x19 _x11 _x15)
  have h8 : ¬ p 2 5 := fun t => c698 h h4 h5 _x11 t _x15 h7
  have h9 : ¬ p 5 6 := fun t => c708 h _x2 h5 _x11 t h7 _x15
  have h10 : p 0 7 := Classical.byContradiction (fun t => c1393 h t h1 h2 h3 h9 h0)
  have h11 : ¬ p 3 7 := fun t => c1766 h h10 _x2 _x17 h7 _x19 t
  have h12 : p 2 7 := Classical.byContradiction (fun t => c2391 h h3 h2 h11 t h8 h9)
  have h13 : p 4 7 := Classical.byContradiction (fun t => c2513 h h3 h2 h11 t h6 h9)
  have h14 : ¬ p 1 4 := fun t => c918 h h10 h5 t h7 _x17 h12
  have h15 : ¬ p 3 6 := fun t => c1774 h h4 _x2 h12 h13 _x19 t
  exact c2527 h h3 h14 h6 h0 h11 h15
theorem c8368 (_x22 : ¬ p 3 7) (_x7 : p 0 7) (_x25 : p 4 7) (_x24 : p 4 6) (_x17 : ¬ p 2 6) (_x2 : p 0 2) (_x9 : ¬ p 1 3) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 0 3 := fun t => c5541 h t _x2
  have h2 : ¬ p 1 6 := fun t => c8331 h t _x11 _x15
  have h3 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h4 : p 2 5 := Classical.byContradiction (fun t => c2395 h h2 _x9 _x22 h0 t _x17)
  have h5 : ¬ p 0 1 := fun t => c698 h h3 t _x11 h4 _x15 _x24
  have h6 : ¬ p 5 6 := fun t => c1902 h _x7 _x2 h4 t _x24 _x25
  exact c1383 h h1 h5 h2 h6 h0 _x22
theorem c8369 (_x7 : p 0 7) (_x23 : ¬ p 4 5) (_x25 : p 4 7) (_x24 : p 4 6) (_x2 : p 0 2) (_x19 : p 3 4) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 2 6 := fun t => c8367 h t _x2 _x19 _x11 _x15
  have h2 : ¬ p 1 3 := fun t => c8358 h t _x19 _x11 _x15
  have h3 : ¬ p 1 6 := fun t => c8331 h t _x11 _x15
  have h4 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h5 : p 3 7 := Classical.byContradiction (fun t => c8368 h t _x7 _x25 _x24 h1 _x2 h2 _x11 _x15)
  have h6 : ¬ p 2 3 := fun t => c1822 h _x7 h4 _x24 _x15 t h5
  have h7 : ¬ p 2 7 := fun t => c1770 h h4 _x2 t h5 _x19 _x24
  have h8 : p 1 4 := Classical.byContradiction (fun t => c2219 h t h2 h6 h7 h0 _x23)
  have h9 : p 5 6 := Classical.byContradiction (fun t => c2379 h h3 h2 h6 h7 h0 t)
  exact c734 h h4 _x2 _x15 h8 _x11 h9
theorem c8370 (_x23 : ¬ p 4 5) (_x25 : p 4 7) (_x24 : p 4 6) (_x2 : p 0 2) (_x19 : p 3 4) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 0 3 := fun t => c5541 h t _x2
  have h2 : ¬ p 1 3 := fun t => c8358 h t _x19 _x11 _x15
  have h3 : ¬ p 1 6 := fun t => c8331 h t _x11 _x15
  have h4 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h5 : ¬ p 0 7 := fun t => c8369 h t _x23 _x25 _x24 _x2 _x19 _x11 _x15
  have h6 : p 5 6 := Classical.byContradiction (fun t => c1393 h h5 h1 h2 h3 t h0)
  have h7 : p 1 4 := Classical.byContradiction (fun t => c1225 h h5 h1 h2 t _x23 h0)
  exact c734 h h4 _x2 _x15 h7 _x11 h6
theorem c8371 (_x7 : ¬ p 0 7) (_x23 : p 4 5) (_x25 : p 4 7) (_x17 : ¬ p 2 6) (_x2 : p 0 2) (_x9 : ¬ p 1 3) (_x12 : ¬ p 1 6) (_x6 : p 0 6) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 0 3 := fun t => c5541 h t _x2
  have h2 : p 2 7 := Classical.byContradiction (fun t => c645 h _x7 h1 _x9 _x12 _x17 t)
  have h3 : p 5 6 := Classical.byContradiction (fun t => c1393 h _x7 h1 _x9 _x12 t h0)
  exact c1914 h _x6 _x2 h2 _x25 _x23 h3
theorem c8372 (_x25 : p 4 7) (_x24 : p 4 6) (_x2 : p 0 2) (_x19 : p 3 4) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 2 6 := fun t => c8367 h t _x2 _x19 _x11 _x15
  have h1 : ¬ p 0 3 := fun t => c5541 h t _x2
  have h2 : ¬ p 1 3 := fun t => c8358 h t _x19 _x11 _x15
  have h3 : ¬ p 1 6 := fun t => c8331 h t _x11 _x15
  have h4 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h5 : p 4 5 := Classical.byContradiction (fun t => c8370 h t _x25 _x24 _x2 _x19 _x11 _x15)
  have h6 : p 0 7 := Classical.byContradiction (fun t => c8371 h t h5 _x25 h0 _x2 h2 h3 h4)
  have h7 : p 3 7 := Classical.byContradiction (fun t => c8368 h t h6 _x25 _x24 h0 _x2 h2 _x11 _x15)
  have h8 : ¬ p 0 1 := fun t => c1206 h h6 t _x11 h5 _x19 h7
  have h9 : ¬ p 5 6 := fun t => c2040 h h6 h4 t h5 _x19 h7
  have h10 : ¬ p 2 3 := fun t => c1822 h h6 h4 _x24 _x15 t h7
  have h11 : ¬ p 2 5 := fun t => c1662 h h6 _x2 t h5 _x19 h7
  exact c405 h h1 h8 h3 h9 h11 h10
theorem c8373 (_x23 : p 4 5) (_x26 : ¬ p 5 6) (_x7 : p 0 7) (_x24 : p 4 6) (_x2 : p 0 2) (_x19 : p 3 4) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 4 7 := fun t => c8372 h t _x24 _x2 _x19 _x11 _x15
  have h2 : ¬ p 2 6 := fun t => c8367 h t _x2 _x19 _x11 _x15
  have h3 : ¬ p 0 3 := fun t => c5541 h t _x2
  have h4 : ¬ p 1 3 := fun t => c8358 h t _x19 _x11 _x15
  have h5 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h6 : ¬ p 1 2 := fun t => c726 h h5 _x2 t _x11 _x23 _x24
  have h7 : ¬ p 1 7 := fun t => c858 h _x7 _x2 _x15 _x23 _x11 t
  have h8 : p 1 4 := Classical.byContradiction (fun t => c2439 h t h6 h2 _x26 h0 h1)
  have h9 : p 0 5 := Classical.byContradiction (fun t => c447 h t h3 h4 h6 h2 _x26)
  have h10 : p 2 3 := Classical.byContradiction (fun t => c2377 h h7 h4 t h2 _x26 h0)
  exact c66 h h9 _x2 h10 _x19 h8 _x11
theorem c8374 (_x26 : ¬ p 5 6) (_x7 : p 0 7) (_x24 : p 4 6) (_x2 : p 0 2) (_x19 : p 3 4) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 4 7 := fun t => c8372 h t _x24 _x2 _x19 _x11 _x15
  have h1 : ¬ p 1 3 := fun t => c8358 h t _x19 _x11 _x15
  have h2 : ¬ p 1 6 := fun t => c8331 h t _x11 _x15
  have h3 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h4 : ¬ p 4 5 := fun t => c8373 h t _x26 _x7 _x24 _x2 _x19 _x11 _x15
  have h5 : p 3 7 := Classical.byContradiction (fun t => c2513 h h2 h1 t h0 h4 _x26)
  have h6 : ¬ p 2 3 := fun t => c1822 h _x7 h3 _x24 _x15 t h5
  have h7 : ¬ p 3 6 := fun t => c1758 h _x7 _x2 _x15 _x24 t h5
  have h8 : ¬ p 2 7 := fun t => c1770 h h3 _x2 t h5 _x19 _x24
  exact c2581 h h8 h6 h7 _x26 h4 h0
theorem c8375 (_x26 : p 5 6) (_x24 : p 4 6) (_x2 : p 0 2) (_x19 : p 3 4) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 4 7 := fun t => c8372 h t _x24 _x2 _x19 _x11 _x15
  have h2 : ¬ p 0 3 := fun t => c5541 h t _x2
  have h3 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h4 : ¬ p 0 1 := fun t => c708 h _x2 t _x11 _x26 _x24 _x15
  have h5 : ¬ p 3 5 := fun t => c1526 h h3 _x2 _x15 _x19 t _x26
  have h6 : ¬ p 1 4 := fun t => c734 h h3 _x2 _x15 t _x11 _x26
  exact c1199 h h2 h4 h6 h1 h0 h5
theorem c8376 (_x24 : p 4 6) (_x2 : p 0 2) (_x19 : p 3 4) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 0 3 := fun t => c5541 h t _x2
  have h2 : ¬ p 1 3 := fun t => c8358 h t _x19 _x11 _x15
  have h3 : ¬ p 1 6 := fun t => c8331 h t _x11 _x15
  have h4 : ¬ p 5 6 := fun t => c8375 h t _x24 _x2 _x19 _x11 _x15
  have h5 : p 0 7 := Classical.byContradiction (fun t => c1393 h t h1 h2 h3 h4 h0)
  exact c8374 h h4 h5 _x24 _x2 _x19 _x11 _x15
theorem c8377 (_x25 : ¬ p 4 7) (_x26 : ¬ p 5 6) (_x7 : p 0 7) (_x2 : p 0 2) (_x19 : p 3 4) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 4 6 := fun t => c8376 h t _x2 _x19 _x11 _x15
  have h2 : ¬ p 0 3 := fun t => c5541 h t _x2
  have h3 : ¬ p 1 3 := fun t => c8358 h t _x19 _x11 _x15
  have h4 : ¬ p 1 6 := fun t => c8331 h t _x11 _x15
  have h5 : p 3 5 := Classical.byContradiction (fun t => c2503 h h4 h3 t h0 _x25 h1)
  have h6 : ¬ p 0 1 := fun t => c44 h _x2 t _x11 h5 _x19 _x15
  have h7 : p 3 7 := Classical.byContradiction (fun t => c1383 h h2 h6 h4 _x26 h0 t)
  have h8 : p 0 4 := Classical.byContradiction (fun t => c1455 h t h6 h4 _x26 h0 _x25)
  have h9 : ¬ p 1 2 := fun t => c534 h _x7 _x2 t _x11 h5 h7
  have h10 : ¬ p 2 5 := fun t => c1722 h _x7 h8 _x15 t h5 h7
  exact c2431 h h4 h9 h10 h0 _x25 h1
theorem c8378 (_x1 : ¬ p 0 1) (_x25 : p 4 7) (_x26 : ¬ p 5 6) (_x2 : p 0 2) (_x19 : p 3 4) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 2 6 := fun t => c8367 h t _x2 _x19 _x11 _x15
  have h2 : ¬ p 0 3 := fun t => c5541 h t _x2
  have h3 : ¬ p 1 3 := fun t => c8358 h t _x19 _x11 _x15
  have h4 : ¬ p 1 6 := fun t => c8331 h t _x11 _x15
  have h5 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h6 : p 3 7 := Classical.byContradiction (fun t => c1383 h h2 _x1 h4 _x26 h0 t)
  have h7 : ¬ p 3 6 := fun t => c1760 h h5 _x2 _x15 _x25 h6 t
  have h8 : p 1 7 := Classical.byContradiction (fun t => c1391 h h2 _x1 t h0 _x26 h7)
  have h9 : ¬ p 0 5 := fun t => c860 h t _x2 _x15 _x25 h8 _x11
  have h10 : ¬ p 2 5 := fun t => c2272 h h8 _x11 t _x15 _x19 h6
  exact c451 h h9 h2 h3 h4 h1 h10
theorem c8379 (_x26 : ¬ p 5 6) (_x7 : p 0 7) (_x2 : p 0 2) (_x19 : p 3 4) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 4 6 := fun t => c8376 h t _x2 _x19 _x11 _x15
  have h2 : ¬ p 2 6 := fun t => c8367 h t _x2 _x19 _x11 _x15
  have h3 : ¬ p 1 3 := fun t => c8358 h t _x19 _x11 _x15
  have h4 : ¬ p 1 6 := fun t => c8331 h t _x11 _x15
  have h5 : p 4 7 := Classical.byContradiction (fun t => c8377 h t _x26 _x7 _x2 _x19 _x11 _x15)
  have h6 : p 0 1 := Classical.byContradiction (fun t => c8378 h t h5 _x26 _x2 _x19 _x11 _x15)
  have h7 : ¬ p 3 5 := fun t => c44 h _x2 h6 _x11 t _x19 _x15
  have h8 : ¬ p 2 5 := fun t => c818 h _x7 h6 _x11 t _x15 h5
  have h9 : p 2 7 := Classical.byContradiction (fun t => c2383 h h4 h3 h7 h0 t h2)
  have h10 : p 1 4 := Classical.byContradiction (fun t => c2111 h t h3 h7 h8 h2 h1)
  have h11 : p 3 7 := Classical.byContradiction (fun t => c2395 h h4 h3 t h0 h8 h2)
  exact c272 h _x2 h6 h10 _x19 h11 h9
theorem c8380 (_x7 : p 0 7) (_x2 : p 0 2) (_x19 : p 3 4) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 4 6 := fun t => c8376 h t _x2 _x19 _x11 _x15
  have h2 : ¬ p 2 6 := fun t => c8367 h t _x2 _x19 _x11 _x15
  have h3 : ¬ p 1 3 := fun t => c8358 h t _x19 _x11 _x15
  have h4 : ¬ p 1 6 := fun t => c8331 h t _x11 _x15
  have h5 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h6 : p 5 6 := Classical.byContradiction (fun t => c8379 h t _x7 _x2 _x19 _x11 _x15)
  have h7 : ¬ p 3 5 := fun t => c1526 h h5 _x2 _x15 _x19 t h6
  have h8 : ¬ p 1 4 := fun t => c734 h h5 _x2 _x15 t _x11 h6
  have h9 : p 4 7 := Classical.byContradiction (fun t => c2503 h h4 h3 h7 h0 t h1)
  have h10 : p 2 5 := Classical.byContradiction (fun t => c2111 h h8 h3 h7 t h2 h1)
  exact c1966 h _x7 h5 h6 h10 _x15 h9
theorem c8381 (_x2 : p 0 2) (_x19 : p 3 4) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 1 3 := fun t => c8358 h t _x19 _x11 _x15
  have h2 : ¬ p 1 6 := fun t => c8331 h t _x11 _x15
  have h3 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h4 : ¬ p 0 3 := fun t => c5541 h t _x2
  have h5 : ¬ p 2 6 := fun t => c8367 h t _x2 _x19 _x11 _x15
  have h6 : ¬ p 4 6 := fun t => c8376 h t _x2 _x19 _x11 _x15
  have h7 : ¬ p 0 7 := fun t => c8380 h t _x2 _x19 _x11 _x15
  have h8 : p 2 7 := Classical.byContradiction (fun t => c645 h h7 h4 h1 h2 h5 t)
  have h9 : p 5 6 := Classical.byContradiction (fun t => c1393 h h7 h4 h1 h2 t h0)
  have h10 : p 4 7 := Classical.byContradiction (fun t => c1321 h h7 h4 h1 h2 h6 t)
  have h11 : ¬ p 4 5 := fun t => c8371 h h7 t h10 h5 _x2 h1 h2 h3
  have h12 : ¬ p 3 6 := fun t => c1774 h h3 _x2 h8 h10 _x19 t
  have h13 : ¬ p 1 7 := fun t => c1024 h h3 _x2 h8 t _x11 h9
  exact c2505 h h13 h1 h12 h6 h11 h0
theorem c8382 (_x24 : ¬ p 4 6) (_x17 : ¬ p 2 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x7 : ¬ p 0 7) (_x19 : p 3 4) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 0 2 := fun t => c8381 h t _x19 _x11 _x15
  have h2 : ¬ p 1 3 := fun t => c8358 h t _x19 _x11 _x15
  have h3 : ¬ p 1 6 := fun t => c8331 h t _x11 _x15
  have h4 : p 3 7 := Classical.byContradiction (fun t => c633 h _x7 h1 _x17 h3 h2 t)
  have h5 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h6 : p 4 5 := Classical.byContradiction (fun t => c1905 h _x7 h1 _x17 _x24 t h0)
  have h7 : ¬ p 0 3 := fun t => c1986 h h5 t h4 _x25 h6 _x26
  have h8 : p 2 7 := Classical.byContradiction (fun t => c645 h _x7 h7 h2 h3 _x17 t)
  have h9 : p 1 4 := Classical.byContradiction (fun t => c203 h h7 h1 _x17 _x24 t h2)
  have h10 : ¬ p 1 2 := fun t => c2198 h _x11 t h8 h4 _x19 h6
  have h11 : ¬ p 3 5 := fun t => c2252 h _x11 h9 _x15 h8 h4 t
  exact c529 h _x7 h1 h10 h2 h11 h0
theorem c8383 (_x17 : ¬ p 2 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x7 : ¬ p 0 7) (_x19 : p 3 4) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 0 2 := fun t => c8381 h t _x19 _x11 _x15
  have h2 : ¬ p 1 3 := fun t => c8358 h t _x19 _x11 _x15
  have h3 : ¬ p 1 6 := fun t => c8331 h t _x11 _x15
  have h4 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h5 : p 3 7 := Classical.byContradiction (fun t => c633 h _x7 h1 _x17 h3 h2 t)
  have h6 : p 4 6 := Classical.byContradiction (fun t => c8382 h t _x17 _x25 _x26 _x7 _x19 _x11 _x15)
  have h7 : ¬ p 1 7 := fun t => c2552 h t _x11 _x26 h6 _x19 h5
  have h8 : p 0 5 := Classical.byContradiction (fun t => c1019 h t h1 _x17 h3 h7 h0)
  have h9 : ¬ p 1 2 := fun t => c782 h h4 h8 _x11 t _x15 h6
  have h10 : ¬ p 3 5 := fun t => c2016 h h4 h8 t h5 _x25 h6
  exact c529 h _x7 h1 h9 h2 h10 h0
theorem c8384 (_x20 : ¬ p 3 5) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x7 : ¬ p 0 7) (_x19 : p 3 4) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 2 6 := Classical.byContradiction (fun t => c8383 h t _x25 _x26 _x7 _x19 _x11 _x15)
  have h2 : ¬ p 1 7 := fun t => c2478 h t _x11 _x26 h1 _x15 _x25
  have h3 : ¬ p 0 2 := fun t => c8381 h t _x19 _x11 _x15
  have h4 : ¬ p 1 3 := fun t => c8358 h t _x19 _x11 _x15
  have h5 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h6 : p 1 2 := Classical.byContradiction (fun t => c529 h _x7 h3 t h4 _x20 h0)
  have h7 : p 2 5 := Classical.byContradiction (fun t => c553 h _x7 h3 t _x20 h4 h2)
  have h8 : ¬ p 2 7 := fun t => c2444 h _x11 h6 t _x25 _x24 _x26
  have h9 : ¬ p 0 5 := fun t => c782 h h5 t _x11 h6 _x15 _x24
  have h10 : ¬ p 2 3 := fun t => c2044 h _x11 h6 t _x19 _x24 _x26
  have h11 : ¬ p 0 1 := fun t => c698 h h5 t _x11 h7 _x15 _x24
  exact c495 h h9 h11 h4 h10 h8 h0
theorem c8385 (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x7 : ¬ p 0 7) (_x19 : p 3 4) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 2 6 := Classical.byContradiction (fun t => c8383 h t _x25 _x26 _x7 _x19 _x11 _x15)
  have h2 : ¬ p 0 2 := fun t => c8381 h t _x19 _x11 _x15
  have h3 : ¬ p 1 3 := fun t => c8358 h t _x19 _x11 _x15
  have h4 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h5 : p 3 5 := Classical.byContradiction (fun t => c8384 h t _x24 _x25 _x26 _x7 _x19 _x11 _x15)
  have h6 : ¬ p 0 5 := fun t => c1628 h h4 t h5 _x19 _x15 h1
  have h7 : ¬ p 1 2 := fun t => c2082 h _x11 t h1 _x24 _x19 h5
  have h8 : ¬ p 3 7 := fun t => c2608 h h1 _x15 _x25 t h5 _x26
  exact c531 h h6 h2 h7 h3 h8 h0
theorem c8386 (_x20 : p 3 5) (_x24 : ¬ p 4 6) (_x13 : ¬ p 1 7) (_x17 : p 2 6) (_x7 : ¬ p 0 7) (_x2 : ¬ p 0 2) (_x9 : ¬ p 1 3) (_x19 : p 3 4) (_x12 : ¬ p 1 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h2 : ¬ p 0 5 := fun t => c1628 h h1 t _x20 _x19 _x15 _x17
  have h3 : p 4 5 := Classical.byContradiction (fun t => c1489 h _x7 h2 t _x24 _x12 _x13)
  have h4 : p 0 4 := Classical.byContradiction (fun t => c1475 h h2 t _x24 _x12 _x13 h0)
  have h5 : p 2 3 := Classical.byContradiction (fun t => c543 h h2 _x2 t _x9 _x13 h0)
  exact c1616 h h1 h4 h3 _x20 h5 _x17
theorem c8387 (_x25 : p 4 7) (_x26 : p 5 6) (_x7 : ¬ p 0 7) (_x19 : p 3 4) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 0 2 := fun t => c8381 h t _x19 _x11 _x15
  have h2 : ¬ p 1 3 := fun t => c8358 h t _x19 _x11 _x15
  have h3 : ¬ p 1 6 := fun t => c8331 h t _x11 _x15
  have h4 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h5 : p 2 6 := Classical.byContradiction (fun t => c8383 h t _x25 _x26 _x7 _x19 _x11 _x15)
  have h6 : ¬ p 1 7 := fun t => c2478 h t _x11 _x26 h5 _x15 _x25
  have h7 : ¬ p 4 6 := fun t => c8385 h t _x25 _x26 _x7 _x19 _x11 _x15
  have h8 : ¬ p 3 5 := fun t => c8386 h t h7 h6 h5 _x7 h1 h2 _x19 h3 _x15
  have h9 : p 1 2 := Classical.byContradiction (fun t => c529 h _x7 h1 t h2 h8 h0)
  have h10 : ¬ p 0 4 := fun t => c766 h h4 t _x15 h9 _x11 _x26
  have h11 : ¬ p 3 6 := fun t => c2056 h _x11 h9 _x15 _x19 t _x26
  exact c1351 h _x7 h10 h7 h11 h2 h6
theorem c8388 (_x24 : ¬ p 4 6) (_x26 : p 5 6) (_x7 : ¬ p 0 7) (_x19 : p 3 4) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 4 7 := fun t => c8387 h t _x26 _x7 _x19 _x11 _x15
  have h2 : ¬ p 0 2 := fun t => c8381 h t _x19 _x11 _x15
  have h3 : ¬ p 1 3 := fun t => c8358 h t _x19 _x11 _x15
  have h4 : ¬ p 1 6 := fun t => c8331 h t _x11 _x15
  have h5 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h6 : p 0 3 := Classical.byContradiction (fun t => c1321 h _x7 t h3 h4 _x24 h1)
  have h7 : p 1 2 := Classical.byContradiction (fun t => c937 h _x7 h2 t h4 _x24 h1)
  have h8 : p 3 5 := Classical.byContradiction (fun t => c2503 h h4 h3 t h0 h1 _x24)
  have h9 : ¬ p 0 5 := fun t => c104 h t h6 _x19 _x15 h7 _x11
  have h10 : ¬ p 2 5 := fun t => c1574 h h5 h6 _x19 _x15 t _x26
  have h11 : ¬ p 2 6 := fun t => c462 h h5 h6 h8 _x11 h7 t
  exact c1941 h _x7 h9 h10 h11 _x24 h1
theorem c8389 (_x17 : ¬ p 2 6) (_x20 : p 3 5) (_x26 : p 5 6) (_x7 : ¬ p 0 7) (_x19 : p 3 4) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : p 4 6 := Classical.byContradiction (fun t => c8388 h t _x26 _x7 _x19 _x11 _x15)
  have h1 : ¬ p 4 7 := fun t => c8387 h t _x26 _x7 _x19 _x11 _x15
  have h2 : ¬ p 0 2 := fun t => c8381 h t _x19 _x11 _x15
  have h3 : ¬ p 1 3 := fun t => c8358 h t _x19 _x11 _x15
  have h4 : ¬ p 1 6 := fun t => c8331 h t _x11 _x15
  have h5 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h6 : p 3 7 := Classical.byContradiction (fun t => c633 h _x7 h2 _x17 h4 h3 t)
  have h7 : p 1 4 := Classical.byContradiction (fun t => c945 h _x7 h2 _x17 h4 t h1)
  have h8 : ¬ p 2 7 := fun t => c2606 h t _x15 h0 _x26 _x20 h6
  have h9 : ¬ p 0 3 := fun t => c1126 h h5 t _x20 _x11 h7 h0
  exact c645 h _x7 h9 h3 h4 _x17 h8
theorem c8390 (_x20 : p 3 5) (_x26 : p 5 6) (_x7 : ¬ p 0 7) (_x19 : p 3 4) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 4 6 := Classical.byContradiction (fun t => c8388 h t _x26 _x7 _x19 _x11 _x15)
  have h2 : ¬ p 4 7 := fun t => c8387 h t _x26 _x7 _x19 _x11 _x15
  have h3 : ¬ p 0 2 := fun t => c8381 h t _x19 _x11 _x15
  have h4 : ¬ p 1 3 := fun t => c8358 h t _x19 _x11 _x15
  have h5 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h6 : p 2 6 := Classical.byContradiction (fun t => c8389 h t _x20 _x26 _x7 _x19 _x11 _x15)
  have h7 : ¬ p 0 5 := fun t => c1628 h h5 t _x20 _x19 _x15 h6
  have h8 : ¬ p 1 2 := fun t => c2082 h _x11 t h6 h1 _x19 _x20
  have h9 : p 3 7 := Classical.byContradiction (fun t => c531 h h7 h3 h8 h4 t h0)
  have h10 : p 1 4 := Classical.byContradiction (fun t => c843 h h7 h3 h8 t h2 h0)
  have h11 : ¬ p 1 7 := fun t => c2552 h t _x11 _x26 h1 _x19 h9
  have h12 : ¬ p 2 3 := fun t => c2146 h _x11 h10 h1 h6 t _x20
  exact c543 h h7 h3 h12 h4 h11 h0
theorem c8391 (_x26 : p 5 6) (_x7 : ¬ p 0 7) (_x19 : p 3 4) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 0 2 := fun t => c8381 h t _x19 _x11 _x15
  have h2 : ¬ p 1 3 := fun t => c8358 h t _x19 _x11 _x15
  have h3 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h4 : ¬ p 4 7 := fun t => c8387 h t _x26 _x7 _x19 _x11 _x15
  have h5 : p 4 6 := Classical.byContradiction (fun t => c8388 h t _x26 _x7 _x19 _x11 _x15)
  have h6 : ¬ p 3 5 := fun t => c8390 h t _x26 _x7 _x19 _x11 _x15
  have h7 : p 1 2 := Classical.byContradiction (fun t => c529 h _x7 h1 t h2 h6 h0)
  have h8 : ¬ p 2 3 := fun t => c2044 h _x11 h7 t _x19 h5 _x26
  have h9 : ¬ p 0 4 := fun t => c766 h h3 t _x15 h7 _x11 _x26
  exact c1639 h h9 h1 h8 h6 h0 h4
theorem c8392 (_x25 : ¬ p 4 7) (_x14 : p 2 3) (_x5 : ¬ p 0 5) (_x3 : p 0 3) (_x26 : ¬ p 5 6) (_x7 : ¬ p 0 7) (_x2 : ¬ p 0 2) (_x19 : p 3 4) (_x12 : ¬ p 1 6) (_x6 : p 0 6) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 1 2 := Classical.byContradiction (fun t => c1009 h _x7 _x2 t _x12 _x26 h0)
  have h2 : p 1 4 := Classical.byContradiction (fun t => c1493 h _x7 _x5 _x26 _x12 t _x25)
  have h3 : ¬ p 2 6 := fun t => c222 h _x6 _x3 _x19 h2 h1 t
  have h4 : ¬ p 4 6 := fun t => c214 h _x6 _x3 _x14 h1 h2 t
  exact c1907 h _x5 _x2 h3 h4 _x25 h0
theorem c8393 (_x7 : ¬ p 0 7) (_x19 : p 3 4) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 0 2 := fun t => c8381 h t _x19 _x11 _x15
  have h2 : ¬ p 1 3 := fun t => c8358 h t _x19 _x11 _x15
  have h3 : ¬ p 1 6 := fun t => c8331 h t _x11 _x15
  have h4 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h5 : ¬ p 5 6 := fun t => c8391 h t _x7 _x19 _x11 _x15
  have h6 : p 0 3 := Classical.byContradiction (fun t => c1393 h _x7 t h2 h3 h5 h0)
  have h7 : p 1 2 := Classical.byContradiction (fun t => c1009 h _x7 h1 t h3 h5 h0)
  have h8 : ¬ p 0 5 := fun t => c104 h t h6 _x19 _x15 h7 _x11
  have h9 : p 2 3 := Classical.byContradiction (fun t => c423 h h8 h1 t h2 h3 h5)
  have h10 : p 3 7 := Classical.byContradiction (fun t => c1421 h _x7 h8 h5 h3 h2 t)
  have h11 : p 4 7 := Classical.byContradiction (fun t => c8392 h t h9 h8 h6 h5 _x7 h1 _x19 h3 h4)
  have h12 : ¬ p 2 6 := fun t => c1796 h h4 h6 h10 h11 _x15 t
  have h13 : ¬ p 0 1 := fun t => c248 h h6 t h7 _x15 h11 h10
  have h14 : ¬ p 3 5 := fun t => c7672 h h3 h12 h10 h5 h11 _x7 h1 _x15 t
  exact c379 h h1 h13 h2 h14 h5 h12
theorem c8394 (_x8 : p 1 2) (_x25 : p 4 7) (_x26 : ¬ p 5 6) (_x19 : p 3 4) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 0 7 := Classical.byContradiction (fun t => c8393 h t _x19 _x11 _x15)
  have h2 : ¬ p 0 2 := fun t => c8381 h t _x19 _x11 _x15
  have h3 : ¬ p 1 3 := fun t => c8358 h t _x19 _x11 _x15
  have h4 : ¬ p 1 6 := fun t => c8331 h t _x11 _x15
  have h5 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h6 : ¬ p 0 5 := fun t => c902 h h1 t _x11 _x8 _x15 _x25
  have h7 : p 2 3 := Classical.byContradiction (fun t => c423 h h6 h2 t h3 h4 _x26)
  have h8 : ¬ p 2 6 := fun t => c1814 h h1 h5 t h7 _x19 _x25
  have h9 : ¬ p 3 6 := fun t => c1818 h h1 h5 t h7 _x15 _x25
  have h10 : ¬ p 0 1 := fun t => c242 h h1 t _x8 h7 _x19 _x25
  have h11 : p 3 5 := Classical.byContradiction (fun t => c437 h h6 h2 h8 h4 h3 t)
  have h12 : p 3 7 := Classical.byContradiction (fun t => c1379 h h6 h10 h4 h9 t h0)
  exact c2182 h _x11 _x8 _x15 _x25 h12 h11
theorem c8395 (_x14 : p 2 3) (_x8 : ¬ p 1 2) (_x25 : p 4 7) (_x26 : ¬ p 5 6) (_x7 : p 0 7) (_x2 : ¬ p 0 2) (_x9 : ¬ p 1 3) (_x19 : p 3 4) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h2 : ¬ p 2 6 := fun t => c1814 h _x7 h1 t _x14 _x19 _x25
  have h3 : ¬ p 3 6 := fun t => c1818 h _x7 h1 t _x14 _x15 _x25
  have h4 : p 3 7 := Classical.byContradiction (fun t => c2367 h _x9 _x8 h2 _x26 h0 t)
  have h5 : p 0 5 := Classical.byContradiction (fun t => c411 h t _x2 _x8 _x9 h3 _x26)
  have h6 : ¬ p 4 6 := fun t => c1822 h _x7 h1 t _x15 _x14 h4
  have h7 : ¬ p 2 5 := fun t => c1744 h _x7 h5 t _x15 _x19 h4
  have h8 : ¬ p 4 5 := fun t => c1750 h _x7 h5 t _x15 _x14 h4
  exact c2071 h _x9 _x8 h7 h8 h6 h3
theorem c8396 (_x25 : p 4 7) (_x26 : ¬ p 5 6) (_x19 : p 3 4) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 0 7 := Classical.byContradiction (fun t => c8393 h t _x19 _x11 _x15)
  have h2 : ¬ p 0 2 := fun t => c8381 h t _x19 _x11 _x15
  have h3 : ¬ p 1 3 := fun t => c8358 h t _x19 _x11 _x15
  have h4 : ¬ p 1 6 := fun t => c8331 h t _x11 _x15
  have h5 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h6 : ¬ p 1 2 := fun t => c8394 h t _x25 _x26 _x19 _x11 _x15
  have h7 : ¬ p 2 3 := fun t => c8395 h t h6 _x25 _x26 h1 h2 h3 _x19 _x15
  have h8 : p 0 5 := Classical.byContradiction (fun t => c423 h t h2 h7 h3 h4 _x26)
  have h9 : p 3 7 := Classical.byContradiction (fun t => c2355 h h4 h6 h7 t h0 _x26)
  have h10 : p 2 7 := Classical.byContradiction (fun t => c2379 h h4 h3 h7 t h0 _x26)
  have h11 : ¬ p 1 4 := fun t => c904 h h1 h8 _x11 t _x15 h10
  have h12 : ¬ p 2 5 := fun t => c1744 h h1 h8 t _x15 _x19 h9
  have h13 : ¬ p 2 6 := fun t => c1816 h h1 h5 t _x15 _x19 h9
  have h14 : ¬ p 3 6 := fun t => c1820 h h1 h5 t _x19 _x15 h10
  have h15 : p 4 5 := Classical.byContradiction (fun t => c2099 h h11 h3 h7 h13 _x26 t)
  have h16 : p 0 3 := Classical.byContradiction (fun t => c435 h t h2 h12 _x26 h4 h3)
  have h17 : p 1 7 := Classical.byContradiction (fun t => c2417 h t h4 h14 h7 h12 h0)
  exact c1242 h h1 h16 _x19 h15 _x11 h17
theorem c8397 (_x14 : ¬ p 2 3) (_x8 : ¬ p 1 2) (_x26 : ¬ p 5 6) (_x19 : p 3 4) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 4 7 := fun t => c8396 h t _x26 _x19 _x11 _x15
  have h2 : p 0 7 := Classical.byContradiction (fun t => c8393 h t _x19 _x11 _x15)
  have h3 : ¬ p 0 2 := fun t => c8381 h t _x19 _x11 _x15
  have h4 : ¬ p 1 3 := fun t => c8358 h t _x19 _x11 _x15
  have h5 : ¬ p 1 6 := fun t => c8331 h t _x11 _x15
  have h6 : p 0 5 := Classical.byContradiction (fun t => c423 h t h3 _x14 h4 h5 _x26)
  have h7 : p 3 7 := Classical.byContradiction (fun t => c2355 h h5 _x8 _x14 t h0 _x26)
  have h8 : p 2 7 := Classical.byContradiction (fun t => c2379 h h5 h4 _x14 t h0 _x26)
  have h9 : ¬ p 1 4 := fun t => c904 h h2 h6 _x11 t _x15 h8
  have h10 : ¬ p 2 5 := fun t => c1744 h h2 h6 t _x15 _x19 h7
  exact c2215 h h9 h4 _x14 h10 h0 h1
theorem c8398 (_x22 : p 3 7) (_x5 : p 0 5) (_x8 : ¬ p 1 2) (_x26 : ¬ p 5 6) (_x19 : p 3 4) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 4 7 := fun t => c8396 h t _x26 _x19 _x11 _x15
  have h2 : p 0 7 := Classical.byContradiction (fun t => c8393 h t _x19 _x11 _x15)
  have h3 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h4 : ¬ p 2 6 := fun t => c1816 h h2 h3 t _x15 _x19 _x22
  have h5 : ¬ p 1 4 := fun t => c1288 h h2 _x5 _x11 t _x19 _x22
  exact c2439 h h5 _x8 h4 _x26 h0 h1
theorem c8399 (_x5 : p 0 5) (_x8 : ¬ p 1 2) (_x26 : ¬ p 5 6) (_x19 : p 3 4) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 2 3 := Classical.byContradiction (fun t => c8397 h t _x8 _x26 _x19 _x11 _x15)
  have h2 : ¬ p 4 7 := fun t => c8396 h t _x26 _x19 _x11 _x15
  have h3 : ¬ p 1 3 := fun t => c8358 h t _x19 _x11 _x15
  have h4 : ¬ p 1 6 := fun t => c8331 h t _x11 _x15
  have h5 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h6 : ¬ p 3 7 := fun t => c8398 h t _x5 _x8 _x26 _x19 _x11 _x15
  have h7 : p 4 5 := Classical.byContradiction (fun t => c2513 h h4 h3 h6 h2 t _x26)
  have h8 : p 2 6 := Classical.byContradiction (fun t => c2367 h h3 _x8 t _x26 h0 h6)
  exact c1632 h h5 _x5 h7 _x19 h1 h8
theorem c8400 (_x8 : ¬ p 1 2) (_x26 : ¬ p 5 6) (_x19 : p 3 4) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 4 7 := fun t => c8396 h t _x26 _x19 _x11 _x15
  have h2 : p 0 7 := Classical.byContradiction (fun t => c8393 h t _x19 _x11 _x15)
  have h3 : ¬ p 0 2 := fun t => c8381 h t _x19 _x11 _x15
  have h4 : ¬ p 1 3 := fun t => c8358 h t _x19 _x11 _x15
  have h5 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h6 : p 2 3 := Classical.byContradiction (fun t => c8397 h t _x8 _x26 _x19 _x11 _x15)
  have h7 : ¬ p 0 5 := fun t => c8399 h t _x8 _x26 _x19 _x11 _x15
  have h8 : p 3 7 := Classical.byContradiction (fun t => c531 h h7 h3 _x8 h4 t h0)
  have h9 : ¬ p 2 6 := fun t => c1816 h h2 h5 t _x15 _x19 h8
  have h10 : ¬ p 4 6 := fun t => c1822 h h2 h5 t _x15 h6 h8
  exact c1907 h h7 h3 h9 h10 h1 h0
theorem c8401 (_x22 : p 3 7) (_x14 : p 2 3) (_x5 : ¬ p 0 5) (_x25 : ¬ p 4 7) (_x7 : p 0 7) (_x2 : ¬ p 0 2) (_x19 : p 3 4) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h2 : ¬ p 2 6 := fun t => c1816 h _x7 h1 t _x15 _x19 _x22
  have h3 : ¬ p 4 6 := fun t => c1822 h _x7 h1 t _x15 _x14 _x22
  exact c1907 h _x5 _x2 h2 h3 _x25 h0
theorem c8402 (_x17 : ¬ p 2 6) (_x5 : ¬ p 0 5) (_x26 : ¬ p 5 6) (_x19 : p 3 4) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 0 2 := fun t => c8381 h t _x19 _x11 _x15
  have h2 : p 0 7 := Classical.byContradiction (fun t => c8393 h t _x19 _x11 _x15)
  have h3 : ¬ p 4 7 := fun t => c8396 h t _x26 _x19 _x11 _x15
  have h4 : ¬ p 1 3 := fun t => c8358 h t _x19 _x11 _x15
  have h5 : ¬ p 1 6 := fun t => c8331 h t _x11 _x15
  have h6 : p 2 3 := Classical.byContradiction (fun t => c423 h _x5 h1 t h4 h5 _x26)
  have h7 : ¬ p 3 7 := fun t => c8401 h t h6 _x5 h3 h2 h1 _x19 _x15
  have h8 : p 4 6 := Classical.byContradiction (fun t => c1907 h _x5 h1 _x17 t h3 h0)
  have h9 : p 0 3 := Classical.byContradiction (fun t => c1839 h t h1 _x17 _x26 h0 h7)
  have h10 : p 3 6 := Classical.byContradiction (fun t => c1835 h _x5 h1 _x17 t h7 h0)
  have h11 : p 2 7 := Classical.byContradiction (fun t => c4694 h h5 h8 h7 _x11 h4 h0 _x17 t _x15 _x5)
  exact c1790 h h2 h9 h10 h8 _x15 h11
theorem c8403 (_x5 : ¬ p 0 5) (_x26 : ¬ p 5 6) (_x19 : p 3 4) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 1 2 := Classical.byContradiction (fun t => c8400 h t _x26 _x19 _x11 _x15)
  have h2 : ¬ p 4 7 := fun t => c8396 h t _x26 _x19 _x11 _x15
  have h3 : p 0 7 := Classical.byContradiction (fun t => c8393 h t _x19 _x11 _x15)
  have h4 : ¬ p 0 2 := fun t => c8381 h t _x19 _x11 _x15
  have h5 : ¬ p 1 3 := fun t => c8358 h t _x19 _x11 _x15
  have h6 : ¬ p 1 6 := fun t => c8331 h t _x11 _x15
  have h7 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h8 : p 2 3 := Classical.byContradiction (fun t => c423 h _x5 h4 t h5 h6 _x26)
  have h9 : ¬ p 3 7 := fun t => c8401 h t h8 _x5 h2 h3 h4 _x19 _x15
  have h10 : p 4 5 := Classical.byContradiction (fun t => c2513 h h6 h5 h9 h2 t _x26)
  have h11 : p 2 6 := Classical.byContradiction (fun t => c8402 h t _x5 _x26 _x19 _x11 _x15)
  have h12 : ¬ p 0 1 := fun t => c702 h h7 t _x11 h10 _x15 h11
  have h13 : ¬ p 0 4 := fun t => c774 h h7 t h10 _x11 h1 h11
  exact c1455 h h13 h12 h6 _x26 h0 h2
theorem c8404 (_x26 : ¬ p 5 6) (_x19 : p 3 4) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 0 7 := Classical.byContradiction (fun t => c8393 h t _x19 _x11 _x15)
  have h2 : ¬ p 0 2 := fun t => c8381 h t _x19 _x11 _x15
  have h3 : ¬ p 1 3 := fun t => c8358 h t _x19 _x11 _x15
  have h4 : ¬ p 1 6 := fun t => c8331 h t _x11 _x15
  have h5 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h6 : ¬ p 4 7 := fun t => c8396 h t _x26 _x19 _x11 _x15
  have h7 : p 1 2 := Classical.byContradiction (fun t => c8400 h t _x26 _x19 _x11 _x15)
  have h8 : p 0 5 := Classical.byContradiction (fun t => c8403 h t _x26 _x19 _x11 _x15)
  have h9 : ¬ p 4 6 := fun t => c782 h h5 h8 _x11 h7 _x15 t
  have h10 : ¬ p 0 3 := fun t => c104 h h8 t _x19 _x15 h7 _x11
  have h11 : p 3 5 := Classical.byContradiction (fun t => c2503 h h4 h3 t h0 h6 h9)
  have h12 : p 2 5 := Classical.byContradiction (fun t => c435 h h10 h2 t _x26 h4 h3)
  have h13 : ¬ p 0 1 := fun t => c6 h h8 t h7 _x15 _x19 h11
  have h14 : ¬ p 3 7 := fun t => c1744 h h1 h8 h12 _x15 _x19 t
  exact c1383 h h10 h13 h4 _x26 h0 h14
theorem c8405 (_x8 : p 1 2) (_x22 : ¬ p 3 7) (_x5 : p 0 5) (_x19 : p 3 4) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : p 5 6 := Classical.byContradiction (fun t => c8404 h t _x19 _x11 _x15)
  have h1 : p 0 7 := Classical.byContradiction (fun t => c8393 h t _x19 _x11 _x15)
  have h2 : ¬ p 0 2 := fun t => c8381 h t _x19 _x11 _x15
  have h3 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h4 : ¬ p 2 7 := fun t => c1054 h h1 h3 h0 _x11 _x8 t
  have h5 : ¬ p 0 4 := fun t => c766 h h3 t _x15 _x8 _x11 h0
  have h6 : ¬ p 3 6 := fun t => c2056 h _x11 _x8 _x15 _x19 t h0
  have h7 : ¬ p 4 6 := fun t => c782 h h3 _x5 _x11 _x8 _x15 t
  exact c1771 h h5 h2 h4 _x22 h6 h7
theorem c8406 (_x24 : ¬ p 4 6) (_x8 : ¬ p 1 2) (_x22 : ¬ p 3 7) (_x5 : p 0 5) (_x25 : ¬ p 4 7) (_x9 : ¬ p 1 3) (_x19 : p 3 4) (_x12 : ¬ p 1 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h2 : p 3 5 := Classical.byContradiction (fun t => c2503 h _x12 _x9 t h0 _x25 _x24)
  have h3 : p 2 6 := Classical.byContradiction (fun t => c2295 h _x9 _x8 t _x24 _x25 _x22)
  exact c1628 h h1 _x5 h2 _x19 _x15 h3
theorem c8407 (_x1 : ¬ p 0 1) (_x18 : ¬ p 2 7) (_x22 : ¬ p 3 7) (_x5 : p 0 5) (_x2 : ¬ p 0 2) (_x9 : ¬ p 1 3) (_x19 : p 3 4) (_x12 : ¬ p 1 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h2 : p 3 6 := Classical.byContradiction (fun t => c615 h _x2 _x1 _x12 t _x22 _x18)
  have h3 : p 2 5 := Classical.byContradiction (fun t => c503 h _x2 _x1 _x9 _x22 h0 t)
  exact c1624 h h1 _x5 h3 _x15 _x19 h2
theorem c8408 (_x22 : ¬ p 3 7) (_x5 : p 0 5) (_x25 : ¬ p 4 7) (_x19 : p 3 4) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 5 6 := Classical.byContradiction (fun t => c8404 h t _x19 _x11 _x15)
  have h2 : p 0 7 := Classical.byContradiction (fun t => c8393 h t _x19 _x11 _x15)
  have h3 : ¬ p 0 2 := fun t => c8381 h t _x19 _x11 _x15
  have h4 : ¬ p 1 3 := fun t => c8358 h t _x19 _x11 _x15
  have h5 : ¬ p 1 6 := fun t => c8331 h t _x11 _x15
  have h6 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h7 : ¬ p 1 2 := fun t => c8405 h t _x22 _x5 _x19 _x11 _x15
  have h8 : p 0 4 := Classical.byContradiction (fun t => c291 h t h3 h7 h4 _x22 _x25)
  have h9 : p 4 6 := Classical.byContradiction (fun t => c8406 h t h7 _x22 _x5 _x25 h4 _x19 h5 _x15)
  have h10 : ¬ p 2 7 := fun t => c1952 h h2 _x5 h1 h9 _x15 t
  have h11 : ¬ p 1 7 := fun t => c1478 h h2 h8 h9 h1 _x11 t
  have h12 : p 0 1 := Classical.byContradiction (fun t => c8407 h t h10 _x22 _x5 h3 h4 _x19 h5 _x15)
  have h13 : ¬ p 2 5 := fun t => c698 h h6 h12 _x11 t _x15 h9
  have h14 : ¬ p 0 3 := fun t => c1092 h t h12 _x11 h1 h9 _x19
  exact c555 h h14 h3 h13 h0 h11 h4
theorem c8409 (_x5 : p 0 5) (_x25 : ¬ p 4 7) (_x19 : p 3 4) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 0 7 := Classical.byContradiction (fun t => c8393 h t _x19 _x11 _x15)
  have h2 : ¬ p 1 6 := fun t => c8331 h t _x11 _x15
  have h3 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h4 : p 3 7 := Classical.byContradiction (fun t => c8408 h t _x5 _x25 _x19 _x11 _x15)
  have h5 : ¬ p 2 6 := fun t => c1816 h h1 h3 t _x15 _x19 h4
  have h6 : ¬ p 1 4 := fun t => c1288 h h1 _x5 _x11 t _x19 h4
  have h7 : ¬ p 2 5 := fun t => c1744 h h1 _x5 t _x15 _x19 h4
  exact c2467 h h2 h6 _x25 h0 h7 h5
theorem c8410 (_x22 : p 3 7) (_x25 : ¬ p 4 7) (_x19 : p 3 4) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 0 5 := fun t => c8409 h t _x25 _x19 _x11 _x15
  have h2 : p 5 6 := Classical.byContradiction (fun t => c8404 h t _x19 _x11 _x15)
  have h3 : p 0 7 := Classical.byContradiction (fun t => c8393 h t _x19 _x11 _x15)
  have h4 : ¬ p 0 2 := fun t => c8381 h t _x19 _x11 _x15
  have h5 : ¬ p 1 6 := fun t => c8331 h t _x11 _x15
  have h6 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h7 : ¬ p 2 6 := fun t => c1816 h h3 h6 t _x15 _x19 _x22
  have h8 : p 4 6 := Classical.byContradiction (fun t => c1907 h h1 h4 h7 t _x25 h0)
  have h9 : p 1 7 := Classical.byContradiction (fun t => c1019 h h1 h4 h7 h5 t h0)
  exact c2552 h h9 _x11 h2 h8 _x19 _x22
theorem c8411 (_x25 : ¬ p 4 7) (_x19 : p 3 4) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 5 6 := Classical.byContradiction (fun t => c8404 h t _x19 _x11 _x15)
  have h2 : p 0 7 := Classical.byContradiction (fun t => c8393 h t _x19 _x11 _x15)
  have h3 : ¬ p 0 2 := fun t => c8381 h t _x19 _x11 _x15
  have h4 : ¬ p 1 3 := fun t => c8358 h t _x19 _x11 _x15
  have h5 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h6 : ¬ p 0 5 := fun t => c8409 h t _x25 _x19 _x11 _x15
  have h7 : ¬ p 3 7 := fun t => c8410 h t _x25 _x19 _x11 _x15
  have h8 : p 1 2 := Classical.byContradiction (fun t => c531 h h6 h3 t h4 h7 h0)
  have h9 : ¬ p 2 7 := fun t => c1054 h h2 h5 h1 _x11 h8 t
  have h10 : ¬ p 0 4 := fun t => c766 h h5 t _x15 h8 _x11 h1
  have h11 : ¬ p 3 6 := fun t => c2056 h _x11 h8 _x15 _x19 t h1
  have h12 : p 4 6 := Classical.byContradiction (fun t => c1771 h h10 h3 h9 h7 h11 t)
  have h13 : ¬ p 2 3 := fun t => c2044 h _x11 h8 t _x19 h12 h1
  have h14 : ¬ p 1 7 := fun t => c984 h h2 h5 h12 _x15 h8 t
  exact c543 h h6 h3 h13 h4 h14 h0
theorem c8412 (_x5 : ¬ p 0 5) (_x8 : ¬ p 1 2) (_x13 : ¬ p 1 7) (_x20 : ¬ p 3 5) (_x7 : p 0 7) (_x2 : ¬ p 0 2) (_x9 : ¬ p 1 3) (_x19 : p 3 4) (_x12 : ¬ p 1 6) (_x15 : p 2 4) : False := by
  have h0 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h1 : p 3 7 := Classical.byContradiction (fun t => c537 h _x5 _x2 _x8 _x13 t _x20)
  have h2 : p 2 6 := Classical.byContradiction (fun t => c437 h _x5 _x2 t _x12 _x9 _x20)
  exact c1816 h _x7 h0 h2 _x15 _x19 h1
theorem c8413 (_x19 : p 3 4) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 1 6 := fun t => c8331 h t _x11 _x15
  have h2 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h3 : ¬ p 1 3 := fun t => c8358 h t _x19 _x11 _x15
  have h4 : ¬ p 0 2 := fun t => c8381 h t _x19 _x11 _x15
  have h5 : p 0 7 := Classical.byContradiction (fun t => c8393 h t _x19 _x11 _x15)
  have h6 : p 5 6 := Classical.byContradiction (fun t => c8404 h t _x19 _x11 _x15)
  have h7 : p 4 7 := Classical.byContradiction (fun t => c8411 h t _x19 _x11 _x15)
  have h8 : ¬ p 2 5 := fun t => c1966 h h5 h2 h6 t _x15 h7
  have h9 : ¬ p 3 5 := fun t => c2038 h h5 h2 h6 t _x19 h7
  have h10 : ¬ p 1 4 := fun t => c1510 h h5 h2 h6 _x11 t h7
  have h11 : p 0 4 := Classical.byContradiction (fun t => c81 h t h4 h8 h9 h3 h10)
  have h12 : ¬ p 1 7 := fun t => c1480 h h2 h11 h7 t _x11 h6
  have h13 : ¬ p 1 2 := fun t => c766 h h2 h11 _x15 t _x11 h6
  have h14 : p 0 5 := Classical.byContradiction (fun t => c8412 h t h13 h12 h9 h5 h4 h3 _x19 h1 _x15)
  have h15 : ¬ p 2 6 := fun t => c1950 h h5 h14 h6 t _x15 h7
  have h16 : ¬ p 3 6 := fun t => c2022 h h5 h14 h6 t _x19 h7
  exact c2361 h h12 h13 h15 h16 h9 h0
theorem c8414 (_x26 : p 5 6) (_x25 : p 4 7) (_x7 : p 0 7) (_x5 : p 0 5) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 1 2 := fun t => c902 h _x7 _x5 _x11 t _x15 _x25
  have h2 : ¬ p 3 4 := fun t => c8413 h t _x11 _x15
  have h3 : ¬ p 1 6 := fun t => c8331 h t _x11 _x15
  have h4 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h5 : ¬ p 2 5 := fun t => c1966 h _x7 h4 _x26 t _x15 _x25
  have h6 : ¬ p 1 4 := fun t => c1510 h _x7 h4 _x26 _x11 t _x25
  have h7 : ¬ p 2 6 := fun t => c1950 h _x7 _x5 _x26 t _x15 _x25
  have h8 : p 3 5 := Classical.byContradiction (fun t => c2137 h h3 h6 h2 t h5 h7)
  have h9 : p 3 7 := Classical.byContradiction (fun t => c2193 h h6 h1 h5 h0 t h2)
  have h10 : ¬ p 0 2 := fun t => c1654 h _x5 t _x15 _x25 h9 h8
  have h11 : ¬ p 2 3 := fun t => c1746 h _x7 _x5 h8 t _x15 _x25
  have h12 : ¬ p 4 6 := fun t => c2016 h h4 _x5 h8 h9 _x25 t
  have h13 : ¬ p 0 4 := fun t => c2008 h h4 t _x25 h9 h8 _x26
  have h14 : ¬ p 1 3 := fun t => c1438 h _x7 h4 _x26 _x11 t h9
  exact c183 h h13 h10 h11 h14 h3 h12
theorem c8415 (_x4 : ¬ p 0 4) (_x9 : ¬ p 1 3) (_x2 : ¬ p 0 2) (_x26 : ¬ p 5 6) (_x8 : ¬ p 1 2) (_x25 : p 4 7) (_x7 : p 0 7) (_x5 : p 0 5) (_x19 : ¬ p 3 4) (_x12 : ¬ p 1 6) (_x6 : p 0 6) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 4 5 := Classical.byContradiction (fun t => c731 h _x4 _x2 _x8 _x12 _x26 t)
  have h2 : p 3 6 := Classical.byContradiction (fun t => c177 h _x4 _x2 _x8 _x12 t _x19)
  have h3 : p 2 6 := Classical.byContradiction (fun t => c197 h _x4 _x2 t _x12 _x9 _x19)
  have h4 : ¬ p 3 5 := fun t => c2032 h _x7 _x6 h2 t h1 _x25
  have h5 : ¬ p 2 7 := fun t => c1948 h _x6 _x5 h1 _x25 t h3
  exact c1677 h _x4 _x2 h5 h0 h4 _x19
theorem c8416 (_x17 : p 2 6) (_x9 : ¬ p 1 3) (_x2 : ¬ p 0 2) (_x25 : p 4 7) (_x7 : p 0 7) (_x5 : p 0 5) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h2 : ¬ p 1 6 := fun t => c8331 h t _x11 _x15
  have h3 : ¬ p 3 4 := fun t => c8413 h t _x11 _x15
  have h4 : ¬ p 1 2 := fun t => c902 h _x7 _x5 _x11 t _x15 _x25
  have h5 : ¬ p 5 6 := fun t => c8414 h t _x25 _x7 _x5 _x11 _x15
  have h6 : p 0 4 := Classical.byContradiction (fun t => c8415 h t _x9 _x2 h5 h4 _x25 _x7 _x5 h3 h2 h1)
  have h7 : ¬ p 1 4 := fun t => c784 h h1 _x5 _x11 t _x15 _x17
  have h8 : p 3 7 := Classical.byContradiction (fun t => c2523 h h2 h7 h3 t h0 h5)
  have h9 : ¬ p 0 3 := fun t => c1796 h h1 t h8 _x25 _x15 _x17
  have h10 : ¬ p 2 3 := fun t => c1812 h h1 h6 _x25 h8 t _x17
  have h11 : ¬ p 3 6 := fun t => c1798 h _x7 h6 _x15 _x17 t h8
  have h12 : p 2 5 := Classical.byContradiction (fun t => c435 h h9 _x2 t h5 h2 _x9)
  have h13 : p 2 7 := Classical.byContradiction (fun t => c1847 h h9 _x2 t h0 h5 h11)
  have h14 : p 4 6 := Classical.byContradiction (fun t => c179 h h9 _x2 h4 h2 t h3)
  have h15 : p 4 5 := Classical.byContradiction (fun t => c2041 h h2 h4 h10 h3 t h5)
  exact c1964 h _x7 h1 h14 h15 h12 h13
theorem c8417 (_x9 : ¬ p 1 3) (_x2 : ¬ p 0 2) (_x25 : p 4 7) (_x7 : p 0 7) (_x5 : p 0 5) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 5 6 := fun t => c8414 h t _x25 _x7 _x5 _x11 _x15
  have h2 : ¬ p 1 2 := fun t => c902 h _x7 _x5 _x11 t _x15 _x25
  have h3 : ¬ p 3 4 := fun t => c8413 h t _x11 _x15
  have h4 : ¬ p 1 6 := fun t => c8331 h t _x11 _x15
  have h5 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h6 : p 0 4 := Classical.byContradiction (fun t => c8415 h t _x9 _x2 h1 h2 _x25 _x7 _x5 h3 h4 h5)
  have h7 : ¬ p 2 6 := fun t => c8416 h t _x9 _x2 _x25 _x7 _x5 _x11 _x15
  have h8 : p 3 7 := Classical.byContradiction (fun t => c2367 h _x9 h2 h7 h1 h0 t)
  have h9 : p 4 5 := Classical.byContradiction (fun t => c2087 h _x9 h2 h7 h1 t h3)
  have h10 : ¬ p 2 3 := fun t => c1750 h _x7 _x5 h9 _x15 t h8
  have h11 : p 2 7 := Classical.byContradiction (fun t => c2379 h h4 _x9 h10 t h0 h1)
  have h12 : p 1 7 := Classical.byContradiction (fun t => c2377 h t _x9 h10 h7 h1 h0)
  exact c892 h _x5 h6 _x15 h11 h12 _x11
theorem c8418 (_x4 : p 0 4) (_x9 : p 1 3) (_x26 : ¬ p 5 6) (_x8 : ¬ p 1 2) (_x25 : p 4 7) (_x5 : p 0 5) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 1 6 := fun t => c8331 h t _x11 _x15
  have h2 : ¬ p 3 7 := fun t => c1284 h _x5 _x4 _x25 t _x9 _x11
  have h3 : ¬ p 2 3 := fun t => c116 h _x5 _x4 _x15 t _x9 _x11
  exact c2355 h h1 _x8 h3 h2 h0 _x26
theorem c8419 (_x2 : ¬ p 0 2) (_x25 : p 4 7) (_x7 : p 0 7) (_x5 : p 0 5) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 6 := fun t => c8414 h t _x25 _x7 _x5 _x11 _x15
  have h1 : ¬ p 1 2 := fun t => c902 h _x7 _x5 _x11 t _x15 _x25
  have h2 : ¬ p 3 4 := fun t => c8413 h t _x11 _x15
  have h3 : ¬ p 1 6 := fun t => c8331 h t _x11 _x15
  have h4 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h5 : p 1 3 := Classical.byContradiction (fun t => c8417 h t _x2 _x25 _x7 _x5 _x11 _x15)
  have h6 : ¬ p 0 4 := fun t => c8418 h t h5 h0 h1 _x25 _x5 _x11 _x15
  have h7 : p 4 5 := Classical.byContradiction (fun t => c731 h h6 _x2 h1 h3 h0 t)
  have h8 : p 3 6 := Classical.byContradiction (fun t => c177 h h6 _x2 h1 h3 t h2)
  have h9 : ¬ p 0 3 := fun t => c1230 h _x7 t h5 _x11 h7 _x25
  have h10 : ¬ p 3 5 := fun t => c2032 h _x7 h4 h8 t h7 _x25
  exact c419 h h9 _x2 h1 h3 h0 h10
theorem c8420 (_x9 : p 1 3) (_x2 : p 0 2) (_x26 : ¬ p 5 6) (_x8 : ¬ p 1 2) (_x25 : p 4 7) (_x7 : p 0 7) (_x5 : p 0 5) (_x19 : ¬ p 3 4) (_x12 : ¬ p 1 6) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 3 7 := fun t => c5571 h _x5 _x25 t _x9 _x26 _x2
  have h2 : p 1 4 := Classical.byContradiction (fun t => c2523 h _x12 t _x19 h1 h0 _x26)
  have h3 : p 2 3 := Classical.byContradiction (fun t => c2355 h _x12 _x8 t h1 h0 _x26)
  exact c302 h _x7 _x2 h3 _x9 h2 _x25
theorem c8421 (_x22 : ¬ p 3 7) (_x9 : ¬ p 1 3) (_x26 : ¬ p 5 6) (_x8 : ¬ p 1 2) (_x5 : p 0 5) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 3 4 := fun t => c8413 h t _x11 _x15
  have h2 : ¬ p 1 6 := fun t => c8331 h t _x11 _x15
  have h3 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h4 : p 1 4 := Classical.byContradiction (fun t => c2523 h h2 t h1 _x22 h0 _x26)
  have h5 : p 2 6 := Classical.byContradiction (fun t => c2367 h _x9 _x8 t _x26 h0 _x22)
  exact c784 h h3 _x5 _x11 h4 _x15 h5
theorem c8422 (_x25 : p 4 7) (_x7 : p 0 7) (_x5 : p 0 5) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 3 4 := fun t => c8413 h t _x11 _x15
  have h2 : ¬ p 1 6 := fun t => c8331 h t _x11 _x15
  have h3 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h4 : ¬ p 1 2 := fun t => c902 h _x7 _x5 _x11 t _x15 _x25
  have h5 : ¬ p 5 6 := fun t => c8414 h t _x25 _x7 _x5 _x11 _x15
  have h6 : p 0 2 := Classical.byContradiction (fun t => c8419 h t _x25 _x7 _x5 _x11 _x15)
  have h7 : ¬ p 1 7 := fun t => c860 h _x5 h6 _x15 _x25 t _x11
  have h8 : ¬ p 1 3 := fun t => c8420 h t h6 h5 h4 _x25 _x7 _x5 h1 h2
  have h9 : p 4 6 := Classical.byContradiction (fun t => c2497 h h7 h8 h1 t h5 h0)
  have h10 : p 3 7 := Classical.byContradiction (fun t => c8421 h t h8 h5 h4 _x5 _x11 _x15)
  have h11 : ¬ p 3 6 := fun t => c1760 h h3 h6 _x15 _x25 h10 t
  have h12 : ¬ p 2 3 := fun t => c1822 h _x7 h3 h9 _x15 t h10
  exact c2353 h h7 h4 h12 h11 h5 h0
theorem c8423 (_x22 : p 3 7) (_x2 : p 0 2) (_x26 : ¬ p 5 6) (_x7 : p 0 7) (_x5 : p 0 5) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 4 7 := fun t => c8422 h t _x7 _x5 _x11 _x15
  have h2 : ¬ p 3 4 := fun t => c8413 h t _x11 _x15
  have h3 : ¬ p 1 6 := fun t => c8331 h t _x11 _x15
  have h4 : p 1 3 := Classical.byContradiction (fun t => c2499 h h3 t h2 h1 h0 _x26)
  have h5 : ¬ p 2 5 := fun t => c550 h _x7 _x2 t _x11 h4 _x22
  have h6 : ¬ p 1 4 := fun t => c310 h _x7 _x2 _x15 t h4 _x22
  have h7 : ¬ p 2 7 := fun t => c562 h _x5 _x2 t _x22 h4 _x11
  exact c2463 h h3 h6 h1 h7 h5 _x26
theorem c8424 (_x2 : p 0 2) (_x26 : ¬ p 5 6) (_x7 : p 0 7) (_x5 : p 0 5) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 4 7 := fun t => c8422 h t _x7 _x5 _x11 _x15
  have h2 : ¬ p 3 4 := fun t => c8413 h t _x11 _x15
  have h3 : ¬ p 1 6 := fun t => c8331 h t _x11 _x15
  have h4 : p 1 3 := Classical.byContradiction (fun t => c2499 h h3 t h2 h1 h0 _x26)
  have h5 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h6 : ¬ p 0 3 := fun t => c5541 h t _x2
  have h7 : ¬ p 3 7 := fun t => c8423 h t _x2 _x26 _x7 _x5 _x11 _x15
  have h8 : p 1 4 := Classical.byContradiction (fun t => c2523 h h3 t h2 h7 h0 _x26)
  have h9 : p 0 1 := Classical.byContradiction (fun t => c1383 h h6 t h3 _x26 h0 h7)
  have h10 : ¬ p 2 6 := fun t => c784 h h5 _x5 _x11 h8 _x15 t
  have h11 : ¬ p 2 7 := fun t => c904 h _x7 _x5 _x11 h8 _x15 t
  have h12 : p 4 5 := Classical.byContradiction (fun t => c2639 h h11 h10 _x26 t h2 h7)
  have h13 : ¬ p 2 3 := fun t => c14 h _x5 h9 h4 t _x15 h12
  exact c2571 h h10 h13 h2 h1 h0 _x26
theorem c8425 (_x17 : ¬ p 2 6) (_x2 : ¬ p 0 2) (_x26 : ¬ p 5 6) (_x25 : ¬ p 4 7) (_x5 : p 0 5) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 3 4 := fun t => c8413 h t _x11 _x15
  have h2 : ¬ p 1 6 := fun t => c8331 h t _x11 _x15
  have h3 : p 1 3 := Classical.byContradiction (fun t => c2499 h h2 t h1 _x25 h0 _x26)
  have h4 : p 0 4 := Classical.byContradiction (fun t => c1911 h t _x2 _x17 _x26 h0 _x25)
  have h5 : p 2 3 := Classical.byContradiction (fun t => c2571 h _x17 t h1 _x25 h0 _x26)
  exact c116 h _x5 h4 _x15 h5 h3 _x11
theorem c8426 (_x26 : ¬ p 5 6) (_x7 : p 0 7) (_x5 : p 0 5) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 4 7 := fun t => c8422 h t _x7 _x5 _x11 _x15
  have h2 : ¬ p 3 4 := fun t => c8413 h t _x11 _x15
  have h3 : ¬ p 1 6 := fun t => c8331 h t _x11 _x15
  have h4 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h5 : p 1 3 := Classical.byContradiction (fun t => c2499 h h3 t h2 h1 h0 _x26)
  have h6 : ¬ p 0 2 := fun t => c8424 h t _x26 _x7 _x5 _x11 _x15
  have h7 : p 2 6 := Classical.byContradiction (fun t => c8425 h t h6 _x26 h1 _x5 _x11 _x15)
  have h8 : ¬ p 1 4 := fun t => c784 h h4 _x5 _x11 t _x15 h7
  have h9 : ¬ p 2 3 := fun t => c472 h h4 _x5 _x11 h5 t h7
  have h10 : p 3 7 := Classical.byContradiction (fun t => c2523 h h3 h8 h2 t h0 _x26)
  have h11 : p 2 5 := Classical.byContradiction (fun t => c2133 h h3 h8 h2 h9 t _x26)
  have h12 : ¬ p 1 2 := fun t => c666 h _x7 h4 h7 t h5 h10
  have h13 : ¬ p 3 5 := fun t => c1888 h _x7 h4 h7 h11 t h10
  exact c2167 h h8 h12 h9 h13 h0 h1
theorem c8427 (_x14 : ¬ p 2 3) (_x10 : ¬ p 1 4) (_x22 : ¬ p 3 7) (_x2 : ¬ p 0 2) (_x26 : p 5 6) (_x25 : ¬ p 4 7) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 1 6 := fun t => c8331 h t _x11 _x15
  have h2 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h3 : p 2 6 := Classical.byContradiction (fun t => c2339 h h1 _x10 _x25 _x22 _x14 t)
  have h4 : p 0 1 := Classical.byContradiction (fun t => c275 h _x2 t _x10 _x25 _x22 _x14)
  have h5 : ¬ p 0 4 := fun t => c706 h t h4 _x11 _x26 h3 _x15
  have h6 : ¬ p 4 5 := fun t => c702 h h2 h4 _x11 t _x15 h3
  exact c1643 h h5 _x2 _x14 _x22 h0 h6
theorem c8428 (_x10 : ¬ p 1 4) (_x9 : p 1 3) (_x2 : ¬ p 0 2) (_x7 : p 0 7) (_x5 : p 0 5) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h1 : p 5 6 := Classical.byContradiction (fun t => c8426 h t _x7 _x5 _x11 _x15)
  have h2 : ¬ p 3 7 := fun t => c1438 h _x7 h0 h1 _x11 _x9 t
  have h3 : ¬ p 4 7 := fun t => c8422 h t _x7 _x5 _x11 _x15
  have h4 : ¬ p 3 4 := fun t => c8413 h t _x11 _x15
  have h5 : ¬ p 1 6 := fun t => c8331 h t _x11 _x15
  have h6 : p 2 3 := Classical.byContradiction (fun t => c8427 h t _x10 h2 _x2 h1 h3 _x11 _x15)
  have h7 : ¬ p 2 6 := fun t => c472 h h0 _x5 _x11 _x9 h6 t
  have h8 : ¬ p 2 7 := fun t => c592 h _x7 _x5 _x11 _x9 h6 t
  exact c2331 h h5 _x10 h4 h2 h8 h7
theorem c8429 (_x14 : p 2 3) (_x18 : ¬ p 2 7) (_x10 : p 1 4) (_x22 : ¬ p 3 7) (_x9 : p 1 3) (_x2 : ¬ p 0 2) (_x26 : p 5 6) (_x5 : p 0 5) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 4 6 := fun t => c2092 h _x11 _x9 _x14 _x15 t _x26
  have h1 : ¬ p 0 4 := fun t => c116 h _x5 t _x15 _x14 _x9 _x11
  have h2 : ¬ p 3 6 := fun t => c2128 h _x11 _x10 _x15 _x14 t _x26
  exact c1771 h h1 _x2 _x18 _x22 h2 h0
theorem c8430 (_x9 : p 1 3) (_x2 : ¬ p 0 2) (_x7 : p 0 7) (_x5 : p 0 5) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 5 6 := Classical.byContradiction (fun t => c8426 h t _x7 _x5 _x11 _x15)
  have h2 : ¬ p 4 7 := fun t => c8422 h t _x7 _x5 _x11 _x15
  have h3 : ¬ p 3 4 := fun t => c8413 h t _x11 _x15
  have h4 : ¬ p 1 6 := fun t => c8331 h t _x11 _x15
  have h5 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h6 : ¬ p 3 7 := fun t => c1438 h _x7 h5 h1 _x11 _x9 t
  have h7 : p 1 4 := Classical.byContradiction (fun t => c8428 h t _x9 _x2 _x7 _x5 _x11 _x15)
  have h8 : ¬ p 2 6 := fun t => c784 h h5 _x5 _x11 h7 _x15 t
  have h9 : ¬ p 2 7 := fun t => c904 h _x7 _x5 _x11 h7 _x15 t
  have h10 : ¬ p 2 3 := fun t => c8429 h t h9 h7 h6 _x9 _x2 h1 _x5 _x11 _x15
  have h11 : p 1 7 := Classical.byContradiction (fun t => c2341 h t h4 h8 h10 h3 h2)
  have h12 : ¬ p 3 5 := fun t => c1440 h _x7 h5 h1 t _x9 h11
  have h13 : ¬ p 4 6 := fun t => c1496 h _x7 _x5 h1 t h7 h11
  exact c2633 h h9 h8 h13 h3 h12 h0
theorem c8431 (_x10 : p 1 4) (_x9 : ¬ p 1 3) (_x7 : p 0 7) (_x5 : p 0 5) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 4 7 := fun t => c8422 h t _x7 _x5 _x11 _x15
  have h1 : ¬ p 3 4 := fun t => c8413 h t _x11 _x15
  have h2 : ¬ p 1 6 := fun t => c8331 h t _x11 _x15
  have h3 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h4 : ¬ p 2 6 := fun t => c784 h h3 _x5 _x11 _x10 _x15 t
  have h5 : ¬ p 2 7 := fun t => c904 h _x7 _x5 _x11 _x10 _x15 t
  exact c2311 h h2 _x9 h1 h0 h5 h4
theorem c8432 (_x18 : ¬ p 2 7) (_x10 : ¬ p 1 4) (_x9 : ¬ p 1 3) (_x2 : ¬ p 0 2) (_x26 : p 5 6) (_x25 : ¬ p 4 7) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 3 4 := fun t => c8413 h t _x11 _x15
  have h2 : ¬ p 1 6 := fun t => c8331 h t _x11 _x15
  have h3 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h4 : p 2 6 := Classical.byContradiction (fun t => c2311 h h2 _x9 h1 _x25 _x18 t)
  have h5 : p 0 3 := Classical.byContradiction (fun t => c323 h t _x2 _x18 _x25 _x10 _x9)
  have h6 : p 0 1 := Classical.byContradiction (fun t => c259 h _x2 t _x9 h1 _x25 _x18)
  have h7 : ¬ p 2 3 := fun t => c394 h h5 h6 _x11 _x26 h4 t
  have h8 : ¬ p 4 5 := fun t => c702 h h3 h6 _x11 t _x15 h4
  exact c2219 h _x10 _x9 h7 _x18 h0 h8
theorem c8433 (_x2 : ¬ p 0 2) (_x7 : p 0 7) (_x5 : p 0 5) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 5 6 := Classical.byContradiction (fun t => c8426 h t _x7 _x5 _x11 _x15)
  have h2 : ¬ p 4 7 := fun t => c8422 h t _x7 _x5 _x11 _x15
  have h3 : ¬ p 3 4 := fun t => c8413 h t _x11 _x15
  have h4 : ¬ p 1 6 := fun t => c8331 h t _x11 _x15
  have h5 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h6 : ¬ p 1 3 := fun t => c8430 h t _x2 _x7 _x5 _x11 _x15
  have h7 : ¬ p 1 4 := fun t => c8431 h t h6 _x7 _x5 _x11 _x15
  have h8 : p 2 7 := Classical.byContradiction (fun t => c8432 h t h7 h6 _x2 h1 h2 _x11 _x15)
  have h9 : ¬ p 4 5 := fun t => c1968 h _x7 h5 h1 t _x15 h8
  have h10 : ¬ p 4 6 := fun t => c1952 h _x7 _x5 h1 t _x15 h8
  have h11 : ¬ p 1 2 := fun t => c1054 h _x7 h5 h1 _x11 t h8
  have h12 : p 3 7 := Classical.byContradiction (fun t => c2517 h h4 h6 t h0 h9 h10)
  have h13 : p 2 5 := Classical.byContradiction (fun t => c2195 h h6 h11 t h0 h2 h3)
  have h14 : p 0 3 := Classical.byContradiction (fun t => c179 h t _x2 h11 h4 h10 h3)
  exact c1864 h h5 h14 h12 h8 h13 h1
theorem c8434 (_x18 : p 2 7) (_x9 : ¬ p 1 3) (_x7 : p 0 7) (_x5 : p 0 5) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 0 2 := Classical.byContradiction (fun t => c8433 h t _x7 _x5 _x11 _x15)
  have h2 : p 5 6 := Classical.byContradiction (fun t => c8426 h t _x7 _x5 _x11 _x15)
  have h3 : ¬ p 4 7 := fun t => c8422 h t _x7 _x5 _x11 _x15
  have h4 : ¬ p 3 4 := fun t => c8413 h t _x11 _x15
  have h5 : ¬ p 1 6 := fun t => c8331 h t _x11 _x15
  have h6 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h7 : ¬ p 1 7 := fun t => c1024 h h6 h1 _x18 t _x11 h2
  have h8 : ¬ p 4 5 := fun t => c1968 h _x7 h6 h2 t _x15 _x18
  have h9 : ¬ p 4 6 := fun t => c1952 h _x7 _x5 h2 t _x15 _x18
  have h10 : ¬ p 1 2 := fun t => c1054 h _x7 h6 h2 _x11 t _x18
  have h11 : p 2 3 := Classical.byContradiction (fun t => c2161 h h7 h10 t h4 h8 h0)
  have h12 : p 3 7 := Classical.byContradiction (fun t => c2517 h h5 _x9 t h0 h8 h9)
  have h13 : p 2 5 := Classical.byContradiction (fun t => c2195 h _x9 h10 t h0 h3 h4)
  exact c1894 h _x7 h6 h2 h13 h11 h12
theorem c8435 (_x23 : ¬ p 4 5) (_x13 : ¬ p 1 7) (_x18 : ¬ p 2 7) (_x9 : ¬ p 1 3) (_x3 : ¬ p 0 3) (_x26 : p 5 6) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 3 4 := fun t => c8413 h t _x11 _x15
  have h2 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h3 : p 1 2 := Classical.byContradiction (fun t => c2207 h _x9 t _x18 h0 _x23 h1)
  have h4 : p 0 4 := Classical.byContradiction (fun t => c1235 h t _x3 _x9 _x13 h0 _x23)
  exact c766 h h2 h4 _x15 h3 _x11 _x26
theorem c8436 (_x9 : ¬ p 1 3) (_x7 : p 0 7) (_x5 : p 0 5) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h2 : p 5 6 := Classical.byContradiction (fun t => c8426 h t _x7 _x5 _x11 _x15)
  have h3 : p 0 2 := Classical.byContradiction (fun t => c8433 h t _x7 _x5 _x11 _x15)
  have h4 : ¬ p 1 4 := fun t => c734 h h1 h3 _x15 t _x11 h2
  have h5 : ¬ p 0 3 := fun t => c5541 h t h3
  have h6 : ¬ p 4 7 := fun t => c8422 h t _x7 _x5 _x11 _x15
  have h7 : ¬ p 3 4 := fun t => c8413 h t _x11 _x15
  have h8 : ¬ p 1 6 := fun t => c8331 h t _x11 _x15
  have h9 : ¬ p 2 7 := fun t => c8434 h t _x9 _x7 _x5 _x11 _x15
  have h10 : p 2 6 := Classical.byContradiction (fun t => c2311 h h8 _x9 h7 h6 h9 t)
  have h11 : ¬ p 1 7 := fun t => c1022 h _x7 h3 h10 h2 _x11 t
  have h12 : p 4 5 := Classical.byContradiction (fun t => c8435 h t h11 h9 _x9 h5 h2 _x11 _x15)
  have h13 : ¬ p 0 1 := fun t => c702 h h1 t _x11 h12 _x15 h10
  have h14 : p 3 5 := Classical.byContradiction (fun t => c1199 h h5 h13 h4 h6 h0 t)
  have h15 : p 1 2 := Classical.byContradiction (fun t => c251 h h5 h13 t h9 h6 h7)
  have h16 : ¬ p 3 7 := fun t => c1650 h _x7 h3 _x15 h12 h14 t
  have h17 : ¬ p 0 4 := fun t => c766 h h1 t _x15 h15 _x11 h2
  have h18 : ¬ p 4 6 := fun t => c726 h h1 h3 h15 _x11 h12 t
  exact c1337 h h17 h5 h16 h11 h8 h18
theorem c8437 (_x7 : p 0 7) (_x5 : p 0 5) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 3 4 := fun t => c8413 h t _x11 _x15
  have h2 : ¬ p 1 6 := fun t => c8331 h t _x11 _x15
  have h3 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h4 : ¬ p 4 7 := fun t => c8422 h t _x7 _x5 _x11 _x15
  have h5 : p 5 6 := Classical.byContradiction (fun t => c8426 h t _x7 _x5 _x11 _x15)
  have h6 : p 0 2 := Classical.byContradiction (fun t => c8433 h t _x7 _x5 _x11 _x15)
  have h7 : ¬ p 1 4 := fun t => c734 h h3 h6 _x15 t _x11 h5
  have h8 : p 1 3 := Classical.byContradiction (fun t => c8436 h t _x7 _x5 _x11 _x15)
  have h9 : ¬ p 2 3 := fun t => c422 h h3 h6 t h8 _x11 h5
  have h10 : ¬ p 3 7 := fun t => c1438 h _x7 h3 h5 _x11 h8 t
  have h11 : p 2 6 := Classical.byContradiction (fun t => c2339 h h2 h7 h4 h10 h9 t)
  have h12 : ¬ p 1 7 := fun t => c1022 h _x7 h6 h11 h5 _x11 t
  have h13 : ¬ p 3 6 := fun t => c442 h _x5 h6 h11 t h8 _x11
  have h14 : p 4 5 := Classical.byContradiction (fun t => c2557 h h12 h2 h13 h1 t h0)
  have h15 : p 2 7 := Classical.byContradiction (fun t => c2337 h h2 h7 h4 t h9 h13)
  exact c1968 h _x7 h3 h5 h14 _x15 h15
theorem c8438 (_x26 : p 5 6) (_x18 : p 2 7) (_x9 : p 1 3) (_x2 : p 0 2) (_x5 : p 0 5) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 0 3 := fun t => c5541 h t _x2
  have h1 : ¬ p 0 7 := fun t => c8437 h t _x5 _x11 _x15
  have h2 : ¬ p 3 4 := fun t => c8413 h t _x11 _x15
  have h3 : ¬ p 1 6 := fun t => c8331 h t _x11 _x15
  have h4 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h5 : ¬ p 2 3 := fun t => c422 h h4 _x2 t _x9 _x11 _x26
  have h6 : ¬ p 1 7 := fun t => c1024 h h4 _x2 _x18 t _x11 _x26
  have h7 : p 4 6 := Classical.byContradiction (fun t => c1325 h h1 h0 h2 t h3 h6)
  have h8 : ¬ p 0 1 := fun t => c708 h _x2 t _x11 _x26 h7 _x15
  have h9 : ¬ p 1 2 := fun t => c782 h h4 _x5 _x11 t _x15 h7
  have h10 : ¬ p 4 7 := fun t => c1916 h _x5 _x2 _x18 t h7 _x26
  exact c241 h h1 h8 h9 h5 h2 h10
theorem c8439 (_x18 : p 2 7) (_x9 : p 1 3) (_x2 : p 0 2) (_x5 : p 0 5) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 0 3 := fun t => c5541 h t _x2
  have h2 : ¬ p 0 7 := fun t => c8437 h t _x5 _x11 _x15
  have h3 : ¬ p 3 4 := fun t => c8413 h t _x11 _x15
  have h4 : ¬ p 1 6 := fun t => c8331 h t _x11 _x15
  have h5 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h6 : ¬ p 3 7 := fun t => c562 h _x5 _x2 _x18 t _x9 _x11
  have h7 : ¬ p 5 6 := fun t => c8438 h t _x18 _x9 _x2 _x5 _x11 _x15
  have h8 : p 4 6 := Classical.byContradiction (fun t => c1969 h h2 h1 h3 t h7 h0)
  have h9 : p 1 4 := Classical.byContradiction (fun t => c2523 h h4 t h3 h6 h0 h7)
  have h10 : ¬ p 1 2 := fun t => c782 h h5 _x5 _x11 t _x15 h8
  have h11 : ¬ p 2 3 := fun t => c182 h h5 _x2 t _x9 h9 h8
  exact c2355 h h4 h10 h11 h6 h0 h7
theorem c8440 (_x8 : ¬ p 1 2) (_x18 : ¬ p 2 7) (_x9 : p 1 3) (_x2 : p 0 2) (_x7 : ¬ p 0 7) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 0 3 := fun t => c5541 h t _x2
  have h1 : ¬ p 3 4 := fun t => c8413 h t _x11 _x15
  have h2 : ¬ p 1 6 := fun t => c8331 h t _x11 _x15
  have h3 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h4 : p 1 4 := Classical.byContradiction (fun t => c341 h _x7 h0 h1 t _x8 _x18)
  have h5 : p 3 6 := Classical.byContradiction (fun t => c653 h _x7 h0 t h2 _x8 _x18)
  exact c190 h h3 _x2 _x15 h4 _x9 h5
theorem c8441 (_x9 : p 1 3) (_x2 : p 0 2) (_x5 : p 0 5) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 0 3 := fun t => c5541 h t _x2
  have h2 : ¬ p 0 7 := fun t => c8437 h t _x5 _x11 _x15
  have h3 : ¬ p 3 4 := fun t => c8413 h t _x11 _x15
  have h4 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h5 : ¬ p 2 7 := fun t => c8439 h t _x9 _x2 _x5 _x11 _x15
  have h6 : p 1 2 := Classical.byContradiction (fun t => c8440 h t h5 _x9 _x2 h2 _x11 _x15)
  have h7 : ¬ p 4 6 := fun t => c782 h h4 _x5 _x11 h6 _x15 t
  have h8 : p 2 6 := Classical.byContradiction (fun t => c1781 h h2 h1 h3 h7 t h5)
  have h9 : p 5 6 := Classical.byContradiction (fun t => c1969 h h2 h1 h3 h7 t h0)
  have h10 : ¬ p 3 6 := fun t => c442 h _x5 _x2 h8 t _x9 _x11
  have h11 : ¬ p 2 3 := fun t => c472 h h4 _x5 _x11 _x9 t h8
  have h12 : ¬ p 0 4 := fun t => c766 h h4 t _x15 h6 _x11 h9
  exact c1807 h h2 h12 h7 h10 h11 h5
theorem c8442 (_x18 : ¬ p 2 7) (_x2 : p 0 2) (_x5 : p 0 5) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 0 3 := fun t => c5541 h t _x2
  have h2 : ¬ p 0 7 := fun t => c8437 h t _x5 _x11 _x15
  have h3 : ¬ p 1 3 := fun t => c8441 h t _x2 _x5 _x11 _x15
  have h4 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h5 : ¬ p 1 6 := fun t => c8331 h t _x11 _x15
  have h6 : p 5 6 := Classical.byContradiction (fun t => c1393 h h2 h1 h3 h5 t h0)
  have h7 : ¬ p 1 4 := fun t => c734 h h4 _x2 _x15 t _x11 h6
  have h8 : p 4 5 := Classical.byContradiction (fun t => c1225 h h2 h1 h3 h7 t h0)
  have h9 : ¬ p 3 4 := fun t => c8413 h t _x11 _x15
  have h10 : p 2 6 := Classical.byContradiction (fun t => c645 h h2 h1 h3 h5 t _x18)
  have h11 : p 1 2 := Classical.byContradiction (fun t => c341 h h2 h1 h9 h7 t _x18)
  have h12 : ¬ p 0 1 := fun t => c702 h h4 t _x11 h8 _x15 h10
  have h13 : ¬ p 4 6 := fun t => c782 h h4 _x5 _x11 h11 _x15 t
  have h14 : ¬ p 0 4 := fun t => c766 h h4 t _x15 h11 _x11 h6
  have h15 : p 2 3 := Classical.byContradiction (fun t => c269 h h2 h12 h7 h9 t _x18)
  have h16 : p 4 7 := Classical.byContradiction (fun t => c1321 h h2 h1 h3 h5 h13 t)
  exact c3391 h h15 h11 h16 h12 _x2 h5 h1 _x11 h3 _x15 h14 h13
theorem c8443 (_x2 : p 0 2) (_x5 : p 0 5) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 0 7 := fun t => c8437 h t _x5 _x11 _x15
  have h2 : ¬ p 3 4 := fun t => c8413 h t _x11 _x15
  have h3 : ¬ p 1 6 := fun t => c8331 h t _x11 _x15
  have h4 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h5 : ¬ p 0 3 := fun t => c5541 h t _x2
  have h6 : ¬ p 1 3 := fun t => c8441 h t _x2 _x5 _x11 _x15
  have h7 : p 5 6 := Classical.byContradiction (fun t => c1393 h h1 h5 h6 h3 t h0)
  have h8 : ¬ p 1 4 := fun t => c734 h h4 _x2 _x15 t _x11 h7
  have h9 : p 4 5 := Classical.byContradiction (fun t => c1225 h h1 h5 h6 h8 t h0)
  have h10 : p 2 7 := Classical.byContradiction (fun t => c8442 h t _x2 _x5 _x11 _x15)
  have h11 : ¬ p 1 7 := fun t => c1024 h h4 _x2 h10 t _x11 h7
  have h12 : ¬ p 4 7 := fun t => c1914 h h4 _x2 h10 t h9 h7
  have h13 : p 4 6 := Classical.byContradiction (fun t => c1325 h h1 h5 h2 t h3 h11)
  have h14 : p 3 6 := Classical.byContradiction (fun t => c1329 h h1 h5 t h3 h8 h12)
  have h15 : ¬ p 0 1 := fun t => c708 h _x2 t _x11 h7 h13 _x15
  have h16 : ¬ p 3 5 := fun t => c1534 h _x5 _x2 _x15 h13 h14 t
  exact c1189 h h1 h15 h8 h2 h16 h0
theorem c8444 (_x24 : p 4 6) (_x3 : ¬ p 0 3) (_x18 : p 2 7) (_x9 : ¬ p 1 3) (_x5 : p 0 5) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 0 2 := fun t => c8443 h t _x5 _x11 _x15
  have h2 : ¬ p 0 7 := fun t => c8437 h t _x5 _x11 _x15
  have h3 : ¬ p 3 4 := fun t => c8413 h t _x11 _x15
  have h4 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h5 : ¬ p 1 2 := fun t => c782 h h4 _x5 _x11 t _x15 _x24
  have h6 : p 4 7 := Classical.byContradiction (fun t => c289 h h2 h1 h5 _x9 h3 t)
  have h7 : p 2 5 := Classical.byContradiction (fun t => c565 h h2 _x3 _x9 h5 t h0)
  exact c1944 h h4 _x5 h7 _x18 h6 _x24
theorem c8445 (_x13 : p 1 7) (_x18 : p 2 7) (_x9 : ¬ p 1 3) (_x5 : p 0 5) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 0 2 := fun t => c8443 h t _x5 _x11 _x15
  have h1 : ¬ p 3 4 := fun t => c8413 h t _x11 _x15
  have h2 : ¬ p 1 6 := fun t => c8331 h t _x11 _x15
  have h3 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h4 : ¬ p 2 6 := fun t => c1032 h h3 _x5 _x11 _x13 _x18 t
  have h5 : ¬ p 0 4 := fun t => c892 h _x5 t _x15 _x18 _x13 _x11
  exact c197 h h5 h0 h4 h2 _x9 h1
theorem c8446 (_x3 : ¬ p 0 3) (_x18 : p 2 7) (_x9 : ¬ p 1 3) (_x5 : p 0 5) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 1 7 := fun t => c8445 h t _x18 _x9 _x5 _x11 _x15
  have h1 : ¬ p 0 7 := fun t => c8437 h t _x5 _x11 _x15
  have h2 : ¬ p 3 4 := fun t => c8413 h t _x11 _x15
  have h3 : ¬ p 1 6 := fun t => c8331 h t _x11 _x15
  have h4 : ¬ p 4 6 := fun t => c8444 h t _x3 _x18 _x9 _x5 _x11 _x15
  exact c1325 h h1 _x3 h2 h4 h3 h0
theorem c8447 (_x17 : ¬ p 2 6) (_x26 : p 5 6) (_x24 : ¬ p 4 6) (_x13 : ¬ p 1 7) (_x18 : p 2 7) (_x9 : ¬ p 1 3) (_x2 : ¬ p 0 2) (_x7 : ¬ p 0 7) (_x12 : ¬ p 1 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 3 7 := Classical.byContradiction (fun t => c633 h _x7 _x2 _x17 _x12 _x9 t)
  have h2 : p 3 6 := Classical.byContradiction (fun t => c637 h _x7 _x2 _x17 t _x9 _x13)
  have h3 : p 4 5 := Classical.byContradiction (fun t => c1905 h _x7 _x2 _x17 _x24 t h0)
  exact c2598 h _x18 _x15 h3 _x26 h2 h1
theorem c8448 (_x24 : ¬ p 4 6) (_x18 : p 2 7) (_x9 : ¬ p 1 3) (_x5 : p 0 5) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 0 3 := Classical.byContradiction (fun t => c8446 h t _x18 _x9 _x5 _x11 _x15)
  have h2 : ¬ p 1 7 := fun t => c8445 h t _x18 _x9 _x5 _x11 _x15
  have h3 : ¬ p 0 2 := fun t => c8443 h t _x5 _x11 _x15
  have h4 : ¬ p 0 7 := fun t => c8437 h t _x5 _x11 _x15
  have h5 : ¬ p 3 4 := fun t => c8413 h t _x11 _x15
  have h6 : ¬ p 1 6 := fun t => c8331 h t _x11 _x15
  have h7 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h8 : p 5 6 := Classical.byContradiction (fun t => c2497 h h2 _x9 h5 _x24 t h0)
  have h9 : p 3 5 := Classical.byContradiction (fun t => c2561 h h2 h6 _x24 h5 t h0)
  have h10 : p 2 6 := Classical.byContradiction (fun t => c8447 h t h8 _x24 h2 _x18 _x9 h3 h4 h6 _x15)
  have h11 : ¬ p 1 4 := fun t => c784 h h7 _x5 _x11 t _x15 h10
  have h12 : ¬ p 3 7 := fun t => c1866 h _x5 h1 t _x18 h10 h8
  have h13 : ¬ p 1 2 := fun t => c462 h h7 h1 h9 _x11 t h10
  exact c293 h h4 h3 h13 h11 h5 h12
theorem c8449 (_x18 : p 2 7) (_x9 : ¬ p 1 3) (_x5 : p 0 5) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 0 2 := fun t => c8443 h t _x5 _x11 _x15
  have h2 : ¬ p 0 7 := fun t => c8437 h t _x5 _x11 _x15
  have h3 : ¬ p 3 4 := fun t => c8413 h t _x11 _x15
  have h4 : ¬ p 1 6 := fun t => c8331 h t _x11 _x15
  have h5 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h6 : p 0 3 := Classical.byContradiction (fun t => c8446 h t _x18 _x9 _x5 _x11 _x15)
  have h7 : p 4 6 := Classical.byContradiction (fun t => c8448 h t _x18 _x9 _x5 _x11 _x15)
  have h8 : ¬ p 1 2 := fun t => c782 h h5 _x5 _x11 t _x15 h7
  have h9 : ¬ p 3 7 := fun t => c1792 h h5 h6 t _x18 _x15 h7
  have h10 : p 4 7 := Classical.byContradiction (fun t => c289 h h2 h1 h8 _x9 h3 t)
  have h11 : p 3 5 := Classical.byContradiction (fun t => c529 h h2 h1 h8 _x9 t h0)
  have h12 : p 2 6 := Classical.byContradiction (fun t => c633 h h2 h1 t h4 _x9 h9)
  have h13 : p 1 4 := Classical.byContradiction (fun t => c293 h h2 h1 h8 t h3 h9)
  exact c7587 h _x11 _x18 h2 h12 h13 h6 _x5 h10 _x15 h11
theorem c8450 (_x8 : ¬ p 1 2) (_x9 : ¬ p 1 3) (_x5 : p 0 5) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 2 7 := fun t => c8449 h t _x9 _x5 _x11 _x15
  have h2 : ¬ p 0 2 := fun t => c8443 h t _x5 _x11 _x15
  have h3 : ¬ p 0 7 := fun t => c8437 h t _x5 _x11 _x15
  have h4 : ¬ p 3 4 := fun t => c8413 h t _x11 _x15
  have h5 : ¬ p 1 6 := fun t => c8331 h t _x11 _x15
  have h6 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h7 : p 4 7 := Classical.byContradiction (fun t => c289 h h3 h2 _x8 _x9 h4 t)
  have h8 : p 0 4 := Classical.byContradiction (fun t => c357 h h3 t h4 _x9 _x8 h1)
  have h9 : p 3 5 := Classical.byContradiction (fun t => c529 h h3 h2 _x8 _x9 t h0)
  have h10 : p 5 6 := Classical.byContradiction (fun t => c1009 h h3 h2 _x8 h5 t h0)
  have h11 : ¬ p 3 7 := fun t => c2008 h h6 h8 h7 t h9 h10
  have h12 : p 2 6 := Classical.byContradiction (fun t => c633 h h3 h2 t h5 _x9 h11)
  have h13 : p 1 4 := Classical.byContradiction (fun t => c293 h h3 h2 _x8 t h4 h11)
  exact c784 h h6 _x5 _x11 h13 _x15 h12
theorem c8451 (_x22 : ¬ p 3 7) (_x10 : ¬ p 1 4) (_x24 : ¬ p 4 6) (_x8 : p 1 2) (_x9 : ¬ p 1 3) (_x7 : ¬ p 0 7) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 3 4 := fun t => c8413 h t _x11 _x15
  have h2 : ¬ p 1 6 := fun t => c8331 h t _x11 _x15
  have h3 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h4 : p 0 4 := Classical.byContradiction (fun t => c1349 h _x7 t _x24 h2 _x9 _x22)
  have h5 : p 5 6 := Classical.byContradiction (fun t => c2523 h h2 _x10 h1 _x22 h0 t)
  exact c766 h h3 h4 _x15 _x8 _x11 h5
theorem c8452 (_x26 : p 5 6) (_x10 : ¬ p 1 4) (_x9 : ¬ p 1 3) (_x5 : p 0 5) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 0 7 := fun t => c8437 h t _x5 _x11 _x15
  have h2 : p 1 2 := Classical.byContradiction (fun t => c8450 h t _x9 _x5 _x11 _x15)
  have h3 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h4 : ¬ p 4 6 := fun t => c782 h h3 _x5 _x11 h2 _x15 t
  have h5 : p 3 7 := Classical.byContradiction (fun t => c8451 h t _x10 h4 h2 _x9 h1 _x11 _x15)
  have h6 : ¬ p 2 7 := fun t => c8449 h t _x9 _x5 _x11 _x15
  have h7 : ¬ p 0 2 := fun t => c8443 h t _x5 _x11 _x15
  have h8 : p 4 7 := Classical.byContradiction (fun t => c8432 h h6 _x10 _x9 h7 _x26 t _x11 _x15)
  have h9 : ¬ p 0 4 := fun t => c766 h h3 t _x15 h2 _x11 _x26
  have h10 : ¬ p 3 5 := fun t => c2182 h _x11 h2 _x15 h8 h5 t
  exact c1261 h h1 h9 _x10 _x9 h10 h0
theorem c8453 (_x17 : p 2 6) (_x9 : ¬ p 1 3) (_x5 : p 0 5) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h2 : p 1 2 := Classical.byContradiction (fun t => c8450 h t _x9 _x5 _x11 _x15)
  have h3 : ¬ p 4 6 := fun t => c782 h h1 _x5 _x11 h2 _x15 t
  have h4 : ¬ p 0 7 := fun t => c8437 h t _x5 _x11 _x15
  have h5 : ¬ p 3 4 := fun t => c8413 h t _x11 _x15
  have h6 : ¬ p 1 6 := fun t => c8331 h t _x11 _x15
  have h7 : ¬ p 1 4 := fun t => c784 h h1 _x5 _x11 t _x15 _x17
  have h8 : p 3 7 := Classical.byContradiction (fun t => c8451 h t h7 h3 h2 _x9 h4 _x11 _x15)
  have h9 : ¬ p 5 6 := fun t => c8452 h t h7 _x9 _x5 _x11 _x15
  have h10 : p 4 7 := Classical.byContradiction (fun t => c2499 h h6 _x9 h5 t h0 h9)
  have h11 : p 0 3 := Classical.byContradiction (fun t => c1393 h h4 t _x9 h6 h9 h0)
  exact c1796 h h1 h11 h8 h10 _x15 _x17
theorem c8454 (_x9 : ¬ p 1 3) (_x5 : p 0 5) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 0 2 := fun t => c8443 h t _x5 _x11 _x15
  have h2 : ¬ p 0 7 := fun t => c8437 h t _x5 _x11 _x15
  have h3 : ¬ p 3 4 := fun t => c8413 h t _x11 _x15
  have h4 : ¬ p 1 6 := fun t => c8331 h t _x11 _x15
  have h5 : ¬ p 2 7 := fun t => c8449 h t _x9 _x5 _x11 _x15
  have h6 : p 1 2 := Classical.byContradiction (fun t => c8450 h t _x9 _x5 _x11 _x15)
  have h7 : ¬ p 2 6 := fun t => c8453 h t _x9 _x5 _x11 _x15
  have h8 : p 4 7 := Classical.byContradiction (fun t => c2311 h h4 _x9 h3 t h5 h7)
  have h9 : p 3 7 := Classical.byContradiction (fun t => c633 h h2 h1 h7 h4 _x9 t)
  have h10 : p 3 5 := Classical.byContradiction (fun t => c2383 h h4 _x9 t h0 h5 h7)
  exact c2182 h _x11 h6 _x15 h8 h9 h10
theorem c8455 (_x8 : p 1 2) (_x22 : p 3 7) (_x17 : ¬ p 2 6) (_x5 : p 0 5) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 1 3 := Classical.byContradiction (fun t => c8454 h t _x5 _x11 _x15)
  have h2 : ¬ p 0 2 := fun t => c8443 h t _x5 _x11 _x15
  have h3 : ¬ p 0 7 := fun t => c8437 h t _x5 _x11 _x15
  have h4 : ¬ p 3 4 := fun t => c8413 h t _x11 _x15
  have h5 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h6 : ¬ p 4 6 := fun t => c782 h h5 _x5 _x11 _x8 _x15 t
  have h7 : p 4 5 := Classical.byContradiction (fun t => c1905 h h3 h2 _x17 h6 t h0)
  have h8 : ¬ p 0 3 := fun t => c86 h _x5 t h1 _x8 _x15 h7
  have h9 : ¬ p 2 7 := fun t => c2238 h _x11 h1 _x22 t _x15 h7
  exact c1781 h h3 h8 h4 h6 _x17 h9
theorem c8456 (_x22 : p 3 7) (_x17 : ¬ p 2 6) (_x5 : p 0 5) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 1 3 := Classical.byContradiction (fun t => c8454 h t _x5 _x11 _x15)
  have h2 : ¬ p 0 2 := fun t => c8443 h t _x5 _x11 _x15
  have h3 : ¬ p 0 7 := fun t => c8437 h t _x5 _x11 _x15
  have h4 : ¬ p 3 4 := fun t => c8413 h t _x11 _x15
  have h5 : ¬ p 1 6 := fun t => c8331 h t _x11 _x15
  have h6 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h7 : ¬ p 1 2 := fun t => c8455 h t _x22 _x17 _x5 _x11 _x15
  have h8 : p 5 6 := Classical.byContradiction (fun t => c1009 h h3 h2 h7 h5 t h0)
  have h9 : ¬ p 4 7 := fun t => c7686 h _x11 _x17 _x22 h8 _x5 t h3 h1 _x15
  have h10 : p 4 6 := Classical.byContradiction (fun t => c937 h h3 h2 h7 h5 t h9)
  have h11 : p 3 6 := Classical.byContradiction (fun t => c1761 h h3 h2 _x17 t h4 h9)
  have h12 : ¬ p 2 3 := fun t => c2092 h _x11 h1 t _x15 h10 h8
  have h13 : ¬ p 0 4 := fun t => c1164 h _x5 t h10 h11 h1 _x11
  have h14 : ¬ p 1 7 := fun t => c1416 h h6 _x5 _x11 t _x22 h11
  exact c359 h h3 h13 h4 h12 h7 h14
theorem c8457 (_x17 : ¬ p 2 6) (_x5 : p 0 5) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 1 3 := Classical.byContradiction (fun t => c8454 h t _x5 _x11 _x15)
  have h2 : ¬ p 0 2 := fun t => c8443 h t _x5 _x11 _x15
  have h3 : ¬ p 0 7 := fun t => c8437 h t _x5 _x11 _x15
  have h4 : ¬ p 3 4 := fun t => c8413 h t _x11 _x15
  have h5 : ¬ p 1 6 := fun t => c8331 h t _x11 _x15
  have h6 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h7 : ¬ p 3 7 := fun t => c8456 h t _x17 _x5 _x11 _x15
  have h8 : p 4 6 := Classical.byContradiction (fun t => c1765 h h3 h2 _x17 t h4 h7)
  have h9 : ¬ p 1 2 := fun t => c782 h h6 _x5 _x11 t _x15 h8
  have h10 : p 5 6 := Classical.byContradiction (fun t => c1009 h h3 h2 h9 h5 t h0)
  have h11 : p 3 6 := Classical.byContradiction (fun t => c625 h h3 h2 h9 h5 t h7)
  have h12 : p 1 4 := Classical.byContradiction (fun t => c293 h h3 h2 h9 t h4 h7)
  have h13 : ¬ p 2 3 := fun t => c2092 h _x11 h1 t _x15 h8 h10
  have h14 : ¬ p 4 5 := fun t => c1174 h h6 _x5 t h12 h1 h11
  exact c1633 h h3 h2 h13 h4 h14 h0
theorem c8458 (_x5 : p 0 5) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 3 4 := fun t => c8413 h t _x11 _x15
  have h2 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h3 : ¬ p 0 7 := fun t => c8437 h t _x5 _x11 _x15
  have h4 : ¬ p 0 2 := fun t => c8443 h t _x5 _x11 _x15
  have h5 : p 1 3 := Classical.byContradiction (fun t => c8454 h t _x5 _x11 _x15)
  have h6 : p 2 6 := Classical.byContradiction (fun t => c8457 h t _x5 _x11 _x15)
  have h7 : ¬ p 1 4 := fun t => c784 h h2 _x5 _x11 t _x15 h6
  have h8 : ¬ p 2 3 := fun t => c472 h h2 _x5 _x11 h5 t h6
  have h9 : p 1 7 := Classical.byContradiction (fun t => c305 h h3 h4 h8 h1 h7 t)
  have h10 : p 4 5 := Classical.byContradiction (fun t => c1633 h h3 h4 h8 h1 t h0)
  have h11 : ¬ p 2 7 := fun t => c1032 h h2 _x5 _x11 h9 t h6
  have h12 : ¬ p 0 1 := fun t => c702 h h2 t _x11 h10 _x15 h6
  exact c269 h h3 h12 h7 h1 h8 h11
theorem c8459 (_x14 : ¬ p 2 3) (_x2 : ¬ p 0 2) (_x17 : p 2 6) (_x9 : p 1 3) (_x7 : ¬ p 0 7) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 0 5 := fun t => c8458 h t _x11 _x15
  have h2 : ¬ p 3 4 := fun t => c8413 h t _x11 _x15
  have h3 : ¬ p 1 6 := fun t => c8331 h t _x11 _x15
  have h4 : p 4 7 := Classical.byContradiction (fun t => c1635 h h1 _x2 _x14 h2 t h0)
  have h5 : p 4 5 := Classical.byContradiction (fun t => c1633 h _x7 _x2 _x14 h2 t h0)
  have h6 : ¬ p 1 7 := fun t => c8303 h _x17 t _x14 _x7 _x2 _x9 h4 _x11 _x15
  have h7 : ¬ p 3 6 := fun t => c2118 h _x11 _x9 t _x17 _x15 h5
  exact c629 h _x7 _x2 _x14 h7 h3 h6
theorem c8460 (_x23 : p 4 5) (_x14 : p 2 3) (_x17 : p 2 6) (_x9 : p 1 3) (_x7 : ¬ p 0 7) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 3 4 := fun t => c8413 h t _x11 _x15
  have h2 : ¬ p 1 6 := fun t => c8331 h t _x11 _x15
  have h3 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h4 : ¬ p 3 6 := fun t => c2118 h _x11 _x9 t _x17 _x15 _x23
  have h5 : ¬ p 0 1 := fun t => c702 h h3 t _x11 _x23 _x15 _x17
  have h6 : p 3 5 := Classical.byContradiction (fun t => c1377 h _x7 h5 h2 h4 t h0)
  have h7 : p 4 7 := Classical.byContradiction (fun t => c1305 h _x7 h5 h2 h4 h1 t)
  have h8 : ¬ p 1 7 := fun t => c2274 h t _x11 h6 _x14 _x15 h7
  have h9 : ¬ p 0 4 := fun t => c1616 h h3 t _x23 h6 _x14 _x17
  exact c1345 h _x7 h9 h1 h4 h2 h8
theorem c8461 (_x13 : ¬ p 1 7) (_x23 : ¬ p 4 5) (_x14 : p 2 3) (_x2 : ¬ p 0 2) (_x9 : p 1 3) (_x7 : ¬ p 0 7) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 0 5 := fun t => c8458 h t _x11 _x15
  have h2 : ¬ p 3 4 := fun t => c8413 h t _x11 _x15
  have h3 : ¬ p 1 6 := fun t => c8331 h t _x11 _x15
  have h4 : p 4 6 := Classical.byContradiction (fun t => c1489 h _x7 h1 _x23 t h3 _x13)
  have h5 : p 3 6 := Classical.byContradiction (fun t => c2557 h _x13 h3 t h2 _x23 h0)
  have h6 : ¬ p 5 6 := fun t => c2092 h _x11 _x9 _x14 _x15 h4 t
  have h7 : ¬ p 2 5 := fun t => c2122 h _x11 _x9 h5 h4 _x15 t
  exact c1013 h _x7 _x2 h7 h6 h3 _x13
theorem c8462 (_x24 : p 4 6) (_x21 : p 3 6) (_x13 : p 1 7) (_x14 : p 2 3) (_x2 : ¬ p 0 2) (_x9 : p 1 3) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 1 6 := fun t => c8331 h t _x11 _x15
  have h2 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h3 : ¬ p 5 6 := fun t => c2092 h _x11 _x9 _x14 _x15 _x24 t
  have h4 : ¬ p 0 1 := fun t => c134 h h2 t _x9 _x14 _x15 _x24
  have h5 : ¬ p 2 7 := fun t => c2318 h _x13 _x9 _x21 _x24 _x15 t
  exact c999 h _x2 h4 h1 h3 h0 h5
theorem c8463 (_x21 : p 3 6) (_x13 : p 1 7) (_x14 : p 2 3) (_x2 : ¬ p 0 2) (_x17 : p 2 6) (_x9 : p 1 3) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 0 5 := fun t => c8458 h t _x11 _x15
  have h2 : ¬ p 3 4 := fun t => c8413 h t _x11 _x15
  have h3 : ¬ p 1 6 := fun t => c8331 h t _x11 _x15
  have h4 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h5 : ¬ p 4 7 := fun t => c2314 h _x13 _x9 _x21 _x17 _x15 t
  have h6 : ¬ p 4 6 := fun t => c8462 h t _x21 _x13 _x14 _x2 _x9 _x11 _x15
  have h7 : p 0 1 := Classical.byContradiction (fun t => c1451 h h1 t h3 h6 h5 h0)
  have h8 : ¬ p 3 5 := fun t => c390 h h4 h7 _x11 t _x14 _x17
  have h9 : ¬ p 0 4 := fun t => c142 h t h7 _x9 _x21 _x17 _x15
  have h10 : ¬ p 2 7 := fun t => c618 h h4 h7 _x13 t _x14 _x21
  exact c1677 h h9 _x2 h10 h0 h8 h2
theorem c8464 (_x2 : ¬ p 0 2) (_x17 : p 2 6) (_x9 : p 1 3) (_x7 : ¬ p 0 7) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 0 5 := fun t => c8458 h t _x11 _x15
  have h1 : ¬ p 3 4 := fun t => c8413 h t _x11 _x15
  have h2 : ¬ p 1 6 := fun t => c8331 h t _x11 _x15
  have h3 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h4 : p 2 3 := Classical.byContradiction (fun t => c8459 h t _x2 _x17 _x9 _x7 _x11 _x15)
  have h5 : ¬ p 4 5 := fun t => c8460 h t h4 _x17 _x9 _x7 _x11 _x15
  have h6 : p 1 7 := Classical.byContradiction (fun t => c8461 h t h5 h4 _x2 _x9 _x7 _x11 _x15)
  have h7 : ¬ p 3 6 := fun t => c8463 h t h6 h4 _x2 _x17 _x9 _x11 _x15
  have h8 : p 0 1 := Classical.byContradiction (fun t => c1093 h h0 t h2 h7 h1 h5)
  have h9 : ¬ p 4 7 := fun t => c934 h h3 h8 h6 t _x15 _x17
  have h10 : ¬ p 3 5 := fun t => c390 h h3 h8 _x11 t h4 _x17
  have h11 : ¬ p 4 6 := fun t => c134 h h3 h8 _x9 h4 _x15 t
  exact c2013 h _x7 h0 h10 h7 h11 h9
theorem c8465 (_x14 : p 2 3) (_x2 : p 0 2) (_x9 : p 1 3) (_x7 : ¬ p 0 7) (_x5 : ¬ p 0 5) (_x19 : ¬ p 3 4) (_x12 : ¬ p 1 6) (_x11 : p 1 5) (_x6 : p 0 6) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 0 3 := fun t => c5541 h t _x2
  have h2 : ¬ p 5 6 := fun t => c422 h _x6 _x2 _x14 _x9 _x11 t
  have h3 : p 4 6 := Classical.byContradiction (fun t => c1969 h _x7 h1 _x19 t h2 h0)
  have h4 : p 1 4 := Classical.byContradiction (fun t => c1119 h _x5 h1 _x19 t _x12 h2)
  exact c182 h _x6 _x2 _x14 _x9 h4 h3
theorem c8466 (_x26 : ¬ p 5 6) (_x24 : p 4 6) (_x2 : p 0 2) (_x9 : p 1 3) (_x7 : ¬ p 0 7) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h2 : ¬ p 1 6 := fun t => c8331 h t _x11 _x15
  have h3 : ¬ p 3 4 := fun t => c8413 h t _x11 _x15
  have h4 : ¬ p 0 5 := fun t => c8458 h t _x11 _x15
  have h5 : ¬ p 2 3 := fun t => c8465 h t _x2 _x9 _x7 h4 h3 h2 _x11 h1
  have h6 : ¬ p 0 3 := fun t => c5541 h t _x2
  have h7 : p 1 2 := Classical.byContradiction (fun t => c455 h h4 h6 h5 t h2 _x26)
  have h8 : p 1 4 := Classical.byContradiction (fun t => c1119 h h4 h6 h3 t h2 _x26)
  have h9 : ¬ p 4 5 := fun t => c726 h h1 _x2 h7 _x11 t _x24
  have h10 : ¬ p 3 6 := fun t => c190 h h1 _x2 _x15 h8 _x9 t
  have h11 : p 2 7 := Classical.byContradiction (fun t => c1751 h _x7 h4 h9 h3 h5 t)
  have h12 : p 0 1 := Classical.byContradiction (fun t => c1103 h h6 t h2 _x26 h9 h3)
  have h13 : p 1 7 := Classical.byContradiction (fun t => c2557 h t h2 h10 h3 h9 h0)
  exact c930 h h1 h12 h13 h11 _x15 _x24
theorem c8467 (_x24 : p 4 6) (_x17 : p 2 6) (_x9 : p 1 3) (_x7 : ¬ p 0 7) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h2 : ¬ p 1 6 := fun t => c8331 h t _x11 _x15
  have h3 : ¬ p 3 4 := fun t => c8413 h t _x11 _x15
  have h4 : ¬ p 0 5 := fun t => c8458 h t _x11 _x15
  have h5 : p 0 2 := Classical.byContradiction (fun t => c8464 h t _x17 _x9 _x7 _x11 _x15)
  have h6 : ¬ p 2 3 := fun t => c8465 h t h5 _x9 _x7 h4 h3 h2 _x11 h1
  have h7 : p 5 6 := Classical.byContradiction (fun t => c8466 h t _x24 h5 _x9 _x7 _x11 _x15)
  have h8 : ¬ p 1 4 := fun t => c734 h h1 h5 _x15 t _x11 h7
  have h9 : ¬ p 0 1 := fun t => c708 h h5 t _x11 h7 _x24 _x15
  have h10 : p 3 7 := Classical.byContradiction (fun t => c1191 h h4 h9 h8 h3 t h0)
  have h11 : p 2 7 := Classical.byContradiction (fun t => c269 h _x7 h9 h8 h3 h6 t)
  exact c2394 h _x11 _x9 h10 h11 _x17 h7
theorem c8468 (_x17 : p 2 6) (_x9 : p 1 3) (_x7 : ¬ p 0 7) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 0 5 := fun t => c8458 h t _x11 _x15
  have h2 : ¬ p 3 4 := fun t => c8413 h t _x11 _x15
  have h3 : ¬ p 1 6 := fun t => c8331 h t _x11 _x15
  have h4 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h5 : p 0 2 := Classical.byContradiction (fun t => c8464 h t _x17 _x9 _x7 _x11 _x15)
  have h6 : ¬ p 0 3 := fun t => c5541 h t h5
  have h7 : ¬ p 2 3 := fun t => c8465 h t h5 _x9 _x7 h1 h2 h3 _x11 h4
  have h8 : ¬ p 4 6 := fun t => c8467 h t _x17 _x9 _x7 _x11 _x15
  have h9 : p 1 7 := Classical.byContradiction (fun t => c1325 h _x7 h6 h2 h8 h3 t)
  have h10 : p 5 6 := Classical.byContradiction (fun t => c1969 h _x7 h6 h2 h8 t h0)
  have h11 : ¬ p 2 7 := fun t => c1024 h h4 h5 t h9 _x11 h10
  have h12 : ¬ p 4 7 := fun t => c2478 h h9 _x11 h10 _x17 _x15 t
  have h13 : ¬ p 1 4 := fun t => c734 h h4 h5 _x15 t _x11 h10
  have h14 : ¬ p 3 6 := fun t => c8323 h t _x17 h5 _x9 h2 h12 h11 _x11 h4
  exact c2337 h h3 h13 h12 h11 h7 h14
theorem c8469 (_x2 : p 0 2) (_x9 : p 1 3) (_x7 : ¬ p 0 7) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 2 6 := fun t => c8468 h t _x9 _x7 _x11 _x15
  have h2 : ¬ p 0 5 := fun t => c8458 h t _x11 _x15
  have h3 : ¬ p 3 4 := fun t => c8413 h t _x11 _x15
  have h4 : ¬ p 1 6 := fun t => c8331 h t _x11 _x15
  have h5 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h6 : ¬ p 0 3 := fun t => c5541 h t _x2
  have h7 : ¬ p 2 3 := fun t => c8465 h t _x2 _x9 _x7 h2 h3 h4 _x11 h5
  have h8 : p 1 7 := Classical.byContradiction (fun t => c649 h _x7 h6 h7 h1 h4 t)
  have h9 : p 5 6 := Classical.byContradiction (fun t => c1849 h _x7 h6 h7 h1 t h0)
  have h10 : ¬ p 2 7 := fun t => c1024 h h5 _x2 t h8 _x11 h9
  have h11 : p 0 1 := Classical.byContradiction (fun t => c995 h h2 t h4 h1 h10 h0)
  have h12 : p 4 6 := Classical.byContradiction (fun t => c1781 h _x7 h6 h3 t h1 h10)
  exact c708 h _x2 h11 _x11 h9 h12 _x15
theorem c8470 (_x24 : p 4 6) (_x14 : ¬ p 2 3) (_x9 : p 1 3) (_x7 : ¬ p 0 7) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 3 4 := fun t => c8413 h t _x11 _x15
  have h2 : ¬ p 0 2 := fun t => c8469 h t _x9 _x7 _x11 _x15
  have h3 : p 4 5 := Classical.byContradiction (fun t => c1633 h _x7 h2 _x14 h1 t h0)
  have h4 : ¬ p 0 5 := fun t => c8458 h t _x11 _x15
  have h5 : p 4 7 := Classical.byContradiction (fun t => c1635 h h4 h2 _x14 h1 t h0)
  have h6 : ¬ p 2 6 := fun t => c8468 h t _x9 _x7 _x11 _x15
  have h7 : ¬ p 1 6 := fun t => c8331 h t _x11 _x15
  have h8 : p 1 7 := Classical.byContradiction (fun t => c1019 h h4 h2 h6 h7 t h0)
  have h9 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h10 : ¬ p 0 3 := fun t => c1110 h h9 t _x9 _x11 h3 _x24
  have h11 : p 5 6 := Classical.byContradiction (fun t => c1849 h _x7 h10 _x14 h6 t h0)
  have h12 : ¬ p 2 7 := fun t => c2480 h h8 _x11 h11 _x24 _x15 t
  have h13 : ¬ p 0 1 := fun t => c1458 h h9 t h8 h5 h3 h11
  exact c995 h h4 h13 h7 h6 h12 h0
theorem c8471 (_x14 : ¬ p 2 3) (_x9 : p 1 3) (_x7 : ¬ p 0 7) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 0 5 := fun t => c8458 h t _x11 _x15
  have h2 : ¬ p 2 6 := fun t => c8468 h t _x9 _x7 _x11 _x15
  have h3 : ¬ p 1 6 := fun t => c8331 h t _x11 _x15
  have h4 : ¬ p 0 2 := fun t => c8469 h t _x9 _x7 _x11 _x15
  have h5 : p 1 7 := Classical.byContradiction (fun t => c1019 h h1 h4 h2 h3 t h0)
  have h6 : ¬ p 3 4 := fun t => c8413 h t _x11 _x15
  have h7 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h8 : p 4 7 := Classical.byContradiction (fun t => c1635 h h1 h4 _x14 h6 t h0)
  have h9 : p 4 5 := Classical.byContradiction (fun t => c1633 h _x7 h4 _x14 h6 t h0)
  have h10 : ¬ p 4 6 := fun t => c8470 h t _x14 _x9 _x7 _x11 _x15
  have h11 : p 0 1 := Classical.byContradiction (fun t => c167 h h4 t h3 h10 h6 _x14)
  have h12 : p 5 6 := Classical.byContradiction (fun t => c1515 h h1 h4 _x14 h6 h10 t)
  exact c1458 h h7 h11 h5 h8 h9 h12
theorem c8472 (_x24 : ¬ p 4 6) (_x14 : p 2 3) (_x2 : ¬ p 0 2) (_x17 : ¬ p 2 6) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 0 5 := fun t => c8458 h t _x11 _x15
  have h2 : ¬ p 1 6 := fun t => c8331 h t _x11 _x15
  have h3 : p 1 7 := Classical.byContradiction (fun t => c1019 h h1 _x2 _x17 h2 t h0)
  have h4 : ¬ p 3 4 := fun t => c8413 h t _x11 _x15
  have h5 : p 4 7 := Classical.byContradiction (fun t => c1907 h h1 _x2 _x17 _x24 t h0)
  have h6 : p 3 5 := Classical.byContradiction (fun t => c1553 h h1 _x2 _x17 _x24 h4 t)
  exact c2274 h h3 _x11 h6 _x14 _x15 h5
theorem c8473 (_x9 : p 1 3) (_x7 : ¬ p 0 7) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 0 5 := fun t => c8458 h t _x11 _x15
  have h2 : ¬ p 3 4 := fun t => c8413 h t _x11 _x15
  have h3 : ¬ p 1 6 := fun t => c8331 h t _x11 _x15
  have h4 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h5 : ¬ p 2 6 := fun t => c8468 h t _x9 _x7 _x11 _x15
  have h6 : ¬ p 0 2 := fun t => c8469 h t _x9 _x7 _x11 _x15
  have h7 : p 1 7 := Classical.byContradiction (fun t => c1019 h h1 h6 h5 h3 t h0)
  have h8 : p 2 3 := Classical.byContradiction (fun t => c8471 h t _x9 _x7 _x11 _x15)
  have h9 : p 4 6 := Classical.byContradiction (fun t => c8472 h t h8 h6 h5 _x11 _x15)
  have h10 : ¬ p 5 6 := fun t => c2092 h _x11 _x9 h8 _x15 h9 t
  have h11 : ¬ p 0 1 := fun t => c134 h h4 t _x9 h8 _x15 h9
  have h12 : ¬ p 3 6 := fun t => c8462 h h9 t h7 h8 h6 _x9 _x11 _x15
  have h13 : p 1 2 := Classical.byContradiction (fun t => c1009 h _x7 h6 t h3 h10 h0)
  have h14 : p 3 7 := Classical.byContradiction (fun t => c1379 h h1 h11 h3 h12 t h0)
  have h15 : p 4 7 := Classical.byContradiction (fun t => c1761 h _x7 h6 h5 h12 h2 t)
  have h16 : p 4 5 := Classical.byContradiction (fun t => c1093 h h1 h11 h3 h12 h2 t)
  exact c2170 h _x11 h13 h8 h14 h15 h16
theorem c8474 (_x2 : ¬ p 0 2) (_x25 : p 4 7) (_x13 : p 1 7) (_x24 : p 4 6) (_x14 : p 2 3) (_x7 : ¬ p 0 7) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 3 5 := fun t => c2274 h _x13 _x11 t _x14 _x15 _x25
  have h2 : ¬ p 1 3 := fun t => c8473 h t _x7 _x11 _x15
  have h3 : ¬ p 0 5 := fun t => c8458 h t _x11 _x15
  have h4 : ¬ p 3 4 := fun t => c8413 h t _x11 _x15
  have h5 : ¬ p 1 6 := fun t => c8331 h t _x11 _x15
  have h6 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h7 : p 1 2 := Classical.byContradiction (fun t => c529 h _x7 _x2 t h2 h1 h0)
  have h8 : p 2 6 := Classical.byContradiction (fun t => c437 h h3 _x2 t h5 h2 h1)
  have h9 : ¬ p 0 4 := fun t => c970 h h6 t _x25 _x13 h7 h8
  have h10 : ¬ p 3 6 := fun t => c2282 h _x13 h7 _x14 t _x24 _x25
  have h11 : ¬ p 5 6 := fun t => c2478 h _x13 _x11 t h8 _x15 _x25
  exact c1993 h _x7 h9 h4 h10 h11 h0
theorem c8475 (_x25 : p 4 7) (_x13 : p 1 7) (_x24 : p 4 6) (_x14 : p 2 3) (_x7 : ¬ p 0 7) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 1 3 := fun t => c8473 h t _x7 _x11 _x15
  have h2 : ¬ p 0 5 := fun t => c8458 h t _x11 _x15
  have h3 : ¬ p 1 6 := fun t => c8331 h t _x11 _x15
  have h4 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h5 : p 0 2 := Classical.byContradiction (fun t => c8474 h t _x25 _x13 _x24 _x14 _x7 _x11 _x15)
  have h6 : ¬ p 0 3 := fun t => c5541 h t h5
  have h7 : ¬ p 1 2 := fun t => c940 h h4 h5 t _x13 _x25 _x24
  have h8 : p 5 6 := Classical.byContradiction (fun t => c1393 h _x7 h6 h1 h3 t h0)
  have h9 : p 2 7 := Classical.byContradiction (fun t => c567 h h2 h6 h1 h7 t h0)
  exact c2480 h _x13 _x11 h8 _x24 _x15 h9
theorem c8476 (_x13 : p 1 7) (_x24 : p 4 6) (_x14 : p 2 3) (_x7 : ¬ p 0 7) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 1 3 := fun t => c8473 h t _x7 _x11 _x15
  have h2 : ¬ p 0 5 := fun t => c8458 h t _x11 _x15
  have h3 : ¬ p 3 4 := fun t => c8413 h t _x11 _x15
  have h4 : ¬ p 1 6 := fun t => c8331 h t _x11 _x15
  have h5 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h6 : ¬ p 4 7 := fun t => c8475 h t _x13 _x24 _x14 _x7 _x11 _x15
  have h7 : p 5 6 := Classical.byContradiction (fun t => c2499 h h4 h1 h3 h6 h0 t)
  have h8 : p 0 1 := Classical.byContradiction (fun t => c1179 h h2 t h1 h3 h6 h0)
  have h9 : ¬ p 2 7 := fun t => c2480 h _x13 _x11 h7 _x24 _x15 t
  have h10 : ¬ p 0 2 := fun t => c708 h t h8 _x11 h7 _x24 _x15
  have h11 : ¬ p 2 5 := fun t => c698 h h5 h8 _x11 t _x15 _x24
  have h12 : p 2 6 := Classical.byContradiction (fun t => c2311 h h4 h1 h3 h6 h9 t)
  have h13 : p 0 3 := Classical.byContradiction (fun t => c1667 h t h10 h11 h0 h6 h3)
  exact c394 h h13 h8 _x11 h7 h12 _x14
theorem c8477 (_x25 : ¬ p 4 7) (_x4 : p 0 4) (_x24 : p 4 6) (_x7 : ¬ p 0 7) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 1 3 := fun t => c8473 h t _x7 _x11 _x15
  have h2 : ¬ p 0 5 := fun t => c8458 h t _x11 _x15
  have h3 : ¬ p 3 4 := fun t => c8413 h t _x11 _x15
  have h4 : ¬ p 1 6 := fun t => c8331 h t _x11 _x15
  have h5 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h6 : p 5 6 := Classical.byContradiction (fun t => c2499 h h4 h1 h3 _x25 h0 t)
  have h7 : p 0 1 := Classical.byContradiction (fun t => c1179 h h2 t h1 h3 _x25 h0)
  have h8 : ¬ p 1 2 := fun t => c766 h h5 _x4 _x15 t _x11 h6
  have h9 : ¬ p 0 2 := fun t => c708 h t h7 _x11 h6 _x24 _x15
  exact c289 h _x7 h9 h8 h1 h3 _x25
theorem c8478 (_x2 : ¬ p 0 2) (_x25 : p 4 7) (_x23 : p 4 5) (_x4 : p 0 4) (_x13 : ¬ p 1 7) (_x14 : p 2 3) (_x9 : ¬ p 1 3) (_x5 : ¬ p 0 5) (_x12 : ¬ p 1 6) (_x11 : p 1 5) (_x6 : p 0 6) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 2 6 := Classical.byContradiction (fun t => c1019 h _x5 _x2 t _x12 _x13 h0)
  have h2 : ¬ p 3 7 := fun t => c1812 h _x6 _x4 _x25 t _x14 h1
  have h3 : ¬ p 1 2 := fun t => c774 h _x6 _x4 _x23 _x11 t h1
  exact c531 h _x5 _x2 h3 _x9 h2 h0
theorem c8479 (_x24 : p 4 6) (_x14 : p 2 3) (_x7 : ¬ p 0 7) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 1 3 := fun t => c8473 h t _x7 _x11 _x15
  have h2 : ¬ p 0 5 := fun t => c8458 h t _x11 _x15
  have h3 : ¬ p 3 4 := fun t => c8413 h t _x11 _x15
  have h4 : ¬ p 1 6 := fun t => c8331 h t _x11 _x15
  have h5 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h6 : ¬ p 1 7 := fun t => c8476 h t _x24 _x14 _x7 _x11 _x15
  have h7 : p 0 4 := Classical.byContradiction (fun t => c1271 h h2 t h3 h1 h6 h0)
  have h8 : p 4 5 := Classical.byContradiction (fun t => c1295 h _x7 h2 t h3 h1 h6)
  have h9 : p 4 7 := Classical.byContradiction (fun t => c8477 h t h7 _x24 _x7 _x11 _x15)
  have h10 : p 0 2 := Classical.byContradiction (fun t => c8478 h t h9 h8 h7 h6 _x14 h1 h2 h4 _x11 h5)
  have h11 : ¬ p 0 3 := fun t => c5541 h t h10
  have h12 : p 2 6 := Classical.byContradiction (fun t => c8371 h _x7 h8 h9 t h10 h1 h4 h5)
  have h13 : p 5 6 := Classical.byContradiction (fun t => c1393 h _x7 h11 h1 h4 t h0)
  have h14 : p 1 4 := Classical.byContradiction (fun t => c1239 h h2 h11 h3 t h6 h0)
  exact c756 h h7 h10 h12 h13 _x11 h14
theorem c8480 (_x13 : ¬ p 1 7) (_x14 : p 2 3) (_x7 : ¬ p 0 7) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 4 6 := fun t => c8479 h t _x14 _x7 _x11 _x15
  have h2 : ¬ p 1 3 := fun t => c8473 h t _x7 _x11 _x15
  have h3 : ¬ p 0 5 := fun t => c8458 h t _x11 _x15
  have h4 : ¬ p 3 4 := fun t => c8413 h t _x11 _x15
  have h5 : ¬ p 1 6 := fun t => c8331 h t _x11 _x15
  have h6 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h7 : p 4 5 := Classical.byContradiction (fun t => c1489 h _x7 h3 t h1 h5 _x13)
  have h8 : p 0 3 := Classical.byContradiction (fun t => c1325 h _x7 t h4 h1 h5 _x13)
  have h9 : p 5 6 := Classical.byContradiction (fun t => c2497 h _x13 h2 h4 h1 t h0)
  exact c1562 h h6 h8 _x14 _x15 h7 h9
theorem c8481 (_x23 : p 4 5) (_x14 : p 2 3) (_x7 : ¬ p 0 7) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : p 1 7 := Classical.byContradiction (fun t => c8480 h t _x14 _x7 _x11 _x15)
  have h1 : ¬ p 4 6 := fun t => c8479 h t _x14 _x7 _x11 _x15
  have h2 : ¬ p 1 3 := fun t => c8473 h t _x7 _x11 _x15
  have h3 : ¬ p 0 5 := fun t => c8458 h t _x11 _x15
  have h4 : ¬ p 1 6 := fun t => c8331 h t _x11 _x15
  have h5 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h6 : ¬ p 3 7 := fun t => c2278 h h0 _x11 _x23 _x15 _x14 t
  have h7 : p 5 6 := Classical.byContradiction (fun t => c1421 h _x7 h3 t h4 h2 h6)
  have h8 : p 0 4 := Classical.byContradiction (fun t => c1349 h _x7 t h1 h4 h2 h6)
  have h9 : ¬ p 4 7 := fun t => c1480 h h5 h8 t h0 _x11 h7
  have h10 : ¬ p 0 3 := fun t => c1562 h h5 t _x14 _x15 _x23 h7
  exact c1321 h _x7 h10 h2 h4 h1 h9
theorem c8482 (_x14 : p 2 3) (_x7 : ¬ p 0 7) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 1 3 := fun t => c8473 h t _x7 _x11 _x15
  have h2 : ¬ p 0 5 := fun t => c8458 h t _x11 _x15
  have h3 : ¬ p 3 4 := fun t => c8413 h t _x11 _x15
  have h4 : ¬ p 1 6 := fun t => c8331 h t _x11 _x15
  have h5 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h6 : ¬ p 4 6 := fun t => c8479 h t _x14 _x7 _x11 _x15
  have h7 : p 1 7 := Classical.byContradiction (fun t => c8480 h t _x14 _x7 _x11 _x15)
  have h8 : ¬ p 4 5 := fun t => c8481 h t _x14 _x7 _x11 _x15
  have h9 : p 0 1 := Classical.byContradiction (fun t => c1177 h _x7 t h1 h3 h8 h0)
  have h10 : p 0 3 := Classical.byContradiction (fun t => c1113 h h2 t h1 h4 h6 h8)
  have h11 : p 3 7 := Classical.byContradiction (fun t => c2517 h h4 h1 t h0 h8 h6)
  have h12 : ¬ p 0 2 := fun t => c5541 h h10 t
  have h13 : ¬ p 2 6 := fun t => c622 h h5 h9 h7 h11 _x14 t
  exact c8472 h h6 _x14 h12 h13 _x11 _x15
end A5.SixCert
