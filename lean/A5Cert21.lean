import A5Cert20
namespace A5.SixCert
variable {p : I → I → Prop} (h : NoHex p)
include h
theorem c4217 (_x27 : p 5 7) (_x26 : p 5 6) (_x15 : ¬ p 2 4) (_x10 : ¬ p 1 4) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 2 6 := fun t => c4216 h t _x15 _x10 _x5 _x4 _x3 _x2
  have h1 : p 3 4 := Classical.byContradiction (fun t => c4213 h t _x10 _x5 _x4 _x3 _x2)
  have h2 : p 1 3 := Classical.byContradiction (fun t => c4184 h t _x10 _x5 _x4 _x3 _x2)
  have h3 : p 3 7 := Classical.byContradiction (fun t => c4132 h t _x10 _x5 _x4 _x3 _x2)
  have h4 : ¬ p 0 6 := fun t => c4040 h t _x5 _x2 _x4 _x3
  have h5 : ¬ p 2 5 := fun t => c1666 h _x4 _x2 t _x27 h3 h1
  have h6 : ¬ p 1 7 := fun t => c1272 h _x5 _x4 h1 h2 t _x27
  have h7 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h8 : ¬ p 4 6 := fun t => c1992 h _x4 _x3 h3 _x27 _x26 t
  have h9 : p 1 5 := Classical.byContradiction (fun t => c2469 h h6 t h5 h0 h8 h7)
  have h10 : p 0 1 := Classical.byContradiction (fun t => c933 h h4 t h6 h7 _x15 h0)
  exact c1210 h _x4 h10 h9 _x27 h3 h1
theorem c4218 (_x13 : p 1 7) (_x26 : p 5 6) (_x15 : ¬ p 2 4) (_x10 : ¬ p 1 4) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 5 7 := fun t => c4217 h t _x26 _x15 _x10 _x5 _x4 _x3 _x2
  have h1 : p 3 4 := Classical.byContradiction (fun t => c4213 h t _x10 _x5 _x4 _x3 _x2)
  have h2 : p 1 3 := Classical.byContradiction (fun t => c4184 h t _x10 _x5 _x4 _x3 _x2)
  have h3 : ¬ p 1 6 := fun t => c1152 h _x5 _x4 h1 h2 t _x26
  have h4 : ¬ p 2 6 := fun t => c4216 h t _x15 _x10 _x5 _x4 _x3 _x2
  have h5 : p 3 7 := Classical.byContradiction (fun t => c4132 h t _x10 _x5 _x4 _x3 _x2)
  have h6 : ¬ p 1 5 := fun t => c1276 h _x5 _x4 h1 h5 _x13 t
  have h7 : ¬ p 2 7 := fun t => c318 h _x4 _x2 t _x13 h2 h1
  have h8 : p 4 7 := Classical.byContradiction (fun t => c2483 h h3 h6 h0 t _x15 h4)
  have h9 : p 4 6 := Classical.byContradiction (fun t => c2481 h h3 h6 h0 h7 _x15 t)
  exact c1988 h _x5 _x3 h5 h8 h9 _x26
theorem c4219 (_x26 : p 5 6) (_x15 : ¬ p 2 4) (_x10 : ¬ p 1 4) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 2 6 := fun t => c4216 h t _x15 _x10 _x5 _x4 _x3 _x2
  have h1 : p 3 4 := Classical.byContradiction (fun t => c4213 h t _x10 _x5 _x4 _x3 _x2)
  have h2 : p 1 3 := Classical.byContradiction (fun t => c4184 h t _x10 _x5 _x4 _x3 _x2)
  have h3 : p 3 7 := Classical.byContradiction (fun t => c4132 h t _x10 _x5 _x4 _x3 _x2)
  have h4 : ¬ p 0 6 := fun t => c4040 h t _x5 _x2 _x4 _x3
  have h5 : ¬ p 1 6 := fun t => c1152 h _x5 _x4 h1 h2 t _x26
  have h6 : ¬ p 5 7 := fun t => c4217 h t _x26 _x15 _x10 _x5 _x4 _x3 _x2
  have h7 : ¬ p 1 7 := fun t => c4218 h t _x26 _x15 _x10 _x5 _x4 _x3 _x2
  have h8 : p 0 7 := Classical.byContradiction (fun t => c979 h t h4 h0 _x15 _x10 h7)
  have h9 : p 4 5 := Classical.byContradiction (fun t => c2485 h h7 h5 h0 _x15 t h6)
  have h10 : ¬ p 4 6 := fun t => c2024 h h8 _x5 _x26 t h1 h3
  have h11 : ¬ p 1 5 := fun t => c1278 h h8 _x4 h9 t h2 h3
  have h12 : ¬ p 2 7 := fun t => c1670 h _x5 _x2 t h3 h1 h9
  exact c2459 h h11 _x10 h10 h0 h12 h6
theorem c4220 (_x27 : p 5 7) (_x26 : ¬ p 5 6) (_x15 : ¬ p 2 4) (_x19 : p 3 4) (_x9 : p 1 3) (_x22 : p 3 7) (_x10 : ¬ p 1 4) (_x6 : ¬ p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 2 5 := fun t => c1666 h _x4 _x2 t _x27 _x22 _x19
  have h1 : ¬ p 1 2 := fun t => c532 h _x5 _x2 t _x9 _x22 _x27
  have h2 : ¬ p 1 7 := fun t => c1272 h _x5 _x4 _x19 _x9 t _x27
  have h3 : p 1 6 := Classical.byContradiction (fun t => c4215 h _x27 _x26 t _x15 _x19 _x9 _x22 _x10 _x6 _x5 _x4 _x2)
  have h4 : p 0 1 := Classical.byContradiction (fun t => c685 h _x6 t _x10 _x15 h0 _x26)
  have h5 : p 0 7 := Classical.byContradiction (fun t => c1055 h t _x6 _x26 h0 h1 h2)
  have h6 : ¬ p 4 6 := fun t => c1310 h h5 h4 h3 t _x19 _x22
  have h7 : ¬ p 4 7 := fun t => c1180 h _x5 h4 _x9 _x19 t _x27
  exact c2429 h h2 h1 h0 _x26 h6 h7
theorem c4221 (_x15 : ¬ p 2 4) (_x10 : ¬ p 1 4) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 3 4 := Classical.byContradiction (fun t => c4213 h t _x10 _x5 _x4 _x3 _x2)
  have h1 : p 1 3 := Classical.byContradiction (fun t => c4184 h t _x10 _x5 _x4 _x3 _x2)
  have h2 : p 3 7 := Classical.byContradiction (fun t => c4132 h t _x10 _x5 _x4 _x3 _x2)
  have h3 : ¬ p 0 6 := fun t => c4040 h t _x5 _x2 _x4 _x3
  have h4 : ¬ p 2 6 := fun t => c4216 h t _x15 _x10 _x5 _x4 _x3 _x2
  have h5 : ¬ p 5 6 := fun t => c4219 h t _x15 _x10 _x5 _x4 _x3 _x2
  have h6 : ¬ p 5 7 := fun t => c4220 h t h5 _x15 h0 h1 h2 _x10 h3 _x5 _x4 _x2
  have h7 : p 1 7 := Classical.byContradiction (fun t => c2449 h t _x10 _x15 h4 h5 h6)
  have h8 : ¬ p 1 5 := fun t => c1276 h _x5 _x4 h0 h2 h7 t
  have h9 : ¬ p 2 7 := fun t => c318 h _x4 _x2 t h7 h1 h0
  have h10 : p 0 1 := Classical.byContradiction (fun t => c991 h h3 t h8 h6 h9 h4)
  have h11 : p 4 7 := Classical.byContradiction (fun t => c2465 h h8 _x10 t h9 h4 h5)
  have h12 : p 1 6 := Classical.byContradiction (fun t => c2451 h t _x10 _x15 h9 h6 h5)
  have h13 : p 4 6 := Classical.byContradiction (fun t => c2459 h h8 _x10 t h4 h9 h6)
  exact c1312 h _x3 h10 h12 h13 h11 h2
theorem c4222 (_x13 : p 1 7) (_x17 : ¬ p 2 6) (_x11 : ¬ p 1 5) (_x27 : ¬ p 5 7) (_x15 : p 2 4) (_x19 : p 3 4) (_x9 : p 1 3) (_x22 : p 3 7) (_x6 : ¬ p 0 6) (_x4 : p 0 4) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 0 7 := fun t => c314 h t _x2 _x15 _x19 _x9 _x13
  have h1 : ¬ p 1 2 := fun t => c298 h _x4 _x2 t _x13 _x22 _x19
  exact c1049 h h0 _x6 _x17 h1 _x11 _x27
theorem c4223 (_x26 : p 5 6) (_x10 : ¬ p 1 4) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 1 3 := Classical.byContradiction (fun t => c4184 h t _x10 _x5 _x4 _x3 _x2)
  have h1 : p 3 4 := Classical.byContradiction (fun t => c4213 h t _x10 _x5 _x4 _x3 _x2)
  have h2 : p 2 4 := Classical.byContradiction (fun t => c4221 h t _x10 _x5 _x4 _x3 _x2)
  have h3 : ¬ p 1 5 := fun t => c74 h _x5 _x2 h2 h1 h0 t
  have h4 : p 3 7 := Classical.byContradiction (fun t => c4132 h t _x10 _x5 _x4 _x3 _x2)
  have h5 : ¬ p 5 7 := fun t => c1648 h _x5 _x2 h2 h1 h4 t
  have h6 : ¬ p 0 6 := fun t => c4040 h t _x5 _x2 _x4 _x3
  have h7 : ¬ p 1 6 := fun t => c1152 h _x5 _x4 h1 h0 t _x26
  have h8 : ¬ p 2 6 := fun t => c1576 h _x5 _x3 h1 h2 t _x26
  have h9 : ¬ p 1 7 := fun t => c4222 h t h8 h3 h5 h2 h1 h0 h4 h6 _x4 _x2
  have h10 : p 4 6 := Classical.byContradiction (fun t => c4181 h t h3 h9 h8 h5 h1 h4 _x10 _x5 _x4)
  have h11 : ¬ p 4 7 := fun t => c1988 h _x5 _x3 h4 t h10 _x26
  have h12 : ¬ p 2 5 := fun t => c1548 h _x3 _x2 t _x26 h10 h1
  exact c2467 h h7 _x10 h11 h5 h12 h8
theorem c4224 (_x25 : ¬ p 4 7) (_x17 : p 2 6) (_x26 : ¬ p 5 6) (_x15 : p 2 4) (_x19 : p 3 4) (_x9 : p 1 3) (_x22 : p 3 7) (_x10 : ¬ p 1 4) (_x6 : ¬ p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 6 := fun t => c198 h _x4 _x2 _x17 t _x9 _x19
  have h1 : ¬ p 1 5 := fun t => c74 h _x5 _x2 _x15 _x19 _x9 t
  have h2 : ¬ p 5 7 := fun t => c1648 h _x5 _x2 _x15 _x19 _x22 t
  have h3 : p 0 1 := Classical.byContradiction (fun t => c1443 h _x6 t _x10 _x25 h2 _x26)
  have h4 : ¬ p 4 6 := fun t => c140 h _x2 h3 _x9 _x19 t _x17
  have h5 : ¬ p 2 7 := fun t => c262 h _x4 h3 _x9 _x22 t _x15
  have h6 : ¬ p 2 5 := fun t => c18 h _x5 h3 _x9 _x19 _x15 t
  exact c2471 h h0 h1 h6 h5 _x25 h4
theorem c4225 (_x17 : p 2 6) (_x10 : ¬ p 1 4) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 5 6 := fun t => c4223 h t _x10 _x5 _x4 _x3 _x2
  have h1 : p 2 4 := Classical.byContradiction (fun t => c4221 h t _x10 _x5 _x4 _x3 _x2)
  have h2 : p 3 4 := Classical.byContradiction (fun t => c4213 h t _x10 _x5 _x4 _x3 _x2)
  have h3 : p 1 3 := Classical.byContradiction (fun t => c4184 h t _x10 _x5 _x4 _x3 _x2)
  have h4 : p 3 7 := Classical.byContradiction (fun t => c4132 h t _x10 _x5 _x4 _x3 _x2)
  have h5 : ¬ p 0 6 := fun t => c4040 h t _x5 _x2 _x4 _x3
  have h6 : p 4 7 := Classical.byContradiction (fun t => c4224 h t _x17 h0 h1 h2 h3 h4 _x10 h5 _x5 _x4 _x2)
  have h7 : ¬ p 1 2 := fun t => c292 h _x4 _x2 t h3 h4 h6
  have h8 : ¬ p 2 5 := fun t => c1714 h _x5 _x3 h4 h6 h1 t
  have h9 : ¬ p 3 5 := fun t => c1654 h _x5 _x2 h1 h6 h4 t
  have h10 : ¬ p 3 6 := fun t => c1764 h _x4 _x2 _x17 t h4 h6
  have h11 : ¬ p 0 1 := fun t => c264 h _x2 t h3 h4 h6 h1
  exact c365 h h5 h11 h7 h8 h9 h10
theorem c4226 (_x25 : ¬ p 4 7) (_x17 : ¬ p 2 6) (_x26 : ¬ p 5 6) (_x11 : ¬ p 1 5) (_x27 : ¬ p 5 7) (_x15 : p 2 4) (_x9 : p 1 3) (_x22 : p 3 7) (_x10 : ¬ p 1 4) (_x6 : ¬ p 0 6) (_x4 : p 0 4) : False := by
  have h0 : p 0 1 := Classical.byContradiction (fun t => c1443 h _x6 t _x10 _x25 _x27 _x26)
  have h1 : p 2 7 := Classical.byContradiction (fun t => c2465 h _x11 _x10 _x25 t _x17 _x26)
  exact c262 h _x4 h0 _x9 _x22 h1 _x15
theorem c4227 (_x10 : ¬ p 1 4) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 0 6 := fun t => c4040 h t _x5 _x2 _x4 _x3
  have h1 : p 3 7 := Classical.byContradiction (fun t => c4132 h t _x10 _x5 _x4 _x3 _x2)
  have h2 : p 1 3 := Classical.byContradiction (fun t => c4184 h t _x10 _x5 _x4 _x3 _x2)
  have h3 : p 3 4 := Classical.byContradiction (fun t => c4213 h t _x10 _x5 _x4 _x3 _x2)
  have h4 : p 2 4 := Classical.byContradiction (fun t => c4221 h t _x10 _x5 _x4 _x3 _x2)
  have h5 : ¬ p 5 7 := fun t => c1648 h _x5 _x2 h4 h3 h1 t
  have h6 : ¬ p 1 5 := fun t => c74 h _x5 _x2 h4 h3 h2 t
  have h7 : ¬ p 5 6 := fun t => c4223 h t _x10 _x5 _x4 _x3 _x2
  have h8 : ¬ p 1 7 := fun t => c4129 h t h6 h4 h7 h2 h3 _x10 h0 _x3 _x2
  have h9 : ¬ p 2 6 := fun t => c4225 h t _x10 _x5 _x4 _x3 _x2
  have h10 : p 4 7 := Classical.byContradiction (fun t => c4226 h t h9 h7 h6 h5 h4 h2 h1 _x10 h0 _x4)
  have h11 : ¬ p 2 5 := fun t => c1714 h _x5 _x3 h1 h10 h4 t
  have h12 : ¬ p 0 1 := fun t => c264 h _x2 t h2 h1 h10 h4
  exact c1005 h h0 h12 h8 h5 h11 h9
theorem c4228 (_x17 : p 2 6) (_x26 : p 5 6) (_x22 : ¬ p 3 7) (_x15 : ¬ p 2 4) (_x19 : ¬ p 3 4) (_x9 : ¬ p 1 3) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 1 4 := Classical.byContradiction (fun t => c4227 h t _x5 _x4 _x3 _x2)
  have h1 : p 5 7 := Classical.byContradiction (fun t => c3888 h _x17 _x19 t _x15 _x22 h0 _x26 _x5 _x4 _x2)
  have h2 : ¬ p 1 5 := fun t => c756 h _x4 _x2 _x17 _x26 t h0
  have h3 : ¬ p 1 2 := fun t => c760 h _x5 _x4 h0 t _x17 _x26
  have h4 : ¬ p 4 7 := fun t => c3393 h t _x26 h1
  have h5 : p 3 5 := Classical.byContradiction (fun t => c2181 h h2 h3 _x15 h4 _x22 t)
  have h6 : p 2 5 := Classical.byContradiction (fun t => c2241 h h2 _x9 _x22 h4 _x15 t)
  have h7 : ¬ p 1 6 := fun t => c1132 h _x4 _x3 h5 _x26 t h0
  have h8 : ¬ p 4 6 := fun t => c1584 h _x4 _x3 h5 h6 _x17 t
  have h9 : p 3 6 := Classical.byContradiction (fun t => c2287 h h7 h3 _x15 h4 _x22 t)
  have h10 : p 2 7 := Classical.byContradiction (fun t => c2319 h h7 _x9 _x22 t _x15 h8)
  exact c1848 h _x3 _x2 h10 h1 _x26 h9
theorem c4229 (_x11 : ¬ p 1 5) (_x27 : ¬ p 5 7) (_x1 : p 0 1) (_x17 : ¬ p 2 6) (_x26 : p 5 6) (_x22 : ¬ p 3 7) (_x15 : ¬ p 2 4) (_x19 : ¬ p 3 4) (_x9 : ¬ p 1 3) (_x10 : p 1 4) (_x5 : p 0 5) (_x4 : p 0 4) (_x2 : p 0 2) : False := by
  have h0 : p 2 7 := Classical.byContradiction (fun t => c2223 h _x11 _x9 _x19 _x15 t _x27)
  have h1 : p 1 2 := Classical.byContradiction (fun t => c2175 h _x11 t _x15 _x19 _x22 _x27)
  have h2 : p 4 7 := Classical.byContradiction (fun t => c3601 h _x22 _x15 _x17 _x10 _x2 _x4 _x11 _x9 t _x26)
  have h3 : ¬ p 4 6 := fun t => c724 h _x5 _x2 h1 _x10 t _x26
  have h4 : ¬ p 2 5 := fun t => c814 h _x5 _x1 _x10 h2 h0 t
  exact c2625 h _x17 h4 _x27 _x22 _x19 h3
theorem c4230 (_x26 : p 5 6) (_x22 : ¬ p 3 7) (_x15 : ¬ p 2 4) (_x19 : ¬ p 3 4) (_x9 : ¬ p 1 3) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 1 4 := Classical.byContradiction (fun t => c4227 h t _x5 _x4 _x3 _x2)
  have h1 : ¬ p 0 6 := fun t => c4040 h t _x5 _x2 _x4 _x3
  have h2 : ¬ p 2 6 := fun t => c4228 h t _x26 _x22 _x15 _x19 _x9 _x5 _x4 _x3 _x2
  have h3 : p 0 1 := Classical.byContradiction (fun t => c137 h h1 t _x9 _x19 _x15 h2)
  have h4 : p 0 7 := Classical.byContradiction (fun t => c1815 h t h1 h2 _x15 _x19 _x22)
  have h5 : ¬ p 5 7 := fun t => c4055 h _x26 t h4 h3 h2 _x9 _x15 _x19 _x22 _x4 _x2
  have h6 : p 1 5 := Classical.byContradiction (fun t => c4229 h t h5 h3 h2 _x26 _x22 _x15 _x19 _x9 h0 _x5 _x4 _x2)
  have h7 : ¬ p 3 6 := fun t => c1140 h _x4 _x3 t _x26 h6 h0
  have h8 : p 4 5 := Classical.byContradiction (fun t => c2599 h h2 _x15 t h5 _x22 h7)
  have h9 : p 4 7 := Classical.byContradiction (fun t => c3891 h t h7 _x9 h2 _x19 h5 _x15 _x22 h0 _x26 _x4 _x2)
  have h10 : ¬ p 2 7 := fun t => c824 h _x2 h3 h6 h8 h9 t
  have h11 : ¬ p 1 6 := fun t => c1494 h h4 _x5 _x26 t h0 h9
  have h12 : ¬ p 4 6 := fun t => c1446 h h4 h3 h6 _x26 t h9
  exact c2319 h h11 _x9 _x22 h10 _x15 h12
theorem c4231 (_x25 : ¬ p 4 7) (_x7 : p 0 7) (_x11 : ¬ p 1 5) (_x27 : p 5 7) (_x17 : p 2 6) (_x26 : ¬ p 5 6) (_x22 : ¬ p 3 7) (_x15 : ¬ p 2 4) (_x9 : ¬ p 1 3) (_x4 : p 0 4) : False := by
  have h0 : p 4 6 := Classical.byContradiction (fun t => c2515 h _x11 _x9 _x22 _x25 t _x26)
  have h1 : p 2 5 := Classical.byContradiction (fun t => c2241 h _x11 _x9 _x22 _x25 _x15 t)
  exact c1930 h _x7 _x4 h0 _x17 h1 _x27
theorem c4232 (_x11 : ¬ p 1 5) (_x27 : p 5 7) (_x17 : p 2 6) (_x22 : ¬ p 3 7) (_x15 : ¬ p 2 4) (_x19 : ¬ p 3 4) (_x9 : ¬ p 1 3) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 5 6 := fun t => c4230 h t _x22 _x15 _x19 _x9 _x5 _x4 _x3 _x2
  have h1 : p 1 4 := Classical.byContradiction (fun t => c4227 h t _x5 _x4 _x3 _x2)
  have h2 : ¬ p 0 6 := fun t => c4040 h t _x5 _x2 _x4 _x3
  have h3 : p 0 7 := Classical.byContradiction (fun t => c1437 h t h2 h0 _x11 _x9 _x22)
  have h4 : p 4 7 := Classical.byContradiction (fun t => c4231 h t h3 _x11 _x27 _x17 h0 _x22 _x15 _x9 _x4)
  have h5 : ¬ p 1 2 := fun t => c844 h _x5 _x2 t h1 h4 _x27
  have h6 : ¬ p 1 6 := fun t => c946 h h3 _x2 _x17 t h1 h4
  have h7 : p 2 7 := Classical.byContradiction (fun t => c4048 h h6 h5 h0 t _x17 _x9 _x15 _x19 _x22 _x4 _x3)
  have h8 : p 3 6 := Classical.byContradiction (fun t => c2055 h _x11 h5 _x15 _x19 t h0)
  exact c1860 h _x5 _x3 h8 _x17 h7 _x27
theorem c4233 (_x27 : p 5 7) (_x17 : p 2 6) (_x22 : ¬ p 3 7) (_x15 : ¬ p 2 4) (_x19 : ¬ p 3 4) (_x9 : ¬ p 1 3) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 1 4 := Classical.byContradiction (fun t => c4227 h t _x5 _x4 _x3 _x2)
  have h1 : p 1 5 := Classical.byContradiction (fun t => c4232 h t _x27 _x17 _x22 _x15 _x19 _x9 _x5 _x4 _x3 _x2)
  have h2 : ¬ p 2 7 := fun t => c876 h _x4 _x2 t _x27 h1 h0
  have h3 : ¬ p 4 6 := fun t => c754 h _x5 _x2 _x17 t h0 h1
  have h4 : ¬ p 1 6 := fun t => c3983 h t _x9 h2 _x17 _x27 _x19 h0 _x5 _x4 _x2
  exact c2319 h h4 _x9 _x22 h2 _x15 h3
theorem c4234 (_x11 : ¬ p 1 5) (_x27 : ¬ p 5 7) (_x17 : p 2 6) (_x26 : ¬ p 5 6) (_x22 : ¬ p 3 7) (_x15 : ¬ p 2 4) (_x19 : ¬ p 3 4) (_x9 : ¬ p 1 3) (_x10 : p 1 4) (_x6 : ¬ p 0 6) (_x4 : p 0 4) : False := by
  have h0 : p 0 1 := Classical.byContradiction (fun t => c1371 h _x6 t _x9 _x22 _x27 _x26)
  have h1 : p 0 7 := Classical.byContradiction (fun t => c1437 h t _x6 _x26 _x11 _x9 _x22)
  have h2 : p 2 7 := Classical.byContradiction (fun t => c2223 h _x11 _x9 _x19 _x15 t _x27)
  have h3 : ¬ p 4 6 := fun t => c918 h h1 h0 _x10 t _x17 h2
  have h4 : ¬ p 1 6 := fun t => c958 h h1 _x4 _x10 t _x17 h2
  exact c2553 h h4 _x11 _x27 _x22 _x19 h3
theorem c4235 (_x17 : p 2 6) (_x22 : ¬ p 3 7) (_x15 : ¬ p 2 4) (_x19 : ¬ p 3 4) (_x9 : ¬ p 1 3) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 5 6 := fun t => c4230 h t _x22 _x15 _x19 _x9 _x5 _x4 _x3 _x2
  have h1 : p 1 4 := Classical.byContradiction (fun t => c4227 h t _x5 _x4 _x3 _x2)
  have h2 : ¬ p 0 6 := fun t => c4040 h t _x5 _x2 _x4 _x3
  have h3 : ¬ p 5 7 := fun t => c4233 h t _x17 _x22 _x15 _x19 _x9 _x5 _x4 _x3 _x2
  have h4 : p 1 5 := Classical.byContradiction (fun t => c4234 h t h3 _x17 h0 _x22 _x15 _x19 _x9 h1 h2 _x4)
  have h5 : ¬ p 4 6 := fun t => c754 h _x5 _x2 _x17 t h1 h4
  have h6 : p 2 3 := Classical.byContradiction (fun t => c2591 h _x15 t _x22 h3 h0 h5)
  have h7 : ¬ p 1 6 := fun t => c220 h _x4 _x3 h6 _x17 t h1
  have h8 : ¬ p 2 5 := fun t => c100 h _x4 _x3 h6 t h4 h1
  exact c2101 h h7 _x9 _x19 _x15 h8 h0
theorem c4236 (_x25 : ¬ p 4 7) (_x8 : ¬ p 1 2) (_x11 : p 1 5) (_x17 : ¬ p 2 6) (_x26 : ¬ p 5 6) (_x22 : ¬ p 3 7) (_x15 : ¬ p 2 4) (_x9 : ¬ p 1 3) (_x4 : p 0 4) (_x3 : p 0 3) : False := by
  have h0 : p 1 6 := Classical.byContradiction (fun t => c2323 h t _x9 _x22 _x25 _x15 _x17)
  have h1 : p 3 5 := Classical.byContradiction (fun t => c2607 h _x17 _x15 _x25 _x22 t _x26)
  have h2 : p 4 6 := Classical.byContradiction (fun t => c2295 h _x9 _x8 _x17 t _x25 _x22)
  exact c1128 h _x4 _x3 h1 _x11 h0 h2
theorem c4237 (_x22 : ¬ p 3 7) (_x15 : ¬ p 2 4) (_x19 : ¬ p 3 4) (_x9 : ¬ p 1 3) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 1 4 := Classical.byContradiction (fun t => c4227 h t _x5 _x4 _x3 _x2)
  have h1 : ¬ p 0 6 := fun t => c4040 h t _x5 _x2 _x4 _x3
  have h2 : ¬ p 5 6 := fun t => c4230 h t _x22 _x15 _x19 _x9 _x5 _x4 _x3 _x2
  have h3 : ¬ p 2 6 := fun t => c4235 h t _x22 _x15 _x19 _x9 _x5 _x4 _x3 _x2
  have h4 : p 0 7 := Classical.byContradiction (fun t => c1815 h t h1 h3 _x15 _x19 _x22)
  have h5 : p 5 7 := Classical.byContradiction (fun t => c2595 h h3 _x15 _x19 _x22 t h2)
  have h6 : p 1 5 := Classical.byContradiction (fun t => c2103 h t _x9 _x19 _x15 h3 h2)
  have h7 : ¬ p 2 7 := fun t => c876 h _x4 _x2 t h5 h6 h0
  have h8 : p 4 5 := Classical.byContradiction (fun t => c2639 h h7 h3 h2 t _x19 _x22)
  have h9 : ¬ p 1 2 := fun t => c842 h h4 _x2 t h0 h8 h5
  have h10 : p 4 7 := Classical.byContradiction (fun t => c4236 h t h9 h6 h3 h2 _x22 _x15 _x9 _x4 _x3)
  have h11 : ¬ p 3 5 := fun t => c1246 h h4 _x3 t h6 h0 h10
  have h12 : p 1 6 := Classical.byContradiction (fun t => c2053 h t h9 _x15 _x19 h11 h2)
  have h13 : p 4 6 := Classical.byContradiction (fun t => c2063 h _x9 h9 _x15 t h2 h11)
  have h14 : p 1 7 := Classical.byContradiction (fun t => c2381 h t _x9 h11 h2 h3 h7)
  exact c1490 h h4 _x5 h8 h13 h12 h14
theorem c4238 (_x27 : p 5 7) (_x17 : p 2 6) (_x15 : ¬ p 2 4) (_x19 : ¬ p 3 4) (_x9 : ¬ p 1 3) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 3 7 := Classical.byContradiction (fun t => c4237 h t _x15 _x19 _x9 _x5 _x4 _x3 _x2)
  have h1 : p 1 4 := Classical.byContradiction (fun t => c4227 h t _x5 _x4 _x3 _x2)
  have h2 : ¬ p 0 6 := fun t => c4040 h t _x5 _x2 _x4 _x3
  have h3 : ¬ p 5 6 := fun t => c1840 h _x3 _x2 _x17 t _x27 h0
  have h4 : ¬ p 1 5 := fun t => c1260 h _x4 _x3 h0 _x27 t h1
  have h5 : ¬ p 3 6 := fun t => c1836 h _x5 _x2 _x17 t h0 _x27
  have h6 : p 1 2 := Classical.byContradiction (fun t => c2055 h h4 t _x15 _x19 h5 h3)
  have h7 : ¬ p 2 7 := fun t => c348 h _x4 _x3 h0 t h6 h1
  have h8 : ¬ p 4 7 := fun t => c844 h _x5 _x2 h6 h1 t _x27
  have h9 : p 0 7 := Classical.byContradiction (fun t => c1819 h t h2 h5 _x19 _x15 h7)
  have h10 : p 2 5 := Classical.byContradiction (fun t => c2227 h h4 _x9 _x19 h8 h7 t)
  exact c878 h h9 _x4 h1 h6 h10 _x27
theorem c4239 (_x27 : ¬ p 5 7) (_x17 : p 2 6) (_x9 : ¬ p 1 3) (_x2 : p 0 2) (_x10 : p 1 4) (_x22 : p 3 7) (_x15 : ¬ p 2 4) (_x19 : ¬ p 3 4) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) : False := by
  have h0 : ¬ p 5 6 := fun t => c3814 h _x17 t _x10 _x27 _x15 _x22 _x19 _x9 _x5 _x4 _x3 _x2
  exact c4151 h _x27 _x17 _x2 _x15 h0 _x19 _x9 _x22 _x5 _x4 _x3
theorem c4240 (_x17 : p 2 6) (_x15 : ¬ p 2 4) (_x19 : ¬ p 3 4) (_x9 : ¬ p 1 3) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 3 7 := Classical.byContradiction (fun t => c4237 h t _x15 _x19 _x9 _x5 _x4 _x3 _x2)
  have h1 : p 1 4 := Classical.byContradiction (fun t => c4227 h t _x5 _x4 _x3 _x2)
  have h2 : ¬ p 5 7 := fun t => c4238 h t _x17 _x15 _x19 _x9 _x5 _x4 _x3 _x2
  exact c4239 h h2 _x17 _x9 _x2 h1 h0 _x15 _x19 _x5 _x4 _x3
theorem c4241 (_x27 : p 5 7) (_x15 : ¬ p 2 4) (_x19 : ¬ p 3 4) (_x9 : ¬ p 1 3) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 2 6 := fun t => c4240 h t _x15 _x19 _x9 _x5 _x4 _x3 _x2
  have h1 : p 3 7 := Classical.byContradiction (fun t => c4237 h t _x15 _x19 _x9 _x5 _x4 _x3 _x2)
  have h2 : p 1 4 := Classical.byContradiction (fun t => c4227 h t _x5 _x4 _x3 _x2)
  have h3 : ¬ p 0 6 := fun t => c4040 h t _x5 _x2 _x4 _x3
  have h4 : p 5 6 := Classical.byContradiction (fun t => c4023 h _x27 h0 _x15 _x19 h1 h2 t _x5 _x4 _x3)
  exact c4134 h _x27 h0 _x15 h4 _x19 _x9 h1 h3 _x4 _x3 _x2
theorem c4242 (_x11 : ¬ p 1 5) (_x26 : p 5 6) (_x15 : ¬ p 2 4) (_x19 : ¬ p 3 4) (_x9 : ¬ p 1 3) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 5 7 := fun t => c4241 h t _x15 _x19 _x9 _x5 _x4 _x3 _x2
  have h1 : ¬ p 2 6 := fun t => c4240 h t _x15 _x19 _x9 _x5 _x4 _x3 _x2
  have h2 : p 3 7 := Classical.byContradiction (fun t => c4237 h t _x15 _x19 _x9 _x5 _x4 _x3 _x2)
  have h3 : p 1 4 := Classical.byContradiction (fun t => c4227 h t _x5 _x4 _x3 _x2)
  have h4 : p 2 7 := Classical.byContradiction (fun t => c2223 h _x11 _x9 _x19 _x15 t h0)
  have h5 : ¬ p 1 2 := fun t => c348 h _x4 _x3 h2 h4 t h3
  have h6 : ¬ p 3 6 := fun t => c1844 h _x5 _x2 h4 h2 t _x26
  have h7 : p 4 5 := Classical.byContradiction (fun t => c2077 h _x11 h5 h1 h6 _x19 t)
  have h8 : ¬ p 1 7 := fun t => c1254 h _x5 _x3 h2 t h3 h7
  have h9 : ¬ p 2 5 := fun t => c1712 h _x4 _x3 h2 h4 t h7
  exact c2221 h h8 _x9 _x19 _x15 h9 h0
theorem c4243 (_x26 : p 5 6) (_x15 : ¬ p 2 4) (_x19 : ¬ p 3 4) (_x9 : ¬ p 1 3) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 2 6 := fun t => c4240 h t _x15 _x19 _x9 _x5 _x4 _x3 _x2
  have h1 : p 3 7 := Classical.byContradiction (fun t => c4237 h t _x15 _x19 _x9 _x5 _x4 _x3 _x2)
  have h2 : p 1 4 := Classical.byContradiction (fun t => c4227 h t _x5 _x4 _x3 _x2)
  have h3 : p 1 5 := Classical.byContradiction (fun t => c4242 h t _x26 _x15 _x19 _x9 _x5 _x4 _x3 _x2)
  have h4 : ¬ p 4 7 := fun t => c1258 h _x5 _x3 h1 t h2 h3
  have h5 : ¬ p 3 6 := fun t => c1140 h _x4 _x3 t _x26 h3 h2
  have h6 : ¬ p 1 7 := fun t => c4136 h t h3 h0 _x26 _x19 _x9 h1 _x5 _x4 _x3 _x2
  exact c2313 h h6 _x9 h5 h0 _x15 h4
theorem c4244 (_x15 : ¬ p 2 4) (_x19 : ¬ p 3 4) (_x9 : ¬ p 1 3) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 1 4 := Classical.byContradiction (fun t => c4227 h t _x5 _x4 _x3 _x2)
  have h1 : p 3 7 := Classical.byContradiction (fun t => c4237 h t _x15 _x19 _x9 _x5 _x4 _x3 _x2)
  have h2 : ¬ p 2 6 := fun t => c4240 h t _x15 _x19 _x9 _x5 _x4 _x3 _x2
  have h3 : ¬ p 5 7 := fun t => c4241 h t _x15 _x19 _x9 _x5 _x4 _x3 _x2
  have h4 : ¬ p 5 6 := fun t => c4243 h t _x15 _x19 _x9 _x5 _x4 _x3 _x2
  have h5 : p 1 5 := Classical.byContradiction (fun t => c2103 h t _x9 _x19 _x15 h2 h4)
  have h6 : ¬ p 4 7 := fun t => c1258 h _x5 _x3 h1 t h0 h5
  have h7 : p 2 3 := Classical.byContradiction (fun t => c2571 h h2 t _x19 h6 h3 h4)
  have h8 : ¬ p 1 7 := fun t => c308 h _x4 _x2 h7 h1 t h0
  have h9 : ¬ p 2 5 := fun t => c100 h _x4 _x3 h7 t h5 h0
  exact c2221 h h8 _x9 _x19 _x15 h9 h3
theorem c4245 (_x26 : p 5 6) (_x27 : p 5 7) (_x17 : p 2 6) (_x15 : p 2 4) (_x19 : ¬ p 3 4) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 1 4 := Classical.byContradiction (fun t => c4227 h t _x5 _x4 _x3 _x2)
  have h1 : ¬ p 0 1 := fun t => c688 h _x5 t h0 _x15 _x17 _x26
  have h2 : ¬ p 1 5 := fun t => c756 h _x4 _x2 _x17 _x26 t h0
  have h3 : ¬ p 3 5 := fun t => c1588 h _x4 _x3 t _x26 _x17 _x15
  have h4 : ¬ p 0 7 := fun t => c1922 h t _x4 _x15 _x17 _x26 _x27
  have h5 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  exact c1201 h h4 h1 h2 h3 _x19 h5
theorem c4246 (_x11 : ¬ p 1 5) (_x26 : ¬ p 5 6) (_x13 : ¬ p 1 7) (_x27 : p 5 7) (_x17 : p 2 6) (_x22 : ¬ p 3 7) (_x15 : p 2 4) (_x19 : ¬ p 3 4) (_x9 : ¬ p 1 3) (_x10 : p 1 4) (_x6 : ¬ p 0 6) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 0 7 := Classical.byContradiction (fun t => c1437 h t _x6 _x26 _x11 _x9 _x22)
  have h1 : p 4 6 := Classical.byContradiction (fun t => c2551 h _x13 _x11 _x26 t _x19 _x22)
  have h2 : ¬ p 1 6 := fun t => c3799 h t _x13 _x17 _x11 _x26 _x15 _x10 _x19 h0 _x3 _x2
  have h3 : ¬ p 4 5 := fun t => c1906 h h0 _x2 _x17 h1 t _x27
  exact c2567 h _x13 h2 _x26 h3 _x19 _x22
theorem c4247 (_x27 : p 5 7) (_x17 : p 2 6) (_x22 : ¬ p 3 7) (_x19 : ¬ p 3 4) (_x9 : ¬ p 1 3) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 4 := Classical.byContradiction (fun t => c4244 h t _x19 _x9 _x5 _x4 _x3 _x2)
  have h1 : p 1 4 := Classical.byContradiction (fun t => c4227 h t _x5 _x4 _x3 _x2)
  have h2 : ¬ p 0 6 := fun t => c4040 h t _x5 _x2 _x4 _x3
  have h3 : ¬ p 1 7 := fun t => c856 h _x5 _x2 h0 h1 t _x27
  have h4 : ¬ p 5 6 := fun t => c4245 h t _x27 _x17 h0 _x19 _x5 _x4 _x3 _x2
  have h5 : p 1 5 := Classical.byContradiction (fun t => c4246 h t h4 h3 _x27 _x17 _x22 h0 _x19 _x9 h1 h2 _x3 _x2)
  have h6 : ¬ p 0 7 := fun t => c854 h t _x2 h0 h1 h5 _x27
  have h7 : ¬ p 4 6 := fun t => c754 h _x5 _x2 _x17 t h1 h5
  exact c1367 h h6 h2 h7 _x19 _x9 h3
theorem c4248 (_x26 : p 5 6) (_x27 : ¬ p 5 7) (_x17 : p 2 6) (_x22 : ¬ p 3 7) (_x15 : p 2 4) (_x19 : ¬ p 3 4) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 1 4 := Classical.byContradiction (fun t => c4227 h t _x5 _x4 _x3 _x2)
  have h1 : ¬ p 0 6 := fun t => c4040 h t _x5 _x2 _x4 _x3
  have h2 : ¬ p 1 6 := fun t => c736 h _x5 _x2 _x15 h0 t _x26
  have h3 : ¬ p 1 5 := fun t => c756 h _x4 _x2 _x17 _x26 t h0
  have h4 : ¬ p 3 5 := fun t => c1588 h _x4 _x3 t _x26 _x17 _x15
  have h5 : ¬ p 0 7 := fun t => c3828 h _x17 h2 h3 h0 _x26 _x27 _x15 _x19 t _x5 _x4
  exact c1431 h h5 h1 h2 h3 h4 _x22
theorem c4249 (_x25 : ¬ p 4 7) (_x7 : p 0 7) (_x11 : ¬ p 1 5) (_x21 : ¬ p 3 6) (_x26 : ¬ p 5 6) (_x17 : p 2 6) (_x22 : ¬ p 3 7) (_x19 : ¬ p 3 4) (_x9 : ¬ p 1 3) (_x10 : p 1 4) (_x2 : p 0 2) : False := by
  have h0 : p 4 6 := Classical.byContradiction (fun t => c2515 h _x11 _x9 _x22 _x25 t _x26)
  have h1 : p 1 7 := Classical.byContradiction (fun t => c2549 h t _x11 _x26 _x21 _x19 _x25)
  exact c950 h _x7 _x2 _x17 h0 _x10 h1
theorem c4250 (_x11 : ¬ p 1 5) (_x21 : ¬ p 3 6) (_x26 : ¬ p 5 6) (_x27 : ¬ p 5 7) (_x17 : p 2 6) (_x22 : ¬ p 3 7) (_x19 : ¬ p 3 4) (_x9 : ¬ p 1 3) (_x10 : p 1 4) (_x6 : ¬ p 0 6) (_x5 : p 0 5) (_x2 : p 0 2) : False := by
  have h0 : p 0 1 := Classical.byContradiction (fun t => c1371 h _x6 t _x9 _x22 _x27 _x26)
  have h1 : p 0 7 := Classical.byContradiction (fun t => c1437 h t _x6 _x26 _x11 _x9 _x22)
  have h2 : p 4 7 := Classical.byContradiction (fun t => c4249 h t h1 _x11 _x21 _x26 _x17 _x22 _x19 _x9 _x10 _x2)
  have h3 : ¬ p 1 6 := fun t => c946 h h1 _x2 _x17 t _x10 h2
  have h4 : p 4 6 := Classical.byContradiction (fun t => c2553 h h3 _x11 _x27 _x22 _x19 t)
  have h5 : ¬ p 1 7 := fun t => c950 h h1 _x2 _x17 h4 _x10 t
  have h6 : ¬ p 2 7 := fun t => c918 h h1 h0 _x10 h4 _x17 t
  have h7 : ¬ p 2 5 := fun t => c694 h _x5 h0 _x10 h4 _x17 t
  exact c2389 h h5 _x9 _x21 _x26 h7 h6
theorem c4251 (_x17 : p 2 6) (_x22 : ¬ p 3 7) (_x19 : ¬ p 3 4) (_x9 : ¬ p 1 3) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 4 := Classical.byContradiction (fun t => c4244 h t _x19 _x9 _x5 _x4 _x3 _x2)
  have h1 : p 1 4 := Classical.byContradiction (fun t => c4227 h t _x5 _x4 _x3 _x2)
  have h2 : ¬ p 0 6 := fun t => c4040 h t _x5 _x2 _x4 _x3
  have h3 : ¬ p 5 7 := fun t => c4247 h t _x17 _x22 _x19 _x9 _x5 _x4 _x3 _x2
  have h4 : ¬ p 5 6 := fun t => c4248 h t h3 _x17 _x22 h0 _x19 _x5 _x4 _x3 _x2
  have h5 : p 0 1 := Classical.byContradiction (fun t => c1371 h h2 t _x9 _x22 h3 h4)
  have h6 : ¬ p 3 6 := fun t => c148 h _x3 h5 h1 h0 _x17 t
  have h7 : p 1 5 := Classical.byContradiction (fun t => c4250 h t h6 h4 h3 _x17 _x22 _x19 _x9 h1 h2 _x5 _x2)
  have h8 : ¬ p 3 5 := fun t => c72 h _x3 _x2 h0 h1 h7 t
  have h9 : ¬ p 2 3 := fun t => c98 h _x5 _x3 t h0 h1 h7
  have h10 : ¬ p 1 6 := fun t => c772 h _x5 _x4 h0 _x17 t h7
  have h11 : ¬ p 4 6 := fun t => c754 h _x5 _x2 _x17 t h1 h7
  have h12 : p 1 7 := Classical.byContradiction (fun t => c2561 h t h10 h11 _x19 h8 h3)
  have h13 : p 2 7 := Classical.byContradiction (fun t => c2379 h h10 _x9 h9 t h3 h4)
  exact c892 h _x5 _x4 h0 h13 h12 h7
theorem c4252 (_x26 : p 5 6) (_x27 : p 5 7) (_x17 : ¬ p 2 6) (_x19 : ¬ p 3 4) (_x9 : ¬ p 1 3) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 4 := Classical.byContradiction (fun t => c4244 h t _x19 _x9 _x5 _x4 _x3 _x2)
  have h1 : p 1 4 := Classical.byContradiction (fun t => c4227 h t _x5 _x4 _x3 _x2)
  have h2 : ¬ p 1 7 := fun t => c856 h _x5 _x2 h0 h1 t _x27
  have h3 : ¬ p 1 6 := fun t => c736 h _x5 _x2 h0 h1 t _x26
  have h4 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h5 : ¬ p 1 5 := fun t => c3592 h t _x9 _x26 _x27
  have h6 : p 2 7 := Classical.byContradiction (fun t => c2311 h h3 _x9 _x19 h4 t _x17)
  have h7 : p 2 3 := Classical.byContradiction (fun t => c2341 h h2 h3 _x17 t _x19 h4)
  have h8 : ¬ p 1 2 := fun t => c880 h _x5 _x4 h1 t h6 _x27
  have h9 : ¬ p 3 6 := fun t => c1848 h _x3 _x2 h6 _x27 _x26 t
  have h10 : ¬ p 4 5 := fun t => c1692 h _x4 _x3 h7 h6 _x27 t
  exact c2077 h h5 h8 _x17 h9 _x19 h10
theorem c4253 (_x27 : p 5 7) (_x22 : ¬ p 3 7) (_x19 : ¬ p 3 4) (_x9 : ¬ p 1 3) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 2 6 := fun t => c4251 h t _x22 _x19 _x9 _x5 _x4 _x3 _x2
  have h1 : p 2 4 := Classical.byContradiction (fun t => c4244 h t _x19 _x9 _x5 _x4 _x3 _x2)
  have h2 : p 1 4 := Classical.byContradiction (fun t => c4227 h t _x5 _x4 _x3 _x2)
  have h3 : ¬ p 1 7 := fun t => c856 h _x5 _x2 h1 h2 t _x27
  have h4 : ¬ p 5 6 := fun t => c4252 h t _x27 h0 _x19 _x9 _x5 _x4 _x3 _x2
  have h5 : p 2 7 := Classical.byContradiction (fun t => c4002 h _x9 t h0 h3 h1 _x22 h2 h4 _x3 _x2)
  have h6 : ¬ p 1 2 := fun t => c880 h _x5 _x4 h2 t h5 _x27
  have h7 : ¬ p 3 5 := fun t => c1708 h _x4 _x3 t _x27 h5 h1
  exact c2365 h h3 h6 h0 h4 h7 _x22
theorem c4254 (_x11 : ¬ p 1 5) (_x21 : ¬ p 3 6) (_x12 : ¬ p 1 6) (_x26 : p 5 6) (_x27 : ¬ p 5 7) (_x17 : ¬ p 2 6) (_x22 : ¬ p 3 7) (_x19 : ¬ p 3 4) (_x10 : p 1 4) (_x5 : p 0 5) (_x2 : p 0 2) : False := by
  have h0 : p 1 2 := Classical.byContradiction (fun t => c2363 h _x11 t _x17 _x21 _x22 _x27)
  have h1 : p 4 6 := Classical.byContradiction (fun t => c2553 h _x12 _x11 _x27 _x22 _x19 t)
  exact c724 h _x5 _x2 h0 _x10 h1 _x26
theorem c4255 (_x26 : p 5 6) (_x22 : ¬ p 3 7) (_x19 : ¬ p 3 4) (_x9 : ¬ p 1 3) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 5 7 := fun t => c4253 h t _x22 _x19 _x9 _x5 _x4 _x3 _x2
  have h1 : ¬ p 2 6 := fun t => c4251 h t _x22 _x19 _x9 _x5 _x4 _x3 _x2
  have h2 : p 2 4 := Classical.byContradiction (fun t => c4244 h t _x19 _x9 _x5 _x4 _x3 _x2)
  have h3 : p 1 4 := Classical.byContradiction (fun t => c4227 h t _x5 _x4 _x3 _x2)
  have h4 : ¬ p 0 6 := fun t => c4040 h t _x5 _x2 _x4 _x3
  have h5 : ¬ p 1 6 := fun t => c736 h _x5 _x2 h2 h3 t _x26
  have h6 : p 2 5 := Classical.byContradiction (fun t => c2395 h h5 _x9 _x22 h0 t h1)
  have h7 : ¬ p 3 6 := fun t => c1596 h _x4 _x3 t _x26 h6 h2
  have h8 : p 1 5 := Classical.byContradiction (fun t => c4254 h t h7 h5 _x26 h0 h1 _x22 _x19 h3 _x5 _x2)
  have h9 : ¬ p 3 5 := fun t => c72 h _x3 _x2 h2 h3 h8 t
  have h10 : p 0 7 := Classical.byContradiction (fun t => c1429 h t h4 h5 _x9 h9 h0)
  have h11 : p 2 7 := Classical.byContradiction (fun t => c2383 h h5 _x9 h9 h0 t h1)
  exact c904 h h10 _x5 h8 h3 h2 h11
theorem c4256 (_x13 : p 1 7) (_x23 : ¬ p 4 5) (_x7 : p 0 7) (_x11 : ¬ p 1 5) (_x27 : ¬ p 5 7) (_x17 : ¬ p 2 6) (_x22 : ¬ p 3 7) (_x15 : p 2 4) (_x9 : ¬ p 1 3) (_x10 : p 1 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 2 3 := fun t => c338 h _x7 _x3 t _x15 _x10 _x13
  have h1 : p 1 6 := Classical.byContradiction (fun t => c2411 h t _x11 _x27 _x22 h0 _x17)
  have h2 : p 4 6 := Classical.byContradiction (fun t => c2097 h _x11 _x9 h0 _x17 t _x23)
  exact c942 h _x7 _x2 _x15 h2 h1 _x13
theorem c4257 (_x11 : ¬ p 1 5) (_x26 : ¬ p 5 6) (_x27 : ¬ p 5 7) (_x17 : ¬ p 2 6) (_x22 : ¬ p 3 7) (_x15 : p 2 4) (_x19 : ¬ p 3 4) (_x9 : ¬ p 1 3) (_x10 : p 1 4) (_x6 : ¬ p 0 6) (_x5 : p 0 5) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 1 2 := Classical.byContradiction (fun t => c2367 h _x9 t _x17 _x26 _x27 _x22)
  have h1 : p 0 1 := Classical.byContradiction (fun t => c1371 h _x6 t _x9 _x22 _x27 _x26)
  have h2 : p 0 7 := Classical.byContradiction (fun t => c1437 h t _x6 _x26 _x11 _x9 _x22)
  have h3 : p 2 7 := Classical.byContradiction (fun t => c2393 h _x11 _x9 _x22 t _x17 _x26)
  have h4 : ¬ p 4 5 := fun t => c910 h h2 _x5 t _x10 h0 h3
  have h5 : ¬ p 1 7 := fun t => c4256 h t h4 h2 _x11 _x27 _x17 _x22 _x15 _x9 _x10 _x3 _x2
  have h6 : p 4 6 := Classical.byContradiction (fun t => c2497 h h5 _x9 _x19 t _x26 _x27)
  have h7 : p 2 3 := Classical.byContradiction (fun t => c2377 h h5 _x9 t _x17 _x26 _x27)
  have h8 : p 1 6 := Classical.byContradiction (fun t => c2567 h h5 t _x26 h4 _x19 _x22)
  exact c166 h _x3 h1 h8 h6 _x15 h7
theorem c4258 (_x26 : ¬ p 5 6) (_x27 : ¬ p 5 7) (_x2 : p 0 2) (_x17 : ¬ p 2 6) (_x22 : ¬ p 3 7) (_x15 : p 2 4) (_x19 : ¬ p 3 4) (_x9 : ¬ p 1 3) (_x10 : p 1 4) (_x6 : ¬ p 0 6) (_x5 : p 0 5) (_x3 : p 0 3) : False := by
  have h0 : p 1 5 := Classical.byContradiction (fun t => c4257 h t _x26 _x27 _x17 _x22 _x15 _x19 _x9 _x10 _x6 _x5 _x3 _x2)
  have h1 : ¬ p 2 3 := fun t => c98 h _x5 _x3 t _x15 _x10 h0
  have h2 : p 4 7 := Classical.byContradiction (fun t => c2571 h _x17 h1 _x19 t _x27 _x26)
  have h3 : p 1 7 := Classical.byContradiction (fun t => c2377 h t _x9 h1 _x17 _x26 _x27)
  exact c860 h _x5 _x2 _x15 h2 h3 h0
theorem c4259 (_x22 : ¬ p 3 7) (_x19 : ¬ p 3 4) (_x9 : ¬ p 1 3) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 4 := Classical.byContradiction (fun t => c4244 h t _x19 _x9 _x5 _x4 _x3 _x2)
  have h1 : p 1 4 := Classical.byContradiction (fun t => c4227 h t _x5 _x4 _x3 _x2)
  have h2 : ¬ p 0 6 := fun t => c4040 h t _x5 _x2 _x4 _x3
  have h3 : ¬ p 2 6 := fun t => c4251 h t _x22 _x19 _x9 _x5 _x4 _x3 _x2
  have h4 : ¬ p 5 7 := fun t => c4253 h t _x22 _x19 _x9 _x5 _x4 _x3 _x2
  have h5 : ¬ p 5 6 := fun t => c4255 h t _x22 _x19 _x9 _x5 _x4 _x3 _x2
  exact c4258 h h5 h4 _x2 h3 _x22 h0 _x19 _x9 h1 h2 _x5 _x3
theorem c4260 (_x27 : p 5 7) (_x17 : p 2 6) (_x19 : ¬ p 3 4) (_x9 : ¬ p 1 3) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 1 4 := Classical.byContradiction (fun t => c4227 h t _x5 _x4 _x3 _x2)
  have h1 : p 2 4 := Classical.byContradiction (fun t => c4244 h t _x19 _x9 _x5 _x4 _x3 _x2)
  have h2 : p 3 7 := Classical.byContradiction (fun t => c4259 h t _x19 _x9 _x5 _x4 _x3 _x2)
  have h3 : ¬ p 1 7 := fun t => c312 h _x3 _x2 h1 h0 t h2
  have h4 : ¬ p 0 6 := fun t => c4040 h t _x5 _x2 _x4 _x3
  have h5 : ¬ p 2 5 := fun t => c1716 h _x4 _x3 h2 _x27 t h1
  have h6 : ¬ p 2 3 := fun t => c1720 h _x5 _x4 h1 t h2 _x27
  have h7 : ¬ p 5 6 := fun t => c1840 h _x3 _x2 _x17 t _x27 h2
  have h8 : ¬ p 1 5 := fun t => c1260 h _x4 _x3 h2 _x27 t h0
  have h9 : ¬ p 3 6 := fun t => c1836 h _x5 _x2 _x17 t h2 _x27
  have h10 : p 0 1 := Classical.byContradiction (fun t => c373 h h4 t _x9 h6 h5 h7)
  have h11 : p 2 7 := Classical.byContradiction (fun t => c2407 h h3 h8 h7 h9 h6 t)
  exact c268 h _x3 h10 h0 h1 h11 h2
theorem c4261 (_x26 : p 5 6) (_x17 : p 2 6) (_x19 : ¬ p 3 4) (_x9 : ¬ p 1 3) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 5 7 := fun t => c4260 h t _x17 _x19 _x9 _x5 _x4 _x3 _x2
  have h1 : p 2 4 := Classical.byContradiction (fun t => c4244 h t _x19 _x9 _x5 _x4 _x3 _x2)
  have h2 : p 1 4 := Classical.byContradiction (fun t => c4227 h t _x5 _x4 _x3 _x2)
  have h3 : ¬ p 0 6 := fun t => c4040 h t _x5 _x2 _x4 _x3
  have h4 : ¬ p 1 6 := fun t => c736 h _x5 _x2 h1 h2 t _x26
  have h5 : ¬ p 1 5 := fun t => c756 h _x4 _x2 _x17 _x26 t h2
  have h6 : ¬ p 3 5 := fun t => c1588 h _x4 _x3 t _x26 _x17 h1
  have h7 : ¬ p 0 7 := fun t => c3828 h _x17 h4 h5 h2 _x26 h0 h1 _x19 t _x5 _x4
  exact c1429 h h7 h3 h4 _x9 h6 h0
theorem c4262 (_x17 : p 2 6) (_x19 : ¬ p 3 4) (_x9 : ¬ p 1 3) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 1 4 := Classical.byContradiction (fun t => c4227 h t _x5 _x4 _x3 _x2)
  have h1 : p 2 4 := Classical.byContradiction (fun t => c4244 h t _x19 _x9 _x5 _x4 _x3 _x2)
  have h2 : p 3 7 := Classical.byContradiction (fun t => c4259 h t _x19 _x9 _x5 _x4 _x3 _x2)
  have h3 : ¬ p 1 7 := fun t => c312 h _x3 _x2 h1 h0 t h2
  have h4 : ¬ p 0 6 := fun t => c4040 h t _x5 _x2 _x4 _x3
  have h5 : ¬ p 5 7 := fun t => c4260 h t _x17 _x19 _x9 _x5 _x4 _x3 _x2
  have h6 : ¬ p 5 6 := fun t => c4261 h t _x17 _x19 _x9 _x5 _x4 _x3 _x2
  have h7 : ¬ p 3 6 := fun t => c4203 h t h6 _x17 h1 _x19 h2 h4 _x5 _x4 _x2
  have h8 : p 4 6 := Classical.byContradiction (fun t => c2497 h h3 _x9 _x19 t h6 h5)
  have h9 : ¬ p 1 5 := fun t => c754 h _x5 _x2 _x17 h8 h0 t
  have h10 : ¬ p 4 7 := fun t => c1768 h _x3 _x2 _x17 h8 t h2
  exact c2549 h h3 h9 h6 h7 _x19 h10
theorem c4263 (_x27 : p 5 7) (_x19 : ¬ p 3 4) (_x9 : ¬ p 1 3) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 2 6 := fun t => c4262 h t _x19 _x9 _x5 _x4 _x3 _x2
  have h1 : p 1 4 := Classical.byContradiction (fun t => c4227 h t _x5 _x4 _x3 _x2)
  have h2 : p 2 4 := Classical.byContradiction (fun t => c4244 h t _x19 _x9 _x5 _x4 _x3 _x2)
  have h3 : p 3 7 := Classical.byContradiction (fun t => c4259 h t _x19 _x9 _x5 _x4 _x3 _x2)
  have h4 : ¬ p 1 7 := fun t => c312 h _x3 _x2 h2 h1 t h3
  have h5 : ¬ p 0 6 := fun t => c4040 h t _x5 _x2 _x4 _x3
  have h6 : ¬ p 2 5 := fun t => c1716 h _x4 _x3 h3 _x27 t h2
  have h7 : ¬ p 2 3 := fun t => c1720 h _x5 _x4 h2 t h3 _x27
  have h8 : ¬ p 4 5 := fun t => c1652 h _x3 _x2 h2 t _x27 h3
  have h9 : ¬ p 1 5 := fun t => c1260 h _x4 _x3 h3 _x27 t h1
  have h10 : ¬ p 5 6 := fun t => c4139 h _x27 h0 h2 t _x19 _x9 h3 _x4 _x3
  have h11 : p 4 6 := Classical.byContradiction (fun t => c2107 h h9 _x9 _x19 t h0 h6)
  have h12 : p 1 6 := Classical.byContradiction (fun t => c2105 h t _x9 _x19 h8 h6 h0)
  have h13 : p 4 7 := Classical.byContradiction (fun t => c2213 h h4 _x9 h7 h6 h8 t)
  have h14 : p 0 1 := Classical.byContradiction (fun t => c373 h h5 t _x9 h7 h6 h10)
  have h15 : p 2 7 := Classical.byContradiction (fun t => c2225 h h4 _x9 _x19 h8 h6 t)
  exact c928 h _x2 h14 h12 h11 h13 h15
theorem c4264 (_x26 : p 5 6) (_x19 : ¬ p 3 4) (_x9 : ¬ p 1 3) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 5 7 := fun t => c4263 h t _x19 _x9 _x5 _x4 _x3 _x2
  have h1 : ¬ p 2 6 := fun t => c4262 h t _x19 _x9 _x5 _x4 _x3 _x2
  have h2 : p 1 4 := Classical.byContradiction (fun t => c4227 h t _x5 _x4 _x3 _x2)
  have h3 : p 2 4 := Classical.byContradiction (fun t => c4244 h t _x19 _x9 _x5 _x4 _x3 _x2)
  have h4 : p 3 7 := Classical.byContradiction (fun t => c4259 h t _x19 _x9 _x5 _x4 _x3 _x2)
  have h5 : ¬ p 1 7 := fun t => c312 h _x3 _x2 h3 h2 t h4
  have h6 : ¬ p 1 6 := fun t => c736 h _x5 _x2 h3 h2 t _x26
  have h7 : p 4 6 := Classical.byContradiction (fun t => c4145 h t h6 h5 h0 h1 h3 _x19 _x9 h4 _x5 _x4)
  have h8 : ¬ p 4 7 := fun t => c1988 h _x5 _x3 h4 t h7 _x26
  have h9 : ¬ p 2 3 := fun t => c1564 h _x5 _x3 t h3 h7 _x26
  exact c2341 h h5 h6 h1 h9 _x19 h8
theorem c4265 (_x21 : ¬ p 3 6) (_x11 : ¬ p 1 5) (_x26 : ¬ p 5 6) (_x27 : ¬ p 5 7) (_x17 : ¬ p 2 6) (_x13 : ¬ p 1 7) (_x22 : p 3 7) (_x15 : p 2 4) (_x19 : ¬ p 3 4) (_x9 : ¬ p 1 3) (_x5 : p 0 5) (_x3 : p 0 3) : False := by
  have h0 : p 2 5 := Classical.byContradiction (fun t => c2385 h _x13 _x9 _x21 _x17 t _x27)
  have h1 : p 4 7 := Classical.byContradiction (fun t => c2549 h _x13 _x11 _x26 _x21 _x19 t)
  exact c1714 h _x5 _x3 _x22 h1 _x15 h0
theorem c4266 (_x19 : ¬ p 3 4) (_x9 : ¬ p 1 3) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 1 4 := Classical.byContradiction (fun t => c4227 h t _x5 _x4 _x3 _x2)
  have h1 : p 2 4 := Classical.byContradiction (fun t => c4244 h t _x19 _x9 _x5 _x4 _x3 _x2)
  have h2 : p 3 7 := Classical.byContradiction (fun t => c4259 h t _x19 _x9 _x5 _x4 _x3 _x2)
  have h3 : ¬ p 1 7 := fun t => c312 h _x3 _x2 h1 h0 t h2
  have h4 : ¬ p 2 6 := fun t => c4262 h t _x19 _x9 _x5 _x4 _x3 _x2
  have h5 : ¬ p 5 7 := fun t => c4263 h t _x19 _x9 _x5 _x4 _x3 _x2
  have h6 : ¬ p 5 6 := fun t => c4264 h t _x19 _x9 _x5 _x4 _x3 _x2
  have h7 : p 2 3 := Classical.byContradiction (fun t => c2377 h h3 _x9 t h4 h6 h5)
  have h8 : p 4 6 := Classical.byContradiction (fun t => c2497 h h3 _x9 _x19 t h6 h5)
  have h9 : ¬ p 1 5 := fun t => c98 h _x5 _x3 h7 h1 h0 t
  have h10 : p 3 6 := Classical.byContradiction (fun t => c4265 h t h9 h6 h5 h4 h3 h2 h1 _x19 _x9 _x5 _x3)
  have h11 : ¬ p 1 2 := fun t => c176 h _x3 _x2 t h0 h8 h10
  have h12 : ¬ p 4 5 := fun t => c1522 h _x5 _x2 h7 h10 h8 t
  exact c2087 h _x9 h11 h4 h6 h12 _x19
theorem c4267 (_x26 : p 5 6) (_x27 : p 5 7) (_x17 : p 2 6) (_x15 : ¬ p 2 4) (_x19 : p 3 4) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 1 4 := Classical.byContradiction (fun t => c4227 h t _x5 _x4 _x3 _x2)
  have h1 : ¬ p 1 7 := fun t => c1240 h _x5 _x3 _x19 h0 t _x27
  have h2 : ¬ p 1 5 := fun t => c756 h _x4 _x2 _x17 _x26 t h0
  have h3 : ¬ p 3 7 := fun t => c1840 h _x3 _x2 _x17 _x26 _x27 t
  exact c3886 h _x17 h2 _x19 h1 _x15 h3 _x26 _x5 _x4 _x3 _x2
theorem c4268 (_x11 : ¬ p 1 5) (_x22 : ¬ p 3 7) (_x26 : ¬ p 5 6) (_x13 : ¬ p 1 7) (_x27 : p 5 7) (_x12 : ¬ p 1 6) (_x17 : p 2 6) (_x15 : ¬ p 2 4) (_x19 : p 3 4) (_x9 : ¬ p 1 3) (_x6 : ¬ p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x2 : p 0 2) : False := by
  have h0 : p 0 7 := Classical.byContradiction (fun t => c1437 h t _x6 _x26 _x11 _x9 _x22)
  have h1 : p 4 6 := Classical.byContradiction (fun t => c4110 h t _x11 _x15 _x26 _x13 _x27 _x12 _x19 _x22 _x5 _x4)
  have h2 : p 4 7 := Classical.byContradiction (fun t => c4231 h t h0 _x11 _x27 _x17 _x26 _x22 _x15 _x9 _x4)
  exact c1908 h _x5 _x2 _x17 h1 h2 _x27
theorem c4269 (_x22 : ¬ p 3 7) (_x27 : p 5 7) (_x17 : p 2 6) (_x15 : ¬ p 2 4) (_x9 : ¬ p 1 3) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 3 4 := Classical.byContradiction (fun t => c4266 h t _x9 _x5 _x4 _x3 _x2)
  have h1 : ¬ p 5 6 := fun t => c4267 h t _x27 _x17 _x15 h0 _x5 _x4 _x3 _x2
  have h2 : p 1 4 := Classical.byContradiction (fun t => c4227 h t _x5 _x4 _x3 _x2)
  have h3 : ¬ p 1 7 := fun t => c1240 h _x5 _x3 h0 h2 t _x27
  have h4 : ¬ p 1 6 := fun t => c200 h _x3 _x2 _x17 t h2 h0
  have h5 : ¬ p 0 6 := fun t => c4040 h t _x5 _x2 _x4 _x3
  have h6 : p 1 5 := Classical.byContradiction (fun t => c4268 h t _x22 h1 h3 _x27 h4 _x17 _x15 h0 _x9 h5 _x5 _x4 _x2)
  have h7 : ¬ p 0 7 := fun t => c1238 h t _x3 h0 h2 h6 _x27
  have h8 : ¬ p 2 5 := fun t => c80 h _x3 _x2 t h6 h2 h0
  have h9 : ¬ p 2 3 := fun t => c66 h _x5 _x2 t h0 h2 h6
  exact c1893 h h7 h5 h1 h8 h9 _x22
theorem c4270 (_x27 : p 5 7) (_x17 : p 2 6) (_x15 : ¬ p 2 4) (_x9 : ¬ p 1 3) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 3 4 := Classical.byContradiction (fun t => c4266 h t _x9 _x5 _x4 _x3 _x2)
  have h1 : p 1 4 := Classical.byContradiction (fun t => c4227 h t _x5 _x4 _x3 _x2)
  have h2 : ¬ p 0 6 := fun t => c4040 h t _x5 _x2 _x4 _x3
  have h3 : ¬ p 1 7 := fun t => c1240 h _x5 _x3 h0 h1 t _x27
  have h4 : ¬ p 5 6 := fun t => c4267 h t _x27 _x17 _x15 h0 _x5 _x4 _x3 _x2
  have h5 : p 3 7 := Classical.byContradiction (fun t => c4269 h t _x27 _x17 _x15 _x9 _x5 _x4 _x3 _x2)
  have h6 : ¬ p 1 5 := fun t => c1260 h _x4 _x3 h5 _x27 t h1
  have h7 : ¬ p 0 1 := fun t => c1192 h _x5 t h1 h0 h5 _x27
  have h8 : ¬ p 2 5 := fun t => c1666 h _x4 _x2 t _x27 h5 h0
  have h9 : ¬ p 3 6 := fun t => c1836 h _x5 _x2 _x17 t h5 _x27
  have h10 : p 2 7 := Classical.byContradiction (fun t => c1001 h h2 h7 h3 t h8 h4)
  have h11 : p 2 3 := Classical.byContradiction (fun t => c385 h h2 h7 h6 h8 t h9)
  exact c1728 h _x5 _x4 h0 h11 h10 _x27
theorem c4271 (_x26 : p 5 6) (_x17 : p 2 6) (_x15 : ¬ p 2 4) (_x9 : ¬ p 1 3) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 5 7 := fun t => c4270 h t _x17 _x15 _x9 _x5 _x4 _x3 _x2
  have h1 : p 3 4 := Classical.byContradiction (fun t => c4266 h t _x9 _x5 _x4 _x3 _x2)
  have h2 : p 1 4 := Classical.byContradiction (fun t => c4227 h t _x5 _x4 _x3 _x2)
  have h3 : ¬ p 1 6 := fun t => c200 h _x3 _x2 _x17 t h2 h1
  have h4 : ¬ p 1 2 := fun t => c760 h _x5 _x4 h2 t _x17 _x26
  have h5 : ¬ p 4 5 := fun t => c1560 h _x3 _x2 _x17 _x26 t h1
  have h6 : ¬ p 3 5 := fun t => c1558 h _x4 _x2 _x17 _x26 t h1
  have h7 : p 4 7 := Classical.byContradiction (fun t => c2183 h _x9 h4 _x15 t h0 h6)
  have h8 : p 3 7 := Classical.byContradiction (fun t => c2179 h _x9 h4 _x15 h5 h0 t)
  have h9 : p 3 6 := Classical.byContradiction (fun t => c2057 h h3 h4 _x15 h5 h6 t)
  exact c2010 h _x5 _x4 h7 h8 h9 _x26
theorem c4272 (_x13 : p 1 7) (_x7 : p 0 7) (_x22 : ¬ p 3 7) (_x26 : ¬ p 5 6) (_x17 : p 2 6) (_x15 : ¬ p 2 4) (_x19 : p 3 4) (_x10 : p 1 4) (_x5 : p 0 5) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 2 7 := fun t => c320 h _x3 _x2 t _x13 _x10 _x19
  have h1 : ¬ p 3 5 := fun t => c1292 h _x7 _x5 t _x19 _x10 _x13
  have h2 : ¬ p 4 6 := fun t => c950 h _x7 _x2 _x17 t _x10 _x13
  exact c2605 h h0 _x15 h2 _x26 h1 _x22
theorem c4273 (_x24 : ¬ p 4 6) (_x13 : ¬ p 1 7) (_x7 : p 0 7) (_x21 : ¬ p 3 6) (_x1 : p 0 1) (_x22 : ¬ p 3 7) (_x26 : ¬ p 5 6) (_x27 : ¬ p 5 7) (_x15 : ¬ p 2 4) (_x19 : p 3 4) (_x9 : ¬ p 1 3) (_x10 : p 1 4) : False := by
  have h0 : p 2 3 := Classical.byContradiction (fun t => c2591 h _x15 t _x22 _x27 _x26 _x24)
  have h1 : p 2 7 := Classical.byContradiction (fun t => c2317 h _x13 _x9 _x21 _x24 _x15 t)
  exact c270 h _x7 _x1 _x10 _x19 h0 h1
theorem c4274 (_x7 : p 0 7) (_x1 : p 0 1) (_x22 : ¬ p 3 7) (_x26 : ¬ p 5 6) (_x27 : ¬ p 5 7) (_x17 : p 2 6) (_x15 : ¬ p 2 4) (_x19 : p 3 4) (_x9 : ¬ p 1 3) (_x10 : p 1 4) (_x5 : p 0 5) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 3 6 := fun t => c152 h _x2 _x1 _x10 _x19 t _x17
  have h1 : ¬ p 1 7 := fun t => c4272 h t _x7 _x22 _x26 _x17 _x15 _x19 _x10 _x5 _x3 _x2
  have h2 : p 4 6 := Classical.byContradiction (fun t => c4273 h t h1 _x7 h0 _x1 _x22 _x26 _x27 _x15 _x19 _x9 _x10)
  have h3 : ¬ p 2 5 := fun t => c1580 h _x5 _x3 _x19 h2 _x17 t
  have h4 : ¬ p 1 2 := fun t => c132 h _x3 _x1 t _x17 h2 _x19
  exact c2357 h h1 h4 h3 _x26 h0 _x22
theorem c4275 (_x22 : ¬ p 3 7) (_x26 : ¬ p 5 6) (_x27 : ¬ p 5 7) (_x17 : p 2 6) (_x15 : ¬ p 2 4) (_x19 : p 3 4) (_x9 : ¬ p 1 3) (_x10 : p 1 4) (_x6 : ¬ p 0 6) (_x5 : p 0 5) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 0 1 := Classical.byContradiction (fun t => c1371 h _x6 t _x9 _x22 _x27 _x26)
  have h1 : ¬ p 0 7 := fun t => c4274 h t h0 _x22 _x26 _x27 _x17 _x15 _x19 _x9 _x10 _x5 _x3 _x2
  have h2 : p 1 5 := Classical.byContradiction (fun t => c1437 h h1 _x6 _x26 t _x9 _x22)
  have h3 : ¬ p 4 6 := fun t => c754 h _x5 _x2 _x17 t _x10 h2
  have h4 : ¬ p 2 3 := fun t => c66 h _x5 _x2 t _x19 _x10 h2
  exact c2591 h _x15 h4 _x22 _x27 _x26 h3
theorem c4276 (_x13 : p 1 7) (_x17 : p 2 6) (_x15 : ¬ p 2 4) (_x9 : ¬ p 1 3) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 0 6 := fun t => c4040 h t _x5 _x2 _x4 _x3
  have h1 : p 1 4 := Classical.byContradiction (fun t => c4227 h t _x5 _x4 _x3 _x2)
  have h2 : p 3 4 := Classical.byContradiction (fun t => c4266 h t _x9 _x5 _x4 _x3 _x2)
  have h3 : ¬ p 5 7 := fun t => c4270 h t _x17 _x15 _x9 _x5 _x4 _x3 _x2
  have h4 : ¬ p 5 6 := fun t => c4271 h t _x17 _x15 _x9 _x5 _x4 _x3 _x2
  have h5 : p 3 7 := Classical.byContradiction (fun t => c4275 h t h4 h3 _x17 _x15 h2 _x9 h1 h0 _x5 _x3 _x2)
  have h6 : ¬ p 1 6 := fun t => c200 h _x3 _x2 _x17 t h1 h2
  have h7 : ¬ p 4 5 := fun t => c1254 h _x5 _x3 h5 _x13 h1 t
  have h8 : ¬ p 2 3 := fun t => c308 h _x4 _x2 t h5 _x13 h1
  exact c2089 h h6 _x9 h8 _x15 h7 h4
theorem c4277 (_x24 : ¬ p 4 6) (_x11 : ¬ p 1 5) (_x13 : ¬ p 1 7) (_x22 : p 3 7) (_x26 : ¬ p 5 6) (_x27 : ¬ p 5 7) (_x12 : ¬ p 1 6) (_x15 : ¬ p 2 4) (_x19 : p 3 4) (_x5 : p 0 5) (_x4 : p 0 4) : False := by
  have h0 : p 2 7 := Classical.byContradiction (fun t => c2479 h _x13 _x11 _x26 _x24 _x15 t)
  have h1 : p 2 5 := Classical.byContradiction (fun t => c2489 h _x13 _x12 _x24 _x15 t _x27)
  exact c1732 h _x5 _x4 _x19 _x22 h0 h1
theorem c4278 (_x24 : p 4 6) (_x22 : p 3 7) (_x27 : ¬ p 5 7) (_x12 : ¬ p 1 6) (_x17 : p 2 6) (_x19 : p 3 4) (_x9 : ¬ p 1 3) (_x6 : ¬ p 0 6) (_x5 : p 0 5) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 0 7 := fun t => c1766 h t _x2 _x17 _x24 _x19 _x22
  have h1 : ¬ p 3 5 := fun t => c1554 h _x5 _x2 _x17 _x24 _x19 t
  exact c1429 h h0 _x6 _x12 _x9 h1 _x27
theorem c4279 (_x17 : p 2 6) (_x15 : ¬ p 2 4) (_x9 : ¬ p 1 3) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 3 4 := Classical.byContradiction (fun t => c4266 h t _x9 _x5 _x4 _x3 _x2)
  have h1 : p 1 4 := Classical.byContradiction (fun t => c4227 h t _x5 _x4 _x3 _x2)
  have h2 : ¬ p 0 6 := fun t => c4040 h t _x5 _x2 _x4 _x3
  have h3 : ¬ p 1 6 := fun t => c200 h _x3 _x2 _x17 t h1 h0
  have h4 : ¬ p 5 7 := fun t => c4270 h t _x17 _x15 _x9 _x5 _x4 _x3 _x2
  have h5 : ¬ p 5 6 := fun t => c4271 h t _x17 _x15 _x9 _x5 _x4 _x3 _x2
  have h6 : p 3 7 := Classical.byContradiction (fun t => c4275 h t h5 h4 _x17 _x15 h0 _x9 h1 h2 _x5 _x3 _x2)
  have h7 : ¬ p 1 7 := fun t => c4276 h t _x17 _x15 _x9 _x5 _x4 _x3 _x2
  have h8 : ¬ p 4 6 := fun t => c4278 h t h6 h4 h3 _x17 h0 _x9 h2 _x5 _x2
  have h9 : p 2 5 := Classical.byContradiction (fun t => c2489 h h7 h3 h8 _x15 t h4)
  have h10 : p 1 5 := Classical.byContradiction (fun t => c4277 h h8 t h7 h6 h5 h4 h3 _x15 h0 _x5 _x4)
  exact c80 h _x3 _x2 h9 h10 h1 h0
theorem c4280 (_x22 : ¬ p 3 7) (_x26 : p 5 6) (_x15 : ¬ p 2 4) (_x9 : ¬ p 1 3) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 3 4 := Classical.byContradiction (fun t => c4266 h t _x9 _x5 _x4 _x3 _x2)
  have h1 : p 1 4 := Classical.byContradiction (fun t => c4227 h t _x5 _x4 _x3 _x2)
  have h2 : ¬ p 1 6 := fun t => c1120 h _x5 _x3 h0 h1 t _x26
  have h3 : ¬ p 2 6 := fun t => c4279 h t _x15 _x9 _x5 _x4 _x3 _x2
  have h4 : p 4 7 := Classical.byContradiction (fun t => c2323 h h2 _x9 _x22 t _x15 h3)
  have h5 : ¬ p 5 7 := fun t => c3393 h h4 _x26 t
  have h6 : p 2 5 := Classical.byContradiction (fun t => c2395 h h2 _x9 _x22 h5 t h3)
  have h7 : ¬ p 1 5 := fun t => c80 h _x3 _x2 h6 t h1 h0
  have h8 : ¬ p 1 2 := fun t => c102 h _x5 _x3 h0 h1 t h6
  have h9 : ¬ p 3 6 := fun t => c1546 h _x4 _x2 h6 _x26 t h0
  exact c2363 h h7 h8 h3 h9 _x22 h5
theorem c4281 (_x27 : p 5 7) (_x22 : p 3 7) (_x26 : p 5 6) (_x17 : ¬ p 2 6) (_x9 : ¬ p 1 3) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 3 4 := Classical.byContradiction (fun t => c4266 h t _x9 _x5 _x4 _x3 _x2)
  have h1 : p 1 4 := Classical.byContradiction (fun t => c4227 h t _x5 _x4 _x3 _x2)
  have h2 : ¬ p 1 7 := fun t => c1240 h _x5 _x3 h0 h1 t _x27
  have h3 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h4 : ¬ p 1 5 := fun t => c3592 h t _x9 _x26 _x27
  have h5 : ¬ p 2 5 := fun t => c1666 h _x4 _x2 t _x27 _x22 h0
  have h6 : ¬ p 4 6 := fun t => c1992 h _x4 _x3 _x22 _x27 _x26 t
  exact c2469 h h2 h4 h5 _x17 h6 h3
theorem c4282 (_x11 : ¬ p 1 5) (_x26 : p 5 6) (_x15 : ¬ p 2 4) (_x9 : ¬ p 1 3) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 2 6 := fun t => c4279 h t _x15 _x9 _x5 _x4 _x3 _x2
  have h1 : p 3 7 := Classical.byContradiction (fun t => c4280 h t _x26 _x15 _x9 _x5 _x4 _x3 _x2)
  have h2 : ¬ p 5 7 := fun t => c4281 h t h1 _x26 h0 _x9 _x5 _x4 _x3 _x2
  have h3 : p 3 4 := Classical.byContradiction (fun t => c4266 h t _x9 _x5 _x4 _x3 _x2)
  have h4 : p 1 4 := Classical.byContradiction (fun t => c4227 h t _x5 _x4 _x3 _x2)
  have h5 : ¬ p 1 6 := fun t => c1120 h _x5 _x3 h3 h4 t _x26
  have h6 : ¬ p 0 6 := fun t => c4040 h t _x5 _x2 _x4 _x3
  have h7 : p 4 7 := Classical.byContradiction (fun t => c2483 h h5 _x11 h2 t _x15 h0)
  have h8 : ¬ p 3 6 := fun t => c2010 h _x5 _x4 h7 h1 t _x26
  have h9 : ¬ p 4 6 := fun t => c1988 h _x5 _x3 h1 h7 t _x26
  have h10 : p 0 7 := Classical.byContradiction (fun t => c1433 h t h6 h8 _x9 _x11 h2)
  have h11 : p 4 5 := Classical.byContradiction (fun t => c2117 h _x11 _x9 h8 h0 _x15 t)
  have h12 : p 2 5 := Classical.byContradiction (fun t => c2121 h _x11 _x9 h8 h9 _x15 t)
  exact c1662 h h10 _x2 h12 h11 h3 h1
theorem c4283 (_x26 : p 5 6) (_x15 : ¬ p 2 4) (_x9 : ¬ p 1 3) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 2 6 := fun t => c4279 h t _x15 _x9 _x5 _x4 _x3 _x2
  have h1 : p 3 4 := Classical.byContradiction (fun t => c4266 h t _x9 _x5 _x4 _x3 _x2)
  have h2 : p 1 4 := Classical.byContradiction (fun t => c4227 h t _x5 _x4 _x3 _x2)
  have h3 : p 3 7 := Classical.byContradiction (fun t => c4280 h t _x26 _x15 _x9 _x5 _x4 _x3 _x2)
  have h4 : p 1 5 := Classical.byContradiction (fun t => c4282 h t _x26 _x15 _x9 _x5 _x4 _x3 _x2)
  have h5 : ¬ p 4 7 := fun t => c1258 h _x5 _x3 h3 t h2 h4
  have h6 : ¬ p 3 6 := fun t => c1140 h _x4 _x3 t _x26 h4 h2
  have h7 : ¬ p 1 7 := fun t => c1276 h _x5 _x4 h1 h3 t h4
  exact c2313 h h7 _x9 h6 h0 _x15 h5
theorem c4284 (_x27 : p 5 7) (_x22 : ¬ p 3 7) (_x26 : ¬ p 5 6) (_x17 : ¬ p 2 6) (_x15 : ¬ p 2 4) (_x19 : p 3 4) (_x9 : ¬ p 1 3) (_x10 : p 1 4) (_x6 : ¬ p 0 6) (_x5 : p 0 5) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 7 := fun t => c1240 h _x5 _x3 _x19 _x10 t _x27
  have h1 : p 1 5 := Classical.byContradiction (fun t => c3712 h _x17 _x15 h0 _x27 t _x26 _x22 _x19 _x5 _x2)
  have h2 : ¬ p 0 7 := fun t => c1238 h t _x3 _x19 _x10 h1 _x27
  have h3 : ¬ p 2 3 := fun t => c66 h _x5 _x2 t _x19 _x10 h1
  exact c667 h h2 _x6 _x17 h3 _x9 h0
theorem c4285 (_x22 : ¬ p 3 7) (_x15 : ¬ p 2 4) (_x9 : ¬ p 1 3) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 5 6 := fun t => c4283 h t _x15 _x9 _x5 _x4 _x3 _x2
  have h1 : ¬ p 2 6 := fun t => c4279 h t _x15 _x9 _x5 _x4 _x3 _x2
  have h2 : p 3 4 := Classical.byContradiction (fun t => c4266 h t _x9 _x5 _x4 _x3 _x2)
  have h3 : p 1 4 := Classical.byContradiction (fun t => c4227 h t _x5 _x4 _x3 _x2)
  have h4 : ¬ p 0 6 := fun t => c4040 h t _x5 _x2 _x4 _x3
  have h5 : ¬ p 5 7 := fun t => c4284 h t _x22 h0 h1 _x15 h2 _x9 h3 h4 _x5 _x3 _x2
  have h6 : p 1 6 := Classical.byContradiction (fun t => c4017 h _x9 t h5 h1 h2 _x22 h3 h0 _x5 _x3)
  have h7 : p 1 2 := Classical.byContradiction (fun t => c2367 h _x9 t h1 h0 h5 _x22)
  have h8 : ¬ p 3 6 := fun t => c178 h _x4 _x2 h7 h6 t h2
  have h9 : ¬ p 2 5 := fun t => c102 h _x5 _x3 h2 h3 h7 t
  have h10 : ¬ p 4 6 := fun t => c180 h _x3 _x2 h7 h6 t h2
  exact c2603 h h9 _x15 h10 h8 _x22 h5
theorem c4286 (_x27 : p 5 7) (_x15 : ¬ p 2 4) (_x9 : ¬ p 1 3) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 3 7 := Classical.byContradiction (fun t => c4285 h t _x15 _x9 _x5 _x4 _x3 _x2)
  have h1 : ¬ p 5 6 := fun t => c4283 h t _x15 _x9 _x5 _x4 _x3 _x2
  have h2 : ¬ p 2 6 := fun t => c4279 h t _x15 _x9 _x5 _x4 _x3 _x2
  have h3 : p 3 4 := Classical.byContradiction (fun t => c4266 h t _x9 _x5 _x4 _x3 _x2)
  have h4 : p 1 4 := Classical.byContradiction (fun t => c4227 h t _x5 _x4 _x3 _x2)
  have h5 : ¬ p 0 6 := fun t => c4040 h t _x5 _x2 _x4 _x3
  have h6 : ¬ p 1 7 := fun t => c1240 h _x5 _x3 h3 h4 t _x27
  have h7 : ¬ p 1 5 := fun t => c1260 h _x4 _x3 h0 _x27 t h4
  have h8 : ¬ p 0 1 := fun t => c1192 h _x5 t h4 h3 h0 _x27
  have h9 : ¬ p 2 5 := fun t => c1666 h _x4 _x2 t _x27 h0 h3
  have h10 : p 4 7 := Classical.byContradiction (fun t => c2477 h h6 h7 h1 h2 _x15 t)
  have h11 : p 2 3 := Classical.byContradiction (fun t => c373 h h5 h8 _x9 t h9 h1)
  exact c1636 h _x5 _x2 h11 h3 h10 _x27
theorem c4287 (_x13 : p 1 7) (_x11 : ¬ p 1 5) (_x15 : ¬ p 2 4) (_x9 : ¬ p 1 3) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 5 7 := fun t => c4286 h t _x15 _x9 _x5 _x4 _x3 _x2
  have h1 : p 3 7 := Classical.byContradiction (fun t => c4285 h t _x15 _x9 _x5 _x4 _x3 _x2)
  have h2 : ¬ p 5 6 := fun t => c4283 h t _x15 _x9 _x5 _x4 _x3 _x2
  have h3 : ¬ p 2 6 := fun t => c4279 h t _x15 _x9 _x5 _x4 _x3 _x2
  have h4 : p 1 4 := Classical.byContradiction (fun t => c4227 h t _x5 _x4 _x3 _x2)
  have h5 : ¬ p 0 6 := fun t => c4040 h t _x5 _x2 _x4 _x3
  have h6 : ¬ p 4 5 := fun t => c1254 h _x5 _x3 h1 _x13 h4 t
  have h7 : ¬ p 2 3 := fun t => c308 h _x4 _x2 t h1 _x13 h4
  have h8 : p 3 6 := Classical.byContradiction (fun t => c2117 h _x11 _x9 t h3 _x15 h6)
  have h9 : p 0 7 := Classical.byContradiction (fun t => c1957 h t h5 h3 _x15 h6 h0)
  have h10 : p 1 6 := Classical.byContradiction (fun t => c2089 h t _x9 h7 _x15 h6 h2)
  have h11 : p 4 7 := Classical.byContradiction (fun t => c2211 h _x11 _x9 h7 _x15 t h0)
  exact c1330 h h9 _x3 h8 h10 h4 h11
theorem c4288 (_x11 : ¬ p 1 5) (_x15 : ¬ p 2 4) (_x9 : ¬ p 1 3) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 5 7 := fun t => c4286 h t _x15 _x9 _x5 _x4 _x3 _x2
  have h1 : p 3 7 := Classical.byContradiction (fun t => c4285 h t _x15 _x9 _x5 _x4 _x3 _x2)
  have h2 : ¬ p 5 6 := fun t => c4283 h t _x15 _x9 _x5 _x4 _x3 _x2
  have h3 : ¬ p 2 6 := fun t => c4279 h t _x15 _x9 _x5 _x4 _x3 _x2
  have h4 : p 1 4 := Classical.byContradiction (fun t => c4227 h t _x5 _x4 _x3 _x2)
  have h5 : ¬ p 0 6 := fun t => c4040 h t _x5 _x2 _x4 _x3
  have h6 : ¬ p 1 7 := fun t => c4287 h t _x11 _x15 _x9 _x5 _x4 _x3 _x2
  have h7 : p 2 3 := Classical.byContradiction (fun t => c2377 h h6 _x9 t h3 h2 h0)
  have h8 : p 4 7 := Classical.byContradiction (fun t => c2477 h h6 _x11 h2 h3 _x15 t)
  have h9 : ¬ p 2 5 := fun t => c1740 h _x5 _x4 h8 h1 h7 t
  have h10 : ¬ p 0 1 := fun t => c276 h _x2 t h4 h8 h1 h7
  exact c1005 h h5 h10 h6 h0 h9 h3
theorem c4289 (_x15 : ¬ p 2 4) (_x9 : ¬ p 1 3) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 3 4 := Classical.byContradiction (fun t => c4266 h t _x9 _x5 _x4 _x3 _x2)
  have h1 : p 1 4 := Classical.byContradiction (fun t => c4227 h t _x5 _x4 _x3 _x2)
  have h2 : ¬ p 0 6 := fun t => c4040 h t _x5 _x2 _x4 _x3
  have h3 : ¬ p 5 6 := fun t => c4283 h t _x15 _x9 _x5 _x4 _x3 _x2
  have h4 : p 3 7 := Classical.byContradiction (fun t => c4285 h t _x15 _x9 _x5 _x4 _x3 _x2)
  have h5 : p 1 5 := Classical.byContradiction (fun t => c4288 h t _x15 _x9 _x5 _x4 _x3 _x2)
  have h6 : ¬ p 4 7 := fun t => c1258 h _x5 _x3 h4 t h1 h5
  have h7 : ¬ p 0 7 := fun t => c1288 h t _x5 h5 h1 h0 h4
  have h8 : ¬ p 2 5 := fun t => c80 h _x3 _x2 t h5 h1 h0
  exact c1965 h h7 h2 h3 h8 _x15 h6
theorem c4290 (_x27 : p 5 7) (_x22 : ¬ p 3 7) (_x26 : p 5 6) (_x15 : p 2 4) (_x19 : p 3 4) (_x9 : ¬ p 1 3) (_x10 : p 1 4) (_x6 : ¬ p 0 6) (_x5 : p 0 5) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 3 6 := fun t => c1528 h _x5 _x2 _x15 _x19 t _x26
  have h1 : ¬ p 2 6 := fun t => c1576 h _x5 _x3 _x19 _x15 t _x26
  have h2 : ¬ p 1 7 := fun t => c856 h _x5 _x2 _x15 _x10 t _x27
  have h3 : ¬ p 2 7 := fun t => c1696 h _x5 _x3 _x19 _x15 t _x27
  have h4 : ¬ p 1 5 := fun t => c3592 h t _x9 _x26 _x27
  have h5 : p 2 5 := Classical.byContradiction (fun t => c2397 h h2 h4 t h1 h0 _x22)
  have h6 : p 0 1 := Classical.byContradiction (fun t => c607 h _x6 t _x9 _x22 h3 h1)
  have h7 : p 3 5 := Classical.byContradiction (fun t => c2401 h h2 h4 t h0 h1 h3)
  exact c32 h _x2 h6 _x10 _x19 h7 h5
theorem c4291 (_x22 : ¬ p 3 7) (_x26 : p 5 6) (_x15 : p 2 4) (_x19 : p 3 4) (_x9 : ¬ p 1 3) (_x10 : p 1 4) (_x6 : ¬ p 0 6) (_x5 : p 0 5) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 3 6 := fun t => c1528 h _x5 _x2 _x15 _x19 t _x26
  have h1 : ¬ p 2 6 := fun t => c1576 h _x5 _x3 _x19 _x15 t _x26
  have h2 : ¬ p 1 6 := fun t => c736 h _x5 _x2 _x15 _x10 t _x26
  have h3 : ¬ p 5 7 := fun t => c4290 h t _x22 _x26 _x15 _x19 _x9 _x10 _x6 _x5 _x3 _x2
  have h4 : p 2 5 := Classical.byContradiction (fun t => c2395 h h2 _x9 _x22 h3 t h1)
  have h5 : ¬ p 1 5 := fun t => c80 h _x3 _x2 h4 t _x10 _x19
  have h6 : ¬ p 1 2 := fun t => c102 h _x5 _x3 _x19 _x10 t h4
  exact c2363 h h5 h6 h1 h0 _x22 h3
theorem c4292 (_x26 : p 5 6) (_x9 : ¬ p 1 3) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 4 := Classical.byContradiction (fun t => c4289 h t _x9 _x5 _x4 _x3 _x2)
  have h1 : p 3 4 := Classical.byContradiction (fun t => c4266 h t _x9 _x5 _x4 _x3 _x2)
  have h2 : p 1 4 := Classical.byContradiction (fun t => c4227 h t _x5 _x4 _x3 _x2)
  have h3 : ¬ p 0 6 := fun t => c4040 h t _x5 _x2 _x4 _x3
  have h4 : ¬ p 2 6 := fun t => c1576 h _x5 _x3 h1 h0 t _x26
  have h5 : ¬ p 3 6 := fun t => c1528 h _x5 _x2 h0 h1 t _x26
  have h6 : p 3 7 := Classical.byContradiction (fun t => c4291 h t _x26 h0 h1 _x9 h2 h3 _x5 _x3 _x2)
  have h7 : ¬ p 1 7 := fun t => c312 h _x3 _x2 h0 h2 t h6
  have h8 : ¬ p 5 7 := fun t => c4281 h t h6 _x26 h4 _x9 _x5 _x4 _x3 _x2
  have h9 : p 2 5 := Classical.byContradiction (fun t => c2385 h h7 _x9 h5 h4 t h8)
  have h10 : ¬ p 2 7 := fun t => c1732 h _x5 _x4 h1 h6 t h9
  have h11 : ¬ p 1 5 := fun t => c80 h _x3 _x2 h9 t h2 h1
  exact c2387 h h11 _x9 h5 h4 h10 h8
theorem c4293 (_x27 : p 5 7) (_x17 : p 2 6) (_x22 : ¬ p 3 7) (_x26 : ¬ p 5 6) (_x15 : p 2 4) (_x19 : p 3 4) (_x9 : ¬ p 1 3) (_x10 : p 1 4) (_x6 : ¬ p 0 6) (_x5 : p 0 5) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 6 := fun t => c200 h _x3 _x2 _x17 t _x10 _x19
  have h1 : ¬ p 2 7 := fun t => c1696 h _x5 _x3 _x19 _x15 t _x27
  have h2 : ¬ p 0 7 := fun t => c4098 h t _x15 _x26 _x27 _x17 _x9 _x19 _x22 _x6 _x5 _x3 _x2
  have h3 : p 2 5 := Classical.byContradiction (fun t => c2391 h h0 _x9 _x22 h1 t _x26)
  have h4 : p 1 5 := Classical.byContradiction (fun t => c1437 h h2 _x6 _x26 t _x9 _x22)
  exact c80 h _x3 _x2 h3 h4 _x10 _x19
theorem c4294 (_x13 : p 1 7) (_x7 : p 0 7) (_x21 : ¬ p 3 6) (_x27 : ¬ p 5 7) (_x26 : ¬ p 5 6) (_x15 : p 2 4) (_x19 : p 3 4) (_x9 : ¬ p 1 3) (_x10 : p 1 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 2 7 := fun t => c320 h _x3 _x2 t _x13 _x10 _x19
  have h1 : ¬ p 1 2 := fun t => c344 h _x7 _x3 _x19 _x15 t _x13
  exact c2375 h _x9 h1 h0 _x27 _x26 _x21
theorem c4295 (_x16 : p 2 5) (_x1 : p 0 1) (_x27 : ¬ p 5 7) (_x12 : ¬ p 1 6) (_x22 : ¬ p 3 7) (_x26 : ¬ p 5 6) (_x19 : p 3 4) (_x10 : p 1 4) (_x5 : p 0 5) (_x3 : p 0 3) : False := by
  have h0 : ¬ p 1 2 := fun t => c102 h _x5 _x3 _x19 _x10 t _x16
  have h1 : ¬ p 2 3 := fun t => c30 h _x5 _x1 _x10 _x19 t _x16
  exact c2355 h _x12 h0 h1 _x22 _x27 _x26
theorem c4296 (_x11 : ¬ p 1 5) (_x16 : ¬ p 2 5) (_x21 : ¬ p 3 6) (_x27 : ¬ p 5 7) (_x12 : ¬ p 1 6) (_x22 : ¬ p 3 7) (_x26 : ¬ p 5 6) (_x15 : p 2 4) (_x19 : p 3 4) (_x9 : ¬ p 1 3) (_x10 : p 1 4) (_x6 : ¬ p 0 6) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 0 1 := Classical.byContradiction (fun t => c1371 h _x6 t _x9 _x22 _x27 _x26)
  have h1 : p 0 7 := Classical.byContradiction (fun t => c1437 h t _x6 _x26 _x11 _x9 _x22)
  have h2 : ¬ p 1 7 := fun t => c4294 h t h1 _x21 _x27 _x26 _x15 _x19 _x9 _x10 _x3 _x2
  have h3 : p 2 3 := Classical.byContradiction (fun t => c2421 h h2 _x12 _x26 _x16 t _x22)
  have h4 : p 2 7 := Classical.byContradiction (fun t => c2399 h _x12 _x11 _x16 t _x22 _x21)
  exact c270 h h1 h0 _x10 _x19 h3 h4
theorem c4297 (_x17 : p 2 6) (_x22 : ¬ p 3 7) (_x26 : ¬ p 5 6) (_x15 : p 2 4) (_x19 : p 3 4) (_x9 : ¬ p 1 3) (_x10 : p 1 4) (_x6 : ¬ p 0 6) (_x5 : p 0 5) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 6 := fun t => c200 h _x3 _x2 _x17 t _x10 _x19
  have h1 : ¬ p 5 7 := fun t => c4293 h t _x17 _x22 _x26 _x15 _x19 _x9 _x10 _x6 _x5 _x3 _x2
  have h2 : p 0 1 := Classical.byContradiction (fun t => c1371 h _x6 t _x9 _x22 h1 _x26)
  have h3 : ¬ p 3 6 := fun t => c148 h _x3 h2 _x10 _x15 _x17 t
  have h4 : ¬ p 2 5 := fun t => c4295 h t h2 h1 h0 _x22 _x26 _x19 _x10 _x5 _x3
  have h5 : p 1 2 := Classical.byContradiction (fun t => c2359 h h0 t h4 h1 _x22 h3)
  have h6 : p 1 5 := Classical.byContradiction (fun t => c4296 h t h4 h3 h1 h0 _x22 _x26 _x15 _x19 _x9 _x10 _x6 _x3 _x2)
  exact c104 h _x5 _x3 _x19 _x15 h5 h6
theorem c4298 (_x27 : p 5 7) (_x17 : ¬ p 2 6) (_x22 : ¬ p 3 7) (_x26 : ¬ p 5 6) (_x15 : p 2 4) (_x19 : p 3 4) (_x9 : ¬ p 1 3) (_x10 : p 1 4) (_x5 : p 0 5) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 7 := fun t => c856 h _x5 _x2 _x15 _x10 t _x27
  have h1 : ¬ p 2 7 := fun t => c1696 h _x5 _x3 _x19 _x15 t _x27
  exact c4002 h _x9 h1 _x17 h0 _x15 _x22 _x10 _x26 _x3 _x2
theorem c4299 (_x17 : ¬ p 2 6) (_x22 : ¬ p 3 7) (_x2 : p 0 2) (_x26 : ¬ p 5 6) (_x15 : p 2 4) (_x19 : p 3 4) (_x9 : ¬ p 1 3) (_x10 : p 1 4) (_x5 : p 0 5) (_x3 : p 0 3) : False := by
  have h0 : ¬ p 5 7 := fun t => c4298 h t _x17 _x22 _x26 _x15 _x19 _x9 _x10 _x5 _x3 _x2
  have h1 : p 1 6 := Classical.byContradiction (fun t => c4017 h _x9 t h0 _x17 _x19 _x22 _x10 _x26 _x5 _x3)
  have h2 : p 1 2 := Classical.byContradiction (fun t => c2367 h _x9 t _x17 _x26 h0 _x22)
  have h3 : ¬ p 3 6 := fun t => c192 h _x3 _x2 _x15 _x10 h1 t
  have h4 : ¬ p 2 5 := fun t => c102 h _x5 _x3 _x19 _x10 h2 t
  have h5 : ¬ p 1 5 := fun t => c104 h _x5 _x3 _x19 _x15 h2 t
  have h6 : p 1 7 := Classical.byContradiction (fun t => c2397 h t h5 h4 _x17 h3 _x22)
  have h7 : p 2 7 := Classical.byContradiction (fun t => c2393 h h5 _x9 _x22 t _x17 _x26)
  exact c320 h _x3 _x2 h7 h6 _x10 _x19
theorem c4300 (_x22 : ¬ p 3 7) (_x26 : ¬ p 5 6) (_x2 : p 0 2) (_x15 : p 2 4) (_x19 : p 3 4) (_x9 : ¬ p 1 3) (_x10 : p 1 4) (_x6 : ¬ p 0 6) (_x5 : p 0 5) (_x3 : p 0 3) : False := by
  have h0 : ¬ p 2 6 := fun t => c4297 h t _x22 _x26 _x15 _x19 _x9 _x10 _x6 _x5 _x3 _x2
  exact c4299 h h0 _x22 _x2 _x26 _x15 _x19 _x9 _x10 _x5 _x3
theorem c4301 (_x16 : p 2 5) (_x17 : p 2 6) (_x27 : ¬ p 5 7) (_x22 : p 3 7) (_x26 : ¬ p 5 6) (_x19 : p 3 4) (_x9 : ¬ p 1 3) (_x10 : p 1 4) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) : False := by
  have h0 : ¬ p 2 7 := fun t => c1732 h _x5 _x4 _x19 _x22 t _x16
  have h1 : ¬ p 1 2 := fun t => c102 h _x5 _x3 _x19 _x10 t _x16
  have h2 : ¬ p 3 6 := fun t => c1612 h _x5 _x4 _x19 t _x17 _x16
  exact c2375 h _x9 h1 h0 _x27 _x26 h2
theorem c4302 (_x21 : ¬ p 3 6) (_x16 : ¬ p 2 5) (_x24 : ¬ p 4 6) (_x27 : ¬ p 5 7) (_x13 : ¬ p 1 7) (_x22 : p 3 7) (_x26 : ¬ p 5 6) (_x15 : p 2 4) (_x9 : ¬ p 1 3) (_x5 : p 0 5) (_x3 : p 0 3) : False := by
  have h0 : p 4 5 := Classical.byContradiction (fun t => c2505 h _x13 _x9 _x21 _x24 t _x27)
  have h1 : p 2 7 := Classical.byContradiction (fun t => c2389 h _x13 _x9 _x21 _x26 _x16 t)
  exact c1710 h _x5 _x3 _x22 h1 _x15 h0
theorem c4303 (_x17 : p 2 6) (_x9 : ¬ p 1 3) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 4 := Classical.byContradiction (fun t => c4289 h t _x9 _x5 _x4 _x3 _x2)
  have h1 : p 3 4 := Classical.byContradiction (fun t => c4266 h t _x9 _x5 _x4 _x3 _x2)
  have h2 : ¬ p 0 6 := fun t => c4040 h t _x5 _x2 _x4 _x3
  have h3 : p 1 4 := Classical.byContradiction (fun t => c4227 h t _x5 _x4 _x3 _x2)
  have h4 : ¬ p 5 6 := fun t => c4292 h t _x9 _x5 _x4 _x3 _x2
  have h5 : p 3 7 := Classical.byContradiction (fun t => c4300 h t h4 _x2 h0 h1 _x9 h3 h2 _x5 _x3)
  have h6 : ¬ p 5 7 := fun t => c1648 h _x5 _x2 h0 h1 h5 t
  have h7 : ¬ p 1 7 := fun t => c312 h _x3 _x2 h0 h3 t h5
  have h8 : ¬ p 1 6 := fun t => c200 h _x3 _x2 _x17 t h3 h1
  have h9 : ¬ p 4 6 := fun t => c4278 h t h5 h6 h8 _x17 h1 _x9 h2 _x5 _x2
  have h10 : ¬ p 2 5 := fun t => c4301 h t _x17 h6 h5 h4 h1 _x9 h3 _x5 _x4 _x3
  have h11 : p 3 6 := Classical.byContradiction (fun t => c4302 h t h10 h9 h6 h7 h5 h4 h0 _x9 _x5 _x3)
  have h12 : ¬ p 1 2 := fun t => c228 h _x4 _x3 h11 _x17 t h3
  have h13 : ¬ p 0 7 := fun t => c1798 h t _x4 h0 _x17 h11 h5
  exact c1055 h h13 h2 h4 h10 h12 h7
theorem c4304 (_x16 : p 2 5) (_x11 : ¬ p 1 5) (_x14 : p 2 3) (_x17 : ¬ p 2 6) (_x27 : ¬ p 5 7) (_x22 : p 3 7) (_x19 : p 3 4) (_x10 : p 1 4) (_x6 : ¬ p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) : False := by
  have h0 : ¬ p 2 7 := fun t => c1732 h _x5 _x4 _x19 _x22 t _x16
  have h1 : ¬ p 0 1 := fun t => c30 h _x5 t _x10 _x19 _x14 _x16
  exact c991 h _x6 h1 _x11 _x27 h0 _x17
theorem c4305 (_x9 : ¬ p 1 3) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 1 4 := Classical.byContradiction (fun t => c4227 h t _x5 _x4 _x3 _x2)
  have h1 : ¬ p 0 6 := fun t => c4040 h t _x5 _x2 _x4 _x3
  have h2 : p 3 4 := Classical.byContradiction (fun t => c4266 h t _x9 _x5 _x4 _x3 _x2)
  have h3 : p 2 4 := Classical.byContradiction (fun t => c4289 h t _x9 _x5 _x4 _x3 _x2)
  have h4 : ¬ p 5 6 := fun t => c4292 h t _x9 _x5 _x4 _x3 _x2
  have h5 : p 3 7 := Classical.byContradiction (fun t => c4300 h t h4 _x2 h3 h2 _x9 h0 h1 _x5 _x3)
  have h6 : ¬ p 1 7 := fun t => c312 h _x3 _x2 h3 h0 t h5
  have h7 : ¬ p 5 7 := fun t => c1648 h _x5 _x2 h3 h2 h5 t
  have h8 : ¬ p 2 6 := fun t => c4303 h t _x9 _x5 _x4 _x3 _x2
  have h9 : p 2 3 := Classical.byContradiction (fun t => c2377 h h6 _x9 t h8 h4 h7)
  have h10 : ¬ p 1 5 := fun t => c98 h _x5 _x3 h9 h3 h0 t
  have h11 : ¬ p 2 5 := fun t => c4304 h t h10 h9 h8 h7 h5 h2 h0 h1 _x5 _x4
  have h12 : p 0 1 := Classical.byContradiction (fun t => c1005 h h1 t h6 h7 h11 h8)
  have h13 : p 0 7 := Classical.byContradiction (fun t => c1051 h t h1 h8 h11 h10 h6)
  exact c266 h h13 h12 h0 h3 h9 h5
theorem c4306 (_x17 : p 2 6) (_x22 : ¬ p 3 7) (_x26 : p 5 6) (_x15 : ¬ p 2 4) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 1 4 := Classical.byContradiction (fun t => c4227 h t _x5 _x4 _x3 _x2)
  have h1 : p 1 3 := Classical.byContradiction (fun t => c4305 h t _x5 _x4 _x3 _x2)
  have h2 : ¬ p 4 6 := fun t => c1108 h _x5 _x3 h1 h0 t _x26
  have h3 : ¬ p 3 6 := fun t => c1144 h _x5 _x4 h0 h1 t _x26
  have h4 : ¬ p 1 2 := fun t => c448 h _x5 _x3 h1 t _x17 _x26
  have h5 : ¬ p 1 5 := fun t => c756 h _x4 _x2 _x17 _x26 t h0
  have h6 : p 1 7 := Classical.byContradiction (fun t => c2285 h t h4 _x15 h2 h3 _x22)
  have h7 : p 3 5 := Classical.byContradiction (fun t => c2061 h h5 h4 _x15 h2 h3 t)
  have h8 : ¬ p 2 7 := fun t => c2382 h h6 h1 h7 _x26 _x17 t
  have h9 : ¬ p 2 5 := fun t => c82 h _x4 _x2 t h7 h1 h0
  have h10 : ¬ p 1 6 := fun t => c1132 h _x4 _x3 h7 _x26 t h0
  exact c2399 h h10 h5 h9 h8 _x22 h3
theorem c4307 (_x27 : p 5 7) (_x19 : ¬ p 3 4) (_x22 : ¬ p 3 7) (_x26 : p 5 6) (_x15 : ¬ p 2 4) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 2 6 := fun t => c4306 h t _x22 _x26 _x15 _x5 _x4 _x3 _x2
  have h1 : ¬ p 0 6 := fun t => c4040 h t _x5 _x2 _x4 _x3
  have h2 : p 0 7 := Classical.byContradiction (fun t => c1815 h t h1 h0 _x15 _x19 _x22)
  have h3 : p 1 4 := Classical.byContradiction (fun t => c4227 h t _x5 _x4 _x3 _x2)
  have h4 : p 1 3 := Classical.byContradiction (fun t => c4305 h t _x5 _x4 _x3 _x2)
  have h5 : ¬ p 4 6 := fun t => c1108 h _x5 _x3 h4 h3 t _x26
  have h6 : ¬ p 4 7 := fun t => c1228 h _x5 _x3 h4 h3 t _x27
  have h7 : p 1 2 := Classical.byContradiction (fun t => c4191 h _x26 t _x27 h0 _x15 _x19 h4 _x5 _x4 _x3 _x2)
  have h8 : ¬ p 3 5 := fun t => c1262 h h2 _x4 h3 h4 t _x27
  have h9 : ¬ p 2 5 := fun t => c566 h h2 _x3 h4 h7 t _x27
  exact c2615 h h0 h9 h8 _x22 h6 h5
theorem c4308 (_x27 : ¬ p 5 7) (_x17 : ¬ p 2 6) (_x22 : ¬ p 3 7) (_x24 : ¬ p 4 6) (_x21 : ¬ p 3 6) (_x15 : ¬ p 2 4) (_x9 : p 1 3) (_x10 : p 1 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 5 := Classical.byContradiction (fun t => c2603 h t _x15 _x24 _x21 _x22 _x27)
  have h1 : p 4 5 := Classical.byContradiction (fun t => c2599 h _x17 _x15 t _x27 _x22 _x21)
  exact c84 h _x3 _x2 h0 h1 _x10 _x9
theorem c4309 (_x22 : ¬ p 3 7) (_x26 : p 5 6) (_x15 : ¬ p 2 4) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 1 4 := Classical.byContradiction (fun t => c4227 h t _x5 _x4 _x3 _x2)
  have h1 : p 1 3 := Classical.byContradiction (fun t => c4305 h t _x5 _x4 _x3 _x2)
  have h2 : ¬ p 4 6 := fun t => c1108 h _x5 _x3 h1 h0 t _x26
  have h3 : ¬ p 3 6 := fun t => c1144 h _x5 _x4 h0 h1 t _x26
  have h4 : ¬ p 2 6 := fun t => c4306 h t _x22 _x26 _x15 _x5 _x4 _x3 _x2
  have h5 : p 5 7 := Classical.byContradiction (fun t => c4308 h t h4 _x22 h2 h3 _x15 h1 h0 _x3 _x2)
  have h6 : ¬ p 4 7 := fun t => c1228 h _x5 _x3 h1 h0 t h5
  have h7 : p 3 4 := Classical.byContradiction (fun t => c4307 h h5 t _x22 _x26 _x15 _x5 _x4 _x3 _x2)
  have h8 : ¬ p 1 6 := fun t => c1152 h _x5 _x4 h7 h1 t _x26
  have h9 : ¬ p 1 7 := fun t => c1240 h _x5 _x3 h7 h0 t h5
  have h10 : p 1 2 := Classical.byContradiction (fun t => c2287 h h8 t _x15 h6 _x22 h3)
  have h11 : p 2 3 := Classical.byContradiction (fun t => c2345 h h9 h8 h3 t _x15 h6)
  have h12 : ¬ p 2 7 := fun t => c568 h _x5 _x3 h1 h10 t h5
  have h13 : ¬ p 2 5 := fun t => c102 h _x5 _x3 h7 h0 h10 t
  have h14 : ¬ p 1 5 := fun t => c66 h _x5 _x2 h11 h7 h0 t
  exact c2399 h h8 h14 h13 h12 _x22 h3
theorem c4310 (_x26 : p 5 6) (_x15 : ¬ p 2 4) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 1 3 := Classical.byContradiction (fun t => c4305 h t _x5 _x4 _x3 _x2)
  have h1 : p 1 4 := Classical.byContradiction (fun t => c4227 h t _x5 _x4 _x3 _x2)
  have h2 : ¬ p 3 6 := fun t => c1144 h _x5 _x4 h1 h0 t _x26
  have h3 : ¬ p 4 6 := fun t => c1108 h _x5 _x3 h0 h1 t _x26
  have h4 : p 3 7 := Classical.byContradiction (fun t => c4309 h t _x26 _x15 _x5 _x4 _x3 _x2)
  have h5 : ¬ p 2 7 := fun t => c322 h _x4 _x2 t h4 h0 h1
  have h6 : ¬ p 5 7 := fun t => c1264 h _x5 _x4 h1 h0 h4 t
  have h7 : p 3 5 := Classical.byContradiction (fun t => c2601 h h5 _x15 h3 h2 t h6)
  have h8 : ¬ p 2 5 := fun t => c82 h _x4 _x2 t h7 h0 h1
  have h9 : ¬ p 1 6 := fun t => c1132 h _x4 _x3 h7 _x26 t h1
  have h10 : ¬ p 1 7 := fun t => c1268 h _x5 _x4 h1 t h4 h7
  exact c2489 h h10 h9 h3 _x15 h8 h6
theorem c4311 (_x27 : p 5 7) (_x17 : p 2 6) (_x22 : ¬ p 3 7) (_x15 : ¬ p 2 4) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 1 4 := Classical.byContradiction (fun t => c4227 h t _x5 _x4 _x3 _x2)
  have h1 : p 1 3 := Classical.byContradiction (fun t => c4305 h t _x5 _x4 _x3 _x2)
  have h2 : ¬ p 3 6 := fun t => c202 h _x4 _x2 _x17 t h1 h0
  have h3 : ¬ p 5 6 := fun t => c4310 h t _x15 _x5 _x4 _x3 _x2
  have h4 : ¬ p 4 7 := fun t => c1228 h _x5 _x3 h1 h0 t _x27
  have h5 : p 2 5 := Classical.byContradiction (fun t => c2609 h t _x15 h4 _x22 h2 h3)
  have h6 : ¬ p 1 7 := fun t => c868 h _x4 _x2 h5 _x27 t h0
  have h7 : ¬ p 1 6 := fun t => c764 h _x5 _x4 h0 t _x17 h5
  have h8 : ¬ p 2 3 := fun t => c112 h _x5 _x4 h0 h1 t h5
  exact c2345 h h6 h7 h2 h8 _x15 h4
theorem c4312 (_x17 : p 2 6) (_x22 : ¬ p 3 7) (_x15 : ¬ p 2 4) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 5 6 := fun t => c4310 h t _x15 _x5 _x4 _x3 _x2
  have h1 : p 1 3 := Classical.byContradiction (fun t => c4305 h t _x5 _x4 _x3 _x2)
  have h2 : p 1 4 := Classical.byContradiction (fun t => c4227 h t _x5 _x4 _x3 _x2)
  have h3 : ¬ p 3 6 := fun t => c202 h _x4 _x2 _x17 t h1 h2
  have h4 : ¬ p 4 6 := fun t => c204 h _x3 _x2 _x17 t h2 h1
  have h5 : ¬ p 5 7 := fun t => c4311 h t _x17 _x22 _x15 _x5 _x4 _x3 _x2
  have h6 : p 2 3 := Classical.byContradiction (fun t => c2591 h _x15 t _x22 h5 h0 h4)
  have h7 : p 2 5 := Classical.byContradiction (fun t => c2603 h t _x15 h4 h3 _x22 h5)
  exact c112 h _x5 _x4 h2 h1 h6 h7
theorem c4313 (_x27 : p 5 7) (_x22 : ¬ p 3 7) (_x15 : ¬ p 2 4) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 2 6 := fun t => c4312 h t _x22 _x15 _x5 _x4 _x3 _x2
  have h1 : ¬ p 5 6 := fun t => c4310 h t _x15 _x5 _x4 _x3 _x2
  have h2 : p 1 3 := Classical.byContradiction (fun t => c4305 h t _x5 _x4 _x3 _x2)
  have h3 : p 1 4 := Classical.byContradiction (fun t => c4227 h t _x5 _x4 _x3 _x2)
  have h4 : ¬ p 0 6 := fun t => c4040 h t _x5 _x2 _x4 _x3
  have h5 : ¬ p 4 7 := fun t => c1228 h _x5 _x3 h2 h3 t _x27
  have h6 : p 3 5 := Classical.byContradiction (fun t => c2607 h h0 _x15 h5 _x22 t h1)
  have h7 : ¬ p 2 5 := fun t => c82 h _x4 _x2 t h6 h2 h3
  have h8 : ¬ p 0 7 := fun t => c1262 h t _x4 h3 h2 h6 _x27
  exact c1965 h h8 h4 h1 h7 _x15 h5
theorem c4314 (_x16 : p 2 5) (_x22 : ¬ p 3 7) (_x15 : ¬ p 2 4) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 2 6 := fun t => c4312 h t _x22 _x15 _x5 _x4 _x3 _x2
  have h1 : ¬ p 5 6 := fun t => c4310 h t _x15 _x5 _x4 _x3 _x2
  have h2 : ¬ p 5 7 := fun t => c4313 h t _x22 _x15 _x5 _x4 _x3 _x2
  have h3 : p 3 4 := Classical.byContradiction (fun t => c2595 h h0 _x15 t _x22 h2 h1)
  have h4 : p 1 3 := Classical.byContradiction (fun t => c4305 h t _x5 _x4 _x3 _x2)
  have h5 : p 1 4 := Classical.byContradiction (fun t => c4227 h t _x5 _x4 _x3 _x2)
  have h6 : ¬ p 0 6 := fun t => c4040 h t _x5 _x2 _x4 _x3
  have h7 : ¬ p 4 5 := fun t => c84 h _x3 _x2 _x16 t h5 h4
  have h8 : ¬ p 2 3 := fun t => c112 h _x5 _x4 h5 h4 t _x16
  have h9 : ¬ p 1 5 := fun t => c80 h _x3 _x2 _x16 t h5 h3
  have h10 : p 3 6 := Classical.byContradiction (fun t => c2599 h h0 _x15 h7 h2 _x22 t)
  have h11 : p 0 7 := Classical.byContradiction (fun t => c1957 h t h6 h0 _x15 h7 h2)
  have h12 : p 4 7 := Classical.byContradiction (fun t => c2585 h h0 h8 _x22 t h7 h1)
  have h13 : p 1 6 := Classical.byContradiction (fun t => c2411 h t h9 h2 _x22 h8 h0)
  exact c1330 h h11 _x3 h10 h13 h5 h12
theorem c4315 (_x21 : ¬ p 3 6) (_x16 : ¬ p 2 5) (_x27 : ¬ p 5 7) (_x17 : ¬ p 2 6) (_x22 : ¬ p 3 7) (_x26 : ¬ p 5 6) (_x15 : ¬ p 2 4) (_x9 : p 1 3) (_x10 : p 1 4) (_x5 : p 0 5) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 3 4 := Classical.byContradiction (fun t => c2595 h _x17 _x15 t _x22 _x27 _x26)
  have h1 : p 4 7 := Classical.byContradiction (fun t => c2609 h _x16 _x15 t _x22 _x21 _x26)
  have h2 : p 4 5 := Classical.byContradiction (fun t => c2599 h _x17 _x15 t _x27 _x22 _x21)
  have h3 : ¬ p 2 3 := fun t => c62 h _x5 _x2 t _x9 _x10 h2
  have h4 : ¬ p 1 2 := fun t => c50 h _x5 _x2 t _x9 h0 h2
  have h5 : ¬ p 1 7 := fun t => c1234 h _x5 _x3 _x9 t h1 h2
  exact c2353 h h5 h4 h3 _x21 _x26 _x27
theorem c4316 (_x12 : p 1 6) (_x11 : ¬ p 1 5) (_x13 : p 1 7) (_x21 : p 3 6) (_x19 : p 3 4) (_x27 : ¬ p 5 7) (_x17 : ¬ p 2 6) (_x6 : ¬ p 0 6) (_x4 : p 0 4) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 2 := fun t => c178 h _x4 _x2 t _x12 _x21 _x19
  have h1 : ¬ p 0 7 := fun t => c1346 h t _x4 _x19 _x21 _x12 _x13
  exact c1049 h h1 _x6 _x17 h0 _x11 _x27
theorem c4317 (_x11 : ¬ p 1 5) (_x13 : p 1 7) (_x22 : ¬ p 3 7) (_x15 : ¬ p 2 4) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 2 6 := fun t => c4312 h t _x22 _x15 _x5 _x4 _x3 _x2
  have h1 : ¬ p 5 6 := fun t => c4310 h t _x15 _x5 _x4 _x3 _x2
  have h2 : ¬ p 5 7 := fun t => c4313 h t _x22 _x15 _x5 _x4 _x3 _x2
  have h3 : p 3 4 := Classical.byContradiction (fun t => c2595 h h0 _x15 t _x22 h2 h1)
  have h4 : p 1 3 := Classical.byContradiction (fun t => c4305 h t _x5 _x4 _x3 _x2)
  have h5 : ¬ p 2 7 := fun t => c318 h _x4 _x2 t _x13 h4 h3
  have h6 : p 1 4 := Classical.byContradiction (fun t => c4227 h t _x5 _x4 _x3 _x2)
  have h7 : ¬ p 2 5 := fun t => c4314 h t _x22 _x15 _x5 _x4 _x3 _x2
  have h8 : p 3 6 := Classical.byContradiction (fun t => c4315 h t h7 h2 h0 _x22 h1 _x15 h4 h6 _x5 _x3 _x2)
  have h9 : ¬ p 0 6 := fun t => c4040 h t _x5 _x2 _x4 _x3
  have h10 : ¬ p 1 6 := fun t => c4316 h t _x11 _x13 h8 h3 h2 h0 h9 _x4 _x2
  have h11 : p 4 6 := Classical.byContradiction (fun t => c2481 h h10 _x11 h2 h5 _x15 t)
  have h12 : p 0 7 := Classical.byContradiction (fun t => c1047 h t h9 h10 _x11 h7 h5)
  exact c1334 h h12 _x3 h8 h11 h6 _x13
theorem c4318 (_x11 : p 1 5) (_x21 : p 3 6) (_x19 : p 3 4) (_x27 : ¬ p 5 7) (_x22 : ¬ p 3 7) (_x26 : ¬ p 5 6) (_x15 : ¬ p 2 4) (_x10 : p 1 4) (_x5 : p 0 5) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 2 3 := fun t => c66 h _x5 _x2 t _x19 _x10 _x11
  have h1 : ¬ p 4 6 := fun t => c1138 h _x5 _x3 _x21 t _x10 _x11
  exact c2591 h _x15 h0 _x22 _x27 _x26 h1
theorem c4319 (_x22 : ¬ p 3 7) (_x15 : ¬ p 2 4) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 5 6 := fun t => c4310 h t _x15 _x5 _x4 _x3 _x2
  have h1 : p 1 3 := Classical.byContradiction (fun t => c4305 h t _x5 _x4 _x3 _x2)
  have h2 : p 1 4 := Classical.byContradiction (fun t => c4227 h t _x5 _x4 _x3 _x2)
  have h3 : ¬ p 0 6 := fun t => c4040 h t _x5 _x2 _x4 _x3
  have h4 : ¬ p 2 6 := fun t => c4312 h t _x22 _x15 _x5 _x4 _x3 _x2
  have h5 : ¬ p 5 7 := fun t => c4313 h t _x22 _x15 _x5 _x4 _x3 _x2
  have h6 : p 3 4 := Classical.byContradiction (fun t => c2595 h h4 _x15 t _x22 h5 h0)
  have h7 : ¬ p 2 5 := fun t => c4314 h t _x22 _x15 _x5 _x4 _x3 _x2
  have h8 : p 3 6 := Classical.byContradiction (fun t => c4315 h t h7 h5 h4 _x22 h0 _x15 h1 h2 _x5 _x3 _x2)
  have h9 : ¬ p 1 5 := fun t => c4318 h t h8 h6 h5 _x22 h0 _x15 h2 _x5 _x3 _x2
  have h10 : ¬ p 1 7 := fun t => c4317 h h9 t _x22 _x15 _x5 _x4 _x3 _x2
  have h11 : p 4 7 := Classical.byContradiction (fun t => c2477 h h10 h9 h0 h4 _x15 t)
  have h12 : p 2 3 := Classical.byContradiction (fun t => c2405 h h10 h9 h0 h4 t _x22)
  have h13 : p 0 7 := Classical.byContradiction (fun t => c1051 h t h3 h4 h7 h9 h10)
  exact c302 h h13 _x2 h12 h1 h2 h11
theorem c4320 (_x17 : p 2 6) (_x15 : ¬ p 2 4) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 1 3 := Classical.byContradiction (fun t => c4305 h t _x5 _x4 _x3 _x2)
  have h1 : p 1 4 := Classical.byContradiction (fun t => c4227 h t _x5 _x4 _x3 _x2)
  have h2 : p 3 7 := Classical.byContradiction (fun t => c4319 h t _x15 _x5 _x4 _x3 _x2)
  have h3 : ¬ p 5 7 := fun t => c1264 h _x5 _x4 h1 h0 h2 t
  have h4 : ¬ p 2 7 := fun t => c322 h _x4 _x2 t h2 h0 h1
  have h5 : ¬ p 5 6 := fun t => c4310 h t _x15 _x5 _x4 _x3 _x2
  have h6 : ¬ p 3 6 := fun t => c202 h _x4 _x2 _x17 t h0 h1
  have h7 : ¬ p 4 6 := fun t => c204 h _x3 _x2 _x17 t h1 h0
  have h8 : p 3 4 := Classical.byContradiction (fun t => c2593 h h4 _x15 t h6 h5 h3)
  have h9 : p 3 5 := Classical.byContradiction (fun t => c2601 h h4 _x15 h7 h6 t h3)
  have h10 : ¬ p 1 6 := fun t => c200 h _x3 _x2 _x17 t h1 h8
  have h11 : ¬ p 2 5 := fun t => c82 h _x4 _x2 t h9 h0 h1
  have h12 : ¬ p 1 7 := fun t => c1268 h _x5 _x4 h1 t h2 h9
  exact c2489 h h12 h10 h7 _x15 h11 h3
theorem c4322 (_x21 : p 3 6) (_x1 : p 0 1) (_x11 : ¬ p 1 5) (_x7 : p 0 7) (_x27 : ¬ p 5 7) (_x18 : ¬ p 2 7) (_x22 : p 3 7) (_x15 : ¬ p 2 4) (_x10 : p 1 4) (_x4 : p 0 4) : False := by
  have h0 : ¬ p 1 6 := fun t => c1342 h _x7 _x4 _x10 t _x21 _x22
  have h1 : ¬ p 4 6 := fun t => c1302 h _x7 _x1 _x10 t _x21 _x22
  exact c2481 h h0 _x11 _x27 _x18 _x15 h1
theorem c4323 (_x16 : p 2 5) (_x15 : ¬ p 2 4) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 2 6 := fun t => c4320 h t _x15 _x5 _x4 _x3 _x2
  have h1 : p 1 3 := Classical.byContradiction (fun t => c4305 h t _x5 _x4 _x3 _x2)
  have h2 : p 1 4 := Classical.byContradiction (fun t => c4227 h t _x5 _x4 _x3 _x2)
  have h3 : p 3 7 := Classical.byContradiction (fun t => c4319 h t _x15 _x5 _x4 _x3 _x2)
  have h4 : ¬ p 5 7 := fun t => c1264 h _x5 _x4 h2 h1 h3 t
  have h5 : ¬ p 2 7 := fun t => c322 h _x4 _x2 t h3 h1 h2
  have h6 : ¬ p 5 6 := fun t => c4310 h t _x15 _x5 _x4 _x3 _x2
  have h7 : ¬ p 0 6 := fun t => c4040 h t _x5 _x2 _x4 _x3
  have h8 : ¬ p 4 5 := fun t => c84 h _x3 _x2 _x16 t h2 h1
  have h9 : ¬ p 2 3 := fun t => c112 h _x5 _x4 h2 h1 t _x16
  have h10 : p 0 7 := Classical.byContradiction (fun t => c1957 h t h7 h0 _x15 h8 h4)
  have h11 : ¬ p 1 2 := fun t => c594 h h10 _x5 _x16 t h1 h3
  have h12 : ¬ p 1 5 := fun t => c550 h h10 _x2 _x16 t h1 h3
  have h13 : p 0 1 := Classical.byContradiction (fun t => c987 h h7 t h11 h5 h4 h6)
  have h14 : ¬ p 3 6 := fun t => c4322 h t h13 h12 h10 h4 h5 h3 _x15 h2 _x4
  have h15 : p 1 6 := Classical.byContradiction (fun t => c2157 h t h12 h8 _x15 h9 h14)
  have h16 : p 4 6 := Classical.byContradiction (fun t => c2049 h h12 h11 h9 h14 t h8)
  exact c1350 h h10 _x4 h16 h15 h1 h3
theorem c4324 (_x11 : ¬ p 1 5) (_x21 : p 3 6) (_x16 : ¬ p 2 5) (_x17 : ¬ p 2 6) (_x27 : ¬ p 5 7) (_x22 : p 3 7) (_x26 : ¬ p 5 6) (_x15 : ¬ p 2 4) (_x9 : p 1 3) (_x10 : p 1 4) (_x6 : ¬ p 0 6) (_x4 : p 0 4) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 2 7 := fun t => c322 h _x4 _x2 t _x22 _x9 _x10
  have h1 : p 0 1 := Classical.byContradiction (fun t => c991 h _x6 t _x11 _x27 h0 _x17)
  have h2 : ¬ p 0 7 := fun t => c4322 h _x21 h1 _x11 t _x27 h0 _x22 _x15 _x10 _x4
  have h3 : p 1 2 := Classical.byContradiction (fun t => c1049 h h2 _x6 _x17 t _x11 _x27)
  have h4 : p 4 7 := Classical.byContradiction (fun t => c1965 h h2 _x6 _x26 _x16 _x15 t)
  exact c292 h _x4 _x2 h3 _x9 _x22 h4
theorem c4325 (_x11 : p 1 5) (_x16 : ¬ p 2 5) (_x17 : ¬ p 2 6) (_x18 : ¬ p 2 7) (_x22 : p 3 7) (_x26 : ¬ p 5 6) (_x15 : ¬ p 2 4) (_x10 : p 1 4) (_x6 : ¬ p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) : False := by
  have h0 : ¬ p 4 7 := fun t => c1258 h _x5 _x3 _x22 t _x10 _x11
  have h1 : p 0 7 := Classical.byContradiction (fun t => c1965 h t _x6 _x26 _x16 _x15 h0)
  have h2 : ¬ p 3 5 := fun t => c1266 h h1 _x4 _x10 _x11 t _x22
  have h3 : ¬ p 3 4 := fun t => c1288 h h1 _x5 _x11 _x10 t _x22
  exact c2637 h _x18 _x17 _x26 h2 h3 h0
theorem c4326 (_x14 : ¬ p 2 3) (_x23 : ¬ p 4 5) (_x7 : p 0 7) (_x21 : ¬ p 3 6) (_x11 : ¬ p 1 5) (_x27 : ¬ p 5 7) (_x18 : ¬ p 2 7) (_x22 : p 3 7) (_x15 : ¬ p 2 4) (_x9 : p 1 3) (_x4 : p 0 4) : False := by
  have h0 : p 1 6 := Classical.byContradiction (fun t => c2157 h t _x11 _x23 _x15 _x14 _x21)
  have h1 : p 4 6 := Classical.byContradiction (fun t => c2577 h _x18 _x14 _x21 t _x23 _x27)
  exact c1350 h _x7 _x4 h1 h0 _x9 _x22
theorem c4327 (_x7 : p 0 7) (_x21 : ¬ p 3 6) (_x11 : ¬ p 1 5) (_x17 : ¬ p 2 6) (_x22 : p 3 7) (_x26 : ¬ p 5 6) (_x15 : ¬ p 2 4) (_x9 : p 1 3) (_x10 : p 1 4) (_x5 : p 0 5) (_x4 : p 0 4) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 5 7 := fun t => c1264 h _x5 _x4 _x10 _x9 _x22 t
  have h1 : ¬ p 2 7 := fun t => c322 h _x4 _x2 t _x22 _x9 _x10
  have h2 : ¬ p 4 5 := fun t => c1294 h _x7 _x5 t _x10 _x9 _x22
  have h3 : p 2 3 := Classical.byContradiction (fun t => c4326 h t h2 _x7 _x21 _x11 h0 h1 _x22 _x15 _x9 _x4)
  have h4 : ¬ p 1 7 := fun t => c308 h _x4 _x2 h3 _x22 t _x10
  have h5 : ¬ p 4 7 := fun t => c302 h _x7 _x2 h3 _x9 _x10 t
  exact c2477 h h4 _x11 _x26 _x17 _x15 h5
theorem c4328 (_x15 : ¬ p 2 4) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 1 3 := Classical.byContradiction (fun t => c4305 h t _x5 _x4 _x3 _x2)
  have h1 : p 1 4 := Classical.byContradiction (fun t => c4227 h t _x5 _x4 _x3 _x2)
  have h2 : ¬ p 0 6 := fun t => c4040 h t _x5 _x2 _x4 _x3
  have h3 : ¬ p 5 6 := fun t => c4310 h t _x15 _x5 _x4 _x3 _x2
  have h4 : p 3 7 := Classical.byContradiction (fun t => c4319 h t _x15 _x5 _x4 _x3 _x2)
  have h5 : ¬ p 2 7 := fun t => c322 h _x4 _x2 t h4 h0 h1
  have h6 : ¬ p 5 7 := fun t => c1264 h _x5 _x4 h1 h0 h4 t
  have h7 : ¬ p 2 6 := fun t => c4320 h t _x15 _x5 _x4 _x3 _x2
  have h8 : ¬ p 2 5 := fun t => c4323 h t _x15 _x5 _x4 _x3 _x2
  have h9 : ¬ p 1 5 := fun t => c4325 h t h8 h7 h5 h4 h3 _x15 h1 h2 _x5 _x4 _x3
  have h10 : ¬ p 3 6 := fun t => c4324 h h9 t h8 h7 h6 h4 h3 _x15 h0 h1 h2 _x4 _x2
  have h11 : ¬ p 0 7 := fun t => c4327 h t h10 h9 h7 h4 h3 _x15 h0 h1 _x5 _x4 _x2
  have h12 : p 1 2 := Classical.byContradiction (fun t => c1049 h h11 h2 h7 t h9 h6)
  have h13 : p 4 7 := Classical.byContradiction (fun t => c1965 h h11 h2 h3 h8 _x15 t)
  exact c292 h _x4 _x2 h12 h0 h4 h13
theorem c4329 (_x22 : p 3 7) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 1 4 := Classical.byContradiction (fun t => c4227 h t _x5 _x4 _x3 _x2)
  have h1 : p 1 3 := Classical.byContradiction (fun t => c4305 h t _x5 _x4 _x3 _x2)
  have h2 : p 2 4 := Classical.byContradiction (fun t => c4328 h t _x5 _x4 _x3 _x2)
  have h3 : ¬ p 2 5 := fun t => c90 h _x5 _x3 h1 h0 h2 t
  have h4 : ¬ p 3 5 := fun t => c70 h _x5 _x2 h2 h0 h1 t
  have h5 : ¬ p 0 6 := fun t => c4040 h t _x5 _x2 _x4 _x3
  have h6 : ¬ p 1 7 := fun t => c312 h _x3 _x2 h2 h0 t _x22
  have h7 : ¬ p 2 7 := fun t => c322 h _x4 _x2 t _x22 h1 h0
  have h8 : ¬ p 5 7 := fun t => c1264 h _x5 _x4 h0 h1 _x22 t
  have h9 : ¬ p 0 7 := fun t => c310 h t _x2 h2 h0 h1 _x22
  have h10 : p 3 6 := Classical.byContradiction (fun t => c1891 h h9 h5 t h4 h3 h7)
  have h11 : ¬ p 2 6 := fun t => c202 h _x4 _x2 t h10 h1 h0
  have h12 : p 1 5 := Classical.byContradiction (fun t => c1051 h h9 h5 h11 h3 t h6)
  have h13 : p 2 3 := Classical.byContradiction (fun t => c1885 h h9 h5 h11 t h4 h8)
  exact c98 h _x5 _x3 h13 h2 h0 h12
theorem c4330 (_x21 : p 3 6) (_x27 : ¬ p 5 7) (_x18 : ¬ p 2 7) (_x17 : ¬ p 2 6) (_x22 : ¬ p 3 7) (_x15 : p 2 4) (_x9 : p 1 3) (_x10 : p 1 4) (_x5 : p 0 5) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 3 5 := fun t => c70 h _x5 _x2 _x15 _x10 _x9 t
  have h1 : ¬ p 1 6 := fun t => c192 h _x3 _x2 _x15 _x10 t _x21
  have h2 : p 1 5 := Classical.byContradiction (fun t => c2403 h h1 t h0 _x22 _x18 _x17)
  have h3 : ¬ p 3 4 := fun t => c74 h _x5 _x2 _x15 t _x9 h2
  have h4 : ¬ p 4 6 := fun t => c1138 h _x5 _x3 _x21 t _x10 h2
  exact c2633 h _x18 _x17 h4 h3 h0 _x27
theorem c4331 (_x11 : ¬ p 1 5) (_x26 : ¬ p 5 6) (_x21 : ¬ p 3 6) (_x27 : ¬ p 5 7) (_x18 : ¬ p 2 7) (_x7 : p 0 7) (_x17 : ¬ p 2 6) (_x22 : ¬ p 3 7) (_x16 : ¬ p 2 5) (_x15 : p 2 4) (_x9 : p 1 3) (_x5 : p 0 5) (_x3 : p 0 3) : False := by
  have h0 : p 1 2 := Classical.byContradiction (fun t => c2363 h _x11 t _x17 _x21 _x22 _x27)
  have h1 : p 1 7 := Classical.byContradiction (fun t => c2397 h t _x11 _x16 _x17 _x21 _x22)
  have h2 : ¬ p 4 5 := fun t => c86 h _x5 _x3 _x9 h0 _x15 t
  have h3 : ¬ p 3 4 := fun t => c344 h _x7 _x3 t _x15 h0 h1
  exact c2639 h _x18 _x17 _x26 h2 h3 _x22
theorem c4332 (_x11 : p 1 5) (_x21 : ¬ p 3 6) (_x27 : ¬ p 5 7) (_x18 : ¬ p 2 7) (_x17 : ¬ p 2 6) (_x15 : p 2 4) (_x9 : p 1 3) (_x5 : p 0 5) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 3 4 := fun t => c74 h _x5 _x2 _x15 t _x9 _x11
  have h1 : ¬ p 4 5 := fun t => c76 h _x3 _x2 _x15 t _x11 _x9
  exact c2629 h _x18 _x17 _x21 h0 h1 _x27
theorem c4333 (_x27 : ¬ p 5 7) (_x17 : ¬ p 2 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 1 3 := Classical.byContradiction (fun t => c4305 h t _x5 _x4 _x3 _x2)
  have h1 : p 1 4 := Classical.byContradiction (fun t => c4227 h t _x5 _x4 _x3 _x2)
  have h2 : p 2 4 := Classical.byContradiction (fun t => c4328 h t _x5 _x4 _x3 _x2)
  have h3 : ¬ p 2 5 := fun t => c90 h _x5 _x3 h0 h1 h2 t
  have h4 : ¬ p 3 7 := fun t => c4329 h t _x5 _x4 _x3 _x2
  have h5 : ¬ p 0 6 := fun t => c4040 h t _x5 _x2 _x4 _x3
  have h6 : ¬ p 3 5 := fun t => c70 h _x5 _x2 h2 h1 h0 t
  have h7 : p 0 7 := Classical.byContradiction (fun t => c1887 h t h5 _x17 h3 h6 h4)
  have h8 : ¬ p 2 7 := fun t => c330 h h7 _x3 h0 h1 h2 t
  have h9 : ¬ p 3 6 := fun t => c4330 h t _x27 h8 _x17 h4 h2 h0 h1 _x5 _x3 _x2
  have h10 : ¬ p 1 5 := fun t => c4332 h t h9 _x27 h8 _x17 h2 h0 _x5 _x3 _x2
  have h11 : p 1 2 := Classical.byContradiction (fun t => c2363 h h10 t _x17 h9 h4 _x27)
  have h12 : p 1 6 := Classical.byContradiction (fun t => c2403 h t h10 h6 h4 h8 _x17)
  have h13 : p 5 6 := Classical.byContradiction (fun t => c4331 h h10 t h9 _x27 h8 h7 _x17 h4 h3 h2 h0 _x5 _x3)
  exact c768 h _x5 _x4 h2 h11 h12 h13
theorem c4334 (_x17 : ¬ p 2 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 3 7 := fun t => c4329 h t _x5 _x4 _x3 _x2
  have h1 : p 1 4 := Classical.byContradiction (fun t => c4227 h t _x5 _x4 _x3 _x2)
  have h2 : p 1 3 := Classical.byContradiction (fun t => c4305 h t _x5 _x4 _x3 _x2)
  have h3 : p 2 4 := Classical.byContradiction (fun t => c4328 h t _x5 _x4 _x3 _x2)
  have h4 : ¬ p 2 5 := fun t => c90 h _x5 _x3 h2 h1 h3 t
  have h5 : ¬ p 3 5 := fun t => c70 h _x5 _x2 h3 h1 h2 t
  have h6 : ¬ p 0 6 := fun t => c4040 h t _x5 _x2 _x4 _x3
  have h7 : p 0 7 := Classical.byContradiction (fun t => c1887 h t h6 _x17 h4 h5 h0)
  have h8 : p 5 7 := Classical.byContradiction (fun t => c4333 h t _x17 _x5 _x4 _x3 _x2)
  have h9 : ¬ p 1 7 := fun t => c856 h _x5 _x2 h3 h1 t h8
  have h10 : ¬ p 1 5 := fun t => c854 h h7 _x2 h3 h1 t h8
  have h11 : p 1 6 := Classical.byContradiction (fun t => c2415 h h9 t _x17 h4 h5 h0)
  have h12 : p 3 6 := Classical.byContradiction (fun t => c2397 h h9 h10 h4 _x17 t h0)
  exact c192 h _x3 _x2 h3 h1 h11 h12
theorem c4335 (_x23 : ¬ p 4 5) (_x24 : ¬ p 4 6) (_x21 : ¬ p 3 6) (_x22 : ¬ p 3 7) (_x16 : ¬ p 2 5) (_x20 : ¬ p 3 5) (_x15 : p 2 4) (_x9 : p 1 3) (_x10 : p 1 4) (_x6 : ¬ p 0 6) (_x3 : p 0 3) : False := by
  have h0 : p 2 7 := Classical.byContradiction (fun t => c2617 h t _x16 _x23 _x24 _x21 _x22)
  have h1 : p 0 7 := Classical.byContradiction (fun t => c2035 h t _x6 _x24 _x23 _x20 _x22)
  exact c330 h h1 _x3 _x9 _x10 _x15 h0
theorem c4336 (_x5 : p 0 5) (_x4 : p 0 4) (_x2 : p 0 2) (_x3 : p 0 3) : False := by
  have h0 : ¬ p 0 6 := fun t => c4040 h t _x5 _x2 _x4 _x3
  have h1 : p 1 4 := Classical.byContradiction (fun t => c4227 h t _x5 _x4 _x3 _x2)
  have h2 : p 1 3 := Classical.byContradiction (fun t => c4305 h t _x5 _x4 _x3 _x2)
  have h3 : p 2 4 := Classical.byContradiction (fun t => c4328 h t _x5 _x4 _x3 _x2)
  have h4 : ¬ p 3 5 := fun t => c70 h _x5 _x2 h3 h1 h2 t
  have h5 : ¬ p 2 5 := fun t => c90 h _x5 _x3 h2 h1 h3 t
  have h6 : ¬ p 3 7 := fun t => c4329 h t _x5 _x4 _x3 _x2
  have h7 : p 2 6 := Classical.byContradiction (fun t => c4334 h t _x5 _x4 _x3 _x2)
  have h8 : ¬ p 3 6 := fun t => c202 h _x4 _x2 h7 t h2 h1
  have h9 : ¬ p 4 6 := fun t => c204 h _x3 _x2 h7 t h1 h2
  have h10 : ¬ p 1 6 := fun t => c212 h _x4 _x3 h2 t h7 h3
  have h11 : p 4 5 := Classical.byContradiction (fun t => c4335 h t h9 h8 h6 h5 h4 h3 h2 h1 h0 _x3)
  have h12 : ¬ p 2 3 := fun t => c62 h _x5 _x2 t h2 h1 h11
  have h13 : ¬ p 1 2 := fun t => c86 h _x5 _x3 h2 t h3 h11
  have h14 : ¬ p 1 5 := fun t => c76 h _x3 _x2 h3 h11 t h2
  have h15 : p 0 1 := Classical.byContradiction (fun t => c385 h h0 t h14 h5 h12 h8)
  have h16 : p 5 7 := Classical.byContradiction (fun t => c2359 h h10 h13 h5 t h6 h8)
  have h17 : p 2 7 := Classical.byContradiction (fun t => c2399 h h10 h14 h5 t h6 h8)
  exact c808 h _x5 h15 h1 h3 h17 h16
theorem c4337 (_x6 : ¬ p 0 6) (_x21 : p 3 6) (_x23 : ¬ p 4 5) (_x18 : ¬ p 2 7) (_x27 : ¬ p 5 7) (_x17 : ¬ p 2 6) (_x10 : p 1 4) (_x22 : p 3 7) (_x15 : ¬ p 2 4) (_x5 : ¬ p 0 5) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 4 7 := Classical.byContradiction (fun t => c1955 h _x6 _x5 _x27 t _x15 _x17)
  have h1 : p 0 7 := Classical.byContradiction (fun t => c1957 h t _x6 _x17 _x15 _x23 _x27)
  have h2 : ¬ p 1 2 := fun t => c296 h _x3 _x2 t _x10 h0 _x22
  have h3 : ¬ p 1 6 := fun t => c1330 h h1 _x3 _x21 t _x10 h0
  exact c1043 h _x6 _x5 _x27 _x18 h2 h3
theorem c4338 (_x21 : p 3 6) (_x16 : p 2 5) (_x9 : p 1 3) (_x27 : ¬ p 5 7) (_x17 : ¬ p 2 6) (_x10 : p 1 4) (_x22 : p 3 7) (_x15 : ¬ p 2 4) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 3 5 := fun t => c82 h _x4 _x2 _x16 t _x9 _x10
  have h1 : ¬ p 4 5 := fun t => c84 h _x3 _x2 _x16 t _x10 _x9
  have h2 : ¬ p 2 7 := fun t => c322 h _x4 _x2 t _x22 _x9 _x10
  have h3 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h4 : p 0 6 := Classical.byContradiction (fun t => c4337 h t _x21 h1 h2 _x27 _x17 _x10 _x22 _x15 h3 _x3 _x2)
  have h5 : ¬ p 1 5 := fun t => c430 h h4 _x2 _x16 t _x9 _x21
  have h6 : ¬ p 1 7 := fun t => c1344 h h4 _x4 _x10 t _x22 _x21
  have h7 : p 3 4 := Classical.byContradiction (fun t => c2275 h h6 h5 h0 t _x15 h2)
  have h8 : p 4 6 := Classical.byContradiction (fun t => c2473 h h6 h5 h1 t _x17 h2)
  have h9 : p 0 1 := Classical.byContradiction (fun t => c829 h h3 t h6 h2 _x15 h1)
  have h10 : ¬ p 5 6 := fun t => c1546 h _x4 _x2 _x16 t _x21 h7
  have h11 : ¬ p 1 2 := fun t => c174 h h4 _x2 t _x10 h7 _x21
  have h12 : ¬ p 4 7 := fun t => c1300 h h4 h9 _x9 _x22 t h8
  exact c2437 h h6 h11 _x17 h10 h1 h12
theorem c4339 (_x16 : p 2 5) (_x9 : p 1 3) (_x27 : ¬ p 5 7) (_x17 : ¬ p 2 6) (_x10 : p 1 4) (_x22 : p 3 7) (_x15 : ¬ p 2 4) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 2 7 := fun t => c322 h _x4 _x2 t _x22 _x9 _x10
  have h1 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h2 : ¬ p 4 5 := fun t => c84 h _x3 _x2 _x16 t _x10 _x9
  have h3 : ¬ p 3 5 := fun t => c82 h _x4 _x2 _x16 t _x9 _x10
  have h4 : ¬ p 3 6 := fun t => c4338 h t _x16 _x9 _x27 _x17 _x10 _x22 _x15 _x4 _x3 _x2
  have h5 : p 4 7 := Classical.byContradiction (fun t => c2611 h _x17 _x15 t _x27 h3 h4)
  have h6 : p 0 7 := Classical.byContradiction (fun t => c1873 h t h1 h3 h4 _x17 h0)
  have h7 : ¬ p 1 5 := fun t => c862 h h6 _x2 _x16 t _x10 h5
  have h8 : ¬ p 2 3 := fun t => c302 h h6 _x2 t _x9 _x10 h5
  exact c4326 h h8 h2 h6 h4 h7 _x27 h0 _x22 _x15 _x9 _x4
theorem c4340 (_x6 : ¬ p 0 6) (_x11 : ¬ p 1 5) (_x21 : p 3 6) (_x18 : ¬ p 2 7) (_x27 : ¬ p 5 7) (_x17 : ¬ p 2 6) (_x22 : p 3 7) (_x15 : ¬ p 2 4) (_x5 : ¬ p 0 5) (_x4 : p 0 4) : False := by
  have h0 : p 4 6 := Classical.byContradiction (fun t => c1953 h _x6 _x5 _x27 _x18 _x15 t)
  have h1 : p 0 1 := Classical.byContradiction (fun t => c991 h _x6 t _x11 _x27 _x18 _x17)
  have h2 : p 1 7 := Classical.byContradiction (fun t => c1031 h _x6 _x5 _x11 t _x18 _x17)
  exact c1316 h _x4 h1 h2 _x22 _x21 h0
theorem c4341 (_x26 : ¬ p 5 6) (_x13 : ¬ p 1 7) (_x6 : p 0 6) (_x11 : ¬ p 1 5) (_x21 : p 3 6) (_x18 : ¬ p 2 7) (_x9 : p 1 3) (_x17 : ¬ p 2 6) (_x10 : p 1 4) (_x22 : p 3 7) (_x15 : ¬ p 2 4) (_x5 : ¬ p 0 5) : False := by
  have h0 : p 4 6 := Classical.byContradiction (fun t => c2479 h _x13 _x11 _x26 t _x15 _x18)
  have h1 : p 0 1 := Classical.byContradiction (fun t => c1003 h _x5 t _x13 _x18 _x17 _x26)
  have h2 : p 0 7 := Classical.byContradiction (fun t => c4036 h _x11 _x13 _x18 _x9 _x17 _x15 _x22 _x26 t _x6)
  exact c1302 h h2 h1 _x10 h0 _x21 _x22
theorem c4342 (_x11 : ¬ p 1 5) (_x21 : p 3 6) (_x9 : p 1 3) (_x27 : ¬ p 5 7) (_x17 : ¬ p 2 6) (_x10 : p 1 4) (_x22 : p 3 7) (_x15 : ¬ p 2 4) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 2 7 := fun t => c322 h _x4 _x2 t _x22 _x9 _x10
  have h1 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h2 : p 0 6 := Classical.byContradiction (fun t => c4340 h t _x11 _x21 h0 _x27 _x17 _x22 _x15 h1 _x4)
  have h3 : ¬ p 1 7 := fun t => c1344 h h2 _x4 _x10 t _x22 _x21
  have h4 : p 5 6 := Classical.byContradiction (fun t => c4341 h t h3 h2 _x11 _x21 h0 _x9 _x17 _x10 _x22 _x15 h1)
  have h5 : ¬ p 4 5 := fun t => c1106 h h2 _x3 _x9 _x10 t h4
  have h6 : ¬ p 3 5 := fun t => c1142 h h2 _x4 _x10 _x9 t h4
  have h7 : p 4 6 := Classical.byContradiction (fun t => c2473 h h3 _x11 h5 t _x17 h0)
  have h8 : ¬ p 2 3 := fun t => c182 h h2 _x2 t _x9 _x10 h7
  have h9 : ¬ p 1 2 := fun t => c176 h _x3 _x2 t _x10 h7 _x21
  have h10 : ¬ p 0 7 := fun t => c1366 h t h2 h7 _x10 _x9 _x22
  exact c599 h h10 h1 h6 h8 h9 h3
theorem c4343 (_x6 : ¬ p 0 6) (_x11 : p 1 5) (_x21 : p 3 6) (_x18 : ¬ p 2 7) (_x27 : ¬ p 5 7) (_x17 : ¬ p 2 6) (_x10 : p 1 4) (_x22 : p 3 7) (_x15 : ¬ p 2 4) (_x5 : ¬ p 0 5) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 4 7 := Classical.byContradiction (fun t => c1955 h _x6 _x5 _x27 t _x15 _x17)
  have h1 : p 4 5 := Classical.byContradiction (fun t => c4337 h _x6 _x21 t _x18 _x27 _x17 _x10 _x22 _x15 _x5 _x3 _x2)
  have h2 : ¬ p 1 2 := fun t => c296 h _x3 _x2 t _x10 h0 _x22
  have h3 : ¬ p 1 6 := fun t => c2548 h t _x11 h1 h0 _x22 _x21
  exact c1043 h _x6 _x5 _x27 _x18 h2 h3
theorem c4344 (_x21 : p 3 6) (_x9 : p 1 3) (_x27 : ¬ p 5 7) (_x17 : ¬ p 2 6) (_x10 : p 1 4) (_x22 : p 3 7) (_x15 : ¬ p 2 4) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 2 7 := fun t => c322 h _x4 _x2 t _x22 _x9 _x10
  have h1 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h2 : p 1 5 := Classical.byContradiction (fun t => c4342 h t _x21 _x9 _x27 _x17 _x10 _x22 _x15 _x4 _x3 _x2)
  have h3 : ¬ p 5 6 := fun t => c1140 h _x4 _x3 _x21 t h2 _x10
  have h4 : p 0 6 := Classical.byContradiction (fun t => c4343 h t h2 _x21 h0 _x27 _x17 _x10 _x22 _x15 h1 _x3 _x2)
  have h5 : ¬ p 1 7 := fun t => c1344 h h4 _x4 _x10 t _x22 _x21
  have h6 : ¬ p 4 5 := fun t => c1158 h h4 _x4 t h2 _x9 _x21
  have h7 : p 0 1 := Classical.byContradiction (fun t => c1003 h h1 t h5 h0 _x17 h3)
  have h8 : p 1 6 := Classical.byContradiction (fun t => c2485 h h5 t _x17 _x15 h6 _x27)
  have h9 : ¬ p 4 7 := fun t => c1304 h h4 h7 _x10 t _x22 _x21
  have h10 : ¬ p 0 7 := fun t => c1342 h t _x4 _x10 h8 _x21 _x22
  exact c1949 h h10 h1 h3 _x17 _x15 h9
theorem c4345 (_x6 : ¬ p 0 6) (_x11 : ¬ p 1 5) (_x21 : ¬ p 3 6) (_x18 : ¬ p 2 7) (_x27 : ¬ p 5 7) (_x17 : ¬ p 2 6) (_x10 : p 1 4) (_x22 : p 3 7) (_x5 : ¬ p 0 5) (_x4 : p 0 4) (_x2 : p 0 2) : False := by
  have h0 : p 2 3 := Classical.byContradiction (fun t => c1881 h _x6 _x5 _x27 _x18 t _x21)
  have h1 : p 1 7 := Classical.byContradiction (fun t => c1031 h _x6 _x5 _x11 t _x18 _x17)
  exact c308 h _x4 _x2 h0 _x22 h1 _x10
theorem c4346 (_x7 : p 0 7) (_x19 : p 3 4) (_x6 : p 0 6) (_x11 : ¬ p 1 5) (_x18 : ¬ p 2 7) (_x9 : p 1 3) (_x27 : ¬ p 5 7) (_x10 : p 1 4) (_x22 : p 3 7) (_x15 : ¬ p 2 4) : False := by
  have h0 : ¬ p 4 6 := fun t => c1366 h _x7 _x6 t _x10 _x9 _x22
  have h1 : ¬ p 1 6 := fun t => c1360 h _x7 _x6 t _x10 _x19 _x22
  exact c2481 h h1 _x11 _x27 _x18 _x15 h0
theorem c4347 (_x26 : ¬ p 5 6) (_x6 : p 0 6) (_x11 : ¬ p 1 5) (_x21 : ¬ p 3 6) (_x18 : ¬ p 2 7) (_x9 : p 1 3) (_x27 : ¬ p 5 7) (_x10 : p 1 4) (_x22 : p 3 7) (_x15 : ¬ p 2 4) (_x5 : ¬ p 0 5) (_x2 : p 0 2) : False := by
  have h0 : p 3 4 := Classical.byContradiction (fun t => c2593 h _x18 _x15 t _x21 _x26 _x27)
  have h1 : ¬ p 0 7 := fun t => c4346 h t h0 _x6 _x11 _x18 _x9 _x27 _x10 _x22 _x15
  have h2 : p 2 3 := Classical.byContradiction (fun t => c1879 h h1 _x5 _x26 _x21 t _x18)
  have h3 : p 4 6 := Classical.byContradiction (fun t => c1951 h h1 _x5 _x26 t _x15 _x18)
  exact c182 h _x6 _x2 h2 _x9 _x10 h3
theorem c4348 (_x11 : ¬ p 1 5) (_x9 : p 1 3) (_x27 : ¬ p 5 7) (_x17 : ¬ p 2 6) (_x10 : p 1 4) (_x22 : p 3 7) (_x15 : ¬ p 2 4) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 3 6 := fun t => c4344 h t _x9 _x27 _x17 _x10 _x22 _x15 _x4 _x3 _x2
  have h1 : ¬ p 2 7 := fun t => c322 h _x4 _x2 t _x22 _x9 _x10
  have h2 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h3 : p 0 6 := Classical.byContradiction (fun t => c4345 h t _x11 h0 h1 _x27 _x17 _x10 _x22 h2 _x4 _x2)
  have h4 : p 5 6 := Classical.byContradiction (fun t => c4347 h t h3 _x11 h0 h1 _x9 _x27 _x10 _x22 _x15 h2 _x2)
  have h5 : ¬ p 4 5 := fun t => c1106 h h3 _x3 _x9 _x10 t h4
  have h6 : ¬ p 3 5 := fun t => c1142 h h3 _x4 _x10 _x9 t h4
  have h7 : p 3 4 := Classical.byContradiction (fun t => c2629 h h1 _x17 h0 t h5 _x27)
  have h8 : p 0 7 := Classical.byContradiction (fun t => c1873 h t h2 h6 h0 _x17 h1)
  exact c4346 h h8 h7 h3 _x11 h1 _x9 _x27 _x10 _x22 _x15
theorem c4349 (_x6 : ¬ p 0 6) (_x21 : ¬ p 3 6) (_x16 : ¬ p 2 5) (_x18 : ¬ p 2 7) (_x27 : ¬ p 5 7) (_x17 : ¬ p 2 6) (_x10 : p 1 4) (_x22 : p 3 7) (_x15 : ¬ p 2 4) (_x5 : ¬ p 0 5) (_x4 : p 0 4) (_x2 : p 0 2) : False := by
  have h0 : p 2 3 := Classical.byContradiction (fun t => c1881 h _x6 _x5 _x27 _x18 t _x21)
  have h1 : p 4 7 := Classical.byContradiction (fun t => c1955 h _x6 _x5 _x27 t _x15 _x17)
  have h2 : ¬ p 1 7 := fun t => c308 h _x4 _x2 h0 _x22 t _x10
  have h3 : ¬ p 0 1 := fun t => c276 h _x2 t _x10 h1 _x22 h0
  exact c1005 h _x6 h3 h2 _x27 _x16 _x17
theorem c4350 (_x7 : p 0 7) (_x6 : p 0 6) (_x11 : p 1 5) (_x21 : ¬ p 3 6) (_x18 : ¬ p 2 7) (_x9 : p 1 3) (_x27 : ¬ p 5 7) (_x10 : p 1 4) (_x22 : p 3 7) (_x15 : ¬ p 2 4) (_x4 : p 0 4) : False := by
  have h0 : ¬ p 4 6 := fun t => c1366 h _x7 _x6 t _x10 _x9 _x22
  have h1 : ¬ p 3 5 := fun t => c1266 h _x7 _x4 _x10 _x11 t _x22
  exact c2601 h _x18 _x15 h0 _x21 h1 _x27
theorem c4351 (_x26 : ¬ p 5 6) (_x7 : ¬ p 0 7) (_x6 : p 0 6) (_x21 : ¬ p 3 6) (_x18 : ¬ p 2 7) (_x9 : p 1 3) (_x10 : p 1 4) (_x15 : ¬ p 2 4) (_x5 : ¬ p 0 5) (_x2 : p 0 2) : False := by
  have h0 : p 2 3 := Classical.byContradiction (fun t => c1879 h _x7 _x5 _x26 _x21 t _x18)
  have h1 : p 4 6 := Classical.byContradiction (fun t => c1951 h _x7 _x5 _x26 t _x15 _x18)
  exact c182 h _x6 _x2 h0 _x9 _x10 h1
theorem c4352 (_x9 : p 1 3) (_x27 : ¬ p 5 7) (_x17 : ¬ p 2 6) (_x10 : p 1 4) (_x22 : p 3 7) (_x15 : ¬ p 2 4) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h1 : ¬ p 2 7 := fun t => c322 h _x4 _x2 t _x22 _x9 _x10
  have h2 : ¬ p 2 5 := fun t => c4339 h t _x9 _x27 _x17 _x10 _x22 _x15 _x4 _x3 _x2
  have h3 : ¬ p 3 6 := fun t => c4344 h t _x9 _x27 _x17 _x10 _x22 _x15 _x4 _x3 _x2
  have h4 : p 1 5 := Classical.byContradiction (fun t => c4348 h t _x9 _x27 _x17 _x10 _x22 _x15 _x4 _x3 _x2)
  have h5 : p 0 6 := Classical.byContradiction (fun t => c4349 h t h3 h2 h1 _x27 _x17 _x10 _x22 _x15 h0 _x4 _x2)
  have h6 : ¬ p 0 7 := fun t => c4350 h t h5 h4 h3 h1 _x9 _x27 _x10 _x22 _x15 _x4
  have h7 : p 3 5 := Classical.byContradiction (fun t => c1873 h h6 h0 t h3 _x17 h1)
  have h8 : p 5 6 := Classical.byContradiction (fun t => c4351 h t h6 h5 h3 h1 _x9 _x10 _x15 h0 _x2)
  exact c1142 h h5 _x4 _x10 _x9 h7 h8
theorem c4353 (_x6 : ¬ p 0 6) (_x21 : p 3 6) (_x27 : ¬ p 5 7) (_x17 : ¬ p 2 6) (_x10 : p 1 4) (_x22 : p 3 7) (_x15 : ¬ p 2 4) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 3 := fun t => c4352 h t _x27 _x17 _x10 _x22 _x15 _x4 _x3 _x2
  have h1 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h2 : p 4 7 := Classical.byContradiction (fun t => c1955 h _x6 h1 _x27 t _x15 _x17)
  have h3 : ¬ p 1 2 := fun t => c296 h _x3 _x2 t _x10 h2 _x22
  have h4 : p 3 5 := Classical.byContradiction (fun t => c477 h _x6 h1 t h0 h3 _x17)
  have h5 : p 1 7 := Classical.byContradiction (fun t => c1041 h _x6 h1 _x27 t h3 _x17)
  have h6 : ¬ p 2 5 := fun t => c1660 h _x4 _x2 t h4 _x22 h2
  have h7 : ¬ p 2 3 := fun t => c308 h _x4 _x2 t _x22 h5 _x10
  have h8 : ¬ p 1 6 := fun t => c1332 h _x4 _x3 _x21 t h5 h2
  exact c475 h _x6 h1 h6 h7 h0 h8
theorem c4355 (_x7 : p 0 7) (_x19 : p 3 4) (_x11 : ¬ p 1 5) (_x18 : ¬ p 2 7) (_x6 : p 0 6) (_x21 : p 3 6) (_x27 : ¬ p 5 7) (_x17 : ¬ p 2 6) (_x10 : p 1 4) (_x22 : p 3 7) (_x15 : ¬ p 2 4) (_x5 : ¬ p 0 5) (_x4 : p 0 4) : False := by
  have h0 : ¬ p 1 6 := fun t => c1360 h _x7 _x6 t _x10 _x19 _x22
  have h1 : ¬ p 0 1 := fun t => c4322 h _x21 t _x11 _x7 _x27 _x18 _x22 _x15 _x10 _x4
  exact c995 h _x5 h1 h0 _x17 _x18 _x27
theorem c4356 (_x11 : ¬ p 1 5) (_x18 : ¬ p 2 7) (_x6 : p 0 6) (_x21 : p 3 6) (_x9 : ¬ p 1 3) (_x27 : ¬ p 5 7) (_x17 : ¬ p 2 6) (_x10 : p 1 4) (_x22 : p 3 7) (_x15 : ¬ p 2 4) (_x5 : ¬ p 0 5) (_x4 : p 0 4) (_x2 : p 0 2) : False := by
  have h0 : p 3 4 := Classical.byContradiction (fun t => c2223 h _x11 _x9 t _x15 _x18 _x27)
  have h1 : ¬ p 0 7 := fun t => c4355 h t h0 _x11 _x18 _x6 _x21 _x27 _x17 _x10 _x22 _x15 _x5 _x4
  have h2 : p 2 3 := Classical.byContradiction (fun t => c591 h h1 _x5 _x11 _x9 t _x18)
  have h3 : p 1 6 := Classical.byContradiction (fun t => c1029 h h1 _x5 _x11 t _x17 _x18)
  exact c186 h _x6 _x2 h2 h0 _x10 h3
theorem c4357 (_x18 : ¬ p 2 7) (_x21 : p 3 6) (_x27 : ¬ p 5 7) (_x17 : ¬ p 2 6) (_x10 : p 1 4) (_x22 : p 3 7) (_x15 : ¬ p 2 4) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 0 6 := Classical.byContradiction (fun t => c4353 h t _x21 _x27 _x17 _x10 _x22 _x15 _x4 _x3 _x2)
  have h1 : ¬ p 1 7 := fun t => c1344 h h0 _x4 _x10 t _x22 _x21
  have h2 : ¬ p 1 3 := fun t => c4352 h t _x27 _x17 _x10 _x22 _x15 _x4 _x3 _x2
  have h3 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h4 : p 1 5 := Classical.byContradiction (fun t => c4356 h t _x18 h0 _x21 h2 _x27 _x17 _x10 _x22 _x15 h3 _x4 _x2)
  have h5 : ¬ p 5 6 := fun t => c1140 h _x4 _x3 _x21 t h4 _x10
  have h6 : ¬ p 3 5 := fun t => c1146 h h0 _x4 _x10 h4 t _x21
  exact c2381 h h1 h2 h6 h5 _x17 _x18
theorem c4358 (_x21 : p 3 6) (_x27 : ¬ p 5 7) (_x17 : ¬ p 2 6) (_x10 : p 1 4) (_x22 : p 3 7) (_x15 : ¬ p 2 4) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 3 := fun t => c4352 h t _x27 _x17 _x10 _x22 _x15 _x4 _x3 _x2
  have h1 : p 0 6 := Classical.byContradiction (fun t => c4353 h t _x21 _x27 _x17 _x10 _x22 _x15 _x4 _x3 _x2)
  have h2 : ¬ p 1 7 := fun t => c1344 h h1 _x4 _x10 t _x22 _x21
  have h3 : p 2 7 := Classical.byContradiction (fun t => c4357 h t _x21 _x27 _x17 _x10 _x22 _x15 _x4 _x3 _x2)
  have h4 : ¬ p 1 2 := fun t => c348 h _x4 _x3 _x22 h3 t _x10
  have h5 : ¬ p 4 6 := fun t => c1772 h _x4 _x2 h3 _x22 _x21 t
  have h6 : p 4 5 := Classical.byContradiction (fun t => c2433 h h2 h4 _x17 h5 t _x27)
  have h7 : p 5 6 := Classical.byContradiction (fun t => c2425 h h2 h4 _x15 h5 t _x27)
  have h8 : ¬ p 4 7 := fun t => c1986 h h1 _x3 _x22 t h6 h7
  have h9 : ¬ p 1 5 := fun t => c1140 h _x4 _x3 _x21 h7 t _x10
  have h10 : ¬ p 2 3 := fun t => c1524 h _x4 _x2 t _x21 h7 h6
  exact c2211 h h9 h0 h10 _x15 h8 _x27
theorem c4359 (_x6 : ¬ p 0 6) (_x27 : ¬ p 5 7) (_x17 : ¬ p 2 6) (_x10 : p 1 4) (_x22 : p 3 7) (_x15 : ¬ p 2 4) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 3 6 := fun t => c4358 h t _x27 _x17 _x10 _x22 _x15 _x4 _x3 _x2
  have h1 : ¬ p 1 3 := fun t => c4352 h t _x27 _x17 _x10 _x22 _x15 _x4 _x3 _x2
  have h2 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h3 : p 4 7 := Classical.byContradiction (fun t => c1955 h _x6 h2 _x27 t _x15 _x17)
  have h4 : ¬ p 1 2 := fun t => c296 h _x3 _x2 t _x10 h3 _x22
  have h5 : p 3 5 := Classical.byContradiction (fun t => c477 h _x6 h2 t h1 h4 _x17)
  have h6 : p 2 5 := Classical.byContradiction (fun t => c473 h _x6 h2 t h4 h1 h0)
  exact c1660 h _x4 _x2 h6 h5 _x22 h3
theorem c4360 (_x20 : ¬ p 3 5) (_x18 : ¬ p 2 7) (_x6 : p 0 6) (_x21 : ¬ p 3 6) (_x9 : ¬ p 1 3) (_x27 : ¬ p 5 7) (_x17 : ¬ p 2 6) (_x10 : p 1 4) (_x22 : p 3 7) (_x15 : ¬ p 2 4) (_x3 : p 0 3) : False := by
  have h0 : p 1 6 := Classical.byContradiction (fun t => c2383 h t _x9 _x20 _x27 _x18 _x17)
  have h1 : p 4 7 := Classical.byContradiction (fun t => c2611 h _x17 _x15 t _x27 _x20 _x21)
  exact c1340 h _x6 _x3 _x22 h1 _x10 h0
theorem c4361 (_x18 : ¬ p 2 7) (_x6 : p 0 6) (_x21 : ¬ p 3 6) (_x9 : ¬ p 1 3) (_x27 : ¬ p 5 7) (_x17 : ¬ p 2 6) (_x10 : p 1 4) (_x22 : p 3 7) (_x15 : ¬ p 2 4) (_x5 : ¬ p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) : False := by
  have h0 : p 1 5 := Classical.byContradiction (fun t => c2387 h t _x9 _x21 _x17 _x18 _x27)
  have h1 : p 3 5 := Classical.byContradiction (fun t => c4360 h t _x18 _x6 _x21 _x9 _x27 _x17 _x10 _x22 _x15 _x3)
  have h2 : ¬ p 4 6 := fun t => c1126 h _x6 _x3 h1 h0 _x10 t
  have h3 : ¬ p 0 7 := fun t => c1266 h t _x4 _x10 h0 h1 _x22
  have h4 : p 1 7 := Classical.byContradiction (fun t => c2317 h t _x9 _x21 h2 _x15 _x18)
  have h5 : p 5 6 := Classical.byContradiction (fun t => c1951 h h3 _x5 t h2 _x15 _x18)
  exact c1408 h _x6 _x3 _x22 h4 h0 h5
theorem c4362 (_x11 : ¬ p 1 5) (_x18 : p 2 7) (_x6 : p 0 6) (_x21 : ¬ p 3 6) (_x9 : ¬ p 1 3) (_x27 : ¬ p 5 7) (_x17 : ¬ p 2 6) (_x10 : p 1 4) (_x22 : p 3 7) (_x15 : ¬ p 2 4) (_x4 : p 0 4) (_x3 : p 0 3) : False := by
  have h0 : p 4 5 := Classical.byContradiction (fun t => c2117 h _x11 _x9 _x21 _x17 _x15 t)
  have h1 : ¬ p 2 5 := fun t => c1712 h _x4 _x3 _x22 _x18 t h0
  have h2 : p 1 7 := Classical.byContradiction (fun t => c2385 h t _x9 _x21 _x17 h1 _x27)
  have h3 : p 4 6 := Classical.byContradiction (fun t => c2121 h _x11 _x9 _x21 t _x15 h1)
  exact c1336 h _x6 _x3 _x22 h2 _x10 h3
theorem c4363 (_x7 : p 0 7) (_x27 : ¬ p 5 7) (_x17 : ¬ p 2 6) (_x10 : p 1 4) (_x22 : p 3 7) (_x15 : ¬ p 2 4) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 3 := fun t => c4352 h t _x27 _x17 _x10 _x22 _x15 _x4 _x3 _x2
  have h1 : ¬ p 3 6 := fun t => c4358 h t _x27 _x17 _x10 _x22 _x15 _x4 _x3 _x2
  have h2 : p 0 6 := Classical.byContradiction (fun t => c4359 h t _x27 _x17 _x10 _x22 _x15 _x4 _x3 _x2)
  have h3 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h4 : p 2 7 := Classical.byContradiction (fun t => c4361 h t h2 h1 h0 _x27 _x17 _x10 _x22 _x15 h3 _x4 _x3)
  have h5 : p 1 5 := Classical.byContradiction (fun t => c4362 h t h4 h2 h1 h0 _x27 _x17 _x10 _x22 _x15 _x4 _x3)
  have h6 : ¬ p 1 2 := fun t => c348 h _x4 _x3 _x22 h4 t _x10
  have h7 : ¬ p 3 5 := fun t => c1266 h _x7 _x4 _x10 h5 t _x22
  have h8 : ¬ p 2 5 := fun t => c882 h _x7 _x4 _x10 h5 t h4
  have h9 : p 4 7 := Classical.byContradiction (fun t => c2611 h _x17 _x15 t _x27 h7 h1)
  have h10 : p 0 1 := Classical.byContradiction (fun t => c369 h h3 t h6 _x17 h1 h7)
  have h11 : ¬ p 1 6 := fun t => c1340 h h2 _x3 _x22 h9 _x10 t
  have h12 : ¬ p 5 6 := fun t => c1510 h _x7 h2 t h5 _x10 h9
  have h13 : ¬ p 3 4 := fun t => c272 h _x2 h10 _x10 t _x22 h4
  exact c2101 h h11 h0 h13 _x15 h8 h12
theorem c4364 (_x26 : ¬ p 5 6) (_x7 : ¬ p 0 7) (_x11 : p 1 5) (_x8 : ¬ p 1 2) (_x21 : ¬ p 3 6) (_x9 : ¬ p 1 3) (_x17 : ¬ p 2 6) (_x22 : p 3 7) (_x15 : ¬ p 2 4) (_x5 : ¬ p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) : False := by
  have h0 : p 4 5 := Classical.byContradiction (fun t => c2059 h _x9 _x8 _x15 t _x26 _x21)
  have h1 : p 1 7 := Classical.byContradiction (fun t => c1039 h _x7 _x5 _x26 _x17 _x8 t)
  exact c1256 h _x4 _x3 _x22 h1 _x11 h0
theorem c4365 (_x27 : ¬ p 5 7) (_x17 : ¬ p 2 6) (_x10 : p 1 4) (_x22 : p 3 7) (_x15 : ¬ p 2 4) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h1 : ¬ p 1 3 := fun t => c4352 h t _x27 _x17 _x10 _x22 _x15 _x4 _x3 _x2
  have h2 : ¬ p 3 6 := fun t => c4358 h t _x27 _x17 _x10 _x22 _x15 _x4 _x3 _x2
  have h3 : p 0 6 := Classical.byContradiction (fun t => c4359 h t _x27 _x17 _x10 _x22 _x15 _x4 _x3 _x2)
  have h4 : p 2 7 := Classical.byContradiction (fun t => c4361 h t h3 h2 h1 _x27 _x17 _x10 _x22 _x15 h0 _x4 _x3)
  have h5 : ¬ p 1 2 := fun t => c348 h _x4 _x3 _x22 h4 t _x10
  have h6 : p 1 5 := Classical.byContradiction (fun t => c4362 h t h4 h3 h2 h1 _x27 _x17 _x10 _x22 _x15 _x4 _x3)
  have h7 : ¬ p 0 7 := fun t => c4363 h t _x27 _x17 _x10 _x22 _x15 _x4 _x3 _x2
  have h8 : p 5 6 := Classical.byContradiction (fun t => c4364 h t h7 h6 h5 h2 h1 _x17 _x22 _x15 h0 _x4 _x3)
  have h9 : ¬ p 3 5 := fun t => c1842 h h3 _x2 h4 _x22 t h8
  have h10 : ¬ p 1 7 := fun t => c1024 h h3 _x2 h4 t h6 h8
  exact c2361 h h10 h5 _x17 h2 h9 _x27
theorem c4366 (_x6 : ¬ p 0 6) (_x21 : p 3 6) (_x18 : ¬ p 2 7) (_x17 : ¬ p 2 6) (_x10 : p 1 4) (_x22 : p 3 7) (_x15 : ¬ p 2 4) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 5 7 := Classical.byContradiction (fun t => c4365 h t _x17 _x10 _x22 _x15 _x4 _x3 _x2)
  have h1 : ¬ p 1 5 := fun t => c1260 h _x4 _x3 _x22 h0 t _x10
  have h2 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h3 : p 1 7 := Classical.byContradiction (fun t => c1031 h _x6 h2 h1 t _x18 _x17)
  have h4 : ¬ p 2 3 := fun t => c308 h _x4 _x2 t _x22 h3 _x10
  have h5 : ¬ p 3 5 := fun t => c1252 h _x4 _x3 t h0 h3 _x10
  have h6 : p 4 6 := Classical.byContradiction (fun t => c1625 h _x6 h2 h5 h4 _x15 t)
  have h7 : p 0 1 := Classical.byContradiction (fun t => c389 h _x6 t h1 h5 h4 _x17)
  exact c1316 h _x4 h7 h3 _x22 _x21 h6
theorem c4367 (_x21 : p 3 6) (_x9 : p 1 3) (_x17 : ¬ p 2 6) (_x10 : p 1 4) (_x22 : p 3 7) (_x15 : ¬ p 2 4) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 2 7 := fun t => c322 h _x4 _x2 t _x22 _x9 _x10
  have h1 : p 5 7 := Classical.byContradiction (fun t => c4365 h t _x17 _x10 _x22 _x15 _x4 _x3 _x2)
  have h2 : ¬ p 1 5 := fun t => c1260 h _x4 _x3 _x22 h1 t _x10
  have h3 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h4 : p 0 6 := Classical.byContradiction (fun t => c4366 h t _x21 h0 _x17 _x10 _x22 _x15 _x4 _x3 _x2)
  have h5 : ¬ p 1 7 := fun t => c1344 h h4 _x4 _x10 t _x22 _x21
  have h6 : ¬ p 4 5 := fun t => c2000 h h4 _x4 t h1 _x22 _x21
  have h7 : p 5 6 := Classical.byContradiction (fun t => c4341 h t h5 h4 h2 _x21 h0 _x9 _x17 _x10 _x22 _x15 h3)
  have h8 : p 4 6 := Classical.byContradiction (fun t => c2473 h h5 h2 h6 t _x17 h0)
  exact c2520 h _x10 _x9 _x22 h1 h7 h8
theorem c4368 (_x6 : ¬ p 0 6) (_x9 : p 1 3) (_x17 : ¬ p 2 6) (_x10 : p 1 4) (_x22 : p 3 7) (_x15 : ¬ p 2 4) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 3 6 := fun t => c4367 h t _x9 _x17 _x10 _x22 _x15 _x4 _x3 _x2
  have h1 : ¬ p 2 7 := fun t => c322 h _x4 _x2 t _x22 _x9 _x10
  have h2 : p 5 7 := Classical.byContradiction (fun t => c4365 h t _x17 _x10 _x22 _x15 _x4 _x3 _x2)
  have h3 : ¬ p 1 5 := fun t => c1260 h _x4 _x3 _x22 h2 t _x10
  have h4 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h5 : p 1 7 := Classical.byContradiction (fun t => c1031 h _x6 h4 h3 t h1 _x17)
  have h6 : ¬ p 2 3 := fun t => c308 h _x4 _x2 t _x22 h5 _x10
  have h7 : ¬ p 4 5 := fun t => c1236 h _x4 _x3 _x9 h5 h2 t
  exact c1629 h _x6 h4 h7 _x15 h6 h0
theorem c4369 (_x13 : p 1 7) (_x6 : p 0 6) (_x21 : ¬ p 3 6) (_x9 : p 1 3) (_x27 : p 5 7) (_x10 : p 1 4) (_x22 : p 3 7) (_x15 : ¬ p 2 4) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 2 7 := fun t => c322 h _x4 _x2 t _x22 _x9 _x10
  have h1 : ¬ p 1 5 := fun t => c1260 h _x4 _x3 _x22 _x27 t _x10
  have h2 : ¬ p 5 6 := fun t => c1396 h _x6 _x3 _x9 _x13 _x27 t
  have h3 : ¬ p 2 3 := fun t => c308 h _x4 _x2 t _x22 _x13 _x10
  have h4 : ¬ p 4 6 := fun t => c1336 h _x6 _x3 _x22 _x13 _x10 t
  have h5 : ¬ p 3 5 := fun t => c1252 h _x4 _x3 t _x27 _x13 _x10
  have h6 : p 4 7 := Classical.byContradiction (fun t => c2573 h h0 h3 h5 h2 h4 t)
  have h7 : p 1 2 := Classical.byContradiction (fun t => c2061 h h1 t _x15 h4 _x21 h5)
  exact c296 h _x3 _x2 h7 _x10 h6 _x22
theorem c4370 (_x9 : p 1 3) (_x17 : ¬ p 2 6) (_x10 : p 1 4) (_x22 : p 3 7) (_x15 : ¬ p 2 4) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 5 7 := Classical.byContradiction (fun t => c4365 h t _x17 _x10 _x22 _x15 _x4 _x3 _x2)
  have h1 : ¬ p 1 5 := fun t => c1260 h _x4 _x3 _x22 h0 t _x10
  have h2 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h3 : ¬ p 2 7 := fun t => c322 h _x4 _x2 t _x22 _x9 _x10
  have h4 : ¬ p 3 6 := fun t => c4367 h t _x9 _x17 _x10 _x22 _x15 _x4 _x3 _x2
  have h5 : p 0 6 := Classical.byContradiction (fun t => c4368 h t _x9 _x17 _x10 _x22 _x15 _x4 _x3 _x2)
  have h6 : ¬ p 1 7 := fun t => c4369 h t h5 h4 _x9 h0 _x10 _x22 _x15 _x4 _x3 _x2
  have h7 : p 3 5 := Classical.byContradiction (fun t => c2401 h h6 h1 t h4 _x17 h3)
  have h8 : ¬ p 5 6 := fun t => c1142 h h5 _x4 _x10 _x9 h7 t
  have h9 : ¬ p 0 7 := fun t => c1262 h t _x4 _x10 _x9 h7 h0
  exact c4351 h h8 h9 h5 h4 h3 _x9 _x10 _x15 h2 _x2
theorem c4371 (_x6 : ¬ p 0 6) (_x21 : p 3 6) (_x17 : ¬ p 2 6) (_x10 : p 1 4) (_x22 : p 3 7) (_x15 : ¬ p 2 4) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 3 := fun t => c4370 h t _x17 _x10 _x22 _x15 _x4 _x3 _x2
  have h1 : p 5 7 := Classical.byContradiction (fun t => c4365 h t _x17 _x10 _x22 _x15 _x4 _x3 _x2)
  have h2 : ¬ p 1 5 := fun t => c1260 h _x4 _x3 _x22 h1 t _x10
  have h3 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h4 : p 2 3 := Classical.byContradiction (fun t => c471 h _x6 h3 h2 h0 t _x17)
  have h5 : p 2 7 := Classical.byContradiction (fun t => c4366 h _x6 _x21 t _x17 _x10 _x22 _x15 _x4 _x3 _x2)
  have h6 : ¬ p 4 5 := fun t => c1644 h _x4 _x2 h4 _x22 h1 t
  have h7 : ¬ p 1 6 := fun t => c188 h _x4 _x2 h4 _x21 t _x10
  have h8 : ¬ p 1 2 := fun t => c348 h _x4 _x3 _x22 h5 t _x10
  exact c791 h _x6 h3 h6 _x15 h8 h7
theorem c4372 (_x18 : ¬ p 2 7) (_x13 : ¬ p 1 7) (_x6 : p 0 6) (_x21 : p 3 6) (_x9 : ¬ p 1 3) (_x11 : ¬ p 1 5) (_x27 : p 5 7) (_x17 : ¬ p 2 6) (_x15 : ¬ p 2 4) (_x4 : p 0 4) : False := by
  have h0 : ¬ p 5 6 := fun t => c3620 h _x21 _x18 _x4 _x9 t _x27
  have h1 : p 3 5 := Classical.byContradiction (fun t => c2381 h _x13 _x9 t h0 _x17 _x18)
  have h2 : p 4 7 := Classical.byContradiction (fun t => c2477 h _x13 _x11 h0 _x17 _x15 t)
  exact c2012 h _x6 _x4 h2 _x27 h1 _x21
theorem c4373 (_x21 : p 3 6) (_x17 : ¬ p 2 6) (_x10 : p 1 4) (_x22 : p 3 7) (_x15 : ¬ p 2 4) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 3 := fun t => c4370 h t _x17 _x10 _x22 _x15 _x4 _x3 _x2
  have h1 : p 5 7 := Classical.byContradiction (fun t => c4365 h t _x17 _x10 _x22 _x15 _x4 _x3 _x2)
  have h2 : ¬ p 1 5 := fun t => c1260 h _x4 _x3 _x22 h1 t _x10
  have h3 : p 0 6 := Classical.byContradiction (fun t => c4371 h t _x21 _x17 _x10 _x22 _x15 _x4 _x3 _x2)
  have h4 : ¬ p 1 7 := fun t => c1344 h h3 _x4 _x10 t _x22 _x21
  have h5 : p 2 7 := Classical.byContradiction (fun t => c4372 h t h4 h3 _x21 h0 h2 h1 _x17 _x15 _x4)
  have h6 : ¬ p 1 2 := fun t => c348 h _x4 _x3 _x22 h5 t _x10
  have h7 : ¬ p 5 6 := fun t => c1848 h _x3 _x2 h5 h1 t _x21
  have h8 : ¬ p 3 5 := fun t => c1846 h h3 _x2 h5 h1 t _x21
  have h9 : ¬ p 4 6 := fun t => c1772 h _x4 _x2 h5 _x22 _x21 t
  exact c2063 h h0 h6 _x15 h9 h7 h8
theorem c4374 (_x17 : ¬ p 2 6) (_x10 : p 1 4) (_x22 : p 3 7) (_x15 : ¬ p 2 4) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h1 : p 5 7 := Classical.byContradiction (fun t => c4365 h t _x17 _x10 _x22 _x15 _x4 _x3 _x2)
  have h2 : ¬ p 1 5 := fun t => c1260 h _x4 _x3 _x22 h1 t _x10
  have h3 : ¬ p 1 3 := fun t => c4370 h t _x17 _x10 _x22 _x15 _x4 _x3 _x2
  have h4 : ¬ p 3 6 := fun t => c4373 h t _x17 _x10 _x22 _x15 _x4 _x3 _x2
  have h5 : p 4 5 := Classical.byContradiction (fun t => c2117 h h2 h3 h4 _x17 _x15 t)
  have h6 : ¬ p 2 3 := fun t => c1644 h _x4 _x2 t _x22 h1 h5
  have h7 : ¬ p 0 1 := fun t => c1196 h _x3 t _x10 h5 h1 _x22
  have h8 : p 0 6 := Classical.byContradiction (fun t => c471 h t h0 h2 h3 h6 _x17)
  have h9 : p 5 6 := Classical.byContradiction (fun t => c375 h h0 h7 h3 h6 _x17 t)
  have h10 : p 2 5 := Classical.byContradiction (fun t => c381 h h0 h7 h3 h4 _x17 t)
  have h11 : ¬ p 4 6 := fun t => c1990 h h8 _x3 _x22 h1 h5 t
  have h12 : ¬ p 1 7 := fun t => c1468 h h8 _x4 _x10 t h1 h9
  have h13 : ¬ p 2 7 := fun t => c1712 h _x4 _x3 _x22 t h10 h5
  exact c2317 h h12 h3 h4 h11 _x15 h13
theorem c4375 (_x9 : p 1 3) (_x27 : ¬ p 5 7) (_x10 : p 1 4) (_x22 : p 3 7) (_x15 : ¬ p 2 4) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 6 := Classical.byContradiction (fun t => c4374 h t _x10 _x22 _x15 _x4 _x3 _x2)
  have h1 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h2 : ¬ p 2 7 := fun t => c322 h _x4 _x2 t _x22 _x9 _x10
  have h3 : ¬ p 3 6 := fun t => c202 h _x4 _x2 h0 t _x9 _x10
  have h4 : ¬ p 4 6 := fun t => c204 h _x3 _x2 h0 t _x10 _x9
  have h5 : p 3 5 := Classical.byContradiction (fun t => c2601 h h2 _x15 h4 h3 t _x27)
  have h6 : p 0 6 := Classical.byContradiction (fun t => c1953 h t h1 _x27 h2 _x15 h4)
  have h7 : ¬ p 5 6 := fun t => c1142 h h6 _x4 _x10 _x9 h5 t
  have h8 : p 1 5 := Classical.byContradiction (fun t => c4347 h h7 h6 t h3 h2 _x9 _x27 _x10 _x22 _x15 h1 _x2)
  have h9 : p 0 7 := Classical.byContradiction (fun t => c4351 h h7 t h6 h3 h2 _x9 _x10 _x15 h1 _x2)
  exact c4350 h h9 h6 h8 h3 h2 _x9 _x27 _x10 _x22 _x15 _x4
theorem c4376 (_x21 : p 3 6) (_x27 : ¬ p 5 7) (_x10 : p 1 4) (_x22 : p 3 7) (_x15 : ¬ p 2 4) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 3 := fun t => c4375 h t _x27 _x10 _x22 _x15 _x4 _x3 _x2
  have h1 : p 2 6 := Classical.byContradiction (fun t => c4374 h t _x10 _x22 _x15 _x4 _x3 _x2)
  have h2 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h3 : ¬ p 1 2 := fun t => c228 h _x4 _x3 _x21 h1 t _x10
  have h4 : ¬ p 4 7 := fun t => c1764 h _x4 _x2 h1 _x21 _x22 t
  have h5 : p 3 5 := Classical.byContradiction (fun t => c2183 h h0 h3 _x15 h4 _x27 t)
  have h6 : p 0 1 := Classical.byContradiction (fun t => c795 h h2 t h3 _x15 h4 _x27)
  have h7 : ¬ p 4 5 := fun t => c1552 h _x4 _x2 h1 _x21 h5 t
  have h8 : ¬ p 3 4 := fun t => c152 h _x2 h6 _x10 t _x21 h1
  have h9 : ¬ p 1 7 := fun t => c624 h _x2 h6 t _x22 _x21 h1
  have h10 : p 0 7 := Classical.byContradiction (fun t => c911 h t h2 h7 _x15 h3 h9)
  have h11 : p 2 7 := Classical.byContradiction (fun t => c2207 h h0 h3 t _x27 h7 h8)
  have h12 : p 2 5 := Classical.byContradiction (fun t => c2221 h h9 h0 h8 _x15 t _x27)
  have h13 : ¬ p 1 6 := fun t => c958 h h10 _x4 _x10 t h1 h11
  have h14 : ¬ p 0 6 := fun t => c1892 h h10 t _x21 h5 h12 h11
  exact c791 h h14 h2 h7 _x15 h3 h13
theorem c4377 (_x6 : ¬ p 0 6) (_x27 : ¬ p 5 7) (_x10 : p 1 4) (_x22 : p 3 7) (_x15 : ¬ p 2 4) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 3 6 := fun t => c4376 h t _x27 _x10 _x22 _x15 _x4 _x3 _x2
  have h1 : ¬ p 1 3 := fun t => c4375 h t _x27 _x10 _x22 _x15 _x4 _x3 _x2
  have h2 : p 2 6 := Classical.byContradiction (fun t => c4374 h t _x10 _x22 _x15 _x4 _x3 _x2)
  have h3 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h4 : p 1 7 := Classical.byContradiction (fun t => c1425 h _x6 h3 _x27 t h1 h0)
  have h5 : ¬ p 2 3 := fun t => c308 h _x4 _x2 t _x22 h4 _x10
  have h6 : ¬ p 1 6 := fun t => c636 h _x3 _x2 h2 t h4 _x22
  have h7 : p 4 5 := Classical.byContradiction (fun t => c1629 h _x6 h3 t _x15 h5 h0)
  have h8 : p 2 7 := Classical.byContradiction (fun t => c1881 h _x6 h3 _x27 t h5 h0)
  have h9 : p 2 5 := Classical.byContradiction (fun t => c475 h _x6 h3 t h5 h1 h6)
  exact c1712 h _x4 _x3 _x22 h8 h9 h7
theorem c4378 (_x11 : ¬ p 1 5) (_x18 : ¬ p 2 7) (_x6 : p 0 6) (_x21 : ¬ p 3 6) (_x9 : ¬ p 1 3) (_x27 : ¬ p 5 7) (_x17 : p 2 6) (_x10 : p 1 4) (_x15 : ¬ p 2 4) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 3 4 := Classical.byContradiction (fun t => c2223 h _x11 _x9 t _x15 _x18 _x27)
  have h1 : ¬ p 1 6 := fun t => c200 h _x3 _x2 _x17 t _x10 h0
  have h2 : ¬ p 1 2 := fun t => c222 h _x6 _x3 h0 _x10 t _x17
  have h3 : p 2 3 := Classical.byContradiction (fun t => c2409 h h1 _x11 _x27 _x18 t _x21)
  have h4 : p 4 6 := Classical.byContradiction (fun t => c2481 h h1 _x11 _x27 _x18 _x15 t)
  have h5 : p 5 6 := Classical.byContradiction (fun t => c2375 h _x9 h2 _x18 _x27 t _x21)
  have h6 : p 3 5 := Classical.byContradiction (fun t => c2373 h h1 h2 _x18 _x27 t _x21)
  exact c1520 h _x4 _x2 h3 h6 h5 h4
theorem c4379 (_x18 : ¬ p 2 7) (_x6 : p 0 6) (_x2 : p 0 2) (_x21 : ¬ p 3 6) (_x9 : ¬ p 1 3) (_x27 : ¬ p 5 7) (_x17 : p 2 6) (_x10 : p 1 4) (_x15 : ¬ p 2 4) (_x4 : p 0 4) (_x3 : p 0 3) : False := by
  have h0 : p 1 5 := Classical.byContradiction (fun t => c4378 h t _x18 _x6 _x21 _x9 _x27 _x17 _x10 _x15 _x4 _x3 _x2)
  have h1 : ¬ p 5 6 := fun t => c756 h _x4 _x2 _x17 t h0 _x10
  have h2 : p 3 4 := Classical.byContradiction (fun t => c2593 h _x18 _x15 t _x21 h1 _x27)
  have h3 : p 1 2 := Classical.byContradiction (fun t => c2375 h _x9 t _x18 _x27 h1 _x21)
  exact c222 h _x6 _x3 h2 _x10 h3 _x17
theorem c4380 (_x27 : ¬ p 5 7) (_x10 : p 1 4) (_x22 : p 3 7) (_x15 : ¬ p 2 4) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 6 := Classical.byContradiction (fun t => c4374 h t _x10 _x22 _x15 _x4 _x3 _x2)
  have h1 : ¬ p 1 3 := fun t => c4375 h t _x27 _x10 _x22 _x15 _x4 _x3 _x2
  have h2 : ¬ p 3 6 := fun t => c4376 h t _x27 _x10 _x22 _x15 _x4 _x3 _x2
  have h3 : p 0 6 := Classical.byContradiction (fun t => c4377 h t _x27 _x10 _x22 _x15 _x4 _x3 _x2)
  have h4 : p 2 7 := Classical.byContradiction (fun t => c4379 h t h3 _x2 h2 h1 _x27 h0 _x10 _x15 _x4 _x3)
  have h5 : ¬ p 3 4 := fun t => c1804 h h3 _x4 t _x22 h4 h0
  have h6 : ¬ p 1 7 := fun t => c960 h h3 _x4 _x10 t h4 h0
  have h7 : ¬ p 4 6 := fun t => c1794 h _x4 _x3 _x22 h4 h0 t
  have h8 : p 2 5 := Classical.byContradiction (fun t => c2221 h h6 h1 h5 _x15 t _x27)
  have h9 : p 4 5 := Classical.byContradiction (fun t => c2505 h h6 h1 h2 h7 t _x27)
  exact c1712 h _x4 _x3 _x22 h4 h8 h9
theorem c4381 (_x9 : p 1 3) (_x10 : p 1 4) (_x22 : p 3 7) (_x15 : ¬ p 2 4) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 5 7 := Classical.byContradiction (fun t => c4380 h t _x10 _x22 _x15 _x4 _x3 _x2)
  have h1 : ¬ p 1 5 := fun t => c1260 h _x4 _x3 _x22 h0 t _x10
  have h2 : p 2 6 := Classical.byContradiction (fun t => c4374 h t _x10 _x22 _x15 _x4 _x3 _x2)
  have h3 : ¬ p 5 6 := fun t => c1840 h _x3 _x2 h2 t h0 _x22
  have h4 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h5 : ¬ p 2 7 := fun t => c322 h _x4 _x2 t _x22 _x9 _x10
  have h6 : ¬ p 3 6 := fun t => c202 h _x4 _x2 h2 t _x9 _x10
  have h7 : ¬ p 4 6 := fun t => c204 h _x3 _x2 h2 t _x10 _x9
  have h8 : p 1 7 := Classical.byContradiction (fun t => c2479 h t h1 h3 h7 _x15 h5)
  have h9 : ¬ p 2 3 := fun t => c308 h _x4 _x2 t _x22 h8 _x10
  have h10 : ¬ p 4 5 := fun t => c1236 h _x4 _x3 _x9 h8 h0 t
  have h11 : ¬ p 0 6 := fun t => c4369 h h8 t h6 _x9 h0 _x10 _x22 _x15 _x4 _x3 _x2
  exact c1629 h h11 h4 h10 _x15 h9 h6
theorem c4382 (_x21 : p 3 6) (_x10 : p 1 4) (_x22 : p 3 7) (_x15 : ¬ p 2 4) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 3 := fun t => c4381 h t _x10 _x22 _x15 _x4 _x3 _x2
  have h1 : p 5 7 := Classical.byContradiction (fun t => c4380 h t _x10 _x22 _x15 _x4 _x3 _x2)
  have h2 : ¬ p 1 5 := fun t => c1260 h _x4 _x3 _x22 h1 t _x10
  have h3 : p 2 6 := Classical.byContradiction (fun t => c4374 h t _x10 _x22 _x15 _x4 _x3 _x2)
  have h4 : ¬ p 5 6 := fun t => c1840 h _x3 _x2 h3 t h1 _x22
  have h5 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h6 : ¬ p 1 2 := fun t => c228 h _x4 _x3 _x21 h3 t _x10
  have h7 : ¬ p 4 7 := fun t => c1764 h _x4 _x2 h3 _x21 _x22 t
  have h8 : p 0 7 := Classical.byContradiction (fun t => c901 h t h5 h2 h6 _x15 h7)
  have h9 : ¬ p 3 5 := fun t => c1834 h h8 _x2 h3 _x21 t h1
  have h10 : ¬ p 1 6 := fun t => c1342 h h8 _x4 _x10 t _x21 _x22
  have h11 : p 4 6 := Classical.byContradiction (fun t => c2063 h h0 h6 _x15 t h4 h9)
  have h12 : p 3 4 := Classical.byContradiction (fun t => c2053 h h10 h6 _x15 t h9 h4)
  exact c1766 h h8 _x2 h3 h11 h12 _x22
theorem c4383 (_x13 : p 1 7) (_x6 : ¬ p 0 6) (_x9 : ¬ p 1 3) (_x27 : p 5 7) (_x17 : p 2 6) (_x10 : p 1 4) (_x22 : p 3 7) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h1 : ¬ p 2 3 := fun t => c308 h _x4 _x2 t _x22 _x13 _x10
  have h2 : ¬ p 1 6 := fun t => c636 h _x3 _x2 _x17 t _x13 _x22
  have h3 : ¬ p 2 5 := fun t => c868 h _x4 _x2 t _x27 _x13 _x10
  exact c475 h _x6 h0 h3 h1 _x9 h2
theorem c4384 (_x18 : ¬ p 2 7) (_x7 : p 0 7) (_x13 : ¬ p 1 7) (_x21 : ¬ p 3 6) (_x9 : ¬ p 1 3) (_x26 : ¬ p 5 6) (_x27 : p 5 7) (_x17 : p 2 6) (_x15 : ¬ p 2 4) (_x4 : p 0 4) : False := by
  have h0 : p 4 6 := Classical.byContradiction (fun t => c2317 h _x13 _x9 _x21 t _x15 _x18)
  have h1 : p 2 5 := Classical.byContradiction (fun t => c2389 h _x13 _x9 _x21 _x26 t _x18)
  exact c1930 h _x7 _x4 h0 _x17 h1 _x27
theorem c4385 (_x6 : ¬ p 0 6) (_x10 : p 1 4) (_x22 : p 3 7) (_x15 : ¬ p 2 4) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 3 6 := fun t => c4382 h t _x10 _x22 _x15 _x4 _x3 _x2
  have h1 : ¬ p 1 3 := fun t => c4381 h t _x10 _x22 _x15 _x4 _x3 _x2
  have h2 : p 5 7 := Classical.byContradiction (fun t => c4380 h t _x10 _x22 _x15 _x4 _x3 _x2)
  have h3 : ¬ p 1 5 := fun t => c1260 h _x4 _x3 _x22 h2 t _x10
  have h4 : p 2 6 := Classical.byContradiction (fun t => c4374 h t _x10 _x22 _x15 _x4 _x3 _x2)
  have h5 : ¬ p 5 6 := fun t => c1840 h _x3 _x2 h4 t h2 _x22
  have h6 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h7 : ¬ p 1 7 := fun t => c4383 h t _x6 h1 h2 h4 _x10 _x22 _x4 _x3 _x2
  have h8 : p 0 7 := Classical.byContradiction (fun t => c1423 h t h6 h5 h0 h1 h7)
  have h9 : p 2 7 := Classical.byContradiction (fun t => c4384 h t h8 h7 h0 h1 h5 h2 h4 _x15 _x4)
  have h10 : ¬ p 1 2 := fun t => c348 h _x4 _x3 _x22 h9 t _x10
  have h11 : ¬ p 4 6 := fun t => c1794 h _x4 _x3 _x22 h9 h4 t
  exact c781 h _x6 h6 h3 h10 _x15 h11
theorem c4386 (_x10 : p 1 4) (_x22 : p 3 7) (_x2 : p 0 2) (_x15 : ¬ p 2 4) (_x4 : p 0 4) (_x3 : p 0 3) : False := by
  have h0 : p 2 6 := Classical.byContradiction (fun t => c4374 h t _x10 _x22 _x15 _x4 _x3 _x2)
  have h1 : p 5 7 := Classical.byContradiction (fun t => c4380 h t _x10 _x22 _x15 _x4 _x3 _x2)
  have h2 : ¬ p 5 6 := fun t => c1840 h _x3 _x2 h0 t h1 _x22
  have h3 : ¬ p 1 5 := fun t => c1260 h _x4 _x3 _x22 h1 t _x10
  have h4 : ¬ p 1 3 := fun t => c4381 h t _x10 _x22 _x15 _x4 _x3 _x2
  have h5 : ¬ p 3 6 := fun t => c4382 h t _x10 _x22 _x15 _x4 _x3 _x2
  have h6 : p 0 6 := Classical.byContradiction (fun t => c4385 h t _x10 _x22 _x15 _x4 _x3 _x2)
  have h7 : ¬ p 2 5 := fun t => c1868 h h6 _x3 _x22 h1 t h0
  have h8 : p 4 6 := Classical.byContradiction (fun t => c2121 h h3 h4 h5 t _x15 h7)
  have h9 : ¬ p 4 5 := fun t => c1990 h h6 _x3 _x22 h1 t h8
  have h10 : ¬ p 4 7 := fun t => c1768 h _x3 _x2 h0 h8 t _x22
  have h11 : ¬ p 1 7 := fun t => c1336 h h6 _x3 _x22 t _x10 h8
  exact c2509 h h11 h4 h5 h2 h9 h10
theorem c4387 (_x6 : ¬ p 0 6) (_x9 : p 1 3) (_x27 : ¬ p 5 7) (_x17 : ¬ p 2 6) (_x22 : p 3 7) (_x15 : ¬ p 2 4) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 4 := fun t => c4386 h t _x22 _x2 _x15 _x4 _x3
  have h1 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h2 : p 4 7 := Classical.byContradiction (fun t => c1955 h _x6 h1 _x27 t _x15 _x17)
  have h3 : p 1 5 := Classical.byContradiction (fun t => c783 h _x6 h1 t h0 _x15 _x17)
  have h4 : ¬ p 1 2 := fun t => c292 h _x4 _x2 t _x9 _x22 h2
  have h5 : p 4 5 := Classical.byContradiction (fun t => c789 h _x6 h1 t h0 h4 _x17)
  have h6 : p 1 7 := Classical.byContradiction (fun t => c1041 h _x6 h1 _x27 t h4 _x17)
  exact c1256 h _x4 _x3 _x22 h6 h3 h5
theorem c4388 (_x11 : ¬ p 1 5) (_x18 : ¬ p 2 7) (_x6 : p 0 6) (_x9 : p 1 3) (_x27 : ¬ p 5 7) (_x17 : ¬ p 2 6) (_x10 : ¬ p 1 4) (_x22 : p 3 7) (_x15 : ¬ p 2 4) (_x5 : ¬ p 0 5) (_x4 : p 0 4) : False := by
  have h0 : p 0 1 := Classical.byContradiction (fun t => c807 h _x5 t _x10 _x15 _x18 _x27)
  have h1 : p 4 6 := Classical.byContradiction (fun t => c2459 h _x11 _x10 t _x17 _x18 _x27)
  have h2 : p 0 7 := Classical.byContradiction (fun t => c903 h t _x5 _x11 _x10 _x15 _x18)
  have h3 : ¬ p 4 7 := fun t => c1300 h _x6 h0 _x9 _x22 t h1
  have h4 : ¬ p 1 6 := fun t => c1350 h h2 _x4 h1 t _x9 _x22
  exact c2483 h h4 _x11 _x27 h3 _x15 _x17
theorem c4389 (_x13 : p 1 7) (_x12 : p 1 6) (_x11 : p 1 5) (_x18 : ¬ p 2 7) (_x21 : p 3 6) (_x6 : p 0 6) (_x27 : ¬ p 5 7) (_x10 : ¬ p 1 4) (_x22 : p 3 7) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 2 := fun t => c628 h _x6 _x2 t _x13 _x22 _x21
  have h1 : ¬ p 4 6 := fun t => c1338 h _x4 _x3 _x22 _x13 _x12 t
  have h2 : ¬ p 5 6 := fun t => c1408 h _x6 _x3 _x22 _x13 _x11 t
  exact c2447 h _x10 h0 _x18 _x27 h2 h1
theorem c4390 (_x18 : ¬ p 2 7) (_x21 : p 3 6) (_x9 : p 1 3) (_x27 : ¬ p 5 7) (_x17 : ¬ p 2 6) (_x22 : p 3 7) (_x15 : ¬ p 2 4) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 0 6 := Classical.byContradiction (fun t => c4387 h t _x9 _x27 _x17 _x22 _x15 _x4 _x3 _x2)
  have h1 : ¬ p 1 4 := fun t => c4386 h t _x22 _x2 _x15 _x4 _x3
  have h2 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h3 : p 1 5 := Classical.byContradiction (fun t => c4388 h t _x18 h0 _x9 _x27 _x17 h1 _x22 _x15 h2 _x4)
  have h4 : ¬ p 2 5 := fun t => c430 h h0 _x2 t h3 _x9 _x21
  have h5 : ¬ p 4 5 := fun t => c1158 h h0 _x4 t h3 _x9 _x21
  have h6 : p 1 6 := Classical.byContradiction (fun t => c2455 h t h1 h5 _x27 _x18 _x17)
  have h7 : ¬ p 1 7 := fun t => c4389 h t h6 h3 _x18 _x21 h0 _x27 h1 _x22 _x4 _x3 _x2
  have h8 : p 0 7 := Classical.byContradiction (fun t => c907 h t h2 h4 _x15 h1 h7)
  have h9 : p 5 6 := Classical.byContradiction (fun t => c2449 h h7 h1 _x15 _x17 t _x27)
  exact c1438 h h8 h0 h9 h3 _x9 _x22
theorem c4391 (_x21 : p 3 6) (_x9 : p 1 3) (_x27 : ¬ p 5 7) (_x17 : ¬ p 2 6) (_x22 : p 3 7) (_x15 : ¬ p 2 4) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 0 6 := Classical.byContradiction (fun t => c4387 h t _x9 _x27 _x17 _x22 _x15 _x4 _x3 _x2)
  have h1 : ¬ p 1 4 := fun t => c4386 h t _x22 _x2 _x15 _x4 _x3
  have h2 : p 2 7 := Classical.byContradiction (fun t => c4390 h t _x21 _x9 _x27 _x17 _x22 _x15 _x4 _x3 _x2)
  have h3 : ¬ p 1 6 := fun t => c644 h h0 _x2 h2 _x22 _x9 t
  have h4 : ¬ p 4 6 := fun t => c1772 h _x4 _x2 h2 _x22 _x21 t
  have h5 : ¬ p 1 7 := fun t => c640 h h0 _x2 h2 t _x9 _x21
  have h6 : p 4 5 := Classical.byContradiction (fun t => c2485 h h5 h3 _x17 _x15 t _x27)
  have h7 : p 2 5 := Classical.byContradiction (fun t => c2457 h h5 h1 h4 _x17 t _x27)
  exact c1712 h _x4 _x3 _x22 h2 h7 h6
theorem c4392 (_x13 : p 1 7) (_x11 : p 1 5) (_x18 : ¬ p 2 7) (_x21 : ¬ p 3 6) (_x6 : p 0 6) (_x27 : ¬ p 5 7) (_x17 : ¬ p 2 6) (_x10 : ¬ p 1 4) (_x22 : p 3 7) (_x4 : p 0 4) (_x3 : p 0 3) : False := by
  have h0 : ¬ p 4 5 := fun t => c1256 h _x4 _x3 _x22 _x13 _x11 t
  have h1 : p 1 6 := Classical.byContradiction (fun t => c2455 h t _x10 h0 _x27 _x18 _x17)
  have h2 : p 3 4 := Classical.byContradiction (fun t => c2629 h _x18 _x17 _x21 t h0 _x27)
  exact c1348 h _x6 _x4 h2 _x22 _x13 h1
theorem c4393 (_x18 : ¬ p 2 7) (_x21 : ¬ p 3 6) (_x6 : p 0 6) (_x9 : p 1 3) (_x27 : ¬ p 5 7) (_x17 : ¬ p 2 6) (_x10 : ¬ p 1 4) (_x22 : p 3 7) (_x15 : ¬ p 2 4) (_x5 : ¬ p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) : False := by
  have h0 : p 1 5 := Classical.byContradiction (fun t => c4388 h t _x18 _x6 _x9 _x27 _x17 _x10 _x22 _x15 _x5 _x4)
  have h1 : ¬ p 1 7 := fun t => c4392 h t h0 _x18 _x21 _x6 _x27 _x17 _x10 _x22 _x4 _x3
  have h2 : p 5 6 := Classical.byContradiction (fun t => c2449 h h1 _x10 _x15 _x17 t _x27)
  have h3 : p 3 4 := Classical.byContradiction (fun t => c2329 h h1 _x10 t _x21 _x17 _x18)
  exact c1150 h _x6 _x4 h3 _x9 h0 h2
theorem c4394 (_x11 : ¬ p 1 5) (_x18 : p 2 7) (_x21 : ¬ p 3 6) (_x6 : p 0 6) (_x9 : p 1 3) (_x27 : ¬ p 5 7) (_x17 : ¬ p 2 6) (_x10 : ¬ p 1 4) (_x22 : p 3 7) (_x15 : ¬ p 2 4) (_x4 : p 0 4) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 6 := fun t => c644 h _x6 _x2 _x18 _x22 _x9 t
  have h1 : p 4 7 := Classical.byContradiction (fun t => c2483 h h0 _x11 _x27 t _x15 _x17)
  have h2 : p 3 5 := Classical.byContradiction (fun t => c2131 h _x11 _x10 _x15 _x17 _x21 t)
  have h3 : ¬ p 1 2 := fun t => c292 h _x4 _x2 t _x9 _x22 h1
  have h4 : ¬ p 4 5 := fun t => c1672 h _x4 _x2 _x18 _x22 h2 t
  have h5 : ¬ p 5 6 := fun t => c2008 h _x6 _x4 h1 _x22 h2 t
  have h6 : p 3 4 := Classical.byContradiction (fun t => c2055 h _x11 h3 _x15 t _x21 h5)
  have h7 : p 1 7 := Classical.byContradiction (fun t => c2485 h t h0 _x17 _x15 h4 _x27)
  exact c318 h _x4 _x2 _x18 h7 _x9 h6
theorem c4395 (_x13 : p 1 7) (_x11 : p 1 5) (_x12 : ¬ p 1 6) (_x18 : p 2 7) (_x21 : ¬ p 3 6) (_x10 : ¬ p 1 4) (_x22 : p 3 7) (_x15 : ¬ p 2 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 3 5 := fun t => c560 h _x3 _x2 _x18 _x13 _x11 t
  have h1 : ¬ p 2 5 := fun t => c552 h _x3 _x2 t _x11 _x13 _x22
  exact c2129 h _x12 _x10 _x15 h1 h0 _x21
theorem c4396 (_x9 : p 1 3) (_x27 : ¬ p 5 7) (_x17 : ¬ p 2 6) (_x22 : p 3 7) (_x15 : ¬ p 2 4) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 4 := fun t => c4386 h t _x22 _x2 _x15 _x4 _x3
  have h1 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h2 : p 0 6 := Classical.byContradiction (fun t => c4387 h t _x9 _x27 _x17 _x22 _x15 _x4 _x3 _x2)
  have h3 : ¬ p 3 6 := fun t => c4391 h t _x9 _x27 _x17 _x22 _x15 _x4 _x3 _x2
  have h4 : p 2 7 := Classical.byContradiction (fun t => c4393 h t h3 h2 _x9 _x27 _x17 h0 _x22 _x15 h1 _x4 _x3)
  have h5 : ¬ p 1 6 := fun t => c644 h h2 _x2 h4 _x22 _x9 t
  have h6 : p 1 5 := Classical.byContradiction (fun t => c4394 h t h4 h3 h2 _x9 _x27 _x17 h0 _x22 _x15 _x4 _x2)
  have h7 : ¬ p 1 7 := fun t => c4395 h t h6 h5 h4 h3 h0 _x22 _x15 _x3 _x2
  have h8 : p 5 6 := Classical.byContradiction (fun t => c2449 h h7 h0 _x15 _x17 t _x27)
  have h9 : p 4 5 := Classical.byContradiction (fun t => c2485 h h7 h5 _x17 _x15 t _x27)
  have h10 : ¬ p 0 7 := fun t => c1438 h t h2 h8 h6 _x9 _x22
  have h11 : ¬ p 2 3 := fun t => c422 h h2 _x2 t _x9 h6 h8
  have h12 : ¬ p 3 5 := fun t => c1842 h h2 _x2 h4 _x22 t h8
  have h13 : ¬ p 4 7 := fun t => c1986 h h2 _x3 _x22 t h9 h8
  exact c1745 h h10 h1 h12 h11 _x15 h13
theorem c4397 (_x18 : ¬ p 2 7) (_x11 : p 1 5) (_x25 : p 4 7) (_x9 : ¬ p 1 3) (_x27 : ¬ p 5 7) (_x10 : ¬ p 1 4) (_x22 : p 3 7) (_x15 : ¬ p 2 4) (_x5 : ¬ p 0 5) (_x4 : p 0 4) : False := by
  have h0 : p 3 5 := Classical.byContradiction (fun t => c2235 h _x10 _x9 t _x27 _x18 _x15)
  have h1 : p 0 1 := Classical.byContradiction (fun t => c807 h _x5 t _x10 _x15 _x18 _x27)
  exact c1204 h _x4 h1 _x11 h0 _x22 _x25
theorem c4398 (_x24 : ¬ p 4 6) (_x18 : p 2 7) (_x11 : p 1 5) (_x6 : ¬ p 0 6) (_x9 : ¬ p 1 3) (_x27 : ¬ p 5 7) (_x10 : ¬ p 1 4) (_x5 : ¬ p 0 5) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 1 7 := Classical.byContradiction (fun t => c1497 h _x6 _x5 _x27 t _x10 _x24)
  have h1 : p 3 5 := Classical.byContradiction (fun t => c1169 h _x6 _x5 t _x9 _x10 _x24)
  exact c560 h _x3 _x2 _x18 h0 _x11 h1
theorem c4399 (_x6 : ¬ p 0 6) (_x27 : ¬ p 5 7) (_x17 : ¬ p 2 6) (_x22 : p 3 7) (_x15 : ¬ p 2 4) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 3 := fun t => c4396 h t _x27 _x17 _x22 _x15 _x4 _x3 _x2
  have h1 : ¬ p 1 4 := fun t => c4386 h t _x22 _x2 _x15 _x4 _x3
  have h2 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h3 : p 4 7 := Classical.byContradiction (fun t => c1955 h _x6 h2 _x27 t _x15 _x17)
  have h4 : p 1 5 := Classical.byContradiction (fun t => c783 h _x6 h2 t h1 _x15 _x17)
  have h5 : p 2 7 := Classical.byContradiction (fun t => c4397 h t h4 h3 h0 _x27 h1 _x22 _x15 h2 _x4)
  have h6 : p 4 6 := Classical.byContradiction (fun t => c4398 h t h5 h4 _x6 h0 _x27 h1 h2 _x3 _x2)
  have h7 : ¬ p 3 6 := fun t => c1772 h _x4 _x2 h5 _x22 t h6
  have h8 : p 1 7 := Classical.byContradiction (fun t => c1425 h _x6 h2 _x27 t h0 h7)
  have h9 : p 4 5 := Classical.byContradiction (fun t => c1173 h _x6 h2 t h1 h0 h7)
  exact c1256 h _x4 _x3 _x22 h8 h4 h9
theorem c4400 (_x11 : ¬ p 1 5) (_x21 : p 3 6) (_x20 : p 3 5) (_x18 : ¬ p 2 7) (_x27 : ¬ p 5 7) (_x17 : ¬ p 2 6) (_x10 : ¬ p 1 4) (_x22 : p 3 7) (_x15 : ¬ p 2 4) (_x5 : ¬ p 0 5) (_x4 : p 0 4) : False := by
  have h0 : p 0 1 := Classical.byContradiction (fun t => c807 h _x5 t _x10 _x15 _x18 _x27)
  have h1 : p 4 6 := Classical.byContradiction (fun t => c2459 h _x11 _x10 t _x17 _x18 _x27)
  have h2 : p 0 7 := Classical.byContradiction (fun t => c903 h t _x5 _x11 _x10 _x15 _x18)
  have h3 : ¬ p 1 7 := fun t => c1316 h _x4 h0 t _x22 _x21 h1
  have h4 : ¬ p 5 6 := fun t => c2006 h h2 _x4 h1 t _x20 _x22
  exact c2449 h h3 _x10 _x15 _x17 h4 _x27
theorem c4401 (_x21 : p 3 6) (_x18 : ¬ p 2 7) (_x27 : ¬ p 5 7) (_x17 : ¬ p 2 6) (_x22 : p 3 7) (_x15 : ¬ p 2 4) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 4 := fun t => c4386 h t _x22 _x2 _x15 _x4 _x3
  have h1 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h2 : p 0 1 := Classical.byContradiction (fun t => c807 h h1 t h0 _x15 _x18 _x27)
  have h3 : ¬ p 1 3 := fun t => c4396 h t _x27 _x17 _x22 _x15 _x4 _x3 _x2
  have h4 : p 3 5 := Classical.byContradiction (fun t => c2235 h h0 h3 t _x27 _x18 _x15)
  have h5 : p 0 6 := Classical.byContradiction (fun t => c4399 h t _x27 _x17 _x22 _x15 _x4 _x3 _x2)
  have h6 : p 1 5 := Classical.byContradiction (fun t => c4400 h t _x21 h4 _x18 _x27 _x17 h0 _x22 _x15 h1 _x4)
  have h7 : ¬ p 4 7 := fun t => c4397 h _x18 h6 t h3 _x27 h0 _x22 _x15 h1 _x4
  have h8 : ¬ p 1 2 := fun t => c414 h h5 _x2 t h6 h4 _x21
  have h9 : ¬ p 4 6 := fun t => c1084 h _x4 h2 h6 h4 _x21 t
  have h10 : p 5 6 := Classical.byContradiction (fun t => c2439 h h0 h8 _x17 t _x27 h7)
  have h11 : ¬ p 3 4 := fun t => c1090 h _x4 h2 h6 h10 _x21 t
  have h12 : ¬ p 1 7 := fun t => c1408 h h5 _x3 _x22 t h6 h10
  exact c2309 h h12 h3 h11 h9 _x17 _x18
theorem c4402 (_x18 : ¬ p 2 7) (_x27 : ¬ p 5 7) (_x17 : ¬ p 2 6) (_x22 : p 3 7) (_x15 : ¬ p 2 4) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 3 := fun t => c4396 h t _x27 _x17 _x22 _x15 _x4 _x3 _x2
  have h1 : ¬ p 1 4 := fun t => c4386 h t _x22 _x2 _x15 _x4 _x3
  have h2 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h3 : ¬ p 3 6 := fun t => c4401 h t _x18 _x27 _x17 _x22 _x15 _x4 _x3 _x2
  have h4 : p 4 7 := Classical.byContradiction (fun t => c2315 h h1 h0 h3 _x17 _x18 t)
  have h5 : p 1 5 := Classical.byContradiction (fun t => c2387 h t h0 h3 _x17 _x18 _x27)
  exact c4397 h _x18 h5 h4 h0 _x27 h1 _x22 _x15 h2 _x4
theorem c4403 (_x13 : p 1 7) (_x11 : ¬ p 1 5) (_x21 : p 3 6) (_x27 : ¬ p 5 7) (_x17 : ¬ p 2 6) (_x22 : p 3 7) (_x15 : ¬ p 2 4) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 7 := Classical.byContradiction (fun t => c4402 h t _x27 _x17 _x22 _x15 _x4 _x3 _x2)
  have h1 : ¬ p 4 6 := fun t => c1772 h _x4 _x2 h0 _x22 _x21 t
  have h2 : p 0 6 := Classical.byContradiction (fun t => c4399 h t _x27 _x17 _x22 _x15 _x4 _x3 _x2)
  have h3 : ¬ p 1 4 := fun t => c4386 h t _x22 _x2 _x15 _x4 _x3
  have h4 : ¬ p 1 2 := fun t => c628 h h2 _x2 t _x13 _x22 _x21
  have h5 : ¬ p 1 6 := fun t => c642 h _x3 _x2 h0 _x13 t _x21
  have h6 : p 4 7 := Classical.byContradiction (fun t => c2435 h _x11 h4 _x17 h1 t _x27)
  have h7 : ¬ p 2 3 := fun t => c1810 h h2 _x4 h6 h0 t _x21
  have h8 : ¬ p 3 4 := fun t => c1774 h h2 _x2 h0 h6 t _x21
  have h9 : p 5 6 := Classical.byContradiction (fun t => c2135 h _x11 h3 h8 h7 _x17 t)
  exact c3693 h _x15 _x17 h5 h9 _x27 _x11 _x22 h8 h2 _x4
theorem c4404 (_x13 : ¬ p 1 7) (_x24 : ¬ p 4 6) (_x18 : p 2 7) (_x6 : p 0 6) (_x27 : ¬ p 5 7) (_x17 : ¬ p 2 6) (_x10 : ¬ p 1 4) (_x22 : p 3 7) (_x15 : ¬ p 2 4) (_x3 : p 0 3) : False := by
  have h0 : p 5 6 := Classical.byContradiction (fun t => c2449 h _x13 _x10 _x15 _x17 t _x27)
  have h1 : p 2 5 := Classical.byContradiction (fun t => c2457 h _x13 _x10 _x24 _x17 t _x27)
  exact c1864 h _x6 _x3 _x22 _x18 h1 h0
theorem c4405 (_x21 : p 3 6) (_x27 : ¬ p 5 7) (_x17 : ¬ p 2 6) (_x22 : p 3 7) (_x15 : ¬ p 2 4) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 7 := Classical.byContradiction (fun t => c4402 h t _x27 _x17 _x22 _x15 _x4 _x3 _x2)
  have h1 : p 0 6 := Classical.byContradiction (fun t => c4399 h t _x27 _x17 _x22 _x15 _x4 _x3 _x2)
  have h2 : ¬ p 1 3 := fun t => c4396 h t _x27 _x17 _x22 _x15 _x4 _x3 _x2
  have h3 : ¬ p 1 4 := fun t => c4386 h t _x22 _x2 _x15 _x4 _x3
  have h4 : ¬ p 4 6 := fun t => c1772 h _x4 _x2 h0 _x22 _x21 t
  have h5 : p 1 7 := Classical.byContradiction (fun t => c4404 h t h4 h0 h1 _x27 _x17 h3 _x22 _x15 _x3)
  have h6 : p 1 5 := Classical.byContradiction (fun t => c4403 h h5 t _x21 _x27 _x17 _x22 _x15 _x4 _x3 _x2)
  have h7 : ¬ p 3 5 := fun t => c560 h _x3 _x2 h0 h5 h6 t
  have h8 : ¬ p 5 6 := fun t => c1024 h h1 _x2 h0 h5 h6 t
  exact c2115 h h3 h2 h7 h8 _x17 _x15
theorem c4406 (_x11 : ¬ p 1 5) (_x21 : ¬ p 3 6) (_x18 : p 2 7) (_x9 : ¬ p 1 3) (_x17 : ¬ p 2 6) (_x10 : ¬ p 1 4) (_x22 : p 3 7) (_x15 : ¬ p 2 4) (_x4 : p 0 4) (_x2 : p 0 2) : False := by
  have h0 : p 3 5 := Classical.byContradiction (fun t => c2131 h _x11 _x10 _x15 _x17 _x21 t)
  have h1 : p 4 5 := Classical.byContradiction (fun t => c2117 h _x11 _x9 _x21 _x17 _x15 t)
  exact c1672 h _x4 _x2 _x18 _x22 h0 h1
theorem c4407 (_x13 : p 1 7) (_x11 : p 1 5) (_x18 : p 2 7) (_x6 : p 0 6) (_x9 : ¬ p 1 3) (_x17 : ¬ p 2 6) (_x10 : ¬ p 1 4) (_x15 : ¬ p 2 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 3 5 := fun t => c560 h _x3 _x2 _x18 _x13 _x11 t
  have h1 : ¬ p 5 6 := fun t => c1024 h _x6 _x2 _x18 _x13 _x11 t
  exact c2115 h _x10 _x9 h0 h1 _x17 _x15
theorem c4408 (_x27 : ¬ p 5 7) (_x17 : ¬ p 2 6) (_x22 : p 3 7) (_x15 : ¬ p 2 4) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 4 := fun t => c4386 h t _x22 _x2 _x15 _x4 _x3
  have h1 : ¬ p 1 3 := fun t => c4396 h t _x27 _x17 _x22 _x15 _x4 _x3 _x2
  have h2 : p 0 6 := Classical.byContradiction (fun t => c4399 h t _x27 _x17 _x22 _x15 _x4 _x3 _x2)
  have h3 : p 2 7 := Classical.byContradiction (fun t => c4402 h t _x27 _x17 _x22 _x15 _x4 _x3 _x2)
  have h4 : ¬ p 3 6 := fun t => c4405 h t _x27 _x17 _x22 _x15 _x4 _x3 _x2
  have h5 : p 1 5 := Classical.byContradiction (fun t => c4406 h t h4 h3 h1 _x17 h0 _x22 _x15 _x4 _x2)
  have h6 : ¬ p 1 7 := fun t => c4407 h t h5 h3 h2 h1 _x17 h0 _x15 _x3 _x2
  have h7 : p 5 6 := Classical.byContradiction (fun t => c2449 h h6 h0 _x15 _x17 t _x27)
  have h8 : p 2 5 := Classical.byContradiction (fun t => c2385 h h6 h1 h4 _x17 t _x27)
  exact c1864 h h2 _x3 _x22 h3 h8 h7
theorem c4409 (_x13 : p 1 7) (_x6 : p 0 6) (_x11 : ¬ p 1 5) (_x9 : p 1 3) (_x21 : p 3 6) (_x18 : ¬ p 2 7) (_x27 : p 5 7) (_x17 : ¬ p 2 6) (_x10 : ¬ p 1 4) (_x4 : p 0 4) (_x3 : p 0 3) : False := by
  have h0 : ¬ p 5 6 := fun t => c1396 h _x6 _x3 _x9 _x13 _x27 t
  have h1 : ¬ p 4 7 := fun t => c1354 h _x6 _x4 t _x13 _x9 _x21
  exact c2465 h _x11 _x10 h1 _x18 _x17 h0
theorem c4410 (_x11 : ¬ p 1 5) (_x9 : p 1 3) (_x21 : p 3 6) (_x18 : ¬ p 2 7) (_x27 : p 5 7) (_x17 : ¬ p 2 6) (_x10 : ¬ p 1 4) (_x22 : p 3 7) (_x15 : ¬ p 2 4) (_x5 : ¬ p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) : False := by
  have h0 : p 0 6 := Classical.byContradiction (fun t => c783 h t _x5 _x11 _x10 _x15 _x17)
  have h1 : p 0 7 := Classical.byContradiction (fun t => c903 h t _x5 _x11 _x10 _x15 _x18)
  have h2 : ¬ p 4 5 := fun t => c2000 h h0 _x4 t _x27 _x22 _x21
  have h3 : ¬ p 1 7 := fun t => c4409 h t h0 _x11 _x9 _x21 _x18 _x27 _x17 _x10 _x4 _x3
  have h4 : p 5 6 := Classical.byContradiction (fun t => c2453 h h3 _x10 h2 t _x17 _x18)
  have h5 : p 0 1 := Classical.byContradiction (fun t => c829 h _x5 t h3 _x18 _x15 h2)
  exact c1370 h h1 h5 _x9 _x21 h4 _x27
theorem c4411 (_x6 : ¬ p 0 6) (_x25 : ¬ p 4 7) (_x9 : p 1 3) (_x18 : ¬ p 2 7) (_x27 : p 5 7) (_x17 : ¬ p 2 6) (_x10 : ¬ p 1 4) (_x22 : p 3 7) (_x5 : ¬ p 0 5) (_x4 : p 0 4) : False := by
  have h0 : p 4 5 := Classical.byContradiction (fun t => c1947 h _x6 _x5 t _x25 _x18 _x17)
  have h1 : p 0 1 := Classical.byContradiction (fun t => c919 h _x6 t _x10 _x25 _x18 _x17)
  exact c1188 h _x4 h1 _x9 _x22 _x27 h0
theorem c4412 (_x9 : p 1 3) (_x21 : p 3 6) (_x18 : ¬ p 2 7) (_x17 : ¬ p 2 6) (_x22 : p 3 7) (_x15 : ¬ p 2 4) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 5 7 := Classical.byContradiction (fun t => c4408 h t _x17 _x22 _x15 _x4 _x3 _x2)
  have h1 : ¬ p 1 4 := fun t => c4386 h t _x22 _x2 _x15 _x4 _x3
  have h2 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h3 : p 1 5 := Classical.byContradiction (fun t => c4410 h t _x9 _x21 _x18 h0 _x17 h1 _x22 _x15 h2 _x4 _x3)
  have h4 : ¬ p 4 7 := fun t => c1232 h _x4 _x3 _x9 h3 h0 t
  have h5 : ¬ p 1 2 := fun t => c536 h _x3 _x2 t h3 h0 _x22
  have h6 : p 0 6 := Classical.byContradiction (fun t => c4411 h t h4 _x9 _x18 h0 _x17 h1 _x22 h2 _x4)
  have h7 : ¬ p 2 5 := fun t => c1832 h h6 _x2 t h0 _x22 _x21
  have h8 : ¬ p 0 7 := fun t => c1434 h t h6 _x21 _x9 h3 h0
  exact c905 h h8 h2 h7 h5 h1 h4
theorem c4413 (_x11 : ¬ p 1 5) (_x20 : p 3 5) (_x26 : ¬ p 5 6) (_x21 : p 3 6) (_x18 : ¬ p 2 7) (_x27 : p 5 7) (_x17 : ¬ p 2 6) (_x10 : ¬ p 1 4) (_x15 : ¬ p 2 4) (_x5 : ¬ p 0 5) (_x4 : p 0 4) : False := by
  have h0 : p 0 6 := Classical.byContradiction (fun t => c783 h t _x5 _x11 _x10 _x15 _x17)
  have h1 : p 4 7 := Classical.byContradiction (fun t => c2465 h _x11 _x10 t _x18 _x17 _x26)
  exact c2012 h h0 _x4 h1 _x27 _x20 _x21
theorem c4414 (_x21 : p 3 6) (_x18 : ¬ p 2 7) (_x17 : ¬ p 2 6) (_x22 : p 3 7) (_x15 : ¬ p 2 4) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 5 7 := Classical.byContradiction (fun t => c4408 h t _x17 _x22 _x15 _x4 _x3 _x2)
  have h1 : ¬ p 1 4 := fun t => c4386 h t _x22 _x2 _x15 _x4 _x3
  have h2 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h3 : ¬ p 1 3 := fun t => c4412 h t _x21 _x18 _x17 _x22 _x15 _x4 _x3 _x2
  have h4 : ¬ p 5 6 := fun t => c3620 h _x21 _x18 _x4 h3 t h0
  have h5 : p 0 1 := Classical.byContradiction (fun t => c687 h h2 t h1 _x15 _x17 h4)
  have h6 : p 3 5 := Classical.byContradiction (fun t => c2115 h h1 h3 t h4 _x17 _x15)
  have h7 : p 1 5 := Classical.byContradiction (fun t => c4413 h t h6 h4 _x21 _x18 h0 _x17 h1 _x15 h2 _x4)
  have h8 : ¬ p 0 6 := fun t => c1376 h t h5 h7 h0 _x22 _x21
  have h9 : ¬ p 3 4 := fun t => c1210 h _x4 h5 h7 h0 _x22 t
  have h10 : ¬ p 4 7 := fun t => c1204 h _x4 h5 h7 h6 _x22 t
  have h11 : ¬ p 4 6 := fun t => c1084 h _x4 h5 h7 h6 _x21 t
  have h12 : p 4 5 := Classical.byContradiction (fun t => c1947 h h8 h2 t h10 _x18 _x17)
  have h13 : p 1 7 := Classical.byContradiction (fun t => c2309 h t h3 h9 h11 _x17 _x18)
  exact c1256 h _x4 _x3 _x22 h13 h7 h12
theorem c4415 (_x26 : ¬ p 5 6) (_x20 : p 3 5) (_x11 : ¬ p 1 5) (_x9 : p 1 3) (_x18 : ¬ p 2 7) (_x27 : p 5 7) (_x17 : ¬ p 2 6) (_x10 : ¬ p 1 4) (_x15 : ¬ p 2 4) (_x5 : ¬ p 0 5) (_x4 : p 0 4) : False := by
  have h0 : p 0 1 := Classical.byContradiction (fun t => c687 h _x5 t _x10 _x15 _x17 _x26)
  have h1 : p 4 7 := Classical.byContradiction (fun t => c2465 h _x11 _x10 t _x18 _x17 _x26)
  exact c1184 h _x4 h0 _x9 _x20 _x27 h1
theorem c4416 (_x11 : ¬ p 1 5) (_x9 : p 1 3) (_x21 : ¬ p 3 6) (_x18 : ¬ p 2 7) (_x27 : p 5 7) (_x17 : ¬ p 2 6) (_x10 : ¬ p 1 4) (_x22 : p 3 7) (_x15 : ¬ p 2 4) (_x5 : ¬ p 0 5) (_x4 : p 0 4) (_x2 : p 0 2) : False := by
  have h0 : p 0 6 := Classical.byContradiction (fun t => c783 h t _x5 _x11 _x10 _x15 _x17)
  have h1 : p 0 7 := Classical.byContradiction (fun t => c903 h t _x5 _x11 _x10 _x15 _x18)
  have h2 : p 3 5 := Classical.byContradiction (fun t => c2131 h _x11 _x10 _x15 _x17 _x21 t)
  have h3 : ¬ p 1 6 := fun t => c1430 h h1 h0 t _x9 h2 _x27
  have h4 : p 5 6 := Classical.byContradiction (fun t => c4415 h t h2 _x11 _x9 _x18 _x27 _x17 _x10 _x15 _x5 _x4)
  have h5 : ¬ p 2 3 := fun t => c1828 h h0 _x2 t _x22 _x27 h4
  have h6 : ¬ p 4 7 := fun t => c3393 h t h4 _x27
  exact c2337 h h3 _x10 h6 _x18 h5 _x21
theorem c4417 (_x9 : p 1 3) (_x18 : ¬ p 2 7) (_x17 : ¬ p 2 6) (_x22 : p 3 7) (_x15 : ¬ p 2 4) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 3 6 := fun t => c4414 h t _x18 _x17 _x22 _x15 _x4 _x3 _x2
  have h1 : p 5 7 := Classical.byContradiction (fun t => c4408 h t _x17 _x22 _x15 _x4 _x3 _x2)
  have h2 : ¬ p 1 4 := fun t => c4386 h t _x22 _x2 _x15 _x4 _x3
  have h3 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h4 : p 1 5 := Classical.byContradiction (fun t => c4416 h t _x9 h0 _x18 h1 _x17 h2 _x22 _x15 h3 _x4 _x2)
  have h5 : ¬ p 4 7 := fun t => c1232 h _x4 _x3 _x9 h4 h1 t
  have h6 : p 0 6 := Classical.byContradiction (fun t => c4411 h t h5 _x9 _x18 h1 _x17 h2 _x22 h3 _x4)
  have h7 : ¬ p 1 6 := fun t => c1412 h h6 _x3 _x22 h1 h4 t
  have h8 : p 2 3 := Classical.byContradiction (fun t => c2337 h h7 h2 h5 _x18 t h0)
  have h9 : ¬ p 5 6 := fun t => c422 h h6 _x2 h8 _x9 h4 t
  have h10 : ¬ p 0 1 := fun t => c516 h _x2 t h4 h1 _x22 h8
  exact c687 h h3 h10 h2 _x15 _x17 h9
theorem c4418 (_x18 : ¬ p 2 7) (_x17 : ¬ p 2 6) (_x22 : p 3 7) (_x15 : ¬ p 2 4) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 5 7 := Classical.byContradiction (fun t => c4408 h t _x17 _x22 _x15 _x4 _x3 _x2)
  have h1 : ¬ p 1 4 := fun t => c4386 h t _x22 _x2 _x15 _x4 _x3
  have h2 : ¬ p 3 6 := fun t => c4414 h t _x18 _x17 _x22 _x15 _x4 _x3 _x2
  have h3 : ¬ p 1 3 := fun t => c4417 h t _x18 _x17 _x22 _x15 _x4 _x3 _x2
  have h4 : p 4 7 := Classical.byContradiction (fun t => c2315 h h1 h3 h2 _x17 _x18 t)
  have h5 : ¬ p 5 6 := fun t => c3393 h h4 t h0
  have h6 : p 2 5 := Classical.byContradiction (fun t => c2123 h h1 h3 h2 h5 t _x15)
  have h7 : p 3 5 := Classical.byContradiction (fun t => c2115 h h1 h3 t h5 _x17 _x15)
  exact c1660 h _x4 _x2 h6 h7 _x22 h4
end A5.SixCert
