import A5Cert49
namespace A5.SixCert
variable {p : I → I → Prop} (h : NoHex p)
include h
theorem c10366 (_x26 : ¬ p 5 6) (_x9 : ¬ p 1 3) (_x5 : p 0 5) (_x25 : ¬ p 4 7) (_x17 : p 2 6) (_x2 : p 0 2) (_x24 : ¬ p 4 6) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : p 1 4 := Classical.byContradiction (fun t => c10365 h t _x24)
  have h2 : ¬ p 0 3 := fun t => c10313 h t _x24
  have h3 : p 0 4 := Classical.byContradiction (fun t => c9134 h _x24 _x26 h0 h2 t)
  have h4 : p 2 3 := Classical.byContradiction (fun t => c9040 h h0 t _x26 _x24)
  have h5 : p 1 5 := Classical.byContradiction (fun t => c2515 h t _x9 h0 _x25 _x24 _x26)
  have h6 : ¬ p 3 5 := fun t => c68 h h3 _x2 h4 t h5 h1
  have h7 : p 2 7 := Classical.byContradiction (fun t => c8985 h h0 t h6 _x26 _x24)
  have h8 : p 0 6 := Classical.byContradiction (fun t => c9267 h _x24 h2 t h6 _x25)
  have h9 : p 1 7 := Classical.byContradiction (fun t => c2501 h t _x9 h6 _x26 _x24 _x25)
  exact c1032 h h8 _x5 h5 h9 h7 _x17
theorem c10367 (_x4 : p 0 4) (_x9 : ¬ p 1 3) (_x5 : p 0 5) (_x25 : ¬ p 4 7) (_x17 : p 2 6) (_x2 : p 0 2) (_x24 : ¬ p 4 6) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : p 5 6 := Classical.byContradiction (fun t => c10366 h t _x9 _x5 _x25 _x17 _x2 _x24)
  have h2 : p 1 4 := Classical.byContradiction (fun t => c10365 h t _x24)
  have h3 : ¬ p 1 5 := fun t => c756 h _x4 _x2 _x17 h1 t h2
  have h4 : ¬ p 1 2 := fun t => c760 h _x5 _x4 h2 t _x17 h1
  have h5 : p 3 6 := Classical.byContradiction (fun t => c8917 h _x24 _x9 t _x25 h3)
  have h6 : p 2 5 := Classical.byContradiction (fun t => c9190 h h0 t _x25 h3 _x9)
  have h7 : p 3 4 := Classical.byContradiction (fun t => c9077 h h0 t h3 h4)
  exact c1612 h _x5 _x4 h7 h5 _x17 h6
theorem c10368 (_x12 : p 1 6) (_x21 : p 3 6) (_x11 : p 1 5) (_x4 : ¬ p 0 4) (_x26 : p 5 6) (_x9 : ¬ p 1 3) (_x5 : p 0 5) (_x17 : p 2 6) (_x2 : p 0 2) (_x24 : ¬ p 4 6) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : p 1 4 := Classical.byContradiction (fun t => c10365 h t _x24)
  have h2 : ¬ p 0 3 := fun t => c10313 h t _x24
  have h3 : ¬ p 2 3 := fun t => c428 h _x5 _x2 t _x21 _x12 _x11
  have h4 : ¬ p 4 5 := fun t => c750 h _x5 _x2 _x17 _x12 h1 t
  have h5 : p 1 7 := Classical.byContradiction (fun t => c9091 h h3 t h4 _x9)
  have h6 : p 2 7 := Classical.byContradiction (fun t => c9150 h _x4 h3 h4 t h2)
  have h7 : p 0 1 := Classical.byContradiction (fun t => c8900 h t _x9 h4 h0 _x4)
  exact c1004 h _x5 h7 h5 h6 _x17 _x26
theorem c10369 (_x12 : ¬ p 1 6) (_x4 : ¬ p 0 4) (_x9 : ¬ p 1 3) (_x5 : p 0 5) (_x2 : p 0 2) (_x24 : ¬ p 4 6) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : p 1 4 := Classical.byContradiction (fun t => c10365 h t _x24)
  have h2 : ¬ p 0 3 := fun t => c10313 h t _x24
  have h3 : p 2 7 := Classical.byContradiction (fun t => c9023 h _x24 h0 _x9 _x12 t)
  have h4 : p 4 5 := Classical.byContradiction (fun t => c8914 h _x9 _x12 _x24 h0 t)
  have h5 : p 1 7 := Classical.byContradiction (fun t => c1337 h _x4 h2 h0 t _x12 _x24)
  exact c870 h _x5 _x2 h3 h5 h1 h4
theorem c10370 (_x9 : ¬ p 1 3) (_x5 : p 0 5) (_x25 : ¬ p 4 7) (_x17 : p 2 6) (_x2 : p 0 2) (_x24 : ¬ p 4 6) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : p 1 4 := Classical.byContradiction (fun t => c10365 h t _x24)
  have h2 : ¬ p 0 3 := fun t => c10313 h t _x24
  have h3 : p 5 6 := Classical.byContradiction (fun t => c10366 h t _x9 _x5 _x25 _x17 _x2 _x24)
  have h4 : ¬ p 0 4 := fun t => c10367 h t _x9 _x5 _x25 _x17 _x2 _x24
  have h5 : p 2 5 := Classical.byContradiction (fun t => c9133 h h0 t h2 h4)
  have h6 : p 1 5 := Classical.byContradiction (fun t => c9307 h h4 _x9 t _x25 h2)
  have h7 : p 1 6 := Classical.byContradiction (fun t => c10369 h t h4 _x9 _x5 _x2 _x24)
  have h8 : ¬ p 4 5 := fun t => c750 h _x5 _x2 _x17 h7 h1 t
  have h9 : ¬ p 3 6 := fun t => c10368 h h7 t h6 h4 h3 _x9 _x5 _x17 _x2 _x24
  have h10 : p 0 6 := Classical.byContradiction (fun t => c9268 h _x24 h0 h2 h8 t)
  have h11 : p 1 7 := Classical.byContradiction (fun t => c9361 h h4 h2 h8 t _x9)
  have h12 : p 0 7 := Classical.byContradiction (fun t => c9237 h h9 t h8 h2 _x24)
  exact c1052 h h12 h10 _x17 h5 h6 h11
theorem c10371 (_x26 : ¬ p 5 6) (_x9 : p 1 3) (_x5 : p 0 5) (_x17 : p 2 6) (_x2 : p 0 2) (_x24 : ¬ p 4 6) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : p 1 4 := Classical.byContradiction (fun t => c10365 h t _x24)
  have h2 : ¬ p 0 3 := fun t => c10313 h t _x24
  have h3 : p 0 4 := Classical.byContradiction (fun t => c9134 h _x24 _x26 h0 h2 t)
  have h4 : p 2 3 := Classical.byContradiction (fun t => c9040 h h0 t _x26 _x24)
  have h5 : ¬ p 3 6 := fun t => c202 h h3 _x2 _x17 t _x9 h1
  have h6 : ¬ p 2 5 := fun t => c112 h _x5 h3 h1 _x9 h4 t
  exact c9159 h h5 _x24 h6 h0
theorem c10372 (_x4 : p 0 4) (_x9 : p 1 3) (_x5 : p 0 5) (_x17 : p 2 6) (_x2 : p 0 2) (_x24 : ¬ p 4 6) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : p 5 6 := Classical.byContradiction (fun t => c10371 h t _x9 _x5 _x17 _x2 _x24)
  have h2 : p 1 4 := Classical.byContradiction (fun t => c10365 h t _x24)
  have h3 : ¬ p 1 5 := fun t => c756 h _x4 _x2 _x17 h1 t h2
  have h4 : ¬ p 3 6 := fun t => c202 h _x4 _x2 _x17 t _x9 h2
  have h5 : ¬ p 1 2 := fun t => c760 h _x5 _x4 h2 t _x17 h1
  have h6 : p 2 5 := Classical.byContradiction (fun t => c9159 h h4 _x24 t h0)
  have h7 : p 1 6 := Classical.byContradiction (fun t => c10251 h h4 h1 h3 t h5 _x24)
  exact c748 h _x4 _x2 h6 h1 h7 h2
theorem c10374 (_x12 : p 1 6) (_x5 : p 0 5) (_x25 : ¬ p 4 7) (_x17 : p 2 6) (_x2 : p 0 2) (_x24 : ¬ p 4 6) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : ¬ p 0 3 := fun t => c10313 h t _x24
  have h2 : p 1 3 := Classical.byContradiction (fun t => c10370 h t _x5 _x25 _x17 _x2 _x24)
  have h3 : ¬ p 0 4 := fun t => c10372 h t h2 _x5 _x17 _x2 _x24
  have h4 : p 2 5 := Classical.byContradiction (fun t => c9133 h h0 t h1 h3)
  have h5 : p 5 6 := Classical.byContradiction (fun t => c10371 h t h2 _x5 _x17 _x2 _x24)
  have h6 : p 1 4 := Classical.byContradiction (fun t => c10365 h t _x24)
  have h7 : ¬ p 3 5 := fun t => c438 h _x5 _x2 _x17 _x12 h2 t
  have h8 : ¬ p 2 3 := fun t => c424 h _x5 _x2 t h2 _x12 h5
  have h9 : ¬ p 4 5 := fun t => c750 h _x5 _x2 _x17 _x12 h6 t
  have h10 : p 2 7 := Classical.byContradiction (fun t => c9132 h h3 t h7 h1)
  have h11 : p 0 6 := Classical.byContradiction (fun t => c9267 h _x24 h1 t h7 _x25)
  have h12 : p 0 7 := Classical.byContradiction (fun t => c9061 h h3 h8 h7 t)
  have h13 : ¬ p 1 7 := fun t => c1036 h h11 _x5 h4 h10 t _x12
  have h14 : ¬ p 1 2 := fun t => c1038 h h12 _x5 h5 _x12 t h10
  exact c9250 h h0 h13 h7 h9 h14
theorem c10375 (_x5 : p 0 5) (_x25 : ¬ p 4 7) (_x17 : p 2 6) (_x2 : p 0 2) (_x24 : ¬ p 4 6) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : ¬ p 0 3 := fun t => c10313 h t _x24
  have h2 : p 1 3 := Classical.byContradiction (fun t => c10370 h t _x5 _x25 _x17 _x2 _x24)
  have h3 : p 5 6 := Classical.byContradiction (fun t => c10371 h t h2 _x5 _x17 _x2 _x24)
  have h4 : ¬ p 0 4 := fun t => c10372 h t h2 _x5 _x17 _x2 _x24
  have h5 : ¬ p 1 6 := fun t => c10374 h t _x5 _x25 _x17 _x2 _x24
  have h6 : p 0 1 := Classical.byContradiction (fun t => c1311 h h1 t h5 _x24 _x25 h0)
  have h7 : p 1 7 := Classical.byContradiction (fun t => c1337 h h4 h1 h0 t h5 _x24)
  have h8 : ¬ p 3 5 := fun t => c380 h _x2 h6 h2 t h3 _x17
  have h9 : ¬ p 2 7 := fun t => c1004 h _x5 h6 h7 t _x17 h3
  exact c9132 h h4 h9 h8 h1
theorem c10376 (_x4 : p 0 4) (_x25 : ¬ p 4 7) (_x17 : p 2 6) (_x2 : p 0 2) (_x24 : ¬ p 4 6) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : ¬ p 0 3 := fun t => c10313 h t _x24
  have h2 : ¬ p 0 5 := fun t => c10375 h t _x25 _x17 _x2 _x24
  have h3 : p 3 6 := Classical.byContradiction (fun t => c9363 h t h2 _x24 h1 _x25)
  have h4 : p 2 5 := Classical.byContradiction (fun t => c9122 h t h2 h0 _x25 h1)
  have h5 : p 5 6 := Classical.byContradiction (fun t => c1987 h h2 h1 h0 _x25 _x24 t)
  have h6 : p 1 4 := Classical.byContradiction (fun t => c10365 h t _x24)
  have h7 : ¬ p 1 5 := fun t => c756 h _x4 _x2 _x17 h5 t h6
  have h8 : ¬ p 1 6 := fun t => c748 h _x4 _x2 h4 h5 t h6
  have h9 : ¬ p 3 4 := fun t => c1546 h _x4 _x2 h4 h5 h3 t
  exact c1123 h h2 h1 h9 _x24 h8 h7
theorem c10377 (_x9 : ¬ p 1 3) (_x4 : ¬ p 0 4) (_x21 : p 3 6) (_x14 : p 2 3) (_x26 : p 5 6) (_x5 : ¬ p 0 5) (_x25 : ¬ p 4 7) (_x17 : p 2 6) (_x2 : p 0 2) (_x10 : p 1 4) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : p 1 5 := Classical.byContradiction (fun t => c1283 h _x5 _x4 _x25 h0 _x9 t)
  have h2 : ¬ p 3 4 := fun t => c2136 h h1 _x10 t _x14 _x17 _x26
  have h3 : ¬ p 0 1 := fun t => c396 h _x2 t h1 _x26 _x21 _x14
  exact c8909 h _x5 h3 _x9 h2 _x25
theorem c10378 (_x25 : ¬ p 4 7) (_x17 : p 2 6) (_x2 : p 0 2) (_x24 : ¬ p 4 6) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : p 1 4 := Classical.byContradiction (fun t => c10365 h t _x24)
  have h2 : ¬ p 0 3 := fun t => c10313 h t _x24
  have h3 : ¬ p 0 5 := fun t => c10375 h t _x25 _x17 _x2 _x24
  have h4 : p 5 6 := Classical.byContradiction (fun t => c1987 h h3 h2 h0 _x25 _x24 t)
  have h5 : p 2 5 := Classical.byContradiction (fun t => c9122 h t h3 h0 _x25 h2)
  have h6 : p 2 3 := Classical.byContradiction (fun t => c9069 h h3 t h2 _x25)
  have h7 : p 3 6 := Classical.byContradiction (fun t => c9363 h t h3 _x24 h2 _x25)
  have h8 : ¬ p 0 4 := fun t => c10376 h t _x25 _x17 _x2 _x24
  have h9 : p 1 3 := Classical.byContradiction (fun t => c10377 h t h8 h7 h6 h4 h3 _x25 _x17 _x2 h1)
  have h10 : ¬ p 4 5 := fun t => c2100 h h1 h9 h6 _x17 h4 t
  have h11 : ¬ p 0 1 := fun t => c384 h _x2 t h9 h7 h4 h5
  have h12 : p 0 6 := Classical.byContradiction (fun t => c9268 h _x24 h0 h2 h10 t)
  have h13 : p 1 5 := Classical.byContradiction (fun t => c1207 h h2 h11 t h10 _x25 h0)
  exact c430 h h12 _x2 h5 h13 h9 h7
theorem c10379 (_x21 : p 3 6) (_x26 : ¬ p 5 6) (_x5 : p 0 5) (_x17 : p 2 6) (_x2 : p 0 2) (_x24 : ¬ p 4 6) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : ¬ p 1 3 := fun t => c10371 h _x26 t _x5 _x17 _x2 _x24
  have h2 : p 2 3 := Classical.byContradiction (fun t => c9040 h h0 t _x26 _x24)
  have h3 : ¬ p 0 3 := fun t => c10313 h t _x24
  have h4 : p 0 4 := Classical.byContradiction (fun t => c9134 h _x24 _x26 h0 h3 t)
  have h5 : p 4 7 := Classical.byContradiction (fun t => c10378 h t _x17 _x2 _x24)
  have h6 : p 1 4 := Classical.byContradiction (fun t => c10365 h t _x24)
  have h7 : ¬ p 1 6 := fun t => c188 h h4 _x2 h2 _x21 t h6
  have h8 : p 2 7 := Classical.byContradiction (fun t => c9023 h _x24 h0 h1 h7 t)
  have h9 : p 0 1 := Classical.byContradiction (fun t => c9340 h t _x26 h3 h0 h7)
  have h10 : p 4 5 := Classical.byContradiction (fun t => c8914 h h1 h7 _x24 h0 t)
  have h11 : p 0 7 := Classical.byContradiction (fun t => c9351 h _x26 h1 h3 h7 t)
  have h12 : ¬ p 0 6 := fun t => c1810 h t h4 h5 h8 h2 _x21
  have h13 : ¬ p 3 5 := fun t => c2632 h h8 _x17 _x21 t h10 h5
  have h14 : ¬ p 1 5 := fun t => c874 h _x5 _x2 h8 h5 h6 t
  have h15 : ¬ p 2 5 := fun t => c814 h _x5 h9 h6 h5 h8 t
  exact c8012 h h15 h11 h4 h6 h14 h7 h13 h3 h12
theorem c10380 (_x26 : ¬ p 5 6) (_x5 : p 0 5) (_x17 : p 2 6) (_x2 : p 0 2) (_x24 : ¬ p 4 6) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : p 4 7 := Classical.byContradiction (fun t => c10378 h t _x17 _x2 _x24)
  have h2 : p 1 4 := Classical.byContradiction (fun t => c10365 h t _x24)
  have h3 : ¬ p 0 3 := fun t => c10313 h t _x24
  have h4 : p 0 4 := Classical.byContradiction (fun t => c9134 h _x24 _x26 h0 h3 t)
  have h5 : ¬ p 1 3 := fun t => c10371 h _x26 t _x5 _x17 _x2 _x24
  have h6 : ¬ p 3 6 := fun t => c10379 h t _x26 _x5 _x17 _x2 _x24
  have h7 : p 2 5 := Classical.byContradiction (fun t => c9159 h h6 _x24 t h0)
  have h8 : ¬ p 1 6 := fun t => c764 h _x5 h4 h2 t _x17 h7
  have h9 : p 2 7 := Classical.byContradiction (fun t => c9023 h _x24 h0 h5 h8 t)
  have h10 : p 0 1 := Classical.byContradiction (fun t => c9340 h t _x26 h3 h0 h8)
  exact c814 h _x5 h10 h2 h1 h9 h7
theorem c10381 (_x4 : p 0 4) (_x9 : ¬ p 1 3) (_x5 : p 0 5) (_x17 : p 2 6) (_x2 : p 0 2) (_x24 : ¬ p 4 6) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : p 5 6 := Classical.byContradiction (fun t => c10380 h t _x5 _x17 _x2 _x24)
  have h2 : p 4 7 := Classical.byContradiction (fun t => c10378 h t _x17 _x2 _x24)
  have h3 : p 1 4 := Classical.byContradiction (fun t => c10365 h t _x24)
  have h4 : ¬ p 1 2 := fun t => c760 h _x5 _x4 h3 t _x17 h1
  have h5 : ¬ p 2 7 := fun t => c1938 h _x5 _x4 h2 t _x17 h1
  have h6 : p 4 5 := Classical.byContradiction (fun t => c8912 h h0 t _x9 h4)
  have h7 : p 1 6 := Classical.byContradiction (fun t => c9023 h _x24 h0 _x9 t h5)
  exact c750 h _x5 _x2 _x17 h7 h3 h6
theorem c10382 (_x9 : ¬ p 1 3) (_x5 : p 0 5) (_x17 : p 2 6) (_x2 : p 0 2) (_x24 : ¬ p 4 6) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : p 5 6 := Classical.byContradiction (fun t => c10380 h t _x5 _x17 _x2 _x24)
  have h2 : p 4 7 := Classical.byContradiction (fun t => c10378 h t _x17 _x2 _x24)
  have h3 : p 1 4 := Classical.byContradiction (fun t => c10365 h t _x24)
  have h4 : ¬ p 0 3 := fun t => c10313 h t _x24
  have h5 : ¬ p 0 4 := fun t => c10381 h t _x9 _x5 _x17 _x2 _x24
  have h6 : p 2 5 := Classical.byContradiction (fun t => c9133 h h0 t h4 h5)
  have h7 : p 1 6 := Classical.byContradiction (fun t => c10369 h t h5 _x9 _x5 _x2 _x24)
  have h8 : ¬ p 4 5 := fun t => c750 h _x5 _x2 _x17 h7 h3 t
  have h9 : ¬ p 2 7 := fun t => c2464 h h7 h3 h2 t h6 h1
  have h10 : p 0 6 := Classical.byContradiction (fun t => c9268 h _x24 h0 h4 h8 t)
  have h11 : p 0 1 := Classical.byContradiction (fun t => c8900 h t _x9 h8 h0 h5)
  have h12 : p 3 5 := Classical.byContradiction (fun t => c9132 h h5 h9 t h4)
  have h13 : p 1 5 := Classical.byContradiction (fun t => c8997 h h0 _x9 h8 t h9)
  have h14 : p 2 3 := Classical.byContradiction (fun t => c9150 h h5 t h8 h9 h4)
  exact c390 h h10 h11 h13 h12 h14 _x17
theorem c10383 (_x21 : p 3 6) (_x16 : p 2 5) (_x4 : ¬ p 0 4) (_x9 : p 1 3) (_x26 : p 5 6) (_x5 : p 0 5) (_x25 : p 4 7) (_x17 : p 2 6) (_x2 : p 0 2) (_x10 : p 1 4) : False := by
  have h0 : ¬ p 2 7 := fun t => c2316 h _x10 _x9 _x21 _x17 t _x25
  have h1 : ¬ p 1 2 := fun t => c412 h _x5 _x2 t _x9 _x21 _x26
  have h2 : ¬ p 0 1 := fun t => c382 h _x5 t _x9 _x21 _x17 _x16
  have h3 : ¬ p 4 5 := fun t => c2120 h _x10 _x9 _x21 _x17 _x16 t
  exact c9337 h h2 h1 _x4 h0 h3
theorem c10384 (_x12 : p 1 6) (_x5 : p 0 5) (_x17 : p 2 6) (_x2 : p 0 2) (_x24 : ¬ p 4 6) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : ¬ p 0 3 := fun t => c10313 h t _x24
  have h2 : p 1 3 := Classical.byContradiction (fun t => c10382 h t _x5 _x17 _x2 _x24)
  have h3 : ¬ p 0 4 := fun t => c10372 h t h2 _x5 _x17 _x2 _x24
  have h4 : p 2 5 := Classical.byContradiction (fun t => c9133 h h0 t h1 h3)
  have h5 : p 5 6 := Classical.byContradiction (fun t => c10380 h t _x5 _x17 _x2 _x24)
  have h6 : p 4 7 := Classical.byContradiction (fun t => c10378 h t _x17 _x2 _x24)
  have h7 : p 1 4 := Classical.byContradiction (fun t => c10365 h t _x24)
  have h8 : ¬ p 3 5 := fun t => c438 h _x5 _x2 _x17 _x12 h2 t
  have h9 : ¬ p 2 7 := fun t => c2464 h _x12 h7 h6 t h4 h5
  exact c9132 h h3 h9 h8 h1
theorem c10385 (_x5 : p 0 5) (_x17 : p 2 6) (_x2 : p 0 2) (_x24 : ¬ p 4 6) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : p 4 7 := Classical.byContradiction (fun t => c10378 h t _x17 _x2 _x24)
  have h2 : p 1 4 := Classical.byContradiction (fun t => c10365 h t _x24)
  have h3 : ¬ p 0 3 := fun t => c10313 h t _x24
  have h4 : p 5 6 := Classical.byContradiction (fun t => c10380 h t _x5 _x17 _x2 _x24)
  have h5 : p 1 3 := Classical.byContradiction (fun t => c10382 h t _x5 _x17 _x2 _x24)
  have h6 : ¬ p 0 4 := fun t => c10372 h t h5 _x5 _x17 _x2 _x24
  have h7 : p 2 5 := Classical.byContradiction (fun t => c9133 h h0 t h3 h6)
  have h8 : ¬ p 3 6 := fun t => c10383 h t h7 h6 h5 h4 _x5 h1 _x17 _x2 h2
  have h9 : ¬ p 1 6 := fun t => c10384 h t _x5 _x17 _x2 _x24
  have h10 : p 1 7 := Classical.byContradiction (fun t => c1337 h h6 h3 h0 t h9 _x24)
  have h11 : p 1 2 := Classical.byContradiction (fun t => c9154 h h6 t h9 h3 h8)
  have h12 : ¬ p 4 5 := fun t => c850 h _x5 _x2 h11 h10 h1 t
  have h13 : ¬ p 0 7 := fun t => c1040 h t _x5 h4 _x17 h11 h10
  exact c9237 h h8 h13 h12 h3 _x24
theorem c10386 (_x21 : p 3 6) (_x9 : ¬ p 1 3) (_x26 : ¬ p 5 6) (_x17 : p 2 6) (_x2 : p 0 2) (_x24 : ¬ p 4 6) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : ¬ p 0 5 := fun t => c10385 h t _x17 _x2 _x24
  have h2 : ¬ p 0 3 := fun t => c10313 h t _x24
  have h3 : p 2 3 := Classical.byContradiction (fun t => c9067 h _x24 _x26 h2 h1 t)
  have h4 : p 0 4 := Classical.byContradiction (fun t => c9134 h _x24 _x26 h0 h2 t)
  have h5 : p 4 7 := Classical.byContradiction (fun t => c10378 h t _x17 _x2 _x24)
  have h6 : p 1 4 := Classical.byContradiction (fun t => c10365 h t _x24)
  have h7 : ¬ p 1 6 := fun t => c188 h h4 _x2 h3 _x21 t h6
  have h8 : p 2 7 := Classical.byContradiction (fun t => c9023 h _x24 h0 _x9 h7 t)
  have h9 : p 0 6 := Classical.byContradiction (fun t => c9254 h h1 h0 _x9 t h7)
  exact c1810 h h9 h4 h5 h8 h3 _x21
theorem c10387 (_x12 : p 1 6) (_x21 : ¬ p 3 6) (_x9 : ¬ p 1 3) (_x4 : p 0 4) (_x26 : ¬ p 5 6) (_x5 : ¬ p 0 5) (_x25 : p 4 7) (_x17 : p 2 6) (_x2 : p 0 2) (_x10 : p 1 4) : False := by
  have h0 : ¬ p 1 7 := fun t => c948 h _x4 _x2 _x17 _x12 t _x25
  have h1 : ¬ p 0 7 := fun t => c946 h t _x2 _x17 _x12 _x10 _x25
  exact c1423 h h1 _x5 _x26 _x21 _x9 h0
theorem c10388 (_x9 : ¬ p 1 3) (_x26 : ¬ p 5 6) (_x17 : p 2 6) (_x2 : p 0 2) (_x24 : ¬ p 4 6) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : ¬ p 0 3 := fun t => c10313 h t _x24
  have h2 : p 0 4 := Classical.byContradiction (fun t => c9134 h _x24 _x26 h0 h1 t)
  have h3 : ¬ p 0 5 := fun t => c10385 h t _x17 _x2 _x24
  have h4 : p 4 7 := Classical.byContradiction (fun t => c10378 h t _x17 _x2 _x24)
  have h5 : p 1 4 := Classical.byContradiction (fun t => c10365 h t _x24)
  have h6 : ¬ p 3 6 := fun t => c10386 h t _x9 _x26 _x17 _x2 _x24
  have h7 : ¬ p 1 6 := fun t => c10387 h t h6 _x9 h2 _x26 h3 h4 _x17 _x2 h5
  have h8 : p 2 7 := Classical.byContradiction (fun t => c9023 h _x24 h0 _x9 h7 t)
  have h9 : p 1 7 := Classical.byContradiction (fun t => c1409 h h3 h1 h0 t h7 _x26)
  have h10 : p 0 6 := Classical.byContradiction (fun t => c9254 h h3 h0 _x9 t h7)
  exact c960 h h10 h2 h5 h9 h8 _x17
theorem c10389 (_x26 : ¬ p 5 6) (_x17 : p 2 6) (_x2 : p 0 2) (_x24 : ¬ p 4 6) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : ¬ p 0 5 := fun t => c10385 h t _x17 _x2 _x24
  have h2 : p 4 7 := Classical.byContradiction (fun t => c10378 h t _x17 _x2 _x24)
  have h3 : p 1 4 := Classical.byContradiction (fun t => c10365 h t _x24)
  have h4 : ¬ p 0 3 := fun t => c10313 h t _x24
  have h5 : p 0 4 := Classical.byContradiction (fun t => c9134 h _x24 _x26 h0 h4 t)
  have h6 : p 2 3 := Classical.byContradiction (fun t => c9067 h _x24 _x26 h4 h1 t)
  have h7 : p 1 3 := Classical.byContradiction (fun t => c10388 h t _x26 _x17 _x2 _x24)
  have h8 : ¬ p 0 6 := fun t => c232 h t h5 h3 h7 h6 _x17
  have h9 : ¬ p 3 6 := fun t => c202 h h5 _x2 _x17 t h7 h3
  have h10 : ¬ p 1 7 := fun t => c304 h h5 _x2 h6 h7 t h2
  have h11 : p 2 7 := Classical.byContradiction (fun t => c9096 h _x24 t h8 h1)
  have h12 : p 4 5 := Classical.byContradiction (fun t => c9268 h _x24 h0 h4 t h8)
  have h13 : p 1 5 := Classical.byContradiction (fun t => c1415 h h8 h1 t h10 h0 h9)
  exact c2218 h h13 h7 h6 h11 h2 h12
theorem c10390 (_x12 : p 1 6) (_x21 : p 3 6) (_x4 : p 0 4) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x5 : ¬ p 0 5) (_x25 : p 4 7) (_x17 : p 2 6) (_x2 : p 0 2) (_x10 : p 1 4) : False := by
  have h0 : ¬ p 2 5 := fun t => c748 h _x4 _x2 t _x26 _x12 _x10
  have h1 : ¬ p 1 7 := fun t => c948 h _x4 _x2 _x17 _x12 t _x25
  have h2 : ¬ p 2 3 := fun t => c188 h _x4 _x2 t _x21 _x12 _x10
  have h3 : ¬ p 0 7 := fun t => c946 h t _x2 _x17 _x12 _x10 _x25
  exact c595 h h3 _x5 h0 h2 _x9 h1
theorem c10391 (_x12 : ¬ p 1 6) (_x9 : ¬ p 1 3) (_x17 : p 2 6) (_x2 : p 0 2) (_x24 : ¬ p 4 6) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : p 5 6 := Classical.byContradiction (fun t => c10389 h t _x17 _x2 _x24)
  have h2 : ¬ p 0 5 := fun t => c10385 h t _x17 _x2 _x24
  have h3 : p 4 7 := Classical.byContradiction (fun t => c10378 h t _x17 _x2 _x24)
  have h4 : p 2 7 := Classical.byContradiction (fun t => c9023 h _x24 h0 _x9 _x12 t)
  have h5 : p 4 5 := Classical.byContradiction (fun t => c8914 h _x9 _x12 _x24 h0 t)
  have h6 : p 0 6 := Classical.byContradiction (fun t => c9254 h h2 h0 _x9 t _x12)
  exact c1914 h h6 _x2 h4 h3 h5 h1
theorem c10392 (_x4 : p 0 4) (_x9 : ¬ p 1 3) (_x17 : p 2 6) (_x2 : p 0 2) (_x24 : ¬ p 4 6) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : p 1 6 := Classical.byContradiction (fun t => c10391 h t _x9 _x17 _x2 _x24)
  have h2 : p 5 6 := Classical.byContradiction (fun t => c10389 h t _x17 _x2 _x24)
  have h3 : ¬ p 0 5 := fun t => c10385 h t _x17 _x2 _x24
  have h4 : p 4 7 := Classical.byContradiction (fun t => c10378 h t _x17 _x2 _x24)
  have h5 : p 1 4 := Classical.byContradiction (fun t => c10365 h t _x24)
  have h6 : ¬ p 2 5 := fun t => c748 h _x4 _x2 t h2 h1 h5
  have h7 : ¬ p 3 6 := fun t => c10390 h h1 t _x4 _x9 h2 h3 h4 _x17 _x2 h5
  exact c9159 h h7 _x24 h6 h0
theorem c10393 (_x9 : ¬ p 1 3) (_x17 : p 2 6) (_x2 : p 0 2) (_x24 : ¬ p 4 6) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : p 5 6 := Classical.byContradiction (fun t => c10389 h t _x17 _x2 _x24)
  have h2 : ¬ p 0 5 := fun t => c10385 h t _x17 _x2 _x24
  have h3 : p 4 7 := Classical.byContradiction (fun t => c10378 h t _x17 _x2 _x24)
  have h4 : p 1 4 := Classical.byContradiction (fun t => c10365 h t _x24)
  have h5 : ¬ p 0 3 := fun t => c10313 h t _x24
  have h6 : p 1 6 := Classical.byContradiction (fun t => c10391 h t _x9 _x17 _x2 _x24)
  have h7 : ¬ p 0 7 := fun t => c946 h t _x2 _x17 h6 h4 h3
  have h8 : ¬ p 0 4 := fun t => c10392 h t _x9 _x17 _x2 _x24
  have h9 : p 1 2 := Classical.byContradiction (fun t => c9411 h h0 h8 _x9 t h7)
  have h10 : p 3 6 := Classical.byContradiction (fun t => c9031 h t h8 _x24 h2 h0)
  have h11 : p 2 5 := Classical.byContradiction (fun t => c9133 h h0 t h5 h8)
  have h12 : p 2 3 := Classical.byContradiction (fun t => c9062 h t h8 h0 h2)
  have h13 : ¬ p 4 5 := fun t => c2052 h h4 h9 h12 h10 h1 t
  have h14 : ¬ p 2 7 := fun t => c2464 h h6 h4 h3 t h11 h1
  exact c9037 h h0 h2 h14 h5 h13
theorem c10394 (_x4 : p 0 4) (_x17 : p 2 6) (_x2 : p 0 2) (_x24 : ¬ p 4 6) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : p 1 3 := Classical.byContradiction (fun t => c10393 h t _x17 _x2 _x24)
  have h2 : p 5 6 := Classical.byContradiction (fun t => c10389 h t _x17 _x2 _x24)
  have h3 : ¬ p 0 5 := fun t => c10385 h t _x17 _x2 _x24
  have h4 : p 4 7 := Classical.byContradiction (fun t => c10378 h t _x17 _x2 _x24)
  have h5 : p 1 4 := Classical.byContradiction (fun t => c10365 h t _x24)
  have h6 : ¬ p 0 3 := fun t => c10313 h t _x24
  have h7 : ¬ p 1 5 := fun t => c756 h _x4 _x2 _x17 h2 t h5
  have h8 : ¬ p 3 6 := fun t => c202 h _x4 _x2 _x17 t h1 h5
  have h9 : p 2 5 := Classical.byContradiction (fun t => c9159 h h8 _x24 t h0)
  have h10 : ¬ p 1 6 := fun t => c748 h _x4 _x2 h9 h2 t h5
  have h11 : ¬ p 3 5 := fun t => c82 h _x4 _x2 h9 t h1 h5
  have h12 : p 1 7 := Classical.byContradiction (fun t => c9362 h t h8 h10 h3 h6)
  have h13 : p 2 3 := Classical.byContradiction (fun t => c9389 h t h10 h7 _x24 h11)
  exact c304 h _x4 _x2 h13 h1 h12 h4
theorem c10395 (_x17 : p 2 6) (_x2 : p 0 2) (_x24 : ¬ p 4 6) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : p 1 4 := Classical.byContradiction (fun t => c10365 h t _x24)
  have h2 : ¬ p 0 3 := fun t => c10313 h t _x24
  have h3 : p 4 7 := Classical.byContradiction (fun t => c10378 h t _x17 _x2 _x24)
  have h4 : ¬ p 0 5 := fun t => c10385 h t _x17 _x2 _x24
  have h5 : p 1 3 := Classical.byContradiction (fun t => c10393 h t _x17 _x2 _x24)
  have h6 : ¬ p 0 4 := fun t => c10394 h t _x17 _x2 _x24
  have h7 : p 3 6 := Classical.byContradiction (fun t => c9031 h t h6 _x24 h4 h0)
  have h8 : p 2 5 := Classical.byContradiction (fun t => c9133 h h0 t h2 h6)
  have h9 : ¬ p 2 7 := fun t => c2316 h h1 h5 h7 _x17 t h3
  have h10 : ¬ p 4 5 := fun t => c2120 h h1 h5 h7 _x17 h8 t
  exact c9037 h h0 h4 h9 h2 h10
theorem c10396 (_x26 : ¬ p 5 6) (_x9 : ¬ p 1 3) (_x25 : ¬ p 4 7) (_x2 : p 0 2) (_x24 : ¬ p 4 6) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : ¬ p 2 6 := fun t => c10395 h t _x2 _x24
  have h2 : p 1 6 := Classical.byContradiction (fun t => c9038 h h0 _x25 h1 t _x9)
  have h3 : ¬ p 0 3 := fun t => c10313 h t _x24
  have h4 : p 0 6 := Classical.byContradiction (fun t => c9035 h h0 _x25 h1 h3 t)
  have h5 : p 2 3 := Classical.byContradiction (fun t => c9040 h h0 t _x26 _x24)
  have h6 : p 3 5 := Classical.byContradiction (fun t => c9032 h h0 _x25 h1 _x26 t)
  have h7 : p 1 5 := Classical.byContradiction (fun t => c2515 h t _x9 h0 _x25 _x24 _x26)
  exact c426 h h4 _x2 h5 h6 h7 h2
theorem c10397 (_x4 : p 0 4) (_x26 : p 5 6) (_x8 : p 1 2) (_x12 : p 1 6) (_x6 : p 0 6) (_x2 : p 0 2) (_x24 : ¬ p 4 6) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : ¬ p 2 6 := fun t => c10395 h t _x2 _x24
  have h2 : p 1 4 := Classical.byContradiction (fun t => c10365 h t _x24)
  have h3 : ¬ p 4 5 := fun t => c722 h _x6 _x2 _x8 h2 t _x26
  have h4 : p 2 3 := Classical.byContradiction (fun t => c8933 h h3 h1 _x24 h0 t)
  have h5 : ¬ p 2 5 := fun t => c758 h _x6 _x4 h2 _x8 t _x26
  have h6 : p 3 6 := Classical.byContradiction (fun t => c9159 h t _x24 h5 h0)
  exact c188 h _x4 _x2 h4 h6 _x12 h2
theorem c10398 (_x9 : ¬ p 1 3) (_x5 : p 0 5) (_x25 : ¬ p 4 7) (_x2 : p 0 2) (_x24 : ¬ p 4 6) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : ¬ p 0 3 := fun t => c10313 h t _x24
  have h2 : ¬ p 2 6 := fun t => c10395 h t _x2 _x24
  have h3 : p 0 6 := Classical.byContradiction (fun t => c9035 h h0 _x25 h2 h1 t)
  have h4 : p 1 4 := Classical.byContradiction (fun t => c10365 h t _x24)
  have h5 : p 1 6 := Classical.byContradiction (fun t => c9038 h h0 _x25 h2 t _x9)
  have h6 : p 1 2 := Classical.byContradiction (fun t => c2295 h _x9 t h2 _x24 _x25 h0)
  have h7 : p 5 6 := Classical.byContradiction (fun t => c10396 h t _x9 _x25 _x2 _x24)
  have h8 : ¬ p 4 5 := fun t => c722 h h3 _x2 h6 h4 t h7
  have h9 : p 2 3 := Classical.byContradiction (fun t => c8933 h h8 h2 _x24 h0 t)
  have h10 : ¬ p 0 4 := fun t => c10397 h t h7 h6 h5 h3 _x2 _x24
  have h11 : p 0 1 := Classical.byContradiction (fun t => c8900 h t _x9 h8 h0 h10)
  have h12 : p 3 6 := Classical.byContradiction (fun t => c8935 h t h2 h0 h8)
  exact c364 h _x5 h11 h6 h9 h12 h7
theorem c10399 (_x26 : ¬ p 5 6) (_x5 : p 0 5) (_x25 : ¬ p 4 7) (_x2 : p 0 2) (_x24 : ¬ p 4 6) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : p 1 3 := Classical.byContradiction (fun t => c10398 h t _x5 _x25 _x2 _x24)
  have h2 : ¬ p 0 3 := fun t => c10313 h t _x24
  have h3 : ¬ p 2 6 := fun t => c10395 h t _x2 _x24
  have h4 : p 0 6 := Classical.byContradiction (fun t => c9035 h h0 _x25 h3 h2 t)
  have h5 : p 1 4 := Classical.byContradiction (fun t => c10365 h t _x24)
  have h6 : p 0 4 := Classical.byContradiction (fun t => c9134 h _x24 _x26 h0 h2 t)
  have h7 : p 2 3 := Classical.byContradiction (fun t => c9040 h h0 t _x26 _x24)
  have h8 : p 3 4 := Classical.byContradiction (fun t => c8934 h h0 t h3 _x26)
  have h9 : p 3 5 := Classical.byContradiction (fun t => c9032 h h0 _x25 h3 _x26 t)
  have h10 : ¬ p 2 5 := fun t => c112 h _x5 h6 h5 h1 h7 t
  have h11 : ¬ p 1 6 := fun t => c186 h h4 _x2 h7 h8 h5 t
  have h12 : ¬ p 1 2 := fun t => c110 h _x5 h6 h5 t h7 h9
  exact c9171 h h12 _x24 _x25 h11 h10
theorem c10400 (_x4 : p 0 4) (_x26 : p 5 6) (_x9 : p 1 3) (_x5 : p 0 5) (_x6 : p 0 6) (_x25 : ¬ p 4 7) (_x17 : ¬ p 2 6) (_x10 : p 1 4) : False := by
  have h0 : ¬ p 3 6 := fun t => c1144 h _x5 _x4 _x10 _x9 t _x26
  have h1 : ¬ p 3 5 := fun t => c1142 h _x6 _x4 _x10 _x9 t _x26
  exact c8936 h h0 h1 _x25 _x17
theorem c10401 (_x21 : p 3 6) (_x16 : p 2 5) (_x26 : p 5 6) (_x9 : p 1 3) (_x5 : p 0 5) (_x25 : ¬ p 4 7) (_x2 : p 0 2) (_x3 : ¬ p 0 3) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : ¬ p 1 2 := fun t => c412 h _x5 _x2 t _x9 _x21 _x26
  have h2 : ¬ p 0 1 := fun t => c384 h _x2 t _x9 _x21 _x26 _x16
  exact c9121 h h1 h0 h2 _x25 _x3
theorem c10402 (_x5 : p 0 5) (_x25 : ¬ p 4 7) (_x2 : p 0 2) (_x24 : ¬ p 4 6) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : ¬ p 0 3 := fun t => c10313 h t _x24
  have h2 : ¬ p 2 6 := fun t => c10395 h t _x2 _x24
  have h3 : p 0 6 := Classical.byContradiction (fun t => c9035 h h0 _x25 h2 h1 t)
  have h4 : p 1 4 := Classical.byContradiction (fun t => c10365 h t _x24)
  have h5 : p 1 3 := Classical.byContradiction (fun t => c10398 h t _x5 _x25 _x2 _x24)
  have h6 : p 5 6 := Classical.byContradiction (fun t => c10399 h t _x5 _x25 _x2 _x24)
  have h7 : ¬ p 0 4 := fun t => c10400 h t h6 h5 _x5 h3 _x25 h2 h4
  have h8 : p 2 7 := Classical.byContradiction (fun t => c1793 h h7 h1 h0 t h2 _x24)
  have h9 : p 2 5 := Classical.byContradiction (fun t => c9133 h h0 t h1 h7)
  have h10 : ¬ p 3 6 := fun t => c10401 h t h9 h6 h5 _x5 _x25 _x2 h1
  have h11 : p 4 5 := Classical.byContradiction (fun t => c8935 h h10 h2 h0 t)
  have h12 : ¬ p 1 7 := fun t => c870 h _x5 _x2 h8 t h4 h11
  have h13 : ¬ p 1 6 := fun t => c746 h h3 _x2 h9 h11 h4 t
  have h14 : ¬ p 2 3 := fun t => c62 h _x5 _x2 t h5 h4 h11
  exact c9029 h h12 h14 h13 _x24 h0
theorem c10403 (_x9 : ¬ p 1 3) (_x21 : p 3 6) (_x14 : p 2 3) (_x26 : p 5 6) (_x5 : ¬ p 0 5) (_x6 : p 0 6) (_x25 : ¬ p 4 7) (_x17 : ¬ p 2 6) (_x2 : p 0 2) (_x10 : p 1 4) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : p 1 6 := Classical.byContradiction (fun t => c9038 h h0 _x25 _x17 t _x9)
  have h2 : ¬ p 0 4 := fun t => c188 h t _x2 _x14 _x21 h1 _x10
  have h3 : ¬ p 3 4 := fun t => c186 h _x6 _x2 _x14 t _x10 h1
  have h4 : p 1 5 := Classical.byContradiction (fun t => c1283 h _x5 h2 _x25 h0 _x9 t)
  have h5 : p 0 1 := Classical.byContradiction (fun t => c8909 h _x5 t _x9 h3 _x25)
  exact c396 h _x2 h5 h4 _x26 _x21 _x14
theorem c10404 (_x25 : ¬ p 4 7) (_x2 : p 0 2) (_x24 : ¬ p 4 6) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : ¬ p 2 6 := fun t => c10395 h t _x2 _x24
  have h2 : p 1 4 := Classical.byContradiction (fun t => c10365 h t _x24)
  have h3 : ¬ p 0 3 := fun t => c10313 h t _x24
  have h4 : p 0 6 := Classical.byContradiction (fun t => c9035 h h0 _x25 h1 h3 t)
  have h5 : ¬ p 0 5 := fun t => c10402 h t _x25 _x2 _x24
  have h6 : p 5 6 := Classical.byContradiction (fun t => c1987 h h5 h3 h0 _x25 _x24 t)
  have h7 : p 2 5 := Classical.byContradiction (fun t => c9122 h t h5 h0 _x25 h3)
  have h8 : p 2 3 := Classical.byContradiction (fun t => c9069 h h5 t h3 _x25)
  have h9 : p 3 6 := Classical.byContradiction (fun t => c9363 h t h5 _x24 h3 _x25)
  have h10 : p 1 3 := Classical.byContradiction (fun t => c10403 h t h9 h8 h6 h5 h4 _x25 h1 _x2 h2)
  have h11 : ¬ p 1 5 := fun t => c422 h h4 _x2 h8 h10 t h6
  have h12 : ¬ p 0 1 := fun t => c374 h h4 t h10 h8 h7 h6
  have h13 : p 1 6 := Classical.byContradiction (fun t => c8976 h t _x25 h11 h1)
  have h14 : p 3 4 := Classical.byContradiction (fun t => c9303 h _x25 h12 h11 h3 t)
  exact c186 h h4 _x2 h8 h14 h2 h13
theorem c10405 (_x5 : p 0 5) (_x26 : ¬ p 5 6) (_x9 : ¬ p 1 3) (_x2 : p 0 2) (_x24 : ¬ p 4 6) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : ¬ p 2 6 := fun t => c10395 h t _x2 _x24
  have h2 : p 3 4 := Classical.byContradiction (fun t => c8934 h h0 t h1 _x26)
  have h3 : p 1 2 := Classical.byContradiction (fun t => c8906 h _x9 h1 t _x26 h0)
  have h4 : p 2 3 := Classical.byContradiction (fun t => c9040 h h0 t _x26 _x24)
  have h5 : ¬ p 0 3 := fun t => c10313 h t _x24
  have h6 : p 0 4 := Classical.byContradiction (fun t => c9134 h _x24 _x26 h0 h5 t)
  have h7 : p 4 7 := Classical.byContradiction (fun t => c10404 h t _x2 _x24)
  have h8 : p 1 4 := Classical.byContradiction (fun t => c10365 h t _x24)
  have h9 : ¬ p 3 5 := fun t => c110 h _x5 h6 h8 h3 h4 t
  have h10 : ¬ p 1 5 := fun t => c66 h _x5 _x2 h4 h2 h8 t
  have h11 : p 2 7 := Classical.byContradiction (fun t => c8985 h h0 t h9 _x26 _x24)
  have h12 : p 0 6 := Classical.byContradiction (fun t => c7852 h h0 _x24 _x9 h11 h5 _x26 h1 t)
  have h13 : ¬ p 3 6 := fun t => c1774 h h12 _x2 h11 h7 h2 t
  have h14 : p 0 7 := Classical.byContradiction (fun t => c8841 h _x2 h5 h7 h11 h8 t h12 h10 h2)
  have h15 : p 4 5 := Classical.byContradiction (fun t => c8935 h h13 h1 h0 t)
  exact c910 h h14 _x5 h15 h8 h3 h11
theorem c10406 (_x26 : ¬ p 5 6) (_x9 : ¬ p 1 3) (_x2 : p 0 2) (_x24 : ¬ p 4 6) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : p 4 7 := Classical.byContradiction (fun t => c10404 h t _x2 _x24)
  have h2 : ¬ p 2 6 := fun t => c10395 h t _x2 _x24
  have h3 : p 1 4 := Classical.byContradiction (fun t => c10365 h t _x24)
  have h4 : ¬ p 0 3 := fun t => c10313 h t _x24
  have h5 : p 2 3 := Classical.byContradiction (fun t => c9040 h h0 t _x26 _x24)
  have h6 : p 1 2 := Classical.byContradiction (fun t => c8906 h _x9 h2 t _x26 h0)
  have h7 : p 3 4 := Classical.byContradiction (fun t => c8934 h h0 t h2 _x26)
  have h8 : ¬ p 0 5 := fun t => c10405 h t _x26 _x9 _x2 _x24
  have h9 : p 2 7 := Classical.byContradiction (fun t => c1865 h h8 h4 h0 t h2 _x26)
  have h10 : p 0 6 := Classical.byContradiction (fun t => c7852 h h0 _x24 _x9 h9 h4 _x26 h2 t)
  have h11 : ¬ p 3 6 := fun t => c1774 h h10 _x2 h9 h1 h7 t
  have h12 : ¬ p 1 6 := fun t => c186 h h10 _x2 h5 h7 h3 t
  have h13 : p 2 5 := Classical.byContradiction (fun t => c9159 h h11 _x24 t h0)
  have h14 : p 4 5 := Classical.byContradiction (fun t => c8935 h h11 h2 h0 t)
  have h15 : p 0 1 := Classical.byContradiction (fun t => c9340 h t _x26 h4 h0 h12)
  have h16 : p 0 7 := Classical.byContradiction (fun t => c9351 h _x26 _x9 h4 h12 t)
  exact c798 h h16 h15 h6 h13 h14 h1
theorem c10407 (_x12 : p 1 6) (_x21 : p 3 6) (_x4 : p 0 4) (_x5 : p 0 5) (_x9 : ¬ p 1 3) (_x2 : p 0 2) (_x24 : ¬ p 4 6) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : p 5 6 := Classical.byContradiction (fun t => c10406 h t _x9 _x2 _x24)
  have h2 : p 4 7 := Classical.byContradiction (fun t => c10404 h t _x2 _x24)
  have h3 : ¬ p 2 6 := fun t => c10395 h t _x2 _x24
  have h4 : p 1 4 := Classical.byContradiction (fun t => c10365 h t _x24)
  have h5 : ¬ p 0 3 := fun t => c10313 h t _x24
  have h6 : ¬ p 2 3 := fun t => c188 h _x4 _x2 t _x21 _x12 h4
  have h7 : ¬ p 2 5 := fun t => c748 h _x4 _x2 t h1 _x12 h4
  have h8 : ¬ p 3 5 := fun t => c1148 h _x5 _x4 h4 _x12 _x21 t
  have h9 : ¬ p 0 7 := fun t => c1494 h t _x5 h1 _x12 h4 h2
  have h10 : p 4 5 := Classical.byContradiction (fun t => c8933 h t h3 _x24 h0 h6)
  have h11 : p 0 6 := Classical.byContradiction (fun t => c8948 h h6 h8 t h9 h3)
  have h12 : p 1 2 := Classical.byContradiction (fun t => c8902 h h7 _x9 h9 h5 t)
  exact c722 h h11 _x2 h12 h4 h10 h1
theorem c10408 (_x21 : p 3 6) (_x4 : p 0 4) (_x5 : p 0 5) (_x9 : ¬ p 1 3) (_x2 : p 0 2) (_x24 : ¬ p 4 6) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : p 5 6 := Classical.byContradiction (fun t => c10406 h t _x9 _x2 _x24)
  have h2 : p 4 7 := Classical.byContradiction (fun t => c10404 h t _x2 _x24)
  have h3 : ¬ p 2 6 := fun t => c10395 h t _x2 _x24
  have h4 : p 1 4 := Classical.byContradiction (fun t => c10365 h t _x24)
  have h5 : ¬ p 1 6 := fun t => c10407 h t _x21 _x4 _x5 _x9 _x2 _x24
  have h6 : p 2 7 := Classical.byContradiction (fun t => c9023 h _x24 h0 _x9 h5 t)
  have h7 : p 4 5 := Classical.byContradiction (fun t => c8914 h _x9 h5 _x24 h0 t)
  have h8 : ¬ p 1 5 := fun t => c874 h _x5 _x2 h6 h2 h4 t
  have h9 : ¬ p 2 3 := fun t => c2582 h h6 t _x21 h1 h7 h2
  exact c9317 h h3 h5 h0 h9 h8
theorem c10409 (_x4 : p 0 4) (_x5 : p 0 5) (_x9 : ¬ p 1 3) (_x2 : p 0 2) (_x24 : ¬ p 4 6) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : p 5 6 := Classical.byContradiction (fun t => c10406 h t _x9 _x2 _x24)
  have h2 : p 4 7 := Classical.byContradiction (fun t => c10404 h t _x2 _x24)
  have h3 : p 1 4 := Classical.byContradiction (fun t => c10365 h t _x24)
  have h4 : ¬ p 0 3 := fun t => c10313 h t _x24
  have h5 : ¬ p 3 6 := fun t => c10408 h t _x4 _x5 _x9 _x2 _x24
  have h6 : p 2 5 := Classical.byContradiction (fun t => c9159 h h5 _x24 t h0)
  have h7 : ¬ p 1 6 := fun t => c748 h _x4 _x2 h6 h1 t h3
  have h8 : p 2 7 := Classical.byContradiction (fun t => c9023 h _x24 h0 _x9 h7 t)
  have h9 : ¬ p 1 5 := fun t => c874 h _x5 _x2 h8 h2 h3 t
  have h10 : ¬ p 0 6 := fun t => c1936 h t _x4 h2 h8 h6 h1
  exact c9262 h h7 h4 h10 h0 h9
theorem c10410 (_x4 : ¬ p 0 4) (_x9 : ¬ p 1 3) (_x2 : p 0 2) (_x24 : ¬ p 4 6) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : p 5 6 := Classical.byContradiction (fun t => c10406 h t _x9 _x2 _x24)
  have h2 : p 4 7 := Classical.byContradiction (fun t => c10404 h t _x2 _x24)
  have h3 : ¬ p 2 6 := fun t => c10395 h t _x2 _x24
  have h4 : p 1 4 := Classical.byContradiction (fun t => c10365 h t _x24)
  have h5 : ¬ p 0 3 := fun t => c10313 h t _x24
  have h6 : p 2 7 := Classical.byContradiction (fun t => c1793 h _x4 h5 h0 t h3 _x24)
  have h7 : p 1 6 := Classical.byContradiction (fun t => c9100 h _x4 _x9 h3 t h5)
  have h8 : p 2 5 := Classical.byContradiction (fun t => c9133 h h0 t h5 _x4)
  exact c2464 h h7 h4 h2 h6 h8 h1
theorem c10411 (_x12 : p 1 6) (_x21 : p 3 6) (_x9 : ¬ p 1 3) (_x2 : p 0 2) (_x24 : ¬ p 4 6) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : p 0 4 := Classical.byContradiction (fun t => c10410 h t _x9 _x2 _x24)
  have h2 : ¬ p 0 5 := fun t => c10409 h h1 t _x9 _x2 _x24
  have h3 : p 5 6 := Classical.byContradiction (fun t => c10406 h t _x9 _x2 _x24)
  have h4 : p 4 7 := Classical.byContradiction (fun t => c10404 h t _x2 _x24)
  have h5 : ¬ p 2 6 := fun t => c10395 h t _x2 _x24
  have h6 : p 1 4 := Classical.byContradiction (fun t => c10365 h t _x24)
  have h7 : ¬ p 0 3 := fun t => c10313 h t _x24
  have h8 : ¬ p 2 3 := fun t => c188 h h1 _x2 t _x21 _x12 h6
  have h9 : p 4 5 := Classical.byContradiction (fun t => c1569 h h2 h7 h8 h5 _x24 t)
  have h10 : p 0 6 := Classical.byContradiction (fun t => c9257 h h2 h8 h0 t h5)
  have h11 : ¬ p 1 2 := fun t => c732 h h1 _x2 t _x12 h3 h9
  have h12 : ¬ p 2 7 := fun t => c1914 h h10 _x2 t h4 h9 h3
  exact c8903 h _x9 h12 h2 h7 h11
theorem c10412 (_x12 : ¬ p 1 6) (_x9 : ¬ p 1 3) (_x2 : p 0 2) (_x24 : ¬ p 4 6) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : p 0 4 := Classical.byContradiction (fun t => c10410 h t _x9 _x2 _x24)
  have h2 : ¬ p 0 5 := fun t => c10409 h h1 t _x9 _x2 _x24
  have h3 : p 5 6 := Classical.byContradiction (fun t => c10406 h t _x9 _x2 _x24)
  have h4 : p 4 7 := Classical.byContradiction (fun t => c10404 h t _x2 _x24)
  have h5 : ¬ p 2 6 := fun t => c10395 h t _x2 _x24
  have h6 : ¬ p 2 5 := fun t => c10351 h _x12 h4 h1 t _x9 h3 h2 _x24
  exact c8929 h h5 _x9 h0 _x12 h6
theorem c10413 (_x9 : ¬ p 1 3) (_x2 : p 0 2) (_x24 : ¬ p 4 6) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : p 1 4 := Classical.byContradiction (fun t => c10365 h t _x24)
  have h2 : p 5 6 := Classical.byContradiction (fun t => c10406 h t _x9 _x2 _x24)
  have h3 : p 0 4 := Classical.byContradiction (fun t => c10410 h t _x9 _x2 _x24)
  have h4 : p 1 6 := Classical.byContradiction (fun t => c10412 h t _x9 _x2 _x24)
  have h5 : ¬ p 2 5 := fun t => c748 h h3 _x2 t h2 h4 h1
  have h6 : ¬ p 3 6 := fun t => c10411 h h4 t _x9 _x2 _x24
  exact c9159 h h6 _x24 h5 h0
theorem c10414 (_x16 : ¬ p 2 5) (_x8 : p 1 2) (_x14 : p 2 3) (_x4 : p 0 4) (_x17 : ¬ p 2 6) (_x24 : ¬ p 4 6) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : p 1 4 := Classical.byContradiction (fun t => c10365 h t _x24)
  have h2 : ¬ p 0 3 := fun t => c10313 h t _x24
  have h3 : p 0 6 := Classical.byContradiction (fun t => c9266 h _x16 h0 h2 _x17 t)
  have h4 : p 3 6 := Classical.byContradiction (fun t => c9159 h t _x24 _x16 h0)
  exact c230 h h3 _x4 h1 _x8 _x14 h4
theorem c10415 (_x26 : ¬ p 5 6) (_x2 : p 0 2) (_x24 : ¬ p 4 6) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : p 1 3 := Classical.byContradiction (fun t => c10413 h t _x2 _x24)
  have h2 : p 4 7 := Classical.byContradiction (fun t => c10404 h t _x2 _x24)
  have h3 : ¬ p 2 6 := fun t => c10395 h t _x2 _x24
  have h4 : p 1 4 := Classical.byContradiction (fun t => c10365 h t _x24)
  have h5 : ¬ p 0 3 := fun t => c10313 h t _x24
  have h6 : p 0 4 := Classical.byContradiction (fun t => c9134 h _x24 _x26 h0 h5 t)
  have h7 : p 2 3 := Classical.byContradiction (fun t => c9040 h h0 t _x26 _x24)
  have h8 : p 3 4 := Classical.byContradiction (fun t => c8934 h h0 t h3 _x26)
  have h9 : ¬ p 1 7 := fun t => c304 h h6 _x2 h7 h1 t h2
  have h10 : ¬ p 0 7 := fun t => c302 h t _x2 h7 h1 h4 h2
  have h11 : p 1 2 := Classical.byContradiction (fun t => c9079 h h9 _x24 t _x26)
  have h12 : p 2 5 := Classical.byContradiction (fun t => c10414 h t h11 h7 h6 h3 _x24)
  have h13 : ¬ p 3 5 := fun t => c82 h h6 _x2 h12 t h1 h4
  have h14 : ¬ p 1 5 := fun t => c78 h h6 _x2 h12 t h1 h8
  have h15 : p 2 7 := Classical.byContradiction (fun t => c8985 h h0 t h13 _x26 _x24)
  have h16 : p 1 6 := Classical.byContradiction (fun t => c1397 h h10 h5 h13 _x26 t h9)
  have h17 : p 0 6 := Classical.byContradiction (fun t => c1407 h t h5 h0 h9 h14 _x26)
  exact c956 h h17 _x2 h15 h2 h4 h16
theorem c10416 (_x5 : p 0 5) (_x4 : p 0 4) (_x2 : p 0 2) (_x24 : ¬ p 4 6) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : p 5 6 := Classical.byContradiction (fun t => c10415 h t _x2 _x24)
  have h2 : p 1 3 := Classical.byContradiction (fun t => c10413 h t _x2 _x24)
  have h3 : p 4 7 := Classical.byContradiction (fun t => c10404 h t _x2 _x24)
  have h4 : p 1 4 := Classical.byContradiction (fun t => c10365 h t _x24)
  have h5 : ¬ p 3 6 := fun t => c1144 h _x5 _x4 h4 h2 t h1
  have h6 : p 2 5 := Classical.byContradiction (fun t => c9159 h h5 _x24 t h0)
  have h7 : ¬ p 1 6 := fun t => c748 h _x4 _x2 h6 h1 t h4
  have h8 : ¬ p 3 5 := fun t => c82 h _x4 _x2 h6 t h2 h4
  have h9 : ¬ p 2 3 := fun t => c112 h _x5 _x4 h4 h2 t h6
  have h10 : p 2 7 := Classical.byContradiction (fun t => c8984 h h8 t h5 _x24)
  have h11 : p 1 5 := Classical.byContradiction (fun t => c9389 h h9 h7 t _x24 h8)
  exact c874 h _x5 _x2 h10 h3 h4 h11
theorem c10417 (_x12 : p 1 6) (_x21 : p 3 6) (_x4 : p 0 4) (_x2 : p 0 2) (_x24 : ¬ p 4 6) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : ¬ p 0 5 := fun t => c10416 h t _x4 _x2 _x24
  have h2 : p 5 6 := Classical.byContradiction (fun t => c10415 h t _x2 _x24)
  have h3 : p 1 3 := Classical.byContradiction (fun t => c10413 h t _x2 _x24)
  have h4 : p 4 7 := Classical.byContradiction (fun t => c10404 h t _x2 _x24)
  have h5 : ¬ p 2 6 := fun t => c10395 h t _x2 _x24
  have h6 : p 1 4 := Classical.byContradiction (fun t => c10365 h t _x24)
  have h7 : ¬ p 0 3 := fun t => c10313 h t _x24
  have h8 : ¬ p 2 5 := fun t => c748 h _x4 _x2 t h2 _x12 h6
  have h9 : ¬ p 2 3 := fun t => c188 h _x4 _x2 t _x21 _x12 h6
  have h10 : p 0 6 := Classical.byContradiction (fun t => c9266 h h8 h0 h7 h5 t)
  have h11 : p 3 4 := Classical.byContradiction (fun t => c8937 h h8 h5 _x24 h0 t)
  have h12 : p 4 5 := Classical.byContradiction (fun t => c1569 h h1 h7 h9 h5 _x24 t)
  have h13 : ¬ p 2 7 := fun t => c1914 h h10 _x2 t h4 h12 h2
  have h14 : ¬ p 1 2 := fun t => c10397 h _x4 h2 t _x12 h10 _x2 _x24
  have h15 : ¬ p 1 5 := fun t => c1150 h h10 _x4 h11 h3 t h2
  exact c587 h h1 h7 h0 h13 h14 h15
theorem c10418 (_x16 : p 2 5) (_x12 : ¬ p 1 6) (_x21 : p 3 6) (_x4 : p 0 4) (_x26 : p 5 6) (_x9 : p 1 3) (_x17 : ¬ p 2 6) (_x2 : p 0 2) (_x3 : ¬ p 0 3) : False := by
  have h0 : ¬ p 3 4 := fun t => c1546 h _x4 _x2 _x16 _x26 _x21 t
  have h1 : ¬ p 0 1 := fun t => c384 h _x2 t _x9 _x21 _x26 _x16
  exact c9342 h h0 _x12 _x3 _x17 h1
theorem c10419 (_x21 : p 3 6) (_x4 : p 0 4) (_x2 : p 0 2) (_x24 : ¬ p 4 6) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : p 5 6 := Classical.byContradiction (fun t => c10415 h t _x2 _x24)
  have h2 : p 1 3 := Classical.byContradiction (fun t => c10413 h t _x2 _x24)
  have h3 : p 4 7 := Classical.byContradiction (fun t => c10404 h t _x2 _x24)
  have h4 : ¬ p 2 6 := fun t => c10395 h t _x2 _x24
  have h5 : ¬ p 0 3 := fun t => c10313 h t _x24
  have h6 : ¬ p 1 6 := fun t => c10417 h t _x21 _x4 _x2 _x24
  have h7 : ¬ p 2 5 := fun t => c10418 h t h6 _x21 _x4 h1 h2 h4 _x2 h5
  have h8 : p 0 6 := Classical.byContradiction (fun t => c9266 h h7 h0 h5 h4 t)
  have h9 : p 1 7 := Classical.byContradiction (fun t => c9092 h _x24 h7 t h6)
  exact c1354 h h8 _x4 h3 h9 h2 _x21
theorem c10420 (_x4 : p 0 4) (_x2 : p 0 2) (_x24 : ¬ p 4 6) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : p 5 6 := Classical.byContradiction (fun t => c10415 h t _x2 _x24)
  have h2 : p 1 3 := Classical.byContradiction (fun t => c10413 h t _x2 _x24)
  have h3 : p 4 7 := Classical.byContradiction (fun t => c10404 h t _x2 _x24)
  have h4 : ¬ p 2 6 := fun t => c10395 h t _x2 _x24
  have h5 : p 1 4 := Classical.byContradiction (fun t => c10365 h t _x24)
  have h6 : ¬ p 0 3 := fun t => c10313 h t _x24
  have h7 : ¬ p 0 5 := fun t => c10416 h t _x4 _x2 _x24
  have h8 : ¬ p 3 6 := fun t => c10419 h t _x4 _x2 _x24
  have h9 : p 2 5 := Classical.byContradiction (fun t => c9159 h h8 _x24 t h0)
  have h10 : p 2 7 := Classical.byContradiction (fun t => c8992 h t h7 h8 h4 h6)
  have h11 : ¬ p 1 6 := fun t => c748 h _x4 _x2 h9 h1 t h5
  have h12 : ¬ p 3 5 := fun t => c82 h _x4 _x2 h9 t h2 h5
  have h13 : ¬ p 0 6 := fun t => c1936 h t _x4 h3 h10 h9 h1
  have h14 : p 1 5 := Classical.byContradiction (fun t => c9262 h h11 h6 h13 h0 t)
  exact c7916 h h14 h8 h3 _x2 h9 h10 h12 _x4 h13
theorem c10421 (_x2 : p 0 2) (_x24 : ¬ p 4 6) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : p 1 4 := Classical.byContradiction (fun t => c10365 h t _x24)
  have h2 : ¬ p 0 3 := fun t => c10313 h t _x24
  have h3 : ¬ p 2 6 := fun t => c10395 h t _x2 _x24
  have h4 : p 4 7 := Classical.byContradiction (fun t => c10404 h t _x2 _x24)
  have h5 : p 1 3 := Classical.byContradiction (fun t => c10413 h t _x2 _x24)
  have h6 : p 5 6 := Classical.byContradiction (fun t => c10415 h t _x2 _x24)
  have h7 : ¬ p 0 4 := fun t => c10420 h t _x2 _x24
  have h8 : p 2 7 := Classical.byContradiction (fun t => c1793 h h7 h2 h0 t h3 _x24)
  have h9 : p 2 5 := Classical.byContradiction (fun t => c9133 h h0 t h2 h7)
  have h10 : ¬ p 3 5 := fun t => c2232 h h1 h5 t h9 h8 h4
  have h11 : ¬ p 1 6 := fun t => c2464 h t h1 h4 h8 h9 h6
  have h12 : p 1 5 := Classical.byContradiction (fun t => c1127 h h7 h2 h10 t h11 _x24)
  have h13 : p 1 7 := Classical.byContradiction (fun t => c1337 h h7 h2 h0 t h11 _x24)
  have h14 : ¬ p 0 5 := fun t => c874 h t _x2 h8 h4 h1 h12
  have h15 : ¬ p 3 6 := fun t => c2390 h h13 h5 t h6 h9 h8
  exact c9400 h h7 h15 h14 h10 h3
theorem c10422 (_x26 : ¬ p 5 6) (_x12 : p 1 6) (_x24 : ¬ p 4 6) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : ¬ p 0 3 := fun t => c10313 h t _x24
  have h2 : ¬ p 0 2 := fun t => c10421 h t _x24
  have h3 : p 4 5 := Classical.byContradiction (fun t => c9051 h h0 h2 t h1)
  have h4 : p 1 4 := Classical.byContradiction (fun t => c10365 h t _x24)
  have h5 : p 3 5 := Classical.byContradiction (fun t => c9048 h _x24 _x26 h2 t h1)
  have h6 : p 2 3 := Classical.byContradiction (fun t => c9040 h h0 t _x26 _x24)
  have h7 : p 2 6 := Classical.byContradiction (fun t => c8942 h h0 t h2 h1 _x26)
  exact c2144 h _x12 h4 h3 h5 h6 h7
theorem c10423 (_x25 : ¬ p 4 7) (_x4 : p 0 4) (_x17 : p 2 6) (_x9 : ¬ p 1 3) (_x24 : ¬ p 4 6) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : ¬ p 0 2 := fun t => c10421 h t _x24
  have h2 : ¬ p 0 3 := fun t => c10313 h t _x24
  have h3 : p 1 6 := Classical.byContradiction (fun t => c9022 h _x24 _x9 h1 t h2)
  have h4 : p 5 6 := Classical.byContradiction (fun t => c10422 h t h3 _x24)
  have h5 : p 4 5 := Classical.byContradiction (fun t => c9051 h h0 h1 t h2)
  have h6 : p 1 4 := Classical.byContradiction (fun t => c10365 h t _x24)
  have h7 : p 3 5 := Classical.byContradiction (fun t => c9052 h h1 h2 t _x25)
  have h8 : p 1 7 := Classical.byContradiction (fun t => c9105 h _x9 t h2 _x25 h1)
  have h9 : p 0 1 := Classical.byContradiction (fun t => c9118 h h0 _x9 t h1 _x25)
  have h10 : ¬ p 2 3 := fun t => c2144 h h3 h6 h5 h7 t _x17
  have h11 : ¬ p 0 7 := fun t => c1470 h t _x4 h5 h4 h3 h8
  have h12 : ¬ p 3 6 := fun t => c1096 h _x4 h9 h3 t h7 h5
  exact c1753 h h11 h1 h10 h12 _x24 _x25
theorem c10424 (_x5 : p 0 5) (_x21 : p 3 6) (_x25 : p 4 7) (_x4 : p 0 4) (_x17 : p 2 6) (_x12 : p 1 6) (_x24 : ¬ p 4 6) : False := by
  have h0 : p 5 6 := Classical.byContradiction (fun t => c10422 h t _x12 _x24)
  have h1 : ¬ p 0 2 := fun t => c10421 h t _x24
  have h2 : p 1 4 := Classical.byContradiction (fun t => c10365 h t _x24)
  have h3 : ¬ p 0 3 := fun t => c10313 h t _x24
  have h4 : ¬ p 3 5 := fun t => c1148 h _x5 _x4 h2 _x12 _x21 t
  have h5 : ¬ p 1 7 := fun t => c1482 h _x5 _x4 _x25 t _x12 h0
  have h6 : ¬ p 1 2 := fun t => c760 h _x5 _x4 h2 t _x17 h0
  exact c9006 h h5 h6 h4 h1 h3
theorem c10425 (_x21 : p 3 6) (_x4 : p 0 4) (_x17 : p 2 6) (_x9 : ¬ p 1 3) (_x24 : ¬ p 4 6) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : p 4 7 := Classical.byContradiction (fun t => c10423 h t _x4 _x17 _x9 _x24)
  have h2 : ¬ p 0 2 := fun t => c10421 h t _x24
  have h3 : ¬ p 0 3 := fun t => c10313 h t _x24
  have h4 : p 1 6 := Classical.byContradiction (fun t => c9022 h _x24 _x9 h2 t h3)
  have h5 : p 4 5 := Classical.byContradiction (fun t => c9051 h h0 h2 t h3)
  have h6 : ¬ p 0 5 := fun t => c10424 h t _x21 h1 _x4 _x17 h4 _x24
  have h7 : p 3 4 := Classical.byContradiction (fun t => c9050 h t h2 h0 h6)
  have h8 : p 1 2 := Classical.byContradiction (fun t => c8904 h _x9 h6 h2 h0 t)
  have h9 : ¬ p 1 5 := fun t => c2078 h t h8 _x17 _x21 h7 h5
  have h10 : ¬ p 2 7 := fun t => c2302 h h4 h8 t h1 h7 _x21
  exact c9014 h _x9 h10 h9 h2 h3
theorem c10426 (_x4 : p 0 4) (_x17 : p 2 6) (_x9 : ¬ p 1 3) (_x24 : ¬ p 4 6) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : ¬ p 0 2 := fun t => c10421 h t _x24
  have h2 : ¬ p 0 3 := fun t => c10313 h t _x24
  have h3 : p 1 6 := Classical.byContradiction (fun t => c9022 h _x24 _x9 h1 t h2)
  have h4 : p 4 5 := Classical.byContradiction (fun t => c9051 h h0 h1 t h2)
  have h5 : ¬ p 3 6 := fun t => c10425 h t _x4 _x17 _x9 _x24
  have h6 : p 2 5 := Classical.byContradiction (fun t => c9159 h h5 _x24 t h0)
  have h7 : p 0 1 := Classical.byContradiction (fun t => c9025 h _x9 _x24 t h1 h5)
  exact c712 h _x4 h7 h3 _x17 h6 h4
theorem c10427 (_x25 : ¬ p 4 7) (_x17 : p 2 6) (_x9 : ¬ p 1 3) (_x24 : ¬ p 4 6) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : ¬ p 0 3 := fun t => c10313 h t _x24
  have h2 : ¬ p 0 4 := fun t => c10426 h t _x17 _x9 _x24
  have h3 : p 2 5 := Classical.byContradiction (fun t => c9133 h h0 t h1 h2)
  have h4 : ¬ p 0 2 := fun t => c10421 h t _x24
  have h5 : p 1 6 := Classical.byContradiction (fun t => c9022 h _x24 _x9 h4 t h1)
  have h6 : p 4 5 := Classical.byContradiction (fun t => c9051 h h0 h4 t h1)
  have h7 : p 1 4 := Classical.byContradiction (fun t => c10365 h t _x24)
  have h8 : p 3 5 := Classical.byContradiction (fun t => c9052 h h4 h1 t _x25)
  have h9 : p 0 1 := Classical.byContradiction (fun t => c9118 h h0 _x9 t h4 _x25)
  have h10 : ¬ p 2 3 := fun t => c2144 h h5 h7 h6 h8 t _x17
  have h11 : ¬ p 0 6 := fun t => c690 h t h9 h7 h6 h3 _x17
  exact c1755 h h11 h4 h10 h0 _x25 _x24
theorem c10428 (_x17 : p 2 6) (_x9 : ¬ p 1 3) (_x24 : ¬ p 4 6) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : ¬ p 0 2 := fun t => c10421 h t _x24
  have h2 : ¬ p 0 3 := fun t => c10313 h t _x24
  have h3 : p 1 6 := Classical.byContradiction (fun t => c9022 h _x24 _x9 h1 t h2)
  have h4 : p 5 6 := Classical.byContradiction (fun t => c10422 h t h3 _x24)
  have h5 : p 4 5 := Classical.byContradiction (fun t => c9051 h h0 h1 t h2)
  have h6 : p 1 4 := Classical.byContradiction (fun t => c10365 h t _x24)
  have h7 : ¬ p 0 4 := fun t => c10426 h t _x17 _x9 _x24
  have h8 : p 2 5 := Classical.byContradiction (fun t => c9133 h h0 t h2 h7)
  have h9 : p 4 7 := Classical.byContradiction (fun t => c10427 h t _x17 _x9 _x24)
  have h10 : ¬ p 2 7 := fun t => c2464 h h3 h6 h9 t h8 h4
  have h11 : ¬ p 1 7 := fun t => c2488 h t h3 _x17 h8 h5 h9
  exact c9101 h _x9 h11 h7 h10 h2
theorem c10429 (_x16 : p 2 5) (_x21 : p 3 6) (_x4 : p 0 4) (_x9 : ¬ p 1 3) (_x24 : ¬ p 4 6) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : ¬ p 0 2 := fun t => c10421 h t _x24
  have h2 : ¬ p 0 3 := fun t => c10313 h t _x24
  have h3 : ¬ p 2 6 := fun t => c10428 h t _x9 _x24
  have h4 : p 4 7 := Classical.byContradiction (fun t => c1767 h h2 h1 h3 _x24 t h0)
  have h5 : p 1 6 := Classical.byContradiction (fun t => c9022 h _x24 _x9 h1 t h2)
  have h6 : p 5 6 := Classical.byContradiction (fun t => c10422 h t h5 _x24)
  have h7 : p 1 4 := Classical.byContradiction (fun t => c10365 h t _x24)
  have h8 : ¬ p 2 7 := fun t => c2464 h h5 h7 h4 t _x16 h6
  have h9 : p 0 6 := Classical.byContradiction (fun t => c9030 h h0 h8 h2 t _x24)
  have h10 : p 1 5 := Classical.byContradiction (fun t => c9014 h _x9 h8 t h1 h2)
  have h11 : ¬ p 1 2 := fun t => c758 h h9 _x4 h7 t _x16 h6
  have h12 : ¬ p 0 7 := fun t => c1510 h t h9 h6 h10 h7 h4
  have h13 : ¬ p 3 5 := fun t => c1146 h h9 _x4 h7 h10 t _x21
  exact c8905 h _x9 h11 h12 h1 h13
theorem c10430 (_x16 : ¬ p 2 5) (_x9 : ¬ p 1 3) (_x24 : ¬ p 4 6) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : ¬ p 0 2 := fun t => c10421 h t _x24
  have h2 : ¬ p 0 3 := fun t => c10313 h t _x24
  have h3 : ¬ p 2 6 := fun t => c10428 h t _x9 _x24
  have h4 : p 4 7 := Classical.byContradiction (fun t => c1767 h h2 h1 h3 _x24 t h0)
  have h5 : p 1 6 := Classical.byContradiction (fun t => c9022 h _x24 _x9 h1 t h2)
  have h6 : p 5 6 := Classical.byContradiction (fun t => c10422 h t h5 _x24)
  have h7 : p 4 5 := Classical.byContradiction (fun t => c9051 h h0 h1 t h2)
  have h8 : p 0 6 := Classical.byContradiction (fun t => c9266 h _x16 h0 h2 h3 t)
  have h9 : p 1 7 := Classical.byContradiction (fun t => c9160 h _x16 t _x9 h1 h2)
  have h10 : p 0 1 := Classical.byContradiction (fun t => c8898 h t _x9 h0 h1 _x16)
  exact c1458 h h8 h10 h9 h4 h7 h6
theorem c10431 (_x21 : ¬ p 3 6) (_x9 : ¬ p 1 3) (_x24 : ¬ p 4 6) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : ¬ p 0 3 := fun t => c10313 h t _x24
  have h2 : ¬ p 0 2 := fun t => c10421 h t _x24
  have h3 : p 1 6 := Classical.byContradiction (fun t => c9022 h _x24 _x9 h2 t h1)
  have h4 : p 5 6 := Classical.byContradiction (fun t => c10422 h t h3 _x24)
  have h5 : ¬ p 2 6 := fun t => c10428 h t _x9 _x24
  have h6 : p 4 7 := Classical.byContradiction (fun t => c1767 h h1 h2 h5 _x24 t h0)
  have h7 : p 1 4 := Classical.byContradiction (fun t => c10365 h t _x24)
  have h8 : p 2 5 := Classical.byContradiction (fun t => c10430 h t _x9 _x24)
  have h9 : ¬ p 2 7 := fun t => c2464 h h3 h7 h6 t h8 h4
  have h10 : p 0 6 := Classical.byContradiction (fun t => c9030 h h0 h9 h1 t _x24)
  have h11 : p 4 5 := Classical.byContradiction (fun t => c9051 h h0 h2 t h1)
  have h12 : p 1 7 := Classical.byContradiction (fun t => c9226 h _x24 _x9 t h9 _x21)
  have h13 : p 0 5 := Classical.byContradiction (fun t => c8941 h t h5 h2 h0 _x21)
  exact c1492 h h10 h13 h11 h6 h12 h3
theorem c10432 (_x9 : ¬ p 1 3) (_x24 : ¬ p 4 6) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : ¬ p 0 2 := fun t => c10421 h t _x24
  have h2 : p 1 4 := Classical.byContradiction (fun t => c10365 h t _x24)
  have h3 : ¬ p 0 3 := fun t => c10313 h t _x24
  have h4 : p 1 6 := Classical.byContradiction (fun t => c9022 h _x24 _x9 h1 t h3)
  have h5 : p 5 6 := Classical.byContradiction (fun t => c10422 h t h4 _x24)
  have h6 : ¬ p 2 6 := fun t => c10428 h t _x9 _x24
  have h7 : p 4 7 := Classical.byContradiction (fun t => c1767 h h3 h1 h6 _x24 t h0)
  have h8 : p 2 5 := Classical.byContradiction (fun t => c10430 h t _x9 _x24)
  have h9 : ¬ p 2 7 := fun t => c2464 h h4 h2 h7 t h8 h5
  have h10 : p 3 6 := Classical.byContradiction (fun t => c10431 h t _x9 _x24)
  have h11 : p 0 4 := Classical.byContradiction (fun t => c1793 h t h3 h0 h9 h6 _x24)
  exact c10429 h h8 h10 h11 _x9 _x24
theorem c10433 (_x12 : p 1 6) (_x25 : ¬ p 4 7) (_x4 : p 0 4) (_x17 : p 2 6) (_x24 : ¬ p 4 6) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : ¬ p 0 3 := fun t => c10313 h t _x24
  have h2 : ¬ p 0 2 := fun t => c10421 h t _x24
  have h3 : p 3 5 := Classical.byContradiction (fun t => c9052 h h2 h1 t _x25)
  have h4 : p 1 3 := Classical.byContradiction (fun t => c10432 h t _x24)
  have h5 : p 4 5 := Classical.byContradiction (fun t => c9051 h h0 h2 t h1)
  have h6 : p 1 4 := Classical.byContradiction (fun t => c10365 h t _x24)
  have h7 : ¬ p 0 6 := fun t => c1160 h t _x4 h5 h3 h4 _x12
  have h8 : ¬ p 2 3 := fun t => c2144 h _x12 h6 h5 h3 t _x17
  exact c1755 h h7 h2 h8 h0 _x25 _x24
theorem c10434 (_x26 : ¬ p 5 6) (_x25 : ¬ p 4 7) (_x4 : p 0 4) (_x17 : p 2 6) (_x24 : ¬ p 4 6) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : p 1 3 := Classical.byContradiction (fun t => c10432 h t _x24)
  have h2 : ¬ p 0 2 := fun t => c10421 h t _x24
  have h3 : p 1 4 := Classical.byContradiction (fun t => c10365 h t _x24)
  have h4 : p 2 3 := Classical.byContradiction (fun t => c9040 h h0 t _x26 _x24)
  have h5 : p 0 6 := Classical.byContradiction (fun t => c9054 h _x26 h2 _x25 t)
  exact c232 h h5 _x4 h3 h1 h4 _x17
theorem c10435 (_x25 : ¬ p 4 7) (_x4 : p 0 4) (_x17 : p 2 6) (_x24 : ¬ p 4 6) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : p 1 3 := Classical.byContradiction (fun t => c10432 h t _x24)
  have h2 : ¬ p 0 3 := fun t => c10313 h t _x24
  have h3 : ¬ p 0 2 := fun t => c10421 h t _x24
  have h4 : p 4 5 := Classical.byContradiction (fun t => c9051 h h0 h3 t h2)
  have h5 : p 1 4 := Classical.byContradiction (fun t => c10365 h t _x24)
  have h6 : ¬ p 1 6 := fun t => c10433 h t _x25 _x4 _x17 _x24
  have h7 : p 0 1 := Classical.byContradiction (fun t => c1311 h h2 t h6 _x24 _x25 h0)
  have h8 : p 5 6 := Classical.byContradiction (fun t => c10434 h t _x25 _x4 _x17 _x24)
  have h9 : ¬ p 2 3 := fun t => c2100 h h5 h1 t _x17 h8 h4
  have h10 : ¬ p 1 2 := fun t => c684 h _x4 h7 t _x17 h8 h4
  exact c2283 h h6 h10 h9 h0 _x25 _x24
theorem c10436 (_x21 : p 3 6) (_x12 : p 1 6) (_x4 : p 0 4) (_x17 : p 2 6) (_x24 : ¬ p 4 6) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : p 5 6 := Classical.byContradiction (fun t => c10422 h t _x12 _x24)
  have h2 : p 4 7 := Classical.byContradiction (fun t => c10435 h t _x4 _x17 _x24)
  have h3 : p 1 3 := Classical.byContradiction (fun t => c10432 h t _x24)
  have h4 : ¬ p 0 3 := fun t => c10313 h t _x24
  have h5 : ¬ p 0 2 := fun t => c10421 h t _x24
  have h6 : p 4 5 := Classical.byContradiction (fun t => c9051 h h0 h5 t h4)
  have h7 : p 1 4 := Classical.byContradiction (fun t => c10365 h t _x24)
  have h8 : ¬ p 2 7 := fun t => c2316 h h7 h3 _x21 _x17 t h2
  have h9 : ¬ p 2 5 := fun t => c2120 h h7 h3 _x21 _x17 t h6
  have h10 : ¬ p 0 1 := fun t => c1068 h _x4 t h3 _x21 h1 h6
  have h11 : ¬ p 1 7 := fun t => c2510 h t h3 _x21 h1 h6 h2
  have h12 : p 0 6 := Classical.byContradiction (fun t => c9030 h h0 h8 h4 t _x24)
  exact c8288 h h11 h9 _x4 h6 h5 h4 h10 h8 _x12 h12
theorem c10437 (_x12 : p 1 6) (_x4 : p 0 4) (_x17 : p 2 6) (_x24 : ¬ p 4 6) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : p 1 3 := Classical.byContradiction (fun t => c10432 h t _x24)
  have h2 : ¬ p 0 3 := fun t => c10313 h t _x24
  have h3 : ¬ p 0 2 := fun t => c10421 h t _x24
  have h4 : p 4 5 := Classical.byContradiction (fun t => c9051 h h0 h3 t h2)
  have h5 : p 1 4 := Classical.byContradiction (fun t => c10365 h t _x24)
  have h6 : ¬ p 3 6 := fun t => c10436 h t _x12 _x4 _x17 _x24
  have h7 : p 2 5 := Classical.byContradiction (fun t => c9159 h h6 _x24 t h0)
  have h8 : ¬ p 0 5 := fun t => c764 h t _x4 h5 _x12 _x17 h7
  have h9 : ¬ p 3 4 := fun t => c2106 h _x12 h1 t h4 h7 _x17
  exact c9050 h h9 h3 h0 h8
theorem c10438 (_x26 : ¬ p 5 6) (_x12 : ¬ p 1 6) (_x25 : p 4 7) (_x24 : ¬ p 4 6) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : p 1 3 := Classical.byContradiction (fun t => c10432 h t _x24)
  have h2 : ¬ p 0 3 := fun t => c10313 h t _x24
  have h3 : ¬ p 0 2 := fun t => c10421 h t _x24
  have h4 : p 4 5 := Classical.byContradiction (fun t => c9051 h h0 h3 t h2)
  have h5 : p 3 5 := Classical.byContradiction (fun t => c9048 h _x24 _x26 h3 t h2)
  have h6 : p 0 7 := Classical.byContradiction (fun t => c9053 h _x26 _x24 h3 t)
  have h7 : p 0 1 := Classical.byContradiction (fun t => c9340 h t _x26 h2 h0 _x12)
  exact c1182 h h6 h7 h1 h5 h4 _x25
theorem c10439 (_x4 : p 0 4) (_x17 : p 2 6) (_x24 : ¬ p 4 6) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : p 1 3 := Classical.byContradiction (fun t => c10432 h t _x24)
  have h2 : ¬ p 0 3 := fun t => c10313 h t _x24
  have h3 : ¬ p 0 2 := fun t => c10421 h t _x24
  have h4 : p 4 5 := Classical.byContradiction (fun t => c9051 h h0 h3 t h2)
  have h5 : p 1 4 := Classical.byContradiction (fun t => c10365 h t _x24)
  have h6 : p 4 7 := Classical.byContradiction (fun t => c10435 h t _x4 _x17 _x24)
  have h7 : ¬ p 1 6 := fun t => c10437 h t _x4 _x17 _x24
  have h8 : p 5 6 := Classical.byContradiction (fun t => c10438 h t h7 h6 _x24)
  have h9 : ¬ p 2 3 := fun t => c2100 h h5 h1 t _x17 h8 h4
  have h10 : p 1 7 := Classical.byContradiction (fun t => c9029 h t h9 h7 _x24 h0)
  have h11 : p 0 1 := Classical.byContradiction (fun t => c9110 h t h9 _x24 h2 h7)
  have h12 : ¬ p 2 7 := fun t => c2454 h h10 h5 h4 h8 _x17 t
  have h13 : ¬ p 0 6 := fun t => c1458 h t h11 h10 h6 h4 h8
  exact c9030 h h0 h12 h2 h13 _x24
theorem c10440 (_x17 : p 2 6) (_x24 : ¬ p 4 6) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : p 1 3 := Classical.byContradiction (fun t => c10432 h t _x24)
  have h2 : ¬ p 0 3 := fun t => c10313 h t _x24
  have h3 : ¬ p 0 2 := fun t => c10421 h t _x24
  have h4 : p 4 5 := Classical.byContradiction (fun t => c9051 h h0 h3 t h2)
  have h5 : p 1 4 := Classical.byContradiction (fun t => c10365 h t _x24)
  have h6 : ¬ p 0 4 := fun t => c10439 h t _x17 _x24
  have h7 : p 2 5 := Classical.byContradiction (fun t => c9133 h h0 t h2 h6)
  have h8 : p 5 6 := Classical.byContradiction (fun t => c9134 h _x24 t h0 h2 h6)
  have h9 : ¬ p 3 6 := fun t => c2120 h h5 h1 t _x17 h7 h4
  have h10 : p 0 7 := Classical.byContradiction (fun t => c9026 h _x24 h9 t h0 h3)
  have h11 : p 2 7 := Classical.byContradiction (fun t => c1771 h h6 h3 t h0 h9 _x24)
  have h12 : p 0 5 := Classical.byContradiction (fun t => c9031 h h9 h6 _x24 t h0)
  have h13 : ¬ p 1 7 := fun t => c2454 h t h5 h4 h8 _x17 h11
  have h14 : ¬ p 1 2 := fun t => c910 h h10 h12 h4 h5 t h11
  exact c9034 h h0 h6 h14 h13 h2
theorem c10441 (_x21 : p 3 6) (_x12 : p 1 6) (_x4 : p 0 4) (_x24 : ¬ p 4 6) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : ¬ p 0 2 := fun t => c10421 h t _x24
  have h2 : ¬ p 0 3 := fun t => c10313 h t _x24
  have h3 : ¬ p 2 6 := fun t => c10440 h t _x24
  have h4 : p 4 7 := Classical.byContradiction (fun t => c1767 h h2 h1 h3 _x24 t h0)
  have h5 : p 5 6 := Classical.byContradiction (fun t => c8942 h h0 h3 h1 h2 t)
  have h6 : p 1 3 := Classical.byContradiction (fun t => c10432 h t _x24)
  have h7 : p 4 5 := Classical.byContradiction (fun t => c9051 h h0 h1 t h2)
  have h8 : p 1 4 := Classical.byContradiction (fun t => c10365 h t _x24)
  have h9 : ¬ p 0 5 := fun t => c1144 h t _x4 h8 h6 _x21 h5
  have h10 : ¬ p 0 1 := fun t => c1068 h _x4 t h6 _x21 h5 h7
  have h11 : ¬ p 1 7 := fun t => c2510 h t h6 _x21 h5 h7 h4
  have h12 : p 3 4 := Classical.byContradiction (fun t => c9050 h t h1 h0 h9)
  have h13 : p 3 5 := Classical.byContradiction (fun t => c8228 h t h11 h5 h12 h2 h10 h1 h7 _x12)
  have h14 : ¬ p 0 6 := fun t => c1160 h t _x4 h7 h13 h6 _x12
  have h15 : p 2 7 := Classical.byContradiction (fun t => c9021 h _x24 t h14 h11 h10)
  have h16 : p 2 3 := Classical.byContradiction (fun t => c621 h h14 h10 h11 h0 t h3)
  exact c2338 h _x12 h8 h4 h15 h16 _x21
theorem c10442 (_x12 : p 1 6) (_x4 : p 0 4) (_x24 : ¬ p 4 6) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : ¬ p 0 2 := fun t => c10421 h t _x24
  have h2 : ¬ p 0 3 := fun t => c10313 h t _x24
  have h3 : ¬ p 2 6 := fun t => c10440 h t _x24
  have h4 : p 4 7 := Classical.byContradiction (fun t => c1767 h h2 h1 h3 _x24 t h0)
  have h5 : p 5 6 := Classical.byContradiction (fun t => c8942 h h0 h3 h1 h2 t)
  have h6 : p 1 4 := Classical.byContradiction (fun t => c10365 h t _x24)
  have h7 : ¬ p 3 6 := fun t => c10441 h t _x12 _x4 _x24
  have h8 : p 0 7 := Classical.byContradiction (fun t => c9026 h _x24 h7 t h0 h1)
  have h9 : p 0 5 := Classical.byContradiction (fun t => c8941 h t h3 h1 h0 h7)
  exact c1494 h h8 h9 h5 _x12 h6 h4
theorem c10443 (_x4 : p 0 4) (_x24 : ¬ p 4 6) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : ¬ p 0 2 := fun t => c10421 h t _x24
  have h2 : ¬ p 0 3 := fun t => c10313 h t _x24
  have h3 : ¬ p 2 6 := fun t => c10440 h t _x24
  have h4 : p 4 7 := Classical.byContradiction (fun t => c1767 h h2 h1 h3 _x24 t h0)
  have h5 : p 5 6 := Classical.byContradiction (fun t => c8942 h h0 h3 h1 h2 t)
  have h6 : p 1 3 := Classical.byContradiction (fun t => c10432 h t _x24)
  have h7 : p 4 5 := Classical.byContradiction (fun t => c9051 h h0 h1 t h2)
  have h8 : p 1 4 := Classical.byContradiction (fun t => c10365 h t _x24)
  have h9 : ¬ p 1 6 := fun t => c10442 h t _x4 _x24
  have h10 : p 1 7 := Classical.byContradiction (fun t => c635 h h2 h1 h3 h9 t h0)
  have h11 : ¬ p 3 6 := fun t => c2510 h h10 h6 t h5 h7 h4
  have h12 : p 2 5 := Classical.byContradiction (fun t => c9159 h h11 _x24 t h0)
  have h13 : p 0 7 := Classical.byContradiction (fun t => c9026 h _x24 h11 t h0 h1)
  have h14 : p 0 5 := Classical.byContradiction (fun t => c8941 h t h3 h1 h0 h11)
  have h15 : ¬ p 1 2 := fun t => c896 h h13 _x4 h7 h12 t h10
  have h16 : ¬ p 3 4 := fun t => c1296 h h13 h14 h7 t h6 h10
  have h17 : ¬ p 2 7 := fun t => c884 h h14 _x4 h8 h10 t h12
  exact c2297 h h9 h15 h17 h0 h16 _x24
theorem c10444 (_x24 : ¬ p 4 6) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : ¬ p 0 3 := fun t => c10313 h t _x24
  have h2 : p 1 4 := Classical.byContradiction (fun t => c10365 h t _x24)
  have h3 : ¬ p 0 2 := fun t => c10421 h t _x24
  have h4 : p 4 5 := Classical.byContradiction (fun t => c9051 h h0 h3 t h1)
  have h5 : p 1 3 := Classical.byContradiction (fun t => c10432 h t _x24)
  have h6 : ¬ p 2 6 := fun t => c10440 h t _x24
  have h7 : p 5 6 := Classical.byContradiction (fun t => c8942 h h0 h6 h3 h1 t)
  have h8 : p 4 7 := Classical.byContradiction (fun t => c1767 h h1 h3 h6 _x24 t h0)
  have h9 : ¬ p 0 4 := fun t => c10443 h t _x24
  have h10 : p 2 7 := Classical.byContradiction (fun t => c1793 h h9 h1 h0 t h6 _x24)
  have h11 : p 2 5 := Classical.byContradiction (fun t => c9133 h h0 t h1 h9)
  have h12 : ¬ p 3 5 := fun t => c2232 h h2 h5 t h11 h10 h8
  have h13 : ¬ p 1 6 := fun t => c2464 h t h2 h8 h10 h11 h7
  have h14 : p 1 5 := Classical.byContradiction (fun t => c1127 h h9 h1 h12 t h13 _x24)
  have h15 : p 1 7 := Classical.byContradiction (fun t => c1337 h h9 h1 h0 t h13 _x24)
  have h16 : ¬ p 3 4 := fun t => c2228 h h14 h5 t h8 h10 h11
  have h17 : ¬ p 3 6 := fun t => c2510 h h15 h5 t h7 h4 h8
  have h18 : p 0 5 := Classical.byContradiction (fun t => c9050 h h16 h3 h0 t)
  have h19 : p 1 2 := Classical.byContradiction (fun t => c177 h h9 h3 t h13 h17 h16)
  have h20 : p 0 7 := Classical.byContradiction (fun t => c1765 h t h3 h6 _x24 h16 h0)
  exact c906 h h20 h18 h11 h19 h2 h8
theorem c10445 (_x14 : ¬ p 2 3) (_x10 : p 1 4) (_x25 : ¬ p 4 7) (_x2 : p 0 2) (_x17 : p 2 6) (_x9 : ¬ p 1 3) : False := by
  have h0 : p 4 6 := Classical.byContradiction (fun t => c10444 h t)
  have h1 : ¬ p 0 3 := fun t => c5541 h t _x2
  have h2 : p 0 5 := Classical.byContradiction (fun t => c9069 h t _x14 h1 _x25)
  have h3 : p 1 5 := Classical.byContradiction (fun t => c9089 h _x9 _x14 t _x25)
  exact c754 h h2 _x2 _x17 h0 _x10 h3
theorem c10446 (_x23 : p 4 5) (_x16 : p 2 5) (_x10 : p 1 4) (_x26 : ¬ p 5 6) (_x12 : p 1 6) (_x2 : p 0 2) (_x9 : ¬ p 1 3) : False := by
  have h0 : p 4 6 := Classical.byContradiction (fun t => c10444 h t)
  have h1 : ¬ p 3 7 := fun t => c10225 h t
  have h2 : ¬ p 0 1 := fun t => c716 h _x2 t _x12 h0 _x23 _x16
  have h3 : ¬ p 0 6 := fun t => c746 h t _x2 _x16 _x23 _x10 _x12
  exact c8901 h _x26 h2 h1 h3 _x9
theorem c10447 (_x10 : p 1 4) (_x26 : ¬ p 5 6) (_x12 : p 1 6) (_x25 : ¬ p 4 7) (_x2 : p 0 2) (_x4 : p 0 4) (_x17 : p 2 6) (_x9 : ¬ p 1 3) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : p 4 6 := Classical.byContradiction (fun t => c10444 h t)
  have h2 : ¬ p 0 3 := fun t => c5541 h t _x2
  have h3 : p 2 3 := Classical.byContradiction (fun t => c10445 h t _x10 _x25 _x2 _x17 _x9)
  have h4 : ¬ p 3 6 := fun t => c188 h _x4 _x2 h3 t _x12 _x10
  have h5 : p 2 5 := Classical.byContradiction (fun t => c9033 h h0 t _x25 h4 _x26)
  have h6 : ¬ p 0 5 := fun t => c764 h t _x4 _x10 _x12 _x17 h5
  have h7 : ¬ p 4 5 := fun t => c10446 h t h5 _x10 _x26 _x12 _x2 _x9
  have h8 : p 0 1 := Classical.byContradiction (fun t => c1185 h h6 t _x9 h0 _x25 h7)
  have h9 : p 2 7 := Classical.byContradiction (fun t => c9037 h h0 h6 t h2 h7)
  have h10 : p 0 7 := Classical.byContradiction (fun t => c1981 h t h2 h4 _x26 h7 _x25)
  exact c918 h h10 h8 _x10 h1 _x17 h9
theorem c10448 (_x26 : ¬ p 5 6) (_x12 : p 1 6) (_x25 : ¬ p 4 7) (_x2 : p 0 2) (_x4 : p 0 4) (_x17 : p 2 6) (_x9 : ¬ p 1 3) : False := by
  have h0 : p 4 6 := Classical.byContradiction (fun t => c10444 h t)
  have h1 : ¬ p 3 7 := fun t => c10225 h t
  have h2 : ¬ p 0 3 := fun t => c5541 h t _x2
  have h3 : ¬ p 1 4 := fun t => c10447 h t _x26 _x12 _x25 _x2 _x4 _x17 _x9
  have h4 : p 2 5 := Classical.byContradiction (fun t => c8930 h t _x9 h1 h3)
  have h5 : p 0 5 := Classical.byContradiction (fun t => c9425 h t _x9 h3 h2 _x25)
  have h6 : p 3 6 := Classical.byContradiction (fun t => c8918 h _x26 _x9 t _x25 h3)
  have h7 : ¬ p 1 5 := fun t => c744 h _x4 _x2 h4 t _x12 h0
  have h8 : ¬ p 2 3 := fun t => c1620 h h5 _x4 h0 h6 t h4
  exact c9085 h h8 h1 h3 h7
theorem c10449 (_x10 : p 1 4) (_x12 : p 1 6) (_x25 : ¬ p 4 7) (_x2 : p 0 2) (_x4 : p 0 4) (_x17 : p 2 6) (_x9 : ¬ p 1 3) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : p 5 6 := Classical.byContradiction (fun t => c10448 h t _x12 _x25 _x2 _x4 _x17 _x9)
  have h2 : ¬ p 1 5 := fun t => c756 h _x4 _x2 _x17 h1 t _x10
  have h3 : ¬ p 2 5 := fun t => c748 h _x4 _x2 t h1 _x12 _x10
  exact c9190 h h0 h3 _x25 h2 _x9
theorem c10450 (_x12 : p 1 6) (_x25 : ¬ p 4 7) (_x2 : p 0 2) (_x4 : p 0 4) (_x17 : p 2 6) (_x9 : ¬ p 1 3) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : p 4 6 := Classical.byContradiction (fun t => c10444 h t)
  have h2 : ¬ p 0 3 := fun t => c5541 h t _x2
  have h3 : p 5 6 := Classical.byContradiction (fun t => c10448 h t _x12 _x25 _x2 _x4 _x17 _x9)
  have h4 : ¬ p 1 4 := fun t => c10449 h t _x12 _x25 _x2 _x4 _x17 _x9
  have h5 : p 2 5 := Classical.byContradiction (fun t => c8930 h t _x9 h0 h4)
  have h6 : p 0 5 := Classical.byContradiction (fun t => c9425 h t _x9 h4 h2 _x25)
  have h7 : ¬ p 1 5 := fun t => c744 h _x4 _x2 h5 t _x12 h1
  have h8 : ¬ p 1 2 := fun t => c778 h h6 _x4 h1 _x12 t h5
  have h9 : p 2 3 := Classical.byContradiction (fun t => c9085 h t h0 h4 h7)
  have h10 : p 3 5 := Classical.byContradiction (fun t => c9078 h h0 _x25 t h8 h7)
  exact c1520 h _x4 _x2 h9 h10 h3 h1
theorem c10451 (_x26 : ¬ p 5 6) (_x14 : p 2 3) (_x12 : ¬ p 1 6) (_x25 : ¬ p 4 7) (_x3 : ¬ p 0 3) (_x4 : p 0 4) (_x17 : p 2 6) (_x9 : ¬ p 1 3) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : p 4 6 := Classical.byContradiction (fun t => c10444 h t)
  have h2 : p 1 2 := Classical.byContradiction (fun t => c9080 h t _x26 _x12 _x25)
  have h3 : p 0 1 := Classical.byContradiction (fun t => c9340 h t _x26 _x3 h0 _x12)
  have h4 : p 4 5 := Classical.byContradiction (fun t => c2513 h _x12 _x9 h0 _x25 t _x26)
  have h5 : p 0 7 := Classical.byContradiction (fun t => c9351 h _x26 _x9 _x3 _x12 t)
  have h6 : ¬ p 3 6 := fun t => c124 h _x4 h3 h2 _x14 t h1
  have h7 : ¬ p 0 5 := fun t => c682 h t h3 h2 _x17 h1 h4
  have h8 : ¬ p 1 7 := fun t => c968 h h5 _x4 h1 _x17 h2 t
  exact c9362 h h8 h6 _x12 h7 _x3
theorem c10452 (_x10 : p 1 4) (_x25 : ¬ p 4 7) (_x2 : p 0 2) (_x4 : p 0 4) (_x17 : p 2 6) (_x9 : ¬ p 1 3) : False := by
  have h0 : p 4 6 := Classical.byContradiction (fun t => c10444 h t)
  have h1 : ¬ p 3 7 := fun t => c10225 h t
  have h2 : ¬ p 1 6 := fun t => c10450 h t _x25 _x2 _x4 _x17 _x9
  have h3 : ¬ p 0 3 := fun t => c5541 h t _x2
  have h4 : p 2 3 := Classical.byContradiction (fun t => c10445 h t _x10 _x25 _x2 _x17 _x9)
  have h5 : p 5 6 := Classical.byContradiction (fun t => c10451 h t h4 h2 _x25 h3 _x4 _x17 _x9)
  have h6 : ¬ p 1 5 := fun t => c756 h _x4 _x2 _x17 h5 t _x10
  have h7 : ¬ p 3 5 := fun t => c1520 h _x4 _x2 h4 t h5 h0
  have h8 : p 2 5 := Classical.byContradiction (fun t => c9190 h h1 t _x25 h6 _x9)
  have h9 : p 0 6 := Classical.byContradiction (fun t => c9262 h h2 h3 t h1 h6)
  have h10 : p 1 2 := Classical.byContradiction (fun t => c8908 h _x9 t h7 _x25)
  exact c758 h h9 _x4 _x10 h10 h8 h5
theorem c10453 (_x26 : ¬ p 5 6) (_x10 : ¬ p 1 4) (_x12 : ¬ p 1 6) (_x25 : ¬ p 4 7) (_x3 : ¬ p 0 3) (_x17 : p 2 6) (_x9 : ¬ p 1 3) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : p 0 5 := Classical.byContradiction (fun t => c9425 h t _x9 _x10 _x3 _x25)
  have h2 : p 1 2 := Classical.byContradiction (fun t => c9080 h t _x26 _x12 _x25)
  have h3 : p 0 1 := Classical.byContradiction (fun t => c9340 h t _x26 _x3 h0 _x12)
  have h4 : p 3 6 := Classical.byContradiction (fun t => c8918 h _x26 _x9 t _x25 _x10)
  have h5 : p 3 5 := Classical.byContradiction (fun t => c2535 h _x12 _x10 _x25 h0 t _x26)
  exact c370 h h1 h3 h2 _x17 h4 h5
theorem c10454 (_x21 : p 3 6) (_x25 : ¬ p 4 7) (_x2 : p 0 2) (_x4 : p 0 4) (_x17 : p 2 6) (_x9 : ¬ p 1 3) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : p 4 6 := Classical.byContradiction (fun t => c10444 h t)
  have h2 : ¬ p 0 3 := fun t => c5541 h t _x2
  have h3 : ¬ p 1 4 := fun t => c10452 h t _x25 _x2 _x4 _x17 _x9
  have h4 : p 0 5 := Classical.byContradiction (fun t => c9425 h t _x9 h3 h2 _x25)
  have h5 : p 2 5 := Classical.byContradiction (fun t => c8930 h t _x9 h0 h3)
  have h6 : ¬ p 3 5 := fun t => c1540 h _x4 _x2 h5 t _x21 h1
  have h7 : ¬ p 2 3 := fun t => c1620 h h4 _x4 h1 _x21 t h5
  have h8 : p 2 7 := Classical.byContradiction (fun t => c8924 h h6 _x9 t h3)
  have h9 : p 0 1 := Classical.byContradiction (fun t => c9332 h h6 t h2 h3 _x25)
  have h10 : p 1 7 := Classical.byContradiction (fun t => c9084 h t h7 h6 h3)
  exact c932 h _x4 h9 h10 h8 _x17 h1
theorem c10455 (_x25 : ¬ p 4 7) (_x2 : p 0 2) (_x4 : p 0 4) (_x17 : p 2 6) (_x9 : ¬ p 1 3) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : p 4 6 := Classical.byContradiction (fun t => c10444 h t)
  have h2 : ¬ p 0 3 := fun t => c5541 h t _x2
  have h3 : ¬ p 1 6 := fun t => c10450 h t _x25 _x2 _x4 _x17 _x9
  have h4 : ¬ p 1 4 := fun t => c10452 h t _x25 _x2 _x4 _x17 _x9
  have h5 : p 2 5 := Classical.byContradiction (fun t => c8930 h t _x9 h0 h4)
  have h6 : p 5 6 := Classical.byContradiction (fun t => c10453 h t h4 h3 _x25 h2 _x17 _x9)
  have h7 : ¬ p 3 6 := fun t => c10454 h t _x25 _x2 _x4 _x17 _x9
  have h8 : p 0 7 := Classical.byContradiction (fun t => c1329 h t h2 h7 h3 h4 _x25)
  have h9 : p 2 7 := Classical.byContradiction (fun t => c9223 h h3 h7 t h0 h4)
  exact c1934 h h8 _x4 h1 h6 h5 h9
theorem c10456 (_x23 : p 4 5) (_x18 : ¬ p 2 7) (_x6 : p 0 6) (_x13 : ¬ p 1 7) (_x12 : p 1 6) (_x10 : p 1 4) (_x2 : p 0 2) (_x17 : p 2 6) (_x9 : ¬ p 1 3) : False := by
  have h0 : ¬ p 0 3 := fun t => c5541 h t _x2
  have h1 : ¬ p 0 5 := fun t => c750 h t _x2 _x17 _x12 _x10 _x23
  have h2 : ¬ p 2 5 := fun t => c746 h _x6 _x2 t _x23 _x10 _x12
  exact c571 h h1 h0 _x9 _x13 _x18 h2
theorem c10457 (_x6 : p 0 6) (_x13 : ¬ p 1 7) (_x12 : p 1 6) (_x10 : p 1 4) (_x25 : p 4 7) (_x2 : p 0 2) (_x17 : p 2 6) (_x9 : ¬ p 1 3) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : p 4 6 := Classical.byContradiction (fun t => c10444 h t)
  have h2 : ¬ p 0 3 := fun t => c5541 h t _x2
  have h3 : ¬ p 2 7 := fun t => c956 h _x6 _x2 t _x25 _x10 _x12
  have h4 : ¬ p 4 5 := fun t => c10456 h t h3 _x6 _x13 _x12 _x10 _x2 _x17 _x9
  have h5 : p 0 5 := Classical.byContradiction (fun t => c9037 h h0 t h3 h2 h4)
  have h6 : p 1 5 := Classical.byContradiction (fun t => c8997 h h0 _x9 h4 t h3)
  exact c754 h h5 _x2 _x17 h1 _x10 h6
theorem c10458 (_x12 : p 1 6) (_x10 : p 1 4) (_x2 : p 0 2) (_x4 : p 0 4) (_x17 : p 2 6) (_x9 : ¬ p 1 3) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : p 4 7 := Classical.byContradiction (fun t => c10455 h t _x2 _x4 _x17 _x9)
  have h2 : ¬ p 0 3 := fun t => c5541 h t _x2
  have h3 : ¬ p 1 7 := fun t => c948 h _x4 _x2 _x17 _x12 t h1
  have h4 : ¬ p 0 7 := fun t => c946 h t _x2 _x17 _x12 _x10 h1
  have h5 : ¬ p 0 6 := fun t => c10457 h t h3 _x12 _x10 h1 _x2 _x17 _x9
  have h6 : p 5 6 := Classical.byContradiction (fun t => c8926 h t _x9 h2 h3 h5)
  have h7 : ¬ p 1 5 := fun t => c756 h _x4 _x2 _x17 h6 t _x10
  have h8 : ¬ p 2 5 := fun t => c748 h _x4 _x2 t h6 _x12 _x10
  have h9 : p 3 4 := Classical.byContradiction (fun t => c9197 h h3 h8 t h7 h0)
  have h10 : p 3 6 := Classical.byContradiction (fun t => c8928 h t _x9 h7 h4 h5)
  have h11 : p 1 2 := Classical.byContradiction (fun t => c8902 h h8 _x9 h4 h2 t)
  exact c178 h _x4 _x2 h11 _x12 h10 h9
theorem c10459 (_x26 : ¬ p 5 6) (_x12 : ¬ p 1 6) (_x10 : p 1 4) (_x25 : p 4 7) (_x2 : p 0 2) (_x17 : p 2 6) (_x9 : ¬ p 1 3) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : p 4 6 := Classical.byContradiction (fun t => c10444 h t)
  have h2 : ¬ p 0 3 := fun t => c5541 h t _x2
  have h3 : p 0 1 := Classical.byContradiction (fun t => c9340 h t _x26 h2 h0 _x12)
  have h4 : p 0 7 := Classical.byContradiction (fun t => c9351 h _x26 _x9 h2 _x12 t)
  have h5 : ¬ p 1 7 := fun t => c936 h _x2 h3 t _x25 h1 _x17
  have h6 : ¬ p 2 7 := fun t => c918 h h4 h3 _x10 h1 _x17 t
  have h7 : p 0 5 := Classical.byContradiction (fun t => c1409 h t h2 h0 h5 _x12 _x26)
  have h8 : p 2 5 := Classical.byContradiction (fun t => c2391 h _x12 _x9 h0 h6 t _x26)
  exact c694 h h7 h3 _x10 h1 _x17 h8
theorem c10460 (_x16 : p 2 5) (_x21 : p 3 6) (_x6 : p 0 6) (_x26 : p 5 6) (_x10 : p 1 4) (_x25 : p 4 7) (_x2 : p 0 2) (_x4 : p 0 4) (_x9 : ¬ p 1 3) : False := by
  have h0 : p 4 6 := Classical.byContradiction (fun t => c10444 h t)
  have h1 : ¬ p 0 1 := fun t => c696 h _x2 t _x10 h0 _x26 _x16
  have h2 : ¬ p 0 7 := fun t => c1902 h t _x2 _x16 _x26 h0 _x25
  have h3 : ¬ p 3 4 := fun t => c1546 h _x4 _x2 _x16 _x26 _x21 t
  have h4 : ¬ p 2 7 := fun t => c1936 h _x6 _x4 _x25 t _x16 _x26
  exact c9369 h h2 h3 h4 h1 _x9
theorem c10461 (_x18 : ¬ p 2 7) (_x16 : ¬ p 2 5) (_x11 : ¬ p 1 5) (_x26 : p 5 6) (_x25 : p 4 7) (_x2 : p 0 2) (_x17 : p 2 6) (_x9 : ¬ p 1 3) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : ¬ p 0 3 := fun t => c5541 h t _x2
  have h2 : p 0 7 := Classical.byContradiction (fun t => c569 h t h1 _x9 _x11 _x16 _x18)
  have h3 : p 4 5 := Classical.byContradiction (fun t => c8997 h h0 _x9 t _x11 _x18)
  exact c1910 h h2 _x2 _x17 _x26 h3 _x25
theorem c10462 (_x21 : p 3 6) (_x10 : p 1 4) (_x2 : p 0 2) (_x4 : p 0 4) (_x17 : p 2 6) (_x9 : ¬ p 1 3) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : p 4 6 := Classical.byContradiction (fun t => c10444 h t)
  have h2 : ¬ p 0 3 := fun t => c5541 h t _x2
  have h3 : ¬ p 1 6 := fun t => c10458 h t _x10 _x2 _x4 _x17 _x9
  have h4 : p 4 7 := Classical.byContradiction (fun t => c10455 h t _x2 _x4 _x17 _x9)
  have h5 : p 5 6 := Classical.byContradiction (fun t => c10459 h t h3 _x10 h4 _x2 _x17 _x9)
  have h6 : ¬ p 1 5 := fun t => c756 h _x4 _x2 _x17 h5 t _x10
  have h7 : p 0 6 := Classical.byContradiction (fun t => c9262 h h3 h2 t h0 h6)
  have h8 : ¬ p 2 5 := fun t => c10460 h t _x21 h7 h5 _x10 h4 _x2 _x4 _x9
  have h9 : p 2 7 := Classical.byContradiction (fun t => c10461 h t h8 h6 h5 h4 _x2 _x17 _x9)
  have h10 : ¬ p 1 7 := fun t => c952 h h7 _x2 h9 t _x10 h1
  have h11 : ¬ p 3 4 := fun t => c1774 h h7 _x2 h9 h4 t _x21
  exact c9189 h h10 _x9 h8 h11
theorem c10463 (_x10 : p 1 4) (_x2 : p 0 2) (_x4 : p 0 4) (_x17 : p 2 6) (_x9 : ¬ p 1 3) : False := by
  have h0 : p 4 6 := Classical.byContradiction (fun t => c10444 h t)
  have h1 : ¬ p 3 7 := fun t => c10225 h t
  have h2 : p 4 7 := Classical.byContradiction (fun t => c10455 h t _x2 _x4 _x17 _x9)
  have h3 : ¬ p 0 3 := fun t => c5541 h t _x2
  have h4 : ¬ p 1 6 := fun t => c10458 h t _x10 _x2 _x4 _x17 _x9
  have h5 : p 5 6 := Classical.byContradiction (fun t => c10459 h t h4 _x10 h2 _x2 _x17 _x9)
  have h6 : ¬ p 1 5 := fun t => c756 h _x4 _x2 _x17 h5 t _x10
  have h7 : p 0 6 := Classical.byContradiction (fun t => c9262 h h4 h3 t h1 h6)
  have h8 : ¬ p 3 6 := fun t => c10462 h t _x10 _x2 _x4 _x17 _x9
  have h9 : p 0 7 := Classical.byContradiction (fun t => c9316 h h8 h3 t h4 h6)
  have h10 : ¬ p 2 5 := fun t => c1902 h h9 _x2 t h5 h0 h2
  exact c8608 h h1 h2 h4 h9 h10 h8 _x9 _x10 h7
theorem c10464 (_x21 : p 3 6) (_x14 : p 2 3) (_x6 : p 0 6) (_x10 : ¬ p 1 4) (_x25 : p 4 7) (_x2 : p 0 2) (_x4 : p 0 4) (_x9 : ¬ p 1 3) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : p 4 6 := Classical.byContradiction (fun t => c10444 h t)
  have h2 : p 2 5 := Classical.byContradiction (fun t => c8930 h t _x9 h0 _x10)
  have h3 : ¬ p 3 5 := fun t => c1540 h _x4 _x2 h2 t _x21 h1
  have h4 : ¬ p 2 7 := fun t => c1810 h _x6 _x4 _x25 t _x14 _x21
  exact c8924 h h3 _x9 h4 _x10
theorem c10465 (_x12 : p 1 6) (_x26 : ¬ p 5 6) (_x2 : p 0 2) (_x4 : p 0 4) (_x17 : p 2 6) (_x9 : ¬ p 1 3) : False := by
  have h0 : p 4 6 := Classical.byContradiction (fun t => c10444 h t)
  have h1 : ¬ p 3 7 := fun t => c10225 h t
  have h2 : ¬ p 1 4 := fun t => c10463 h t _x2 _x4 _x17 _x9
  have h3 : p 2 5 := Classical.byContradiction (fun t => c8930 h t _x9 h1 h2)
  have h4 : p 4 7 := Classical.byContradiction (fun t => c10455 h t _x2 _x4 _x17 _x9)
  have h5 : ¬ p 0 3 := fun t => c5541 h t _x2
  have h6 : ¬ p 1 7 := fun t => c948 h _x4 _x2 _x17 _x12 t h4
  have h7 : ¬ p 1 5 := fun t => c744 h _x4 _x2 h3 t _x12 h0
  have h8 : p 0 6 := Classical.byContradiction (fun t => c8926 h _x26 _x9 h5 h6 t)
  have h9 : p 2 3 := Classical.byContradiction (fun t => c9085 h t h1 h2 h7)
  have h10 : ¬ p 3 6 := fun t => c10464 h t h9 h8 h2 h4 _x2 _x4 _x9
  have h11 : p 0 7 := Classical.byContradiction (fun t => c1405 h t h5 h10 _x26 h7 h6)
  have h12 : p 4 5 := Classical.byContradiction (fun t => c2525 h h6 h2 t _x26 h10 h1)
  exact c1960 h h11 h8 _x17 h3 h12 h4
theorem c10466 (_x26 : ¬ p 5 6) (_x2 : p 0 2) (_x4 : p 0 4) (_x17 : p 2 6) (_x9 : ¬ p 1 3) : False := by
  have h0 : p 4 6 := Classical.byContradiction (fun t => c10444 h t)
  have h1 : ¬ p 3 7 := fun t => c10225 h t
  have h2 : ¬ p 1 4 := fun t => c10463 h t _x2 _x4 _x17 _x9
  have h3 : p 2 5 := Classical.byContradiction (fun t => c8930 h t _x9 h1 h2)
  have h4 : p 4 7 := Classical.byContradiction (fun t => c10455 h t _x2 _x4 _x17 _x9)
  have h5 : ¬ p 0 3 := fun t => c5541 h t _x2
  have h6 : ¬ p 1 6 := fun t => c10465 h t _x26 _x2 _x4 _x17 _x9
  have h7 : p 0 1 := Classical.byContradiction (fun t => c9340 h t _x26 h5 h1 h6)
  have h8 : p 0 7 := Classical.byContradiction (fun t => c9351 h _x26 _x9 h5 h6 t)
  have h9 : ¬ p 1 7 := fun t => c936 h _x2 h7 t h4 h0 _x17
  have h10 : ¬ p 0 5 := fun t => c1942 h h8 t h3 _x17 h0 h4
  exact c1409 h h10 h5 h1 h9 h6 _x26
theorem c10467 (_x2 : p 0 2) (_x4 : p 0 4) (_x17 : p 2 6) (_x9 : ¬ p 1 3) : False := by
  have h0 : p 4 6 := Classical.byContradiction (fun t => c10444 h t)
  have h1 : ¬ p 3 7 := fun t => c10225 h t
  have h2 : ¬ p 0 3 := fun t => c5541 h t _x2
  have h3 : p 4 7 := Classical.byContradiction (fun t => c10455 h t _x2 _x4 _x17 _x9)
  have h4 : ¬ p 1 4 := fun t => c10463 h t _x2 _x4 _x17 _x9
  have h5 : p 2 5 := Classical.byContradiction (fun t => c8930 h t _x9 h1 h4)
  have h6 : p 5 6 := Classical.byContradiction (fun t => c10466 h t _x2 _x4 _x17 _x9)
  have h7 : ¬ p 0 7 := fun t => c1902 h t _x2 h5 h6 h0 h3
  have h8 : p 4 5 := Classical.byContradiction (fun t => c9404 h _x9 h2 h7 h4 t)
  have h9 : p 2 7 := Classical.byContradiction (fun t => c9112 h _x9 t h7 h2 h4)
  have h10 : ¬ p 0 6 := fun t => c1936 h t _x4 h3 h9 h5 h6
  have h11 : ¬ p 0 5 := fun t => c1938 h t _x4 h3 h9 _x17 h6
  have h12 : p 1 6 := Classical.byContradiction (fun t => c9254 h h11 h1 _x9 h10 t)
  have h13 : ¬ p 1 7 := fun t => c948 h _x4 _x2 _x17 h12 t h3
  have h14 : ¬ p 1 2 := fun t => c732 h _x4 _x2 t h12 h6 h8
  exact c7979 h h11 _x4 _x2 h14 h13 _x9 h12 h3 h2 _x17 h10
theorem c10468 (_x3 : ¬ p 0 3) (_x12 : p 1 6) (_x10 : p 1 4) (_x26 : ¬ p 5 6) (_x1 : p 0 1) (_x25 : ¬ p 4 7) (_x2 : ¬ p 0 2) (_x4 : p 0 4) (_x17 : p 2 6) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : p 0 6 := Classical.byContradiction (fun t => c9054 h _x26 _x2 _x25 t)
  have h2 : p 4 5 := Classical.byContradiction (fun t => c9051 h h0 _x2 t _x3)
  have h3 : p 3 5 := Classical.byContradiction (fun t => c9052 h _x2 _x3 t _x25)
  have h4 : ¬ p 2 5 := fun t => c690 h h1 _x1 _x10 h2 t _x17
  have h5 : ¬ p 3 6 := fun t => c1096 h _x4 _x1 _x12 t h3 h2
  exact c9033 h h0 h4 _x25 h5 _x26
theorem c10469 (_x12 : p 1 6) (_x10 : p 1 4) (_x26 : ¬ p 5 6) (_x25 : ¬ p 4 7) (_x4 : p 0 4) (_x17 : p 2 6) (_x9 : ¬ p 1 3) : False := by
  have h0 : p 4 6 := Classical.byContradiction (fun t => c10444 h t)
  have h1 : ¬ p 3 7 := fun t => c10225 h t
  have h2 : ¬ p 0 2 := fun t => c10467 h t _x4 _x17 _x9
  have h3 : p 0 1 := Classical.byContradiction (fun t => c9118 h h1 _x9 t h2 _x25)
  have h4 : p 0 3 := Classical.byContradiction (fun t => c10468 h t _x12 _x10 _x26 h3 _x25 h2 _x4 _x17)
  have h5 : ¬ p 2 3 := fun t => c220 h _x4 h4 t _x17 _x12 _x10
  have h6 : p 3 6 := Classical.byContradiction (fun t => c9039 h h5 _x26 t _x25)
  have h7 : p 1 5 := Classical.byContradiction (fun t => c9089 h _x9 h5 t _x25)
  have h8 : ¬ p 0 5 := fun t => c1138 h t h4 h6 h0 _x10 h7
  have h9 : ¬ p 1 2 := fun t => c228 h _x4 h4 h6 _x17 t _x10
  exact c8904 h _x9 h8 h2 h1 h9
theorem c10470 (_x10 : p 1 4) (_x26 : ¬ p 5 6) (_x25 : ¬ p 4 7) (_x4 : p 0 4) (_x17 : p 2 6) (_x9 : ¬ p 1 3) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : ¬ p 0 2 := fun t => c10467 h t _x4 _x17 _x9
  have h2 : p 0 6 := Classical.byContradiction (fun t => c9054 h _x26 h1 _x25 t)
  have h3 : p 0 1 := Classical.byContradiction (fun t => c9118 h h0 _x9 t h1 _x25)
  have h4 : ¬ p 1 6 := fun t => c10469 h t _x10 _x26 _x25 _x4 _x17 _x9
  have h5 : p 1 2 := Classical.byContradiction (fun t => c9080 h t _x26 h4 _x25)
  have h6 : p 3 4 := Classical.byContradiction (fun t => c8921 h _x25 _x9 h4 t _x26)
  have h7 : p 4 5 := Classical.byContradiction (fun t => c2513 h h4 _x9 h0 _x25 t _x26)
  have h8 : ¬ p 0 5 := fun t => c790 h h2 t h7 _x10 h5 _x17
  have h9 : ¬ p 0 3 := fun t => c222 h h2 t h6 _x10 h5 _x17
  have h10 : ¬ p 2 5 := fun t => c690 h h2 h3 _x10 h7 t _x17
  exact c9122 h h10 h8 h0 _x25 h9
theorem c10471 (_x26 : ¬ p 5 6) (_x25 : ¬ p 4 7) (_x4 : p 0 4) (_x17 : p 2 6) (_x9 : ¬ p 1 3) : False := by
  have h0 : p 4 6 := Classical.byContradiction (fun t => c10444 h t)
  have h1 : ¬ p 3 7 := fun t => c10225 h t
  have h2 : ¬ p 0 2 := fun t => c10467 h t _x4 _x17 _x9
  have h3 : p 0 1 := Classical.byContradiction (fun t => c9118 h h1 _x9 t h2 _x25)
  have h4 : p 0 6 := Classical.byContradiction (fun t => c9054 h _x26 h2 _x25 t)
  have h5 : ¬ p 1 4 := fun t => c10470 h t _x26 _x25 _x4 _x17 _x9
  have h6 : p 2 5 := Classical.byContradiction (fun t => c8930 h t _x9 h1 h5)
  have h7 : p 0 7 := Classical.byContradiction (fun t => c9407 h h1 h2 h5 t _x9)
  have h8 : p 3 6 := Classical.byContradiction (fun t => c8918 h _x26 _x9 t _x25 h5)
  have h9 : ¬ p 1 5 := fun t => c700 h _x4 h3 t h6 _x17 h0
  have h10 : p 2 3 := Classical.byContradiction (fun t => c9085 h t h1 h5 h9)
  have h11 : ¬ p 2 7 := fun t => c1808 h h7 _x4 h0 h8 h10 t
  have h12 : ¬ p 4 5 := fun t => c1614 h h4 _x4 t h6 h10 h8
  exact c8997 h h1 _x9 h12 h9 h11
theorem c10472 (_x3 : ¬ p 0 3) (_x12 : p 1 6) (_x26 : p 5 6) (_x1 : p 0 1) (_x25 : ¬ p 4 7) (_x2 : ¬ p 0 2) (_x4 : p 0 4) (_x17 : p 2 6) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : p 4 5 := Classical.byContradiction (fun t => c9051 h h0 _x2 t _x3)
  have h2 : p 3 5 := Classical.byContradiction (fun t => c9052 h _x2 _x3 t _x25)
  have h3 : ¬ p 2 5 := fun t => c712 h _x4 _x1 _x12 _x17 t h1
  have h4 : ¬ p 3 4 := fun t => c1102 h _x4 _x1 _x12 _x26 h2 t
  exact c9162 h h3 _x25 h4 _x3 _x2
theorem c10473 (_x12 : p 1 6) (_x10 : p 1 4) (_x25 : ¬ p 4 7) (_x4 : p 0 4) (_x17 : p 2 6) (_x9 : ¬ p 1 3) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : p 4 6 := Classical.byContradiction (fun t => c10444 h t)
  have h2 : p 5 6 := Classical.byContradiction (fun t => c10471 h t _x25 _x4 _x17 _x9)
  have h3 : ¬ p 0 2 := fun t => c10467 h t _x4 _x17 _x9
  have h4 : p 0 1 := Classical.byContradiction (fun t => c9118 h h0 _x9 t h3 _x25)
  have h5 : p 0 3 := Classical.byContradiction (fun t => c10472 h t _x12 h2 h4 _x25 h3 _x4 _x17)
  have h6 : ¬ p 2 3 := fun t => c220 h _x4 h5 t _x17 _x12 _x10
  have h7 : ¬ p 3 5 := fun t => c1080 h h5 h4 _x10 h1 h2 t
  have h8 : p 1 5 := Classical.byContradiction (fun t => c9089 h _x9 h6 t _x25)
  have h9 : p 0 5 := Classical.byContradiction (fun t => c9399 h t _x25 h0 h3 h7)
  have h10 : p 1 2 := Classical.byContradiction (fun t => c8908 h _x9 t h7 _x25)
  exact c780 h h9 _x4 h1 _x17 h10 h8
theorem c10474 (_x3 : ¬ p 0 3) (_x10 : p 1 4) (_x25 : ¬ p 4 7) (_x4 : p 0 4) (_x17 : p 2 6) (_x9 : ¬ p 1 3) : False := by
  have h0 : p 4 6 := Classical.byContradiction (fun t => c10444 h t)
  have h1 : ¬ p 3 7 := fun t => c10225 h t
  have h2 : ¬ p 1 6 := fun t => c10473 h t _x10 _x25 _x4 _x17 _x9
  have h3 : p 5 6 := Classical.byContradiction (fun t => c10471 h t _x25 _x4 _x17 _x9)
  have h4 : ¬ p 0 2 := fun t => c10467 h t _x4 _x17 _x9
  have h5 : p 0 1 := Classical.byContradiction (fun t => c9118 h h1 _x9 t h4 _x25)
  have h6 : p 4 5 := Classical.byContradiction (fun t => c9051 h h1 h4 t _x3)
  have h7 : p 3 5 := Classical.byContradiction (fun t => c9052 h h4 _x3 t _x25)
  have h8 : p 1 7 := Classical.byContradiction (fun t => c9105 h _x9 t _x3 _x25 h4)
  have h9 : ¬ p 1 2 := fun t => c684 h _x4 h5 t _x17 h3 h6
  have h10 : ¬ p 2 7 := fun t => c932 h _x4 h5 h8 t _x17 h0
  have h11 : p 1 5 := Classical.byContradiction (fun t => c9005 h h1 h9 h4 t _x3)
  have h12 : p 3 6 := Classical.byContradiction (fun t => c9236 h h1 _x25 t h9 h2)
  have h13 : p 0 6 := Classical.byContradiction (fun t => c659 h t _x3 h1 h10 h9 h2)
  exact c1146 h h13 _x4 _x10 h11 h7 h12
theorem c10475 (_x10 : p 1 4) (_x25 : ¬ p 4 7) (_x4 : p 0 4) (_x17 : p 2 6) (_x9 : ¬ p 1 3) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : p 4 6 := Classical.byContradiction (fun t => c10444 h t)
  have h2 : p 5 6 := Classical.byContradiction (fun t => c10471 h t _x25 _x4 _x17 _x9)
  have h3 : ¬ p 0 2 := fun t => c10467 h t _x4 _x17 _x9
  have h4 : p 0 1 := Classical.byContradiction (fun t => c9118 h h0 _x9 t h3 _x25)
  have h5 : p 0 3 := Classical.byContradiction (fun t => c10474 h t _x10 _x25 _x4 _x17 _x9)
  have h6 : ¬ p 2 3 := fun t => c154 h h5 h4 _x10 h1 _x17 t
  have h7 : ¬ p 3 5 := fun t => c1080 h h5 h4 _x10 h1 h2 t
  have h8 : p 1 5 := Classical.byContradiction (fun t => c9089 h _x9 h6 t _x25)
  have h9 : p 0 5 := Classical.byContradiction (fun t => c9399 h t _x25 h0 h3 h7)
  have h10 : p 1 2 := Classical.byContradiction (fun t => c8908 h _x9 t h7 _x25)
  exact c780 h h9 _x4 h1 _x17 h10 h8
theorem c10476 (_x25 : ¬ p 4 7) (_x4 : p 0 4) (_x17 : p 2 6) (_x9 : ¬ p 1 3) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : p 4 6 := Classical.byContradiction (fun t => c10444 h t)
  have h2 : ¬ p 0 2 := fun t => c10467 h t _x4 _x17 _x9
  have h3 : p 0 1 := Classical.byContradiction (fun t => c9118 h h0 _x9 t h2 _x25)
  have h4 : p 5 6 := Classical.byContradiction (fun t => c10471 h t _x25 _x4 _x17 _x9)
  have h5 : ¬ p 1 4 := fun t => c10475 h t _x25 _x4 _x17 _x9
  have h6 : p 2 5 := Classical.byContradiction (fun t => c8930 h t _x9 h0 h5)
  have h7 : ¬ p 1 5 := fun t => c700 h _x4 h3 t h6 _x17 h1
  have h8 : ¬ p 1 2 := fun t => c680 h _x4 h3 t h6 h4 h1
  have h9 : p 2 3 := Classical.byContradiction (fun t => c9085 h t h0 h5 h7)
  have h10 : p 0 3 := Classical.byContradiction (fun t => c9005 h h0 h8 h2 h7 t)
  exact c1568 h _x4 h10 h9 h6 h4 h1
theorem c10477 (_x16 : p 2 5) (_x12 : p 1 6) (_x23 : p 4 5) (_x10 : p 1 4) (_x26 : ¬ p 5 6) (_x4 : p 0 4) (_x17 : p 2 6) (_x9 : ¬ p 1 3) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : ¬ p 0 2 := fun t => c10467 h t _x4 _x17 _x9
  have h2 : ¬ p 0 1 := fun t => c712 h _x4 t _x12 _x17 _x16 _x23
  have h3 : ¬ p 0 5 := fun t => c764 h t _x4 _x10 _x12 _x17 _x16
  have h4 : p 0 6 := Classical.byContradiction (fun t => c8901 h _x26 h2 h0 t _x9)
  have h5 : p 1 2 := Classical.byContradiction (fun t => c8904 h _x9 h3 h1 h0 t)
  exact c776 h h4 _x4 _x23 _x16 h5 _x12
theorem c10478 (_x12 : p 1 6) (_x3 : ¬ p 0 3) (_x10 : p 1 4) (_x26 : ¬ p 5 6) (_x4 : p 0 4) (_x17 : p 2 6) (_x9 : ¬ p 1 3) : False := by
  have h0 : p 4 6 := Classical.byContradiction (fun t => c10444 h t)
  have h1 : ¬ p 3 7 := fun t => c10225 h t
  have h2 : ¬ p 0 2 := fun t => c10467 h t _x4 _x17 _x9
  have h3 : p 4 5 := Classical.byContradiction (fun t => c9051 h h1 h2 t _x3)
  have h4 : p 4 7 := Classical.byContradiction (fun t => c10476 h t _x4 _x17 _x9)
  have h5 : ¬ p 2 5 := fun t => c10477 h t _x12 h3 _x10 _x26 _x4 _x17 _x9
  have h6 : p 1 7 := Classical.byContradiction (fun t => c9160 h h5 t _x9 h2 _x3)
  have h7 : p 0 1 := Classical.byContradiction (fun t => c8898 h t _x9 h1 h2 h5)
  have h8 : ¬ p 2 7 := fun t => c932 h _x4 h7 h6 t _x17 h0
  have h9 : p 0 6 := Classical.byContradiction (fun t => c1863 h t _x3 h1 h8 h5 _x26)
  have h10 : p 1 5 := Classical.byContradiction (fun t => c9014 h _x9 h8 t h2 _x3)
  have h11 : ¬ p 1 2 := fun t => c774 h h9 _x4 h3 h10 t _x17
  have h12 : ¬ p 0 5 := fun t => c1492 h h9 t h3 h4 h6 _x12
  exact c8904 h _x9 h12 h2 h1 h11
theorem c10479 (_x3 : ¬ p 0 3) (_x10 : p 1 4) (_x26 : ¬ p 5 6) (_x4 : p 0 4) (_x17 : p 2 6) (_x9 : ¬ p 1 3) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : p 4 6 := Classical.byContradiction (fun t => c10444 h t)
  have h2 : ¬ p 0 2 := fun t => c10467 h t _x4 _x17 _x9
  have h3 : ¬ p 1 6 := fun t => c10478 h t _x3 _x10 _x26 _x4 _x17 _x9
  have h4 : p 0 1 := Classical.byContradiction (fun t => c9340 h t _x26 _x3 h0 h3)
  have h5 : p 2 5 := Classical.byContradiction (fun t => c435 h _x3 h2 t _x26 h3 _x9)
  have h6 : p 0 7 := Classical.byContradiction (fun t => c9351 h _x26 _x9 _x3 h3 t)
  have h7 : ¬ p 1 5 := fun t => c700 h _x4 h4 t h5 _x17 h1
  have h8 : ¬ p 2 7 := fun t => c918 h h6 h4 _x10 h1 _x17 t
  exact c9014 h _x9 h8 h7 h2 _x3
theorem c10480 (_x5 : ¬ p 0 5) (_x6 : p 0 6) (_x3 : p 0 3) (_x10 : p 1 4) (_x2 : ¬ p 0 2) (_x17 : p 2 6) (_x9 : ¬ p 1 3) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : p 3 4 := Classical.byContradiction (fun t => c9050 h t _x2 h0 _x5)
  have h2 : p 1 2 := Classical.byContradiction (fun t => c8904 h _x9 _x5 _x2 h0 t)
  exact c222 h _x6 _x3 h1 _x10 h2 _x17
theorem c10481 (_x11 : ¬ p 1 5) (_x18 : ¬ p 2 7) (_x5 : p 0 5) (_x14 : ¬ p 2 3) (_x12 : p 1 6) (_x3 : p 0 3) (_x10 : p 1 4) (_x26 : ¬ p 5 6) (_x25 : p 4 7) (_x2 : ¬ p 0 2) (_x9 : ¬ p 1 3) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : p 4 6 := Classical.byContradiction (fun t => c10444 h t)
  have h2 : p 0 7 := Classical.byContradiction (fun t => c9309 h _x9 _x14 _x11 t _x2)
  have h3 : p 4 5 := Classical.byContradiction (fun t => c8997 h h0 _x9 t _x11 _x18)
  have h4 : ¬ p 3 6 := fun t => c1330 h h2 _x3 t _x12 _x10 _x25
  have h5 : ¬ p 1 7 := fun t => c1490 h h2 _x5 h3 h1 _x12 t
  exact c2407 h h5 _x11 _x26 h4 _x14 _x18
theorem c10482 (_x12 : p 1 6) (_x10 : p 1 4) (_x26 : ¬ p 5 6) (_x4 : p 0 4) (_x17 : p 2 6) (_x9 : ¬ p 1 3) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : p 4 6 := Classical.byContradiction (fun t => c10444 h t)
  have h2 : p 0 3 := Classical.byContradiction (fun t => c10479 h t _x10 _x26 _x4 _x17 _x9)
  have h3 : p 4 7 := Classical.byContradiction (fun t => c10476 h t _x4 _x17 _x9)
  have h4 : ¬ p 0 2 := fun t => c10467 h t _x4 _x17 _x9
  have h5 : ¬ p 2 3 := fun t => c220 h _x4 h2 t _x17 _x12 _x10
  have h6 : p 0 6 := Classical.byContradiction (fun t => c9270 h h5 _x26 t h4 h0)
  have h7 : p 0 5 := Classical.byContradiction (fun t => c10480 h t h6 h2 _x10 h4 _x17 _x9)
  have h8 : ¬ p 2 5 := fun t => c764 h h7 _x4 _x10 _x12 _x17 t
  have h9 : p 0 1 := Classical.byContradiction (fun t => c8898 h t _x9 h0 h4 h8)
  have h10 : ¬ p 2 7 := fun t => c924 h _x4 h9 _x12 _x17 t h3
  have h11 : p 1 5 := Classical.byContradiction (fun t => c10481 h t h10 h7 h5 _x12 h2 _x10 _x26 h3 h4 _x9)
  have h12 : ¬ p 3 5 := fun t => c1126 h h6 h2 t h11 _x10 h1
  have h13 : ¬ p 1 2 := fun t => c780 h h7 _x4 h1 _x17 t h11
  have h14 : ¬ p 0 7 := fun t => c1486 h t h7 h11 _x12 h1 h3
  exact c8905 h _x9 h13 h14 h4 h12
theorem c10483 (_x1 : ¬ p 0 1) (_x20 : ¬ p 3 5) (_x12 : ¬ p 1 6) (_x3 : p 0 3) (_x26 : ¬ p 5 6) (_x25 : p 4 7) (_x2 : ¬ p 0 2) (_x9 : ¬ p 1 3) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : p 4 6 := Classical.byContradiction (fun t => c10444 h t)
  have h2 : p 0 6 := Classical.byContradiction (fun t => c8901 h _x26 _x1 h0 t _x9)
  have h3 : p 2 7 := Classical.byContradiction (fun t => c9016 h _x1 t _x26 _x2 _x12)
  have h4 : p 2 3 := Classical.byContradiction (fun t => c407 h _x2 _x1 _x12 _x26 _x20 t)
  exact c1780 h h2 _x3 h4 h3 _x25 h1
theorem c10484 (_x16 : p 2 5) (_x10 : p 1 4) (_x26 : ¬ p 5 6) (_x4 : p 0 4) (_x17 : p 2 6) (_x9 : ¬ p 1 3) : False := by
  have h0 : p 4 6 := Classical.byContradiction (fun t => c10444 h t)
  have h1 : ¬ p 1 6 := fun t => c10482 h t _x10 _x26 _x4 _x17 _x9
  have h2 : p 0 3 := Classical.byContradiction (fun t => c10479 h t _x10 _x26 _x4 _x17 _x9)
  have h3 : p 4 7 := Classical.byContradiction (fun t => c10476 h t _x4 _x17 _x9)
  have h4 : ¬ p 0 2 := fun t => c10467 h t _x4 _x17 _x9
  have h5 : ¬ p 3 5 := fun t => c1584 h _x4 h2 t _x16 _x17 h0
  have h6 : p 0 1 := Classical.byContradiction (fun t => c10483 h t h5 h1 h2 _x26 h3 h4 _x9)
  have h7 : ¬ p 0 5 := fun t => c694 h t h6 _x10 h0 _x17 _x16
  have h8 : ¬ p 2 3 := fun t => c154 h h2 h6 _x10 h0 _x17 t
  exact c423 h h7 h4 h8 _x9 h1 _x26
theorem c10485 (_x10 : p 1 4) (_x26 : ¬ p 5 6) (_x4 : p 0 4) (_x17 : p 2 6) (_x9 : ¬ p 1 3) : False := by
  have h0 : p 4 6 := Classical.byContradiction (fun t => c10444 h t)
  have h1 : ¬ p 3 7 := fun t => c10225 h t
  have h2 : p 4 7 := Classical.byContradiction (fun t => c10476 h t _x4 _x17 _x9)
  have h3 : ¬ p 0 2 := fun t => c10467 h t _x4 _x17 _x9
  have h4 : p 0 3 := Classical.byContradiction (fun t => c10479 h t _x10 _x26 _x4 _x17 _x9)
  have h5 : ¬ p 1 6 := fun t => c10482 h t _x10 _x26 _x4 _x17 _x9
  have h6 : ¬ p 2 5 := fun t => c10484 h t _x10 _x26 _x4 _x17 _x9
  have h7 : p 0 1 := Classical.byContradiction (fun t => c8898 h t _x9 h1 h3 h6)
  have h8 : p 3 4 := Classical.byContradiction (fun t => c9188 h h5 t _x9 _x26 h6)
  have h9 : p 2 7 := Classical.byContradiction (fun t => c2391 h h5 _x9 h1 t h6 _x26)
  have h10 : ¬ p 2 3 := fun t => c154 h h4 h7 _x10 h0 _x17 t
  have h11 : ¬ p 0 6 := fun t => c1784 h t h4 h8 h2 h9 _x17
  exact c9270 h h10 _x26 h11 h3 h1
theorem c10486 (_x10 : ¬ p 1 4) (_x4 : p 0 4) (_x17 : p 2 6) (_x9 : ¬ p 1 3) : False := by
  have h0 : p 4 6 := Classical.byContradiction (fun t => c10444 h t)
  have h1 : ¬ p 3 7 := fun t => c10225 h t
  have h2 : p 4 7 := Classical.byContradiction (fun t => c10476 h t _x4 _x17 _x9)
  have h3 : ¬ p 0 2 := fun t => c10467 h t _x4 _x17 _x9
  have h4 : p 2 5 := Classical.byContradiction (fun t => c8930 h t _x9 h1 _x10)
  have h5 : p 0 7 := Classical.byContradiction (fun t => c9407 h h1 h3 _x10 t _x9)
  have h6 : ¬ p 0 5 := fun t => c1942 h h5 t h4 _x17 h0 h2
  have h7 : p 3 4 := Classical.byContradiction (fun t => c9050 h t h3 h1 h6)
  have h8 : p 1 7 := Classical.byContradiction (fun t => c9044 h t h3 h6 _x10)
  have h9 : p 1 2 := Classical.byContradiction (fun t => c8904 h _x9 h6 h3 h1 t)
  have h10 : p 3 5 := Classical.byContradiction (fun t => c9397 h t _x9 h6 h3 _x10)
  exact c2186 h h8 h9 h4 h10 h7 h2
theorem c10487 (_x16 : p 2 5) (_x12 : p 1 6) (_x3 : ¬ p 0 3) (_x4 : p 0 4) (_x17 : p 2 6) (_x9 : ¬ p 1 3) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : p 4 6 := Classical.byContradiction (fun t => c10444 h t)
  have h2 : ¬ p 0 2 := fun t => c10467 h t _x4 _x17 _x9
  have h3 : p 4 5 := Classical.byContradiction (fun t => c9051 h h0 h2 t _x3)
  have h4 : p 1 4 := Classical.byContradiction (fun t => c10486 h t _x4 _x17 _x9)
  have h5 : p 5 6 := Classical.byContradiction (fun t => c10485 h h4 t _x4 _x17 _x9)
  have h6 : p 4 7 := Classical.byContradiction (fun t => c10476 h t _x4 _x17 _x9)
  have h7 : ¬ p 2 7 := fun t => c2464 h _x12 h4 h6 t _x16 h5
  have h8 : ¬ p 1 7 := fun t => c2488 h t _x12 _x17 _x16 h3 h6
  have h9 : ¬ p 0 5 := fun t => c764 h t _x4 h4 _x12 _x17 _x16
  have h10 : p 1 5 := Classical.byContradiction (fun t => c9014 h _x9 h7 t h2 _x3)
  have h11 : p 2 3 := Classical.byContradiction (fun t => c9373 h _x9 t h8 h9 h2)
  have h12 : p 3 5 := Classical.byContradiction (fun t => c557 h h9 h2 h7 h8 _x9 t)
  exact c2146 h h10 h4 h1 _x17 h11 h12
theorem c10488 (_x12 : p 1 6) (_x3 : ¬ p 0 3) (_x4 : p 0 4) (_x17 : p 2 6) (_x9 : ¬ p 1 3) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : ¬ p 0 2 := fun t => c10467 h t _x4 _x17 _x9
  have h2 : p 4 5 := Classical.byContradiction (fun t => c9051 h h0 h1 t _x3)
  have h3 : p 1 4 := Classical.byContradiction (fun t => c10486 h t _x4 _x17 _x9)
  have h4 : p 5 6 := Classical.byContradiction (fun t => c10485 h h3 t _x4 _x17 _x9)
  have h5 : p 4 7 := Classical.byContradiction (fun t => c10476 h t _x4 _x17 _x9)
  have h6 : ¬ p 2 5 := fun t => c10487 h t _x12 _x3 _x4 _x17 _x9
  have h7 : p 1 7 := Classical.byContradiction (fun t => c9160 h h6 t _x9 h1 _x3)
  have h8 : ¬ p 0 7 := fun t => c1470 h t _x4 h2 h4 _x12 h7
  have h9 : ¬ p 1 2 := fun t => c2438 h h7 t _x17 h4 h2 h5
  exact c8902 h h6 _x9 h8 _x3 h9
theorem c10489 (_x5 : p 0 5) (_x16 : p 2 5) (_x3 : ¬ p 0 3) (_x4 : p 0 4) (_x17 : p 2 6) (_x9 : ¬ p 1 3) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : ¬ p 1 6 := fun t => c10488 h t _x3 _x4 _x17 _x9
  have h2 : p 1 4 := Classical.byContradiction (fun t => c10486 h t _x4 _x17 _x9)
  have h3 : p 5 6 := Classical.byContradiction (fun t => c10485 h h2 t _x4 _x17 _x9)
  have h4 : p 4 7 := Classical.byContradiction (fun t => c10476 h t _x4 _x17 _x9)
  have h5 : ¬ p 0 2 := fun t => c10467 h t _x4 _x17 _x9
  have h6 : ¬ p 2 7 := fun t => c1938 h _x5 _x4 h4 t _x17 h3
  have h7 : ¬ p 1 2 := fun t => c760 h _x5 _x4 h2 t _x17 h3
  have h8 : p 1 5 := Classical.byContradiction (fun t => c9014 h _x9 h6 t h5 _x3)
  have h9 : p 0 6 := Classical.byContradiction (fun t => c659 h t _x3 h0 h6 h7 h1)
  exact c762 h h9 _x4 h2 h8 _x16 _x17
theorem c10490 (_x16 : p 2 5) (_x3 : ¬ p 0 3) (_x4 : p 0 4) (_x17 : p 2 6) (_x9 : ¬ p 1 3) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : ¬ p 1 6 := fun t => c10488 h t _x3 _x4 _x17 _x9
  have h2 : p 1 4 := Classical.byContradiction (fun t => c10486 h t _x4 _x17 _x9)
  have h3 : p 5 6 := Classical.byContradiction (fun t => c10485 h h2 t _x4 _x17 _x9)
  have h4 : ¬ p 0 2 := fun t => c10467 h t _x4 _x17 _x9
  have h5 : ¬ p 0 5 := fun t => c10489 h t _x16 _x3 _x4 _x17 _x9
  have h6 : p 1 2 := Classical.byContradiction (fun t => c8904 h _x9 h5 h4 h0 t)
  have h7 : p 0 6 := Classical.byContradiction (fun t => c9254 h h5 h0 _x9 t h1)
  exact c758 h h7 _x4 h2 h6 _x16 h3
theorem c10491 (_x3 : ¬ p 0 3) (_x4 : p 0 4) (_x17 : p 2 6) (_x9 : ¬ p 1 3) : False := by
  have h0 : p 4 6 := Classical.byContradiction (fun t => c10444 h t)
  have h1 : ¬ p 3 7 := fun t => c10225 h t
  have h2 : p 1 4 := Classical.byContradiction (fun t => c10486 h t _x4 _x17 _x9)
  have h3 : p 5 6 := Classical.byContradiction (fun t => c10485 h h2 t _x4 _x17 _x9)
  have h4 : p 4 7 := Classical.byContradiction (fun t => c10476 h t _x4 _x17 _x9)
  have h5 : ¬ p 0 2 := fun t => c10467 h t _x4 _x17 _x9
  have h6 : p 4 5 := Classical.byContradiction (fun t => c9051 h h1 h5 t _x3)
  have h7 : ¬ p 1 6 := fun t => c10488 h t _x3 _x4 _x17 _x9
  have h8 : ¬ p 2 5 := fun t => c10490 h t _x3 _x4 _x17 _x9
  have h9 : p 1 7 := Classical.byContradiction (fun t => c9160 h h8 t _x9 h5 _x3)
  have h10 : p 0 1 := Classical.byContradiction (fun t => c8898 h t _x9 h1 h5 h8)
  have h11 : ¬ p 2 7 := fun t => c932 h _x4 h10 h9 t _x17 h0
  have h12 : ¬ p 1 2 := fun t => c2438 h h9 t _x17 h3 h6 h4
  have h13 : ¬ p 0 6 := fun t => c1458 h t h10 h9 h4 h6 h3
  exact c659 h h13 _x3 h1 h11 h12 h7
theorem c10492 (_x16 : p 2 5) (_x12 : p 1 6) (_x4 : p 0 4) (_x17 : p 2 6) (_x9 : ¬ p 1 3) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : p 4 6 := Classical.byContradiction (fun t => c10444 h t)
  have h2 : p 1 4 := Classical.byContradiction (fun t => c10486 h t _x4 _x17 _x9)
  have h3 : p 0 3 := Classical.byContradiction (fun t => c10491 h t _x4 _x17 _x9)
  have h4 : p 5 6 := Classical.byContradiction (fun t => c10485 h h2 t _x4 _x17 _x9)
  have h5 : ¬ p 3 5 := fun t => c1132 h _x4 h3 t h4 _x12 h2
  have h6 : p 4 7 := Classical.byContradiction (fun t => c10476 h t _x4 _x17 _x9)
  have h7 : ¬ p 0 2 := fun t => c10467 h t _x4 _x17 _x9
  have h8 : ¬ p 2 7 := fun t => c2464 h _x12 h2 h6 t _x16 h4
  have h9 : ¬ p 0 5 := fun t => c764 h t _x4 h2 _x12 _x17 _x16
  have h10 : p 1 5 := Classical.byContradiction (fun t => c561 h h9 h7 h8 h0 _x9 t)
  have h11 : p 0 1 := Classical.byContradiction (fun t => c8897 h h8 t _x9 h7 h5)
  exact c700 h _x4 h11 h10 _x16 _x17 h1
theorem c10493 (_x5 : p 0 5) (_x20 : ¬ p 3 5) (_x12 : p 1 6) (_x3 : p 0 3) (_x26 : p 5 6) (_x10 : p 1 4) (_x25 : p 4 7) (_x2 : ¬ p 0 2) : False := by
  have h0 : ¬ p 3 4 := fun t => c1120 h _x5 _x3 t _x10 _x12 _x26
  have h1 : ¬ p 0 7 := fun t => c1494 h t _x5 _x26 _x12 _x10 _x25
  exact c9049 h h0 _x2 _x20 h1
theorem c10494 (_x12 : p 1 6) (_x4 : p 0 4) (_x17 : p 2 6) (_x9 : ¬ p 1 3) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : p 4 6 := Classical.byContradiction (fun t => c10444 h t)
  have h2 : p 0 3 := Classical.byContradiction (fun t => c10491 h t _x4 _x17 _x9)
  have h3 : p 1 4 := Classical.byContradiction (fun t => c10486 h t _x4 _x17 _x9)
  have h4 : p 5 6 := Classical.byContradiction (fun t => c10485 h h3 t _x4 _x17 _x9)
  have h5 : p 4 7 := Classical.byContradiction (fun t => c10476 h t _x4 _x17 _x9)
  have h6 : ¬ p 0 2 := fun t => c10467 h t _x4 _x17 _x9
  have h7 : ¬ p 3 5 := fun t => c1132 h _x4 h2 t h4 _x12 h3
  have h8 : ¬ p 2 5 := fun t => c10492 h t _x12 _x4 _x17 _x9
  have h9 : p 0 1 := Classical.byContradiction (fun t => c8898 h t _x9 h0 h6 h8)
  have h10 : ¬ p 2 7 := fun t => c924 h _x4 h9 _x12 _x17 t h5
  have h11 : ¬ p 0 5 := fun t => c10493 h t h7 _x12 h2 h4 h3 h5 h6
  have h12 : p 3 4 := Classical.byContradiction (fun t => c9050 h t h6 h0 h11)
  have h13 : p 1 5 := Classical.byContradiction (fun t => c561 h h11 h6 h10 h0 _x9 t)
  exact c1092 h h2 h9 h13 h4 h1 h12
theorem c10495 (_x5 : p 0 5) (_x16 : p 2 5) (_x4 : p 0 4) (_x17 : p 2 6) (_x9 : ¬ p 1 3) : False := by
  have h0 : p 4 6 := Classical.byContradiction (fun t => c10444 h t)
  have h1 : p 0 3 := Classical.byContradiction (fun t => c10491 h t _x4 _x17 _x9)
  have h2 : ¬ p 3 5 := fun t => c1584 h _x4 h1 t _x16 _x17 h0
  have h3 : p 1 4 := Classical.byContradiction (fun t => c10486 h t _x4 _x17 _x9)
  have h4 : p 5 6 := Classical.byContradiction (fun t => c10485 h h3 t _x4 _x17 _x9)
  have h5 : p 4 7 := Classical.byContradiction (fun t => c10476 h t _x4 _x17 _x9)
  have h6 : ¬ p 0 2 := fun t => c10467 h t _x4 _x17 _x9
  have h7 : ¬ p 2 7 := fun t => c1938 h _x5 _x4 h5 t _x17 h4
  have h8 : ¬ p 0 1 := fun t => c694 h _x5 t h3 h0 _x17 _x16
  exact c8897 h h7 h8 _x9 h6 h2
theorem c10496 (_x5 : ¬ p 0 5) (_x4 : p 0 4) (_x17 : p 2 6) (_x9 : ¬ p 1 3) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : ¬ p 1 6 := fun t => c10494 h t _x4 _x17 _x9
  have h2 : p 0 3 := Classical.byContradiction (fun t => c10491 h t _x4 _x17 _x9)
  have h3 : p 1 4 := Classical.byContradiction (fun t => c10486 h t _x4 _x17 _x9)
  have h4 : ¬ p 0 2 := fun t => c10467 h t _x4 _x17 _x9
  have h5 : p 0 6 := Classical.byContradiction (fun t => c9254 h _x5 h0 _x9 t h1)
  exact c10480 h _x5 h5 h2 h3 h4 _x17 _x9
theorem c10497 (_x4 : p 0 4) (_x17 : p 2 6) (_x9 : ¬ p 1 3) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : ¬ p 0 2 := fun t => c10467 h t _x4 _x17 _x9
  have h2 : p 1 4 := Classical.byContradiction (fun t => c10486 h t _x4 _x17 _x9)
  have h3 : p 5 6 := Classical.byContradiction (fun t => c10485 h h2 t _x4 _x17 _x9)
  have h4 : p 0 3 := Classical.byContradiction (fun t => c10491 h t _x4 _x17 _x9)
  have h5 : ¬ p 1 6 := fun t => c10494 h t _x4 _x17 _x9
  have h6 : p 0 5 := Classical.byContradiction (fun t => c10496 h t _x4 _x17 _x9)
  have h7 : ¬ p 1 2 := fun t => c760 h h6 _x4 h2 t _x17 h3
  have h8 : ¬ p 2 5 := fun t => c10495 h h6 t _x4 _x17 _x9
  have h9 : p 4 5 := Classical.byContradiction (fun t => c8912 h h0 t _x9 h7)
  have h10 : p 3 6 := Classical.byContradiction (fun t => c9170 h t h5 h7 h8 h0)
  have h11 : p 0 1 := Classical.byContradiction (fun t => c8898 h t _x9 h0 h1 h8)
  exact c1076 h h4 h11 h2 h9 h3 h10
theorem c10498 (_x23 : ¬ p 4 5) (_x10 : p 1 4) (_x26 : ¬ p 5 6) (_x2 : p 0 2) (_x17 : p 2 6) (_x9 : ¬ p 1 3) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : p 4 6 := Classical.byContradiction (fun t => c10444 h t)
  have h2 : ¬ p 0 4 := fun t => c10497 h t _x17 _x9
  have h3 : ¬ p 0 3 := fun t => c5541 h t _x2
  have h4 : p 2 5 := Classical.byContradiction (fun t => c9133 h h0 t h3 h2)
  have h5 : p 0 1 := Classical.byContradiction (fun t => c8900 h t _x9 _x23 h0 h2)
  have h6 : p 1 7 := Classical.byContradiction (fun t => c9361 h h2 h3 _x23 t _x9)
  have h7 : ¬ p 0 5 := fun t => c694 h t h5 _x10 h1 _x17 h4
  have h8 : ¬ p 4 7 := fun t => c936 h _x2 h5 h6 t h1 _x17
  have h9 : p 2 3 := Classical.byContradiction (fun t => c9069 h h7 t h3 h8)
  have h10 : p 1 5 := Classical.byContradiction (fun t => c1283 h h7 h2 h8 h0 _x9 t)
  have h11 : p 3 6 := Classical.byContradiction (fun t => c2009 h h7 h2 h8 h0 t _x26)
  exact c2148 h h10 _x10 h1 h11 h9 h4
theorem c10499 (_x10 : p 1 4) (_x26 : ¬ p 5 6) (_x2 : p 0 2) (_x17 : p 2 6) (_x9 : ¬ p 1 3) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : p 4 6 := Classical.byContradiction (fun t => c10444 h t)
  have h2 : ¬ p 0 4 := fun t => c10497 h t _x17 _x9
  have h3 : ¬ p 0 3 := fun t => c5541 h t _x2
  have h4 : p 2 5 := Classical.byContradiction (fun t => c9133 h h0 t h3 h2)
  have h5 : p 4 5 := Classical.byContradiction (fun t => c10498 h t _x10 _x26 _x2 _x17 _x9)
  have h6 : ¬ p 1 6 := fun t => c10446 h h5 h4 _x10 _x26 t _x2 _x9
  have h7 : ¬ p 4 7 := fun t => c10459 h _x26 h6 _x10 t _x2 _x17 _x9
  have h8 : p 0 1 := Classical.byContradiction (fun t => c9340 h t _x26 h3 h0 h6)
  have h9 : p 1 5 := Classical.byContradiction (fun t => c9307 h h2 _x9 t h7 h3)
  exact c704 h _x2 h8 h9 h5 h1 _x17
theorem c10501 (_x23 : ¬ p 4 5) (_x12 : p 1 6) (_x10 : ¬ p 1 4) (_x3 : ¬ p 0 3) (_x17 : p 2 6) (_x9 : ¬ p 1 3) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : ¬ p 0 4 := fun t => c10497 h t _x17 _x9
  have h2 : p 0 5 := Classical.byContradiction (fun t => c9423 h h1 _x9 h0 _x10 t)
  have h3 : p 2 5 := Classical.byContradiction (fun t => c9133 h h0 t _x3 h1)
  have h4 : p 1 7 := Classical.byContradiction (fun t => c9361 h h1 _x3 _x23 t _x9)
  have h5 : p 0 7 := Classical.byContradiction (fun t => c9404 h _x9 _x3 t _x10 _x23)
  exact c1034 h h5 h2 h3 _x17 _x12 h4
theorem c10502 (_x12 : p 1 6) (_x26 : ¬ p 5 6) (_x2 : p 0 2) (_x17 : p 2 6) (_x9 : ¬ p 1 3) : False := by
  have h0 : p 4 6 := Classical.byContradiction (fun t => c10444 h t)
  have h1 : ¬ p 3 7 := fun t => c10225 h t
  have h2 : ¬ p 0 4 := fun t => c10497 h t _x17 _x9
  have h3 : ¬ p 1 4 := fun t => c10499 h t _x26 _x2 _x17 _x9
  have h4 : p 0 5 := Classical.byContradiction (fun t => c9423 h h2 _x9 h1 h3 t)
  have h5 : ¬ p 0 3 := fun t => c5541 h t _x2
  have h6 : p 2 5 := Classical.byContradiction (fun t => c9133 h h1 t h5 h2)
  have h7 : p 4 5 := Classical.byContradiction (fun t => c10501 h t _x12 h3 h5 _x17 _x9)
  have h8 : ¬ p 0 1 := fun t => c716 h _x2 t _x12 h0 h7 h6
  have h9 : ¬ p 1 2 := fun t => c730 h h4 _x2 t _x12 h0 h7
  have h10 : p 0 6 := Classical.byContradiction (fun t => c8901 h _x26 h8 h1 t _x9)
  have h11 : p 4 7 := Classical.byContradiction (fun t => c9121 h h9 h1 h8 t h5)
  have h12 : p 0 7 := Classical.byContradiction (fun t => c9411 h h1 h2 _x9 h9 t)
  exact c1960 h h12 h10 _x17 h6 h7 h11
theorem c10503 (_x26 : ¬ p 5 6) (_x2 : p 0 2) (_x17 : p 2 6) (_x9 : ¬ p 1 3) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : p 4 6 := Classical.byContradiction (fun t => c10444 h t)
  have h2 : ¬ p 0 4 := fun t => c10497 h t _x17 _x9
  have h3 : ¬ p 0 3 := fun t => c5541 h t _x2
  have h4 : p 2 5 := Classical.byContradiction (fun t => c9133 h h0 t h3 h2)
  have h5 : ¬ p 1 4 := fun t => c10499 h t _x26 _x2 _x17 _x9
  have h6 : p 0 5 := Classical.byContradiction (fun t => c9423 h h2 _x9 h0 h5 t)
  have h7 : ¬ p 1 6 := fun t => c10502 h t _x26 _x2 _x17 _x9
  have h8 : p 4 7 := Classical.byContradiction (fun t => c10453 h _x26 h5 h7 t h3 _x17 _x9)
  have h9 : p 0 7 := Classical.byContradiction (fun t => c9351 h _x26 _x9 h3 h7 t)
  exact c1942 h h9 h6 h4 _x17 h1 h8
theorem c10504 (_x10 : p 1 4) (_x26 : p 5 6) (_x2 : p 0 2) (_x4 : ¬ p 0 4) (_x9 : ¬ p 1 3) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : p 4 6 := Classical.byContradiction (fun t => c10444 h t)
  have h2 : ¬ p 0 3 := fun t => c5541 h t _x2
  have h3 : p 2 5 := Classical.byContradiction (fun t => c9133 h h0 t h2 _x4)
  have h4 : ¬ p 0 1 := fun t => c696 h _x2 t _x10 h1 _x26 h3
  have h5 : p 4 5 := Classical.byContradiction (fun t => c8900 h h4 _x9 t h0 _x4)
  have h6 : p 2 7 := Classical.byContradiction (fun t => c9117 h _x4 h0 t _x9 h4)
  have h7 : ¬ p 1 7 := fun t => c2462 h t _x10 h1 _x26 h3 h6
  have h8 : p 1 2 := Classical.byContradiction (fun t => c9034 h h0 _x4 t h7 h2)
  have h9 : p 2 3 := Classical.byContradiction (fun t => c9125 h _x4 h7 h4 h0 t)
  have h10 : ¬ p 0 5 := fun t => c724 h t _x2 h8 _x10 h1 _x26
  have h11 : ¬ p 0 6 := fun t => c722 h t _x2 h8 _x10 h5 _x26
  have h12 : ¬ p 3 5 := fun t => c2048 h _x10 h8 h9 t _x26 h1
  have h13 : p 4 7 := Classical.byContradiction (fun t => c1281 h h10 _x4 t h7 _x9 h12)
  exact c7939 h h3 _x10 h1 h13 h6 h12 h2 _x26 h8 h11
theorem c10506 (_x1 : ¬ p 0 1) (_x6 : p 0 6) (_x25 : ¬ p 4 7) (_x11 : p 1 5) (_x2 : p 0 2) (_x4 : ¬ p 0 4) (_x9 : ¬ p 1 3) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : p 4 6 := Classical.byContradiction (fun t => c10444 h t)
  have h2 : ¬ p 0 3 := fun t => c5541 h t _x2
  have h3 : p 4 5 := Classical.byContradiction (fun t => c8900 h _x1 _x9 t h0 _x4)
  have h4 : p 1 2 := Classical.byContradiction (fun t => c9121 h t h0 _x1 _x25 h2)
  exact c726 h _x6 _x2 h4 _x11 h3 h1
theorem c10507 (_x23 : ¬ p 4 5) (_x2 : p 0 2) (_x17 : p 2 6) (_x9 : ¬ p 1 3) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : ¬ p 0 4 := fun t => c10497 h t _x17 _x9
  have h2 : p 5 6 := Classical.byContradiction (fun t => c10503 h t _x2 _x17 _x9)
  have h3 : ¬ p 1 4 := fun t => c10504 h t h2 _x2 h1 _x9
  have h4 : p 0 5 := Classical.byContradiction (fun t => c9423 h h1 _x9 h0 h3 t)
  have h5 : ¬ p 0 3 := fun t => c5541 h t _x2
  have h6 : p 1 7 := Classical.byContradiction (fun t => c9361 h h1 h5 _x23 t _x9)
  have h7 : p 1 2 := Classical.byContradiction (fun t => c8912 h h0 _x23 _x9 t)
  have h8 : p 0 7 := Classical.byContradiction (fun t => c9404 h _x9 h5 t h3 _x23)
  exact c1040 h h8 h4 h2 _x17 h7 h6
theorem c10508 (_x2 : p 0 2) (_x17 : p 2 6) (_x9 : ¬ p 1 3) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : p 4 6 := Classical.byContradiction (fun t => c10444 h t)
  have h2 : ¬ p 0 4 := fun t => c10497 h t _x17 _x9
  have h3 : ¬ p 0 3 := fun t => c5541 h t _x2
  have h4 : p 5 6 := Classical.byContradiction (fun t => c10503 h t _x2 _x17 _x9)
  have h5 : ¬ p 1 4 := fun t => c10504 h t h4 _x2 h2 _x9
  have h6 : p 0 5 := Classical.byContradiction (fun t => c9423 h h2 _x9 h0 h5 t)
  have h7 : p 1 5 := Classical.byContradiction (fun t => c9130 h h0 h2 h5 t h3)
  have h8 : p 4 5 := Classical.byContradiction (fun t => c10507 h t _x2 _x17 _x9)
  have h9 : ¬ p 0 1 := fun t => c704 h _x2 t h7 h8 h1 _x17
  have h10 : p 2 7 := Classical.byContradiction (fun t => c9119 h h0 t h3 h5 h9)
  have h11 : ¬ p 1 7 := fun t => c2474 h t h7 h8 h1 _x17 h10
  have h12 : ¬ p 4 7 := fun t => c1916 h h6 _x2 h10 t h1 h4
  have h13 : ¬ p 0 7 := fun t => c1946 h t h6 h8 h1 _x17 h10
  have h14 : p 1 2 := Classical.byContradiction (fun t => c9034 h h0 h2 t h11 h3)
  have h15 : p 2 3 := Classical.byContradiction (fun t => c9125 h h2 h11 h9 h0 t)
  have h16 : ¬ p 0 6 := fun t => c10506 h h9 t h12 h7 _x2 h2 _x9
  have h17 : p 3 6 := Classical.byContradiction (fun t => c1361 h h13 h16 t _x9 h5 h12)
  exact c2050 h h7 h14 h15 h17 h1 h8
theorem c10509 (_x25 : ¬ p 4 7) (_x3 : ¬ p 0 3) (_x26 : ¬ p 5 6) (_x17 : p 2 6) (_x9 : ¬ p 1 3) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : p 4 6 := Classical.byContradiction (fun t => c10444 h t)
  have h2 : ¬ p 0 4 := fun t => c10497 h t _x17 _x9
  have h3 : p 2 5 := Classical.byContradiction (fun t => c9133 h h0 t _x3 h2)
  have h4 : ¬ p 0 2 := fun t => c10508 h t _x17 _x9
  have h5 : p 4 5 := Classical.byContradiction (fun t => c9051 h h0 h4 t _x3)
  have h6 : p 1 2 := Classical.byContradiction (fun t => c291 h h2 h4 t _x9 h0 _x25)
  have h7 : p 0 1 := Classical.byContradiction (fun t => c9118 h h0 _x9 t h4 _x25)
  have h8 : p 0 6 := Classical.byContradiction (fun t => c9054 h _x26 h4 _x25 t)
  exact c678 h h8 h7 h6 h3 h5 h1
theorem c10510 (_x1 : ¬ p 0 1) (_x3 : ¬ p 0 3) (_x26 : ¬ p 5 6) (_x17 : p 2 6) (_x9 : ¬ p 1 3) : False := by
  have h0 : p 4 6 := Classical.byContradiction (fun t => c10444 h t)
  have h1 : ¬ p 3 7 := fun t => c10225 h t
  have h2 : p 4 7 := Classical.byContradiction (fun t => c10509 h t _x3 _x26 _x17 _x9)
  have h3 : ¬ p 0 4 := fun t => c10497 h t _x17 _x9
  have h4 : p 2 5 := Classical.byContradiction (fun t => c9133 h h1 t _x3 h3)
  have h5 : ¬ p 0 2 := fun t => c10508 h t _x17 _x9
  have h6 : p 4 5 := Classical.byContradiction (fun t => c9051 h h1 h5 t _x3)
  have h7 : p 1 6 := Classical.byContradiction (fun t => c9340 h _x1 _x26 _x3 h1 t)
  have h8 : p 0 6 := Classical.byContradiction (fun t => c8901 h _x26 _x1 h1 t _x9)
  have h9 : p 2 7 := Classical.byContradiction (fun t => c9117 h h3 h1 t _x9 _x1)
  have h10 : ¬ p 1 7 := fun t => c2492 h t h7 h0 h6 h4 h9
  have h11 : ¬ p 0 5 := fun t => c1944 h h8 t h4 h9 h2 h0
  have h12 : p 1 2 := Classical.byContradiction (fun t => c9034 h h1 h3 t h10 _x3)
  have h13 : p 3 6 := Classical.byContradiction (fun t => c1387 h h11 _x1 h10 h1 t _x26)
  have h14 : p 3 4 := Classical.byContradiction (fun t => c9368 h h1 h10 t _x1 h5)
  exact c2302 h h7 h12 h9 h2 h14 h13
theorem c10511 (_x3 : ¬ p 0 3) (_x26 : ¬ p 5 6) (_x10 : p 1 4) (_x17 : p 2 6) (_x9 : ¬ p 1 3) : False := by
  have h0 : p 4 6 := Classical.byContradiction (fun t => c10444 h t)
  have h1 : ¬ p 3 7 := fun t => c10225 h t
  have h2 : ¬ p 0 2 := fun t => c10508 h t _x17 _x9
  have h3 : ¬ p 0 4 := fun t => c10497 h t _x17 _x9
  have h4 : p 4 5 := Classical.byContradiction (fun t => c9051 h h1 h2 t _x3)
  have h5 : p 2 5 := Classical.byContradiction (fun t => c9133 h h1 t _x3 h3)
  have h6 : p 4 7 := Classical.byContradiction (fun t => c10509 h t _x3 _x26 _x17 _x9)
  have h7 : p 0 1 := Classical.byContradiction (fun t => c10510 h t _x3 _x26 _x17 _x9)
  have h8 : ¬ p 0 5 := fun t => c694 h t h7 _x10 h0 _x17 h5
  have h9 : ¬ p 0 6 := fun t => c690 h t h7 _x10 h4 h5 _x17
  have h10 : p 2 3 := Classical.byContradiction (fun t => c9062 h t h3 h1 h8)
  have h11 : p 3 4 := Classical.byContradiction (fun t => c9050 h t h2 h1 h8)
  have h12 : p 1 7 := Classical.byContradiction (fun t => c8926 h _x26 _x9 _x3 t h9)
  have h13 : p 1 6 := Classical.byContradiction (fun t => c9254 h h8 h1 _x9 h9 t)
  exact c2342 h h12 h13 _x17 h10 h11 h6
theorem c10512 (_x25 : ¬ p 4 7) (_x26 : ¬ p 5 6) (_x10 : p 1 4) (_x17 : p 2 6) (_x9 : ¬ p 1 3) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : p 4 6 := Classical.byContradiction (fun t => c10444 h t)
  have h2 : p 0 3 := Classical.byContradiction (fun t => c10511 h t _x26 _x10 _x17 _x9)
  have h3 : ¬ p 0 2 := fun t => c10508 h t _x17 _x9
  have h4 : ¬ p 0 4 := fun t => c10497 h t _x17 _x9
  have h5 : p 1 2 := Classical.byContradiction (fun t => c291 h h4 h3 t _x9 h0 _x25)
  have h6 : p 0 1 := Classical.byContradiction (fun t => c9118 h h0 _x9 t h3 _x25)
  have h7 : p 0 6 := Classical.byContradiction (fun t => c9054 h _x26 h3 _x25 t)
  have h8 : ¬ p 3 4 := fun t => c132 h h2 h6 h5 _x17 h1 t
  have h9 : p 0 5 := Classical.byContradiction (fun t => c10480 h t h7 h2 _x10 h3 _x17 _x9)
  have h10 : p 2 5 := Classical.byContradiction (fun t => c9131 h t h4 h8 h3 h0)
  exact c786 h h7 h9 h10 h5 _x10 h1
theorem c10513 (_x1 : ¬ p 0 1) (_x16 : p 2 5) (_x26 : ¬ p 5 6) (_x10 : p 1 4) (_x17 : p 2 6) (_x9 : ¬ p 1 3) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : p 4 6 := Classical.byContradiction (fun t => c10444 h t)
  have h2 : p 4 7 := Classical.byContradiction (fun t => c10512 h t _x26 _x10 _x17 _x9)
  have h3 : p 0 3 := Classical.byContradiction (fun t => c10511 h t _x26 _x10 _x17 _x9)
  have h4 : ¬ p 0 2 := fun t => c10508 h t _x17 _x9
  have h5 : ¬ p 0 4 := fun t => c10497 h t _x17 _x9
  have h6 : p 0 6 := Classical.byContradiction (fun t => c8901 h _x26 _x1 h0 t _x9)
  have h7 : p 2 7 := Classical.byContradiction (fun t => c9117 h h5 h0 t _x9 _x1)
  have h8 : p 0 5 := Classical.byContradiction (fun t => c10480 h t h6 h3 _x10 h4 _x17 _x9)
  exact c1944 h h6 h8 _x16 h7 h2 h1
theorem c10514 (_x16 : p 2 5) (_x26 : ¬ p 5 6) (_x10 : p 1 4) (_x17 : p 2 6) (_x9 : ¬ p 1 3) : False := by
  have h0 : p 4 6 := Classical.byContradiction (fun t => c10444 h t)
  have h1 : ¬ p 3 7 := fun t => c10225 h t
  have h2 : p 0 3 := Classical.byContradiction (fun t => c10511 h t _x26 _x10 _x17 _x9)
  have h3 : ¬ p 0 4 := fun t => c10497 h t _x17 _x9
  have h4 : p 0 1 := Classical.byContradiction (fun t => c10513 h t _x16 _x26 _x10 _x17 _x9)
  have h5 : ¬ p 2 3 := fun t => c154 h h2 h4 _x10 h0 _x17 t
  have h6 : ¬ p 0 5 := fun t => c694 h t h4 _x10 h0 _x17 _x16
  exact c9062 h h5 h3 h1 h6
theorem c10515 (_x26 : ¬ p 5 6) (_x10 : p 1 4) (_x17 : p 2 6) (_x9 : ¬ p 1 3) : False := by
  have h0 : p 4 6 := Classical.byContradiction (fun t => c10444 h t)
  have h1 : ¬ p 3 7 := fun t => c10225 h t
  have h2 : ¬ p 0 2 := fun t => c10508 h t _x17 _x9
  have h3 : ¬ p 0 4 := fun t => c10497 h t _x17 _x9
  have h4 : p 0 3 := Classical.byContradiction (fun t => c10511 h t _x26 _x10 _x17 _x9)
  have h5 : p 4 7 := Classical.byContradiction (fun t => c10512 h t _x26 _x10 _x17 _x9)
  have h6 : ¬ p 2 5 := fun t => c10514 h t _x26 _x10 _x17 _x9
  have h7 : p 3 4 := Classical.byContradiction (fun t => c9131 h h6 h3 t h2 h1)
  have h8 : p 0 1 := Classical.byContradiction (fun t => c8898 h t _x9 h1 h2 h6)
  have h9 : ¬ p 1 2 := fun t => c132 h h4 h8 t _x17 h0 h7
  have h10 : ¬ p 2 3 := fun t => c154 h h4 h8 _x10 h0 _x17 t
  have h11 : p 1 6 := Classical.byContradiction (fun t => c9353 h t _x26 h10 h1 h9)
  have h12 : p 4 5 := Classical.byContradiction (fun t => c8912 h h1 t _x9 h9)
  have h13 : p 0 5 := Classical.byContradiction (fun t => c8904 h _x9 t h2 h1 h9)
  have h14 : p 0 6 := Classical.byContradiction (fun t => c9270 h h10 _x26 t h2 h1)
  have h15 : ¬ p 1 7 := fun t => c1492 h h14 h13 h12 h5 t h11
  have h16 : ¬ p 3 6 := fun t => c1134 h h13 h4 t h11 _x10 h12
  exact c2357 h h15 h9 h6 _x26 h16 h1
theorem c10516 (_x25 : ¬ p 4 7) (_x3 : ¬ p 0 3) (_x10 : p 1 4) (_x17 : p 2 6) (_x9 : ¬ p 1 3) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : p 4 6 := Classical.byContradiction (fun t => c10444 h t)
  have h2 : ¬ p 0 4 := fun t => c10497 h t _x17 _x9
  have h3 : p 2 5 := Classical.byContradiction (fun t => c9133 h h0 t _x3 h2)
  have h4 : ¬ p 0 2 := fun t => c10508 h t _x17 _x9
  have h5 : p 4 5 := Classical.byContradiction (fun t => c9051 h h0 h4 t _x3)
  have h6 : p 5 6 := Classical.byContradiction (fun t => c10515 h t _x10 _x17 _x9)
  have h7 : p 1 2 := Classical.byContradiction (fun t => c291 h h2 h4 t _x9 h0 _x25)
  have h8 : p 0 1 := Classical.byContradiction (fun t => c9118 h h0 _x9 t h4 _x25)
  have h9 : p 3 5 := Classical.byContradiction (fun t => c9052 h h4 _x3 t _x25)
  have h10 : ¬ p 0 6 := fun t => c678 h t h8 h7 h3 h5 h1
  have h11 : ¬ p 0 5 := fun t => c682 h t h8 h7 _x17 h1 h5
  have h12 : ¬ p 3 6 := fun t => c2068 h _x10 h7 h3 h9 t h1
  have h13 : ¬ p 2 3 := fun t => c2048 h _x10 h7 t h9 h6 h1
  exact c7530 h h11 h12 _x10 h3 h13 _x25 _x9 h10 h9
theorem c10517 (_x1 : ¬ p 0 1) (_x3 : ¬ p 0 3) (_x10 : p 1 4) (_x17 : p 2 6) (_x9 : ¬ p 1 3) : False := by
  have h0 : p 4 6 := Classical.byContradiction (fun t => c10444 h t)
  have h1 : ¬ p 3 7 := fun t => c10225 h t
  have h2 : p 4 7 := Classical.byContradiction (fun t => c10516 h t _x3 _x10 _x17 _x9)
  have h3 : ¬ p 0 4 := fun t => c10497 h t _x17 _x9
  have h4 : p 2 5 := Classical.byContradiction (fun t => c9133 h h1 t _x3 h3)
  have h5 : ¬ p 0 2 := fun t => c10508 h t _x17 _x9
  have h6 : p 4 5 := Classical.byContradiction (fun t => c9051 h h1 h5 t _x3)
  have h7 : p 5 6 := Classical.byContradiction (fun t => c10515 h t _x10 _x17 _x9)
  have h8 : p 2 7 := Classical.byContradiction (fun t => c9117 h h3 h1 t _x9 _x1)
  have h9 : ¬ p 1 7 := fun t => c2462 h t _x10 h0 h7 h4 h8
  have h10 : ¬ p 1 5 := fun t => c2466 h t _x10 h2 h8 _x17 h7
  have h11 : ¬ p 1 6 := fun t => c2464 h t _x10 h2 h8 h4 h7
  have h12 : p 1 2 := Classical.byContradiction (fun t => c9034 h h1 h3 t h9 _x3)
  have h13 : p 2 3 := Classical.byContradiction (fun t => c9125 h h3 h9 _x1 h1 t)
  have h14 : p 0 6 := Classical.byContradiction (fun t => c9262 h h11 _x3 t h1 h10)
  have h15 : ¬ p 0 7 := fun t => c978 h t h14 _x17 h12 _x10 h2
  have h16 : ¬ p 3 6 := fun t => c2582 h h8 h13 t h7 h6 h2
  exact c9316 h h16 _x3 h15 h11 h10
theorem c10518 (_x3 : ¬ p 0 3) (_x10 : p 1 4) (_x17 : p 2 6) (_x9 : ¬ p 1 3) : False := by
  have h0 : p 4 6 := Classical.byContradiction (fun t => c10444 h t)
  have h1 : ¬ p 3 7 := fun t => c10225 h t
  have h2 : p 5 6 := Classical.byContradiction (fun t => c10515 h t _x10 _x17 _x9)
  have h3 : ¬ p 0 2 := fun t => c10508 h t _x17 _x9
  have h4 : ¬ p 0 4 := fun t => c10497 h t _x17 _x9
  have h5 : p 4 5 := Classical.byContradiction (fun t => c9051 h h1 h3 t _x3)
  have h6 : p 2 5 := Classical.byContradiction (fun t => c9133 h h1 t _x3 h4)
  have h7 : p 0 1 := Classical.byContradiction (fun t => c10517 h t _x3 _x10 _x17 _x9)
  have h8 : ¬ p 0 5 := fun t => c694 h t h7 _x10 h0 _x17 h6
  have h9 : ¬ p 0 6 := fun t => c690 h t h7 _x10 h5 h6 _x17
  have h10 : p 2 3 := Classical.byContradiction (fun t => c9062 h t h4 h1 h8)
  have h11 : p 3 4 := Classical.byContradiction (fun t => c9050 h t h3 h1 h8)
  have h12 : p 1 6 := Classical.byContradiction (fun t => c9254 h h8 h1 _x9 h9 t)
  exact c2134 h h12 _x10 h11 h10 h6 h2
theorem c10519 (_x25 : ¬ p 4 7) (_x16 : p 2 5) (_x10 : p 1 4) (_x17 : p 2 6) (_x9 : ¬ p 1 3) : False := by
  have h0 : p 4 6 := Classical.byContradiction (fun t => c10444 h t)
  have h1 : ¬ p 3 7 := fun t => c10225 h t
  have h2 : p 0 3 := Classical.byContradiction (fun t => c10518 h t _x10 _x17 _x9)
  have h3 : ¬ p 0 2 := fun t => c10508 h t _x17 _x9
  have h4 : ¬ p 0 4 := fun t => c10497 h t _x17 _x9
  have h5 : p 1 2 := Classical.byContradiction (fun t => c291 h h4 h3 t _x9 h1 _x25)
  have h6 : p 0 1 := Classical.byContradiction (fun t => c9118 h h1 _x9 t h3 _x25)
  have h7 : ¬ p 3 4 := fun t => c132 h h2 h6 h5 _x17 h0 t
  have h8 : ¬ p 0 5 := fun t => c694 h t h6 _x10 h0 _x17 _x16
  exact c9050 h h7 h3 h1 h8
theorem c10520 (_x1 : ¬ p 0 1) (_x16 : p 2 5) (_x10 : p 1 4) (_x17 : p 2 6) (_x9 : ¬ p 1 3) : False := by
  have h0 : p 4 6 := Classical.byContradiction (fun t => c10444 h t)
  have h1 : ¬ p 3 7 := fun t => c10225 h t
  have h2 : p 4 7 := Classical.byContradiction (fun t => c10519 h t _x16 _x10 _x17 _x9)
  have h3 : p 0 3 := Classical.byContradiction (fun t => c10518 h t _x10 _x17 _x9)
  have h4 : p 5 6 := Classical.byContradiction (fun t => c10515 h t _x10 _x17 _x9)
  have h5 : ¬ p 0 4 := fun t => c10497 h t _x17 _x9
  have h6 : p 4 5 := Classical.byContradiction (fun t => c8900 h _x1 _x9 t h1 h5)
  have h7 : p 2 7 := Classical.byContradiction (fun t => c9117 h h5 h1 t _x9 _x1)
  have h8 : ¬ p 1 7 := fun t => c2462 h t _x10 h0 h4 _x16 h7
  have h9 : ¬ p 1 5 := fun t => c2466 h t _x10 h2 h7 _x17 h4
  have h10 : ¬ p 1 6 := fun t => c2464 h t _x10 h2 h7 _x16 h4
  have h11 : p 2 3 := Classical.byContradiction (fun t => c9125 h h5 h8 _x1 h1 t)
  have h12 : p 1 2 := Classical.byContradiction (fun t => c9589 h h1 _x17 h3 h5 h9 h0 t h7)
  have h13 : ¬ p 0 5 := fun t => c1690 h t h3 h11 h7 h2 h6
  have h14 : ¬ p 0 7 := fun t => c334 h t h3 h11 h12 _x10 h2
  have h15 : ¬ p 3 6 := fun t => c2052 h _x10 h12 h11 t h4 h6
  exact c1413 h h14 h13 h9 h10 h15 h1
theorem c10521 (_x16 : p 2 5) (_x10 : p 1 4) (_x17 : p 2 6) (_x9 : ¬ p 1 3) : False := by
  have h0 : p 4 6 := Classical.byContradiction (fun t => c10444 h t)
  have h1 : ¬ p 3 7 := fun t => c10225 h t
  have h2 : p 0 3 := Classical.byContradiction (fun t => c10518 h t _x10 _x17 _x9)
  have h3 : ¬ p 0 4 := fun t => c10497 h t _x17 _x9
  have h4 : p 0 1 := Classical.byContradiction (fun t => c10520 h t _x16 _x10 _x17 _x9)
  have h5 : ¬ p 2 3 := fun t => c154 h h2 h4 _x10 h0 _x17 t
  have h6 : ¬ p 0 5 := fun t => c694 h t h4 _x10 h0 _x17 _x16
  exact c9062 h h5 h3 h1 h6
theorem c10522 (_x10 : p 1 4) (_x17 : p 2 6) (_x9 : ¬ p 1 3) : False := by
  have h0 : p 4 6 := Classical.byContradiction (fun t => c10444 h t)
  have h1 : ¬ p 3 7 := fun t => c10225 h t
  have h2 : ¬ p 0 2 := fun t => c10508 h t _x17 _x9
  have h3 : ¬ p 0 4 := fun t => c10497 h t _x17 _x9
  have h4 : p 5 6 := Classical.byContradiction (fun t => c10515 h t _x10 _x17 _x9)
  have h5 : p 0 3 := Classical.byContradiction (fun t => c10518 h t _x10 _x17 _x9)
  have h6 : ¬ p 2 5 := fun t => c10521 h t _x10 _x17 _x9
  have h7 : p 3 4 := Classical.byContradiction (fun t => c9131 h h6 h3 t h2 h1)
  have h8 : p 0 1 := Classical.byContradiction (fun t => c8898 h t _x9 h1 h2 h6)
  have h9 : ¬ p 1 5 := fun t => c1092 h h5 h8 t h4 h0 h7
  have h10 : ¬ p 1 2 := fun t => c132 h h5 h8 t _x17 h0 h7
  have h11 : ¬ p 2 3 := fun t => c154 h h5 h8 _x10 h0 _x17 t
  have h12 : ¬ p 3 5 := fun t => c1080 h h5 h8 _x10 h0 h4 t
  have h13 : p 0 5 := Classical.byContradiction (fun t => c9388 h _x9 h11 t h9 h3)
  have h14 : p 4 7 := Classical.byContradiction (fun t => c9190 h h1 h6 t h9 _x9)
  have h15 : ¬ p 2 7 := fun t => c9589 h h1 _x17 h5 h3 h9 h0 h10 t
  have h16 : ¬ p 1 6 := fun t => c10493 h h13 h12 t h5 h4 _x10 h14 h2
  have h17 : p 3 6 := Classical.byContradiction (fun t => c9345 h h16 t h15 h12 h10)
  exact c1072 h h13 h8 _x10 h7 h17 h4
theorem c10523 (_x26 : ¬ p 5 6) (_x17 : p 2 6) (_x9 : ¬ p 1 3) : False := by
  have h0 : p 4 6 := Classical.byContradiction (fun t => c10444 h t)
  have h1 : ¬ p 3 7 := fun t => c10225 h t
  have h2 : ¬ p 0 2 := fun t => c10508 h t _x17 _x9
  have h3 : ¬ p 0 4 := fun t => c10497 h t _x17 _x9
  have h4 : ¬ p 1 4 := fun t => c10522 h t _x17 _x9
  have h5 : p 0 5 := Classical.byContradiction (fun t => c9423 h h3 _x9 h1 h4 t)
  have h6 : p 2 7 := Classical.byContradiction (fun t => c321 h h3 h2 t h1 _x9 h4)
  have h7 : p 0 7 := Classical.byContradiction (fun t => c9407 h h1 h2 h4 t _x9)
  have h8 : ¬ p 4 5 := fun t => c1946 h h7 h5 t h0 _x17 h6
  have h9 : p 0 3 := Classical.byContradiction (fun t => c9051 h h1 h2 h8 t)
  have h10 : p 2 5 := Classical.byContradiction (fun t => c8930 h t _x9 h1 h4)
  have h11 : ¬ p 4 7 := fun t => c1942 h h7 h5 h10 _x17 h0 t
  have h12 : p 1 2 := Classical.byContradiction (fun t => c291 h h3 h2 t _x9 h1 h11)
  have h13 : p 3 6 := Classical.byContradiction (fun t => c8918 h _x26 _x9 t h11 h4)
  have h14 : p 1 6 := Classical.byContradiction (fun t => c2513 h t _x9 h1 h11 h8 _x26)
  exact c466 h h5 h9 h13 h14 h12 h10
theorem c10524 (_x17 : p 2 6) (_x9 : ¬ p 1 3) : False := by
  have h0 : p 4 6 := Classical.byContradiction (fun t => c10444 h t)
  have h1 : ¬ p 3 7 := fun t => c10225 h t
  have h2 : ¬ p 0 4 := fun t => c10497 h t _x17 _x9
  have h3 : ¬ p 0 2 := fun t => c10508 h t _x17 _x9
  have h4 : ¬ p 1 4 := fun t => c10522 h t _x17 _x9
  have h5 : p 2 5 := Classical.byContradiction (fun t => c8930 h t _x9 h1 h4)
  have h6 : p 0 5 := Classical.byContradiction (fun t => c9423 h h2 _x9 h1 h4 t)
  have h7 : p 0 7 := Classical.byContradiction (fun t => c9407 h h1 h3 h4 t _x9)
  have h8 : p 2 7 := Classical.byContradiction (fun t => c321 h h2 h3 t h1 _x9 h4)
  have h9 : ¬ p 4 7 := fun t => c1942 h h7 h6 h5 _x17 h0 t
  have h10 : ¬ p 4 5 := fun t => c1946 h h7 h6 t h0 _x17 h8
  have h11 : p 1 2 := Classical.byContradiction (fun t => c291 h h2 h3 t _x9 h1 h9)
  have h12 : p 0 1 := Classical.byContradiction (fun t => c9118 h h1 _x9 t h3 h9)
  have h13 : p 0 3 := Classical.byContradiction (fun t => c9051 h h1 h3 h10 t)
  have h14 : p 2 3 := Classical.byContradiction (fun t => c9141 h h10 h2 h3 h1 t)
  have h15 : ¬ p 3 4 := fun t => c132 h h13 h12 h11 _x17 h0 t
  have h16 : p 5 6 := Classical.byContradiction (fun t => c10523 h t _x17 _x9)
  have h17 : ¬ p 1 5 := fun t => c990 h h7 h12 t h16 _x17 h8
  exact c7460 h h16 h17 h11 h15 h6 h7 h9 h14 h8
theorem c10525 (_x25 : ¬ p 4 7) (_x26 : ¬ p 5 6) (_x16 : p 2 5) (_x3 : ¬ p 0 3) (_x17 : ¬ p 2 6) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : p 4 6 := Classical.byContradiction (fun t => c10444 h t)
  have h2 : p 3 4 := Classical.byContradiction (fun t => c8934 h h0 t _x17 _x26)
  have h3 : p 0 2 := Classical.byContradiction (fun t => c8942 h h0 _x17 t _x3 _x26)
  have h4 : p 0 6 := Classical.byContradiction (fun t => c9035 h h0 _x25 _x17 _x3 t)
  have h5 : p 3 5 := Classical.byContradiction (fun t => c9032 h h0 _x25 _x17 _x26 t)
  exact c1538 h h4 h3 _x16 h5 h2 h1
theorem c10526 (_x12 : p 1 6) (_x26 : ¬ p 5 6) (_x16 : p 2 5) (_x10 : p 1 4) (_x4 : p 0 4) (_x3 : ¬ p 0 3) (_x9 : ¬ p 1 3) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : p 4 6 := Classical.byContradiction (fun t => c10444 h t)
  have h2 : ¬ p 2 6 := fun t => c10524 h t _x9
  have h3 : p 3 4 := Classical.byContradiction (fun t => c8934 h h0 t h2 _x26)
  have h4 : p 1 2 := Classical.byContradiction (fun t => c8906 h _x9 h2 t _x26 h0)
  have h5 : p 0 2 := Classical.byContradiction (fun t => c8942 h h0 h2 t _x3 _x26)
  have h6 : ¬ p 4 5 := fun t => c10446 h t _x16 _x10 _x26 _x12 h5 _x9
  have h7 : ¬ p 0 5 := fun t => c778 h t _x4 h1 _x12 h4 _x16
  have h8 : ¬ p 3 6 := fun t => c178 h _x4 h5 h4 _x12 t h3
  exact c9228 h h6 h7 _x3 h8 h2
theorem c10527 (_x26 : ¬ p 5 6) (_x16 : p 2 5) (_x10 : p 1 4) (_x4 : p 0 4) (_x3 : ¬ p 0 3) (_x9 : ¬ p 1 3) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : p 4 6 := Classical.byContradiction (fun t => c10444 h t)
  have h2 : ¬ p 2 6 := fun t => c10524 h t _x9
  have h3 : p 0 2 := Classical.byContradiction (fun t => c8942 h h0 h2 t _x3 _x26)
  have h4 : p 1 2 := Classical.byContradiction (fun t => c8906 h _x9 h2 t _x26 h0)
  have h5 : p 3 4 := Classical.byContradiction (fun t => c8934 h h0 t h2 _x26)
  have h6 : p 4 7 := Classical.byContradiction (fun t => c10525 h t _x26 _x16 _x3 h2)
  have h7 : ¬ p 1 6 := fun t => c10526 h t _x26 _x16 _x10 _x4 _x3 _x9
  have h8 : p 0 1 := Classical.byContradiction (fun t => c9340 h t _x26 _x3 h0 h7)
  have h9 : p 0 7 := Classical.byContradiction (fun t => c9351 h _x26 _x9 _x3 h7 t)
  have h10 : ¬ p 3 5 := fun t => c32 h h3 h8 _x10 h5 t _x16
  have h11 : ¬ p 4 5 := fun t => c7843 h h6 _x16 h0 t h1 h9 h3 _x3 _x26 h4
  exact c9243 h h10 h11 h2 h7 _x9
theorem c10528 (_x2 : p 0 2) (_x16 : p 2 5) (_x10 : p 1 4) (_x4 : p 0 4) (_x3 : ¬ p 0 3) (_x9 : ¬ p 1 3) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : p 4 6 := Classical.byContradiction (fun t => c10444 h t)
  have h2 : p 5 6 := Classical.byContradiction (fun t => c10527 h t _x16 _x10 _x4 _x3 _x9)
  have h3 : ¬ p 2 6 := fun t => c10524 h t _x9
  have h4 : ¬ p 1 6 := fun t => c748 h _x4 _x2 _x16 h2 t _x10
  have h5 : ¬ p 0 1 := fun t => c696 h _x2 t _x10 h1 h2 _x16
  have h6 : p 4 7 := Classical.byContradiction (fun t => c9038 h h0 t h3 h4 _x9)
  have h7 : p 3 4 := Classical.byContradiction (fun t => c9342 h t h4 _x3 h3 h5)
  have h8 : p 2 7 := Classical.byContradiction (fun t => c611 h _x3 h5 h4 h3 t h0)
  have h9 : ¬ p 3 6 := fun t => c1546 h _x4 _x2 _x16 h2 t h7
  have h10 : ¬ p 0 6 := fun t => c1936 h t _x4 h6 h8 _x16 h2
  have h11 : ¬ p 0 5 := fun t => c1916 h t _x2 h8 h6 h1 h2
  have h12 : ¬ p 1 7 := fun t => c2462 h t _x10 h1 h2 _x16 h8
  exact c9274 h h12 _x9 h9 h10 h11
theorem c10529 (_x25 : ¬ p 4 7) (_x16 : p 2 5) (_x10 : p 1 4) (_x4 : p 0 4) (_x3 : ¬ p 0 3) (_x9 : ¬ p 1 3) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : ¬ p 0 2 := fun t => c10528 h t _x16 _x10 _x4 _x3 _x9
  have h2 : p 4 5 := Classical.byContradiction (fun t => c9051 h h0 h1 t _x3)
  have h3 : p 5 6 := Classical.byContradiction (fun t => c10527 h t _x16 _x10 _x4 _x3 _x9)
  have h4 : ¬ p 2 6 := fun t => c10524 h t _x9
  have h5 : p 0 6 := Classical.byContradiction (fun t => c9035 h h0 _x25 h4 _x3 t)
  have h6 : p 1 6 := Classical.byContradiction (fun t => c9038 h h0 _x25 h4 t _x9)
  have h7 : p 1 7 := Classical.byContradiction (fun t => c9105 h _x9 t _x3 _x25 h1)
  have h8 : ¬ p 1 2 := fun t => c758 h h5 _x4 _x10 t _x16 h3
  have h9 : ¬ p 0 7 := fun t => c1470 h t _x4 h2 h3 h6 h7
  exact c9408 h _x9 h8 _x3 _x25 h9
theorem c10530 (_x12 : p 1 6) (_x5 : p 0 5) (_x1 : ¬ p 0 1) (_x16 : p 2 5) (_x10 : p 1 4) (_x4 : p 0 4) (_x3 : ¬ p 0 3) (_x9 : ¬ p 1 3) : False := by
  have h0 : p 4 6 := Classical.byContradiction (fun t => c10444 h t)
  have h1 : p 4 7 := Classical.byContradiction (fun t => c10529 h t _x16 _x10 _x4 _x3 _x9)
  have h2 : ¬ p 0 2 := fun t => c10528 h t _x16 _x10 _x4 _x3 _x9
  have h3 : p 5 6 := Classical.byContradiction (fun t => c10527 h t _x16 _x10 _x4 _x3 _x9)
  have h4 : ¬ p 2 6 := fun t => c10524 h t _x9
  have h5 : ¬ p 2 7 := fun t => c2464 h _x12 _x10 h1 t _x16 h3
  have h6 : ¬ p 0 7 := fun t => c1494 h t _x5 h3 _x12 _x10 h1
  have h7 : ¬ p 1 7 := fun t => c1482 h _x5 _x4 h1 t _x12 h3
  have h8 : p 0 6 := Classical.byContradiction (fun t => c647 h t _x3 _x9 h7 h5 h4)
  have h9 : p 1 5 := Classical.byContradiction (fun t => c9014 h _x9 h5 t h2 _x3)
  have h10 : p 3 5 := Classical.byContradiction (fun t => c8897 h h5 _x1 _x9 h2 t)
  have h11 : p 3 6 := Classical.byContradiction (fun t => c637 h h6 h2 h4 t _x9 h7)
  exact c9972 h h0 _x10 _x16 h7 h11 h10 _x5 h6 h8 h9
theorem c10531 (_x12 : ¬ p 1 6) (_x1 : ¬ p 0 1) (_x2 : ¬ p 0 2) (_x26 : p 5 6) (_x16 : p 2 5) (_x4 : p 0 4) (_x3 : ¬ p 0 3) (_x9 : ¬ p 1 3) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : p 4 6 := Classical.byContradiction (fun t => c10444 h t)
  have h2 : ¬ p 2 6 := fun t => c10524 h t _x9
  have h3 : p 0 7 := Classical.byContradiction (fun t => c633 h t _x2 h2 _x12 _x9 h0)
  have h4 : p 2 7 := Classical.byContradiction (fun t => c611 h _x3 _x1 _x12 h2 t h0)
  exact c1934 h h3 _x4 h1 _x26 _x16 h4
theorem c10532 (_x1 : ¬ p 0 1) (_x16 : p 2 5) (_x10 : p 1 4) (_x4 : p 0 4) (_x3 : ¬ p 0 3) (_x9 : ¬ p 1 3) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : p 4 6 := Classical.byContradiction (fun t => c10444 h t)
  have h2 : p 4 7 := Classical.byContradiction (fun t => c10529 h t _x16 _x10 _x4 _x3 _x9)
  have h3 : ¬ p 0 2 := fun t => c10528 h t _x16 _x10 _x4 _x3 _x9
  have h4 : p 5 6 := Classical.byContradiction (fun t => c10527 h t _x16 _x10 _x4 _x3 _x9)
  have h5 : p 1 6 := Classical.byContradiction (fun t => c10531 h t _x1 h3 h4 _x16 _x4 _x3 _x9)
  have h6 : ¬ p 2 7 := fun t => c2464 h h5 _x10 h2 t _x16 h4
  have h7 : ¬ p 0 5 := fun t => c10530 h h5 t _x1 _x16 _x10 _x4 _x3 _x9
  have h8 : p 1 5 := Classical.byContradiction (fun t => c9014 h _x9 h6 t h3 _x3)
  have h9 : p 3 4 := Classical.byContradiction (fun t => c8990 h h7 t _x3 h6)
  have h10 : p 1 2 := Classical.byContradiction (fun t => c8904 h _x9 h7 h3 h0 t)
  have h11 : p 2 3 := Classical.byContradiction (fun t => c8923 h _x9 _x1 h7 t h6)
  exact c2044 h h8 h10 h11 h9 h1 h4
theorem c10533 (_x16 : p 2 5) (_x10 : p 1 4) (_x4 : p 0 4) (_x3 : ¬ p 0 3) (_x9 : ¬ p 1 3) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : p 4 6 := Classical.byContradiction (fun t => c10444 h t)
  have h2 : ¬ p 2 6 := fun t => c10524 h t _x9
  have h3 : p 5 6 := Classical.byContradiction (fun t => c10527 h t _x16 _x10 _x4 _x3 _x9)
  have h4 : ¬ p 0 2 := fun t => c10528 h t _x16 _x10 _x4 _x3 _x9
  have h5 : p 4 7 := Classical.byContradiction (fun t => c10529 h t _x16 _x10 _x4 _x3 _x9)
  have h6 : p 0 1 := Classical.byContradiction (fun t => c10532 h t _x16 _x10 _x4 _x3 _x9)
  have h7 : ¬ p 1 2 := fun t => c680 h _x4 h6 t _x16 h3 h1
  have h8 : p 1 5 := Classical.byContradiction (fun t => c9005 h h0 h7 h4 t _x3)
  have h9 : p 0 5 := Classical.byContradiction (fun t => c8904 h _x9 t h4 h0 h7)
  have h10 : ¬ p 0 7 := fun t => c1446 h t h6 h8 h3 h1 h5
  have h11 : ¬ p 1 7 := fun t => c1460 h h9 h6 t h5 h1 h3
  have h12 : p 3 6 := Classical.byContradiction (fun t => c637 h h10 h4 h2 t _x9 h11)
  have h13 : p 3 5 := Classical.byContradiction (fun t => c8905 h _x9 h7 h10 h4 t)
  have h14 : p 0 6 := Classical.byContradiction (fun t => c665 h h10 t h2 h7 _x9 h0)
  exact c9972 h h1 _x10 _x16 h11 h12 h13 h9 h10 h14 h8
theorem c10534 (_x26 : ¬ p 5 6) (_x16 : ¬ p 2 5) (_x10 : p 1 4) (_x3 : ¬ p 0 3) (_x9 : ¬ p 1 3) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : p 4 6 := Classical.byContradiction (fun t => c10444 h t)
  have h2 : ¬ p 2 6 := fun t => c10524 h t _x9
  have h3 : p 0 6 := Classical.byContradiction (fun t => c9266 h _x16 h0 _x3 h2 t)
  have h4 : p 0 2 := Classical.byContradiction (fun t => c8942 h h0 h2 t _x3 _x26)
  have h5 : p 1 2 := Classical.byContradiction (fun t => c8906 h _x9 h2 t _x26 h0)
  have h6 : p 3 4 := Classical.byContradiction (fun t => c8934 h h0 t h2 _x26)
  have h7 : ¬ p 3 6 := fun t => c174 h h3 h4 h5 _x10 h6 t
  have h8 : p 4 7 := Classical.byContradiction (fun t => c9033 h h0 _x16 t h7 _x26)
  have h9 : p 1 7 := Classical.byContradiction (fun t => c8966 h _x16 t h2 _x9 h7)
  exact c940 h h3 h4 h5 h9 h8 h1
theorem c10535 (_x25 : ¬ p 4 7) (_x2 : p 0 2) (_x10 : p 1 4) (_x4 : p 0 4) (_x3 : ¬ p 0 3) (_x9 : ¬ p 1 3) : False := by
  have h0 : p 4 6 := Classical.byContradiction (fun t => c10444 h t)
  have h1 : ¬ p 3 7 := fun t => c10225 h t
  have h2 : ¬ p 2 5 := fun t => c10533 h t _x10 _x4 _x3 _x9
  have h3 : p 5 6 := Classical.byContradiction (fun t => c10534 h t h2 _x10 _x3 _x9)
  have h4 : ¬ p 2 6 := fun t => c10524 h t _x9
  have h5 : p 1 6 := Classical.byContradiction (fun t => c8929 h h4 _x9 h1 t h2)
  have h6 : p 1 5 := Classical.byContradiction (fun t => c9190 h h1 h2 _x25 t _x9)
  have h7 : ¬ p 1 2 := fun t => c728 h _x4 _x2 t h6 h3 h0
  have h8 : p 0 1 := Classical.byContradiction (fun t => c9121 h h7 h1 t _x25 _x3)
  have h9 : p 3 4 := Classical.byContradiction (fun t => c8894 h _x9 h7 t h2 _x25)
  have h10 : p 3 5 := Classical.byContradiction (fun t => c8908 h _x9 h7 t _x25)
  exact c1102 h _x4 h8 h5 h3 h10 h9
theorem c10536 (_x1 : ¬ p 0 1) (_x18 : ¬ p 2 7) (_x25 : p 4 7) (_x16 : ¬ p 2 5) (_x10 : p 1 4) (_x3 : ¬ p 0 3) (_x9 : ¬ p 1 3) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : p 4 6 := Classical.byContradiction (fun t => c10444 h t)
  have h2 : p 5 6 := Classical.byContradiction (fun t => c10534 h t _x16 _x10 _x3 _x9)
  have h3 : ¬ p 2 6 := fun t => c10524 h t _x9
  have h4 : p 1 6 := Classical.byContradiction (fun t => c8929 h h3 _x9 h0 t _x16)
  have h5 : ¬ p 0 7 := fun t => c6854 h _x16 _x3 _x25 h0 _x9 t h1 _x18 _x1 h4
  have h6 : p 3 5 := Classical.byContradiction (fun t => c497 h h5 _x1 _x9 t _x16 _x18)
  have h7 : p 2 3 := Classical.byContradiction (fun t => c8922 h _x9 t _x16 h5 _x1)
  have h8 : p 1 2 := Classical.byContradiction (fun t => c9165 h _x16 _x1 _x3 h0 t)
  exact c2048 h _x10 h8 h7 h6 h2 h1
theorem c10537 (_x5 : p 0 5) (_x25 : p 4 7) (_x2 : p 0 2) (_x16 : ¬ p 2 5) (_x10 : p 1 4) (_x3 : ¬ p 0 3) (_x9 : ¬ p 1 3) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : p 4 6 := Classical.byContradiction (fun t => c10444 h t)
  have h2 : p 5 6 := Classical.byContradiction (fun t => c10534 h t _x16 _x10 _x3 _x9)
  have h3 : ¬ p 2 6 := fun t => c10524 h t _x9
  have h4 : p 1 6 := Classical.byContradiction (fun t => c8929 h h3 _x9 h0 t _x16)
  have h5 : ¬ p 1 2 := fun t => c724 h _x5 _x2 t _x10 h1 h2
  have h6 : ¬ p 0 7 := fun t => c1494 h t _x5 h2 h4 _x10 _x25
  exact c8902 h _x16 _x9 h6 _x3 h5
theorem c10538 (_x2 : p 0 2) (_x10 : p 1 4) (_x4 : p 0 4) (_x3 : ¬ p 0 3) (_x9 : ¬ p 1 3) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : ¬ p 2 6 := fun t => c10524 h t _x9
  have h2 : ¬ p 2 5 := fun t => c10533 h t _x10 _x4 _x3 _x9
  have h3 : p 1 6 := Classical.byContradiction (fun t => c8929 h h1 _x9 h0 t h2)
  have h4 : p 0 6 := Classical.byContradiction (fun t => c9266 h h2 h0 _x3 h1 t)
  have h5 : p 4 7 := Classical.byContradiction (fun t => c10535 h t _x2 _x10 _x4 _x3 _x9)
  have h6 : ¬ p 2 7 := fun t => c956 h h4 _x2 t h5 _x10 h3
  have h7 : p 0 1 := Classical.byContradiction (fun t => c10536 h t h6 h5 h2 _x10 _x3 _x9)
  have h8 : ¬ p 0 5 := fun t => c10537 h t h5 _x2 h2 _x10 _x3 _x9
  have h9 : p 3 6 := Classical.byContradiction (fun t => c8992 h h6 h8 t h1 _x3)
  have h10 : p 1 7 := Classical.byContradiction (fun t => c571 h h8 _x3 _x9 t h6 h2)
  have h11 : p 3 4 := Classical.byContradiction (fun t => c8990 h h8 t _x3 h6)
  exact c1318 h h4 h7 h10 h5 h11 h9
theorem c10539 (_x10 : p 1 4) (_x4 : p 0 4) (_x3 : ¬ p 0 3) (_x9 : ¬ p 1 3) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : ¬ p 2 6 := fun t => c10524 h t _x9
  have h2 : ¬ p 2 5 := fun t => c10533 h t _x10 _x4 _x3 _x9
  have h3 : p 0 6 := Classical.byContradiction (fun t => c9266 h h2 h0 _x3 h1 t)
  have h4 : p 1 6 := Classical.byContradiction (fun t => c8929 h h1 _x9 h0 t h2)
  have h5 : p 5 6 := Classical.byContradiction (fun t => c10534 h t h2 _x10 _x3 _x9)
  have h6 : ¬ p 0 2 := fun t => c10538 h t _x10 _x4 _x3 _x9
  have h7 : p 4 5 := Classical.byContradiction (fun t => c9051 h h0 h6 t _x3)
  have h8 : p 1 7 := Classical.byContradiction (fun t => c9160 h h2 t _x9 h6 _x3)
  have h9 : p 0 1 := Classical.byContradiction (fun t => c8898 h t _x9 h0 h6 h2)
  have h10 : ¬ p 0 7 := fun t => c1470 h t _x4 h7 h5 h4 h8
  have h11 : ¬ p 4 7 := fun t => c1458 h h3 h9 h8 t h7 h5
  have h12 : p 3 5 := Classical.byContradiction (fun t => c9209 h h2 _x3 t h11 h10)
  have h13 : p 3 6 := Classical.byContradiction (fun t => c9217 h t _x3 h1 h10 h11)
  exact c1096 h _x4 h9 h4 h13 h12 h7
theorem c10540 (_x26 : ¬ p 5 6) (_x2 : p 0 2) (_x10 : ¬ p 1 4) (_x3 : ¬ p 0 3) (_x9 : ¬ p 1 3) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : p 4 6 := Classical.byContradiction (fun t => c10444 h t)
  have h2 : ¬ p 2 6 := fun t => c10524 h t _x9
  have h3 : p 0 6 := Classical.byContradiction (fun t => c9103 h _x9 _x3 _x10 h2 t)
  have h4 : p 2 5 := Classical.byContradiction (fun t => c8930 h t _x9 h0 _x10)
  have h5 : p 1 2 := Classical.byContradiction (fun t => c8906 h _x9 h2 t _x26 h0)
  have h6 : p 4 7 := Classical.byContradiction (fun t => c10525 h t _x26 h4 _x3 h2)
  have h7 : p 1 7 := Classical.byContradiction (fun t => c8967 h _x26 t h2 _x10)
  exact c940 h h3 _x2 h5 h7 h6 h1
theorem c10541 (_x25 : ¬ p 4 7) (_x2 : p 0 2) (_x4 : p 0 4) (_x3 : ¬ p 0 3) (_x9 : ¬ p 1 3) : False := by
  have h0 : p 4 6 := Classical.byContradiction (fun t => c10444 h t)
  have h1 : ¬ p 3 7 := fun t => c10225 h t
  have h2 : ¬ p 1 4 := fun t => c10539 h t _x4 _x3 _x9
  have h3 : p 5 6 := Classical.byContradiction (fun t => c10540 h t _x2 h2 _x3 _x9)
  have h4 : ¬ p 2 6 := fun t => c10524 h t _x9
  have h5 : p 0 6 := Classical.byContradiction (fun t => c9103 h _x9 _x3 h2 h4 t)
  have h6 : p 2 5 := Classical.byContradiction (fun t => c8930 h t _x9 h1 h2)
  have h7 : p 1 6 := Classical.byContradiction (fun t => c9038 h h1 _x25 h4 t _x9)
  have h8 : p 0 5 := Classical.byContradiction (fun t => c9425 h t _x9 h2 _x3 _x25)
  have h9 : ¬ p 1 5 := fun t => c744 h _x4 _x2 h6 t h7 h0
  have h10 : ¬ p 1 2 := fun t => c778 h h8 _x4 h0 h7 t h6
  have h11 : p 2 3 := Classical.byContradiction (fun t => c9085 h t h1 h2 h9)
  have h12 : p 3 4 := Classical.byContradiction (fun t => c9077 h h1 t h9 h10)
  exact c1606 h h5 _x4 h12 h11 h6 h3
theorem c10542 (_x2 : p 0 2) (_x4 : p 0 4) (_x3 : ¬ p 0 3) (_x9 : ¬ p 1 3) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : p 4 6 := Classical.byContradiction (fun t => c10444 h t)
  have h2 : ¬ p 2 6 := fun t => c10524 h t _x9
  have h3 : ¬ p 1 4 := fun t => c10539 h t _x4 _x3 _x9
  have h4 : p 0 6 := Classical.byContradiction (fun t => c9103 h _x9 _x3 h3 h2 t)
  have h5 : p 2 5 := Classical.byContradiction (fun t => c8930 h t _x9 h0 h3)
  have h6 : p 5 6 := Classical.byContradiction (fun t => c10540 h t _x2 h3 _x3 _x9)
  have h7 : p 4 7 := Classical.byContradiction (fun t => c10541 h t _x2 _x4 _x3 _x9)
  have h8 : ¬ p 0 7 := fun t => c1902 h t _x2 h5 h6 h1 h7
  have h9 : ¬ p 2 7 := fun t => c1936 h h4 _x4 h7 t h5 h6
  exact c9112 h _x9 h9 h8 _x3 h3
theorem c10543 (_x4 : p 0 4) (_x3 : ¬ p 0 3) (_x9 : ¬ p 1 3) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : p 4 6 := Classical.byContradiction (fun t => c10444 h t)
  have h2 : ¬ p 2 6 := fun t => c10524 h t _x9
  have h3 : ¬ p 1 4 := fun t => c10539 h t _x4 _x3 _x9
  have h4 : p 2 5 := Classical.byContradiction (fun t => c8930 h t _x9 h0 h3)
  have h5 : ¬ p 0 2 := fun t => c10542 h t _x4 _x3 _x9
  have h6 : p 5 6 := Classical.byContradiction (fun t => c8942 h h0 h2 h5 _x3 t)
  have h7 : p 0 7 := Classical.byContradiction (fun t => c9407 h h0 h5 h3 t _x9)
  have h8 : p 1 7 := Classical.byContradiction (fun t => c9106 h h0 t _x3 h3 h5)
  have h9 : ¬ p 2 7 := fun t => c1934 h h7 _x4 h1 h6 h4 t
  have h10 : ¬ p 1 5 := fun t => c1478 h h7 _x4 h1 h6 t h8
  exact c9014 h _x9 h9 h10 h5 _x3
theorem c10544 (_x2 : p 0 2) (_x10 : p 1 4) (_x3 : ¬ p 0 3) (_x9 : ¬ p 1 3) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : p 4 6 := Classical.byContradiction (fun t => c10444 h t)
  have h2 : ¬ p 0 4 := fun t => c10543 h t _x3 _x9
  have h3 : p 2 5 := Classical.byContradiction (fun t => c9133 h h0 t _x3 h2)
  have h4 : ¬ p 2 6 := fun t => c10524 h t _x9
  have h5 : p 1 6 := Classical.byContradiction (fun t => c9100 h h2 _x9 h4 t _x3)
  have h6 : ¬ p 5 6 := fun t => c10504 h _x10 t _x2 h2 _x9
  have h7 : p 1 2 := Classical.byContradiction (fun t => c8906 h _x9 h4 t h6 h0)
  have h8 : p 0 7 := Classical.byContradiction (fun t => c8954 h h2 h6 h4 t)
  have h9 : p 4 7 := Classical.byContradiction (fun t => c10525 h t h6 h3 _x3 h4)
  exact c938 h h8 _x2 h7 h5 h1 h9
theorem c10545 (_x25 : ¬ p 4 7) (_x2 : ¬ p 0 2) (_x3 : ¬ p 0 3) (_x9 : ¬ p 1 3) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : p 4 6 := Classical.byContradiction (fun t => c10444 h t)
  have h2 : p 4 5 := Classical.byContradiction (fun t => c9051 h h0 _x2 t _x3)
  have h3 : ¬ p 0 4 := fun t => c10543 h t _x3 _x9
  have h4 : p 2 5 := Classical.byContradiction (fun t => c9133 h h0 t _x3 h3)
  have h5 : ¬ p 2 6 := fun t => c10524 h t _x9
  have h6 : p 1 2 := Classical.byContradiction (fun t => c291 h h3 _x2 t _x9 h0 _x25)
  have h7 : p 0 6 := Classical.byContradiction (fun t => c9035 h h0 _x25 h5 _x3 t)
  have h8 : p 0 1 := Classical.byContradiction (fun t => c9118 h h0 _x9 t _x2 _x25)
  exact c678 h h7 h8 h6 h4 h2 h1
theorem c10546 (_x10 : p 1 4) (_x3 : ¬ p 0 3) (_x9 : ¬ p 1 3) : False := by
  have h0 : p 4 6 := Classical.byContradiction (fun t => c10444 h t)
  have h1 : ¬ p 3 7 := fun t => c10225 h t
  have h2 : ¬ p 0 4 := fun t => c10543 h t _x3 _x9
  have h3 : p 2 5 := Classical.byContradiction (fun t => c9133 h h1 t _x3 h2)
  have h4 : ¬ p 2 6 := fun t => c10524 h t _x9
  have h5 : p 1 6 := Classical.byContradiction (fun t => c9100 h h2 _x9 h4 t _x3)
  have h6 : ¬ p 0 2 := fun t => c10544 h t _x10 _x3 _x9
  have h7 : p 5 6 := Classical.byContradiction (fun t => c8942 h h1 h4 h6 _x3 t)
  have h8 : p 4 7 := Classical.byContradiction (fun t => c10545 h t h6 _x3 _x9)
  have h9 : ¬ p 2 7 := fun t => c2464 h h5 _x10 h8 t h3 h7
  have h10 : p 1 5 := Classical.byContradiction (fun t => c9014 h _x9 h9 t h6 _x3)
  have h11 : p 3 5 := Classical.byContradiction (fun t => c9132 h h2 h9 t _x3)
  have h12 : p 1 7 := Classical.byContradiction (fun t => c9101 h _x9 t h2 h9 _x3)
  have h13 : p 0 1 := Classical.byContradiction (fun t => c9117 h h2 h1 h9 _x9 t)
  have h14 : ¬ p 3 6 := fun t => c2542 h h12 h10 h11 t h0 h8
  have h15 : ¬ p 0 5 := fun t => c1460 h t h13 h12 h8 h0 h7
  exact c8941 h h15 h4 h6 h1 h14
theorem c10547 (_x23 : ¬ p 4 5) (_x2 : p 0 2) (_x3 : ¬ p 0 3) (_x9 : ¬ p 1 3) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : ¬ p 1 4 := fun t => c10546 h t _x3 _x9
  have h2 : p 5 6 := Classical.byContradiction (fun t => c10540 h t _x2 h1 _x3 _x9)
  have h3 : ¬ p 0 4 := fun t => c10543 h t _x3 _x9
  have h4 : p 2 5 := Classical.byContradiction (fun t => c9133 h h0 t _x3 h3)
  have h5 : ¬ p 2 6 := fun t => c10524 h t _x9
  have h6 : p 1 6 := Classical.byContradiction (fun t => c9100 h h3 _x9 h5 t _x3)
  have h7 : p 1 7 := Classical.byContradiction (fun t => c9361 h h3 _x3 _x23 t _x9)
  have h8 : p 0 7 := Classical.byContradiction (fun t => c9404 h _x9 _x3 t h1 _x23)
  exact c1014 h h8 _x2 h4 h2 h6 h7
theorem c10548 (_x2 : p 0 2) (_x3 : ¬ p 0 3) (_x9 : ¬ p 1 3) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : p 4 6 := Classical.byContradiction (fun t => c10444 h t)
  have h2 : ¬ p 0 4 := fun t => c10543 h t _x3 _x9
  have h3 : ¬ p 1 4 := fun t => c10546 h t _x3 _x9
  have h4 : p 1 5 := Classical.byContradiction (fun t => c9130 h h0 h2 h3 t _x3)
  have h5 : ¬ p 2 6 := fun t => c10524 h t _x9
  have h6 : p 0 6 := Classical.byContradiction (fun t => c9103 h _x9 _x3 h3 h5 t)
  have h7 : p 0 5 := Classical.byContradiction (fun t => c9423 h h2 _x9 h0 h3 t)
  have h8 : p 2 5 := Classical.byContradiction (fun t => c9133 h h0 t _x3 h2)
  have h9 : p 1 6 := Classical.byContradiction (fun t => c9100 h h2 _x9 h5 t _x3)
  have h10 : p 5 6 := Classical.byContradiction (fun t => c10540 h t _x2 h3 _x3 _x9)
  have h11 : p 4 5 := Classical.byContradiction (fun t => c10547 h t _x2 _x3 _x9)
  have h12 : ¬ p 0 1 := fun t => c716 h _x2 t h9 h1 h11 h8
  have h13 : p 2 7 := Classical.byContradiction (fun t => c9119 h h0 t _x3 h3 h12)
  have h14 : p 4 7 := Classical.byContradiction (fun t => c10506 h h12 h6 t h4 _x2 h2 _x9)
  exact c1916 h h7 _x2 h13 h14 h1 h10
theorem c10549 (_x3 : ¬ p 0 3) (_x9 : ¬ p 1 3) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : p 4 6 := Classical.byContradiction (fun t => c10444 h t)
  have h2 : ¬ p 2 6 := fun t => c10524 h t _x9
  have h3 : ¬ p 0 4 := fun t => c10543 h t _x3 _x9
  have h4 : p 2 5 := Classical.byContradiction (fun t => c9133 h h0 t _x3 h3)
  have h5 : ¬ p 1 4 := fun t => c10546 h t _x3 _x9
  have h6 : p 0 6 := Classical.byContradiction (fun t => c9103 h _x9 _x3 h5 h2 t)
  have h7 : ¬ p 0 2 := fun t => c10548 h t _x3 _x9
  have h8 : p 4 5 := Classical.byContradiction (fun t => c9051 h h0 h7 t _x3)
  have h9 : p 0 7 := Classical.byContradiction (fun t => c9407 h h0 h7 h5 t _x9)
  have h10 : p 2 7 := Classical.byContradiction (fun t => c321 h h3 h7 t h0 _x9 h5)
  exact c1964 h h9 h6 h1 h8 h4 h10
theorem c10550 (_x26 : ¬ p 5 6) (_x10 : p 1 4) (_x4 : p 0 4) (_x16 : p 2 5) (_x9 : ¬ p 1 3) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : p 0 3 := Classical.byContradiction (fun t => c10549 h t _x9)
  have h2 : ¬ p 0 2 := fun t => c5541 h h1 t
  have h3 : ¬ p 2 6 := fun t => c10524 h t _x9
  have h4 : p 1 2 := Classical.byContradiction (fun t => c8906 h _x9 h3 t _x26 h0)
  have h5 : p 3 4 := Classical.byContradiction (fun t => c8934 h h0 t h3 _x26)
  have h6 : ¬ p 3 5 := fun t => c108 h _x4 h1 t _x16 h4 _x10
  have h7 : ¬ p 0 5 := fun t => c102 h t h1 h5 _x10 h4 _x16
  have h8 : p 0 1 := Classical.byContradiction (fun t => c379 h h2 t _x9 h6 _x26 h3)
  have h9 : p 4 7 := Classical.byContradiction (fun t => c9032 h h0 t h3 _x26 h6)
  have h10 : p 0 7 := Classical.byContradiction (fun t => c1837 h t h2 h3 _x26 h6 h0)
  have h11 : p 3 6 := Classical.byContradiction (fun t => c8941 h h7 h3 h2 h0 t)
  have h12 : p 1 6 := Classical.byContradiction (fun t => c437 h h7 h2 h3 t _x9 h6)
  exact c1306 h h10 h8 h12 h11 h5 h9
theorem c10551 (_x25 : ¬ p 4 7) (_x10 : p 1 4) (_x4 : p 0 4) (_x16 : p 2 5) (_x9 : ¬ p 1 3) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : p 4 6 := Classical.byContradiction (fun t => c10444 h t)
  have h2 : p 5 6 := Classical.byContradiction (fun t => c10550 h t _x10 _x4 _x16 _x9)
  have h3 : p 0 3 := Classical.byContradiction (fun t => c10549 h t _x9)
  have h4 : ¬ p 0 2 := fun t => c5541 h h3 t
  have h5 : p 0 1 := Classical.byContradiction (fun t => c9118 h h0 _x9 t h4 _x25)
  have h6 : ¬ p 1 2 := fun t => c680 h _x4 h5 t _x16 h2 h1
  have h7 : ¬ p 3 5 := fun t => c1080 h h3 h5 _x10 h1 h2 t
  exact c8908 h _x9 h6 h7 _x25
theorem c10552 (_x1 : ¬ p 0 1) (_x25 : p 4 7) (_x14 : ¬ p 2 3) (_x26 : p 5 6) (_x10 : p 1 4) (_x4 : p 0 4) (_x9 : ¬ p 1 3) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : p 4 6 := Classical.byContradiction (fun t => c10444 h t)
  have h2 : p 0 3 := Classical.byContradiction (fun t => c10549 h t _x9)
  have h3 : ¬ p 0 2 := fun t => c5541 h h2 t
  have h4 : ¬ p 2 6 := fun t => c10524 h t _x9
  have h5 : p 1 5 := Classical.byContradiction (fun t => c9301 h _x1 _x14 t h0 h3)
  have h6 : ¬ p 3 6 := fun t => c1140 h _x4 h2 t _x26 h5 _x10
  have h7 : p 0 5 := Classical.byContradiction (fun t => c8941 h t h4 h3 h0 h6)
  have h8 : p 1 7 := Classical.byContradiction (fun t => c623 h h3 _x1 t h0 h6 h4)
  have h9 : ¬ p 3 4 := fun t => c1244 h h7 h2 t _x25 h8 h5
  have h10 : ¬ p 3 5 := fun t => c1248 h _x4 h2 t h5 h8 _x25
  have h11 : ¬ p 0 7 := fun t => c1478 h t _x4 h1 _x26 h5 h8
  exact c9049 h h9 h3 h10 h11
theorem c10553 (_x10 : p 1 4) (_x4 : p 0 4) (_x16 : p 2 5) (_x9 : ¬ p 1 3) : False := by
  have h0 : p 4 6 := Classical.byContradiction (fun t => c10444 h t)
  have h1 : ¬ p 3 7 := fun t => c10225 h t
  have h2 : p 0 3 := Classical.byContradiction (fun t => c10549 h t _x9)
  have h3 : ¬ p 0 2 := fun t => c5541 h h2 t
  have h4 : ¬ p 2 6 := fun t => c10524 h t _x9
  have h5 : p 5 6 := Classical.byContradiction (fun t => c10550 h t _x10 _x4 _x16 _x9)
  have h6 : ¬ p 2 3 := fun t => c1568 h _x4 h2 t _x16 h5 h0
  have h7 : p 4 7 := Classical.byContradiction (fun t => c10551 h t _x10 _x4 _x16 _x9)
  have h8 : p 0 1 := Classical.byContradiction (fun t => c10552 h t h7 h6 h5 _x10 _x4 _x9)
  have h9 : ¬ p 1 2 := fun t => c680 h _x4 h8 t _x16 h5 h0
  have h10 : ¬ p 3 5 := fun t => c1080 h h2 h8 _x10 h0 h5 t
  have h11 : p 0 5 := Classical.byContradiction (fun t => c8904 h _x9 t h3 h1 h9)
  have h12 : ¬ p 1 6 := fun t => c10493 h h11 h10 t h2 h5 _x10 h7 h3
  have h13 : ¬ p 2 7 := fun t => c814 h h11 h8 _x10 h7 t _x16
  exact c8925 h _x9 h13 h10 h4 h12
theorem c10554 (_x26 : ¬ p 5 6) (_x10 : ¬ p 1 4) (_x16 : p 2 5) (_x9 : ¬ p 1 3) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : p 0 3 := Classical.byContradiction (fun t => c10549 h t _x9)
  have h2 : ¬ p 0 2 := fun t => c5541 h h1 t
  have h3 : p 0 7 := Classical.byContradiction (fun t => c9407 h h0 h2 _x10 t _x9)
  have h4 : ¬ p 2 6 := fun t => c10524 h t _x9
  have h5 : p 1 2 := Classical.byContradiction (fun t => c8906 h _x9 h4 t _x26 h0)
  have h6 : p 1 7 := Classical.byContradiction (fun t => c8967 h _x26 t h4 _x10)
  have h7 : p 3 5 := Classical.byContradiction (fun t => c8972 h t _x26 _x9 _x10 h4)
  exact c584 h h3 h1 h7 _x16 h5 h6
theorem c10555 (_x4 : p 0 4) (_x16 : p 2 5) (_x9 : ¬ p 1 3) : False := by
  have h0 : p 4 6 := Classical.byContradiction (fun t => c10444 h t)
  have h1 : ¬ p 3 7 := fun t => c10225 h t
  have h2 : p 0 3 := Classical.byContradiction (fun t => c10549 h t _x9)
  have h3 : ¬ p 0 2 := fun t => c5541 h h2 t
  have h4 : ¬ p 2 6 := fun t => c10524 h t _x9
  have h5 : ¬ p 1 4 := fun t => c10553 h t _x4 _x16 _x9
  have h6 : p 0 7 := Classical.byContradiction (fun t => c9407 h h1 h3 h5 t _x9)
  have h7 : p 5 6 := Classical.byContradiction (fun t => c10554 h t h5 _x16 _x9)
  have h8 : ¬ p 2 3 := fun t => c1568 h _x4 h2 t _x16 h7 h0
  have h9 : ¬ p 2 7 := fun t => c1934 h h6 _x4 h0 h7 _x16 t
  have h10 : p 1 5 := Classical.byContradiction (fun t => c9085 h h8 h1 h5 t)
  have h11 : p 3 5 := Classical.byContradiction (fun t => c8924 h t _x9 h9 h5)
  have h12 : ¬ p 4 7 := fun t => c1974 h h6 h2 h11 h7 h0 t
  have h13 : ¬ p 1 6 := fun t => c1128 h _x4 h2 h11 h10 t h0
  exact c9038 h h1 h12 h4 h13 _x9
theorem c10556 (_x26 : ¬ p 5 6) (_x10 : p 1 4) (_x16 : p 2 5) (_x9 : ¬ p 1 3) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : ¬ p 0 4 := fun t => c10555 h t _x16 _x9
  have h2 : p 0 3 := Classical.byContradiction (fun t => c10549 h t _x9)
  have h3 : ¬ p 0 2 := fun t => c5541 h h2 t
  have h4 : ¬ p 2 6 := fun t => c10524 h t _x9
  have h5 : p 1 2 := Classical.byContradiction (fun t => c8906 h _x9 h4 t _x26 h0)
  have h6 : p 4 7 := Classical.byContradiction (fun t => c8945 h _x26 h3 h4 t h1)
  have h7 : p 0 7 := Classical.byContradiction (fun t => c8954 h h1 _x26 h4 t)
  have h8 : ¬ p 0 5 := fun t => c906 h h7 t _x16 h5 _x10 h6
  have h9 : ¬ p 2 3 := fun t => c334 h h7 h2 t h5 _x10 h6
  exact c9062 h h9 h1 h0 h8
theorem c10557 (_x25 : ¬ p 4 7) (_x26 : p 5 6) (_x16 : p 2 5) (_x9 : ¬ p 1 3) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : ¬ p 0 4 := fun t => c10555 h t _x16 _x9
  have h2 : p 0 3 := Classical.byContradiction (fun t => c10549 h t _x9)
  have h3 : ¬ p 0 2 := fun t => c5541 h h2 t
  have h4 : ¬ p 2 6 := fun t => c10524 h t _x9
  have h5 : p 1 2 := Classical.byContradiction (fun t => c291 h h1 h3 t _x9 h0 _x25)
  have h6 : p 0 1 := Classical.byContradiction (fun t => c9118 h h0 _x9 t h3 _x25)
  have h7 : p 3 6 := Classical.byContradiction (fun t => c1763 h h1 h3 h4 t h0 _x25)
  exact c368 h h2 h6 h5 _x16 _x26 h7
theorem c10558 (_x1 : ¬ p 0 1) (_x10 : p 1 4) (_x16 : p 2 5) (_x9 : ¬ p 1 3) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : p 5 6 := Classical.byContradiction (fun t => c10556 h t _x10 _x16 _x9)
  have h2 : p 4 7 := Classical.byContradiction (fun t => c10557 h t h1 _x16 _x9)
  have h3 : ¬ p 0 4 := fun t => c10555 h t _x16 _x9
  have h4 : p 0 3 := Classical.byContradiction (fun t => c10549 h t _x9)
  have h5 : ¬ p 0 2 := fun t => c5541 h h4 t
  have h6 : ¬ p 2 6 := fun t => c10524 h t _x9
  have h7 : p 4 5 := Classical.byContradiction (fun t => c8900 h _x1 _x9 t h0 h3)
  have h8 : p 3 6 := Classical.byContradiction (fun t => c9116 h _x9 _x1 h3 t h6)
  have h9 : p 2 7 := Classical.byContradiction (fun t => c9117 h h3 h0 t _x9 _x1)
  have h10 : ¬ p 0 7 := fun t => c1982 h t h4 h8 h1 h7 h2
  have h11 : ¬ p 1 6 := fun t => c2464 h t _x10 h2 h9 _x16 h1
  exact c633 h h10 h5 h6 h11 _x9 h0
theorem c10559 (_x12 : p 1 6) (_x1 : p 0 1) (_x25 : p 4 7) (_x26 : p 5 6) (_x10 : p 1 4) (_x4 : ¬ p 0 4) (_x16 : p 2 5) (_x3 : p 0 3) : False := by
  have h0 : p 4 6 := Classical.byContradiction (fun t => c10444 h t)
  have h1 : ¬ p 3 7 := fun t => c10225 h t
  have h2 : ¬ p 3 5 := fun t => c1080 h _x3 _x1 _x10 h0 _x26 t
  have h3 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h4 : ¬ p 0 5 := fun t => c10493 h t h2 _x12 _x3 _x26 _x10 _x25 h3
  have h5 : ¬ p 2 3 := fun t => c406 h _x3 _x1 _x12 _x26 _x16 t
  exact c9062 h h5 _x4 h1 h4
theorem c10560 (_x10 : p 1 4) (_x16 : p 2 5) (_x9 : ¬ p 1 3) : False := by
  have h0 : p 4 6 := Classical.byContradiction (fun t => c10444 h t)
  have h1 : ¬ p 3 7 := fun t => c10225 h t
  have h2 : ¬ p 0 4 := fun t => c10555 h t _x16 _x9
  have h3 : p 0 3 := Classical.byContradiction (fun t => c10549 h t _x9)
  have h4 : ¬ p 0 2 := fun t => c5541 h h3 t
  have h5 : ¬ p 2 6 := fun t => c10524 h t _x9
  have h6 : p 5 6 := Classical.byContradiction (fun t => c10556 h t _x10 _x16 _x9)
  have h7 : p 4 7 := Classical.byContradiction (fun t => c10557 h t h6 _x16 _x9)
  have h8 : p 0 1 := Classical.byContradiction (fun t => c10558 h t _x10 _x16 _x9)
  have h9 : ¬ p 3 5 := fun t => c1080 h h3 h8 _x10 h0 h6 t
  have h10 : ¬ p 1 6 := fun t => c10559 h t h8 h7 h6 _x10 h2 _x16 h3
  have h11 : p 0 7 := Classical.byContradiction (fun t => c633 h t h4 h5 h10 _x9 h1)
  have h12 : p 2 7 := Classical.byContradiction (fun t => c8925 h _x9 t h9 h5 h10)
  have h13 : p 4 5 := Classical.byContradiction (fun t => c9243 h h9 t h5 h10 _x9)
  exact c810 h h11 h8 _x10 h13 _x16 h12
theorem c10561 (_x16 : p 2 5) (_x9 : ¬ p 1 3) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : p 0 3 := Classical.byContradiction (fun t => c10549 h t _x9)
  have h2 : ¬ p 0 2 := fun t => c5541 h h1 t
  have h3 : ¬ p 2 6 := fun t => c10524 h t _x9
  have h4 : ¬ p 0 4 := fun t => c10555 h t _x16 _x9
  have h5 : ¬ p 1 4 := fun t => c10560 h t _x16 _x9
  have h6 : p 0 7 := Classical.byContradiction (fun t => c9407 h h0 h2 h5 t _x9)
  have h7 : p 2 7 := Classical.byContradiction (fun t => c321 h h4 h2 t h0 _x9 h5)
  have h8 : p 3 6 := Classical.byContradiction (fun t => c201 h h4 h2 h3 t _x9 h5)
  have h9 : p 5 6 := Classical.byContradiction (fun t => c10554 h t h5 _x16 _x9)
  exact c1862 h h6 h1 h8 h9 _x16 h7
theorem c10562 (_x26 : ¬ p 5 6) (_x4 : p 0 4) (_x9 : ¬ p 1 3) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : p 4 6 := Classical.byContradiction (fun t => c10444 h t)
  have h2 : ¬ p 2 6 := fun t => c10524 h t _x9
  have h3 : ¬ p 2 5 := fun t => c10561 h t _x9
  have h4 : p 1 6 := Classical.byContradiction (fun t => c8929 h h2 _x9 h0 t h3)
  have h5 : p 1 4 := Classical.byContradiction (fun t => c8930 h h3 _x9 h0 t)
  have h6 : p 0 3 := Classical.byContradiction (fun t => c10549 h t _x9)
  have h7 : ¬ p 0 2 := fun t => c5541 h h6 t
  have h8 : p 1 2 := Classical.byContradiction (fun t => c8906 h _x9 h2 t _x26 h0)
  have h9 : p 3 4 := Classical.byContradiction (fun t => c8934 h h0 t h2 _x26)
  have h10 : ¬ p 2 3 := fun t => c216 h _x4 h6 t h8 h4 h1
  have h11 : p 0 6 := Classical.byContradiction (fun t => c9270 h h10 _x26 t h7 h0)
  have h12 : p 1 7 := Classical.byContradiction (fun t => c8965 h t _x26 _x9 h2 h10)
  have h13 : ¬ p 0 7 := fun t => c1326 h t h6 h9 h1 h4 h12
  have h14 : ¬ p 4 7 := fun t => c1328 h h11 h6 h9 t h12 h4
  have h15 : p 0 5 := Classical.byContradiction (fun t => c8955 h t _x26 h14 h13 h2)
  have h16 : p 1 5 := Classical.byContradiction (fun t => c549 h h13 h7 h3 t _x9 h0)
  have h17 : p 3 6 := Classical.byContradiction (fun t => c1829 h h13 h7 h3 _x26 t h0)
  exact c1138 h h15 h6 h17 h1 h5 h16
theorem c10563 (_x25 : ¬ p 4 7) (_x4 : p 0 4) (_x9 : ¬ p 1 3) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : ¬ p 2 5 := fun t => c10561 h t _x9
  have h2 : p 1 4 := Classical.byContradiction (fun t => c8930 h h1 _x9 h0 t)
  have h3 : p 0 3 := Classical.byContradiction (fun t => c10549 h t _x9)
  have h4 : ¬ p 2 6 := fun t => c10524 h t _x9
  have h5 : p 1 6 := Classical.byContradiction (fun t => c8929 h h4 _x9 h0 t h1)
  have h6 : p 5 6 := Classical.byContradiction (fun t => c10562 h t _x4 _x9)
  have h7 : ¬ p 3 5 := fun t => c1132 h _x4 h3 t h6 h5 h2
  have h8 : p 1 5 := Classical.byContradiction (fun t => c9190 h h0 h1 _x25 t _x9)
  have h9 : p 3 6 := Classical.byContradiction (fun t => c8936 h t h7 _x25 h4)
  exact c1140 h _x4 h3 h9 h6 h8 h2
theorem c10564 (_x4 : p 0 4) (_x9 : ¬ p 1 3) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : p 4 6 := Classical.byContradiction (fun t => c10444 h t)
  have h2 : p 0 3 := Classical.byContradiction (fun t => c10549 h t _x9)
  have h3 : ¬ p 0 2 := fun t => c5541 h h2 t
  have h4 : ¬ p 2 5 := fun t => c10561 h t _x9
  have h5 : p 0 1 := Classical.byContradiction (fun t => c8898 h t _x9 h0 h3 h4)
  have h6 : ¬ p 2 6 := fun t => c10524 h t _x9
  have h7 : p 1 6 := Classical.byContradiction (fun t => c8929 h h6 _x9 h0 t h4)
  have h8 : p 1 4 := Classical.byContradiction (fun t => c8930 h h4 _x9 h0 t)
  have h9 : p 5 6 := Classical.byContradiction (fun t => c10562 h t _x4 _x9)
  have h10 : ¬ p 3 5 := fun t => c1132 h _x4 h2 t h9 h7 h8
  have h11 : p 4 7 := Classical.byContradiction (fun t => c10563 h t _x4 _x9)
  have h12 : ¬ p 0 5 := fun t => c10493 h t h10 h7 h2 h9 h8 h11 h3
  have h13 : p 3 4 := Classical.byContradiction (fun t => c9050 h t h3 h0 h12)
  have h14 : p 1 2 := Classical.byContradiction (fun t => c8904 h _x9 h12 h3 h0 t)
  have h15 : p 3 6 := Classical.byContradiction (fun t => c8941 h h12 h6 h3 h0 t)
  have h16 : ¬ p 1 5 := fun t => c1090 h _x4 h5 t h9 h15 h13
  have h17 : ¬ p 2 3 := fun t => c216 h _x4 h2 t h14 h7 h1
  have h18 : ¬ p 0 7 := fun t => c1306 h t h5 h7 h15 h13 h11
  exact c9309 h _x9 h17 h16 h18 h3
theorem c10565 (_x26 : ¬ p 5 6) (_x9 : ¬ p 1 3) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : p 4 6 := Classical.byContradiction (fun t => c10444 h t)
  have h2 : ¬ p 2 5 := fun t => c10561 h t _x9
  have h3 : p 0 3 := Classical.byContradiction (fun t => c10549 h t _x9)
  have h4 : ¬ p 0 2 := fun t => c5541 h h3 t
  have h5 : ¬ p 0 4 := fun t => c10564 h t _x9
  have h6 : p 3 4 := Classical.byContradiction (fun t => c9131 h h2 h5 t h4 h0)
  have h7 : p 0 1 := Classical.byContradiction (fun t => c8898 h t _x9 h0 h4 h2)
  have h8 : ¬ p 2 6 := fun t => c10524 h t _x9
  have h9 : p 1 6 := Classical.byContradiction (fun t => c8929 h h8 _x9 h0 t h2)
  have h10 : p 4 7 := Classical.byContradiction (fun t => c8945 h _x26 h4 h8 t h5)
  have h11 : p 0 7 := Classical.byContradiction (fun t => c8954 h h5 _x26 h8 t)
  have h12 : ¬ p 3 6 := fun t => c1306 h h11 h7 h9 t h6 h10
  have h13 : ¬ p 1 7 := fun t => c1326 h h11 h3 h6 h1 h9 t
  exact c8966 h h2 h13 h8 _x9 h12
theorem c10566 (_x9 : ¬ p 1 3) : False := by
  have h0 : p 4 6 := Classical.byContradiction (fun t => c10444 h t)
  have h1 : ¬ p 3 7 := fun t => c10225 h t
  have h2 : ¬ p 2 6 := fun t => c10524 h t _x9
  have h3 : p 0 3 := Classical.byContradiction (fun t => c10549 h t _x9)
  have h4 : ¬ p 0 2 := fun t => c5541 h h3 t
  have h5 : ¬ p 2 5 := fun t => c10561 h t _x9
  have h6 : p 1 4 := Classical.byContradiction (fun t => c8930 h h5 _x9 h1 t)
  have h7 : p 1 6 := Classical.byContradiction (fun t => c8929 h h2 _x9 h1 t h5)
  have h8 : p 0 1 := Classical.byContradiction (fun t => c8898 h t _x9 h1 h4 h5)
  have h9 : ¬ p 0 4 := fun t => c10564 h t _x9
  have h10 : p 3 4 := Classical.byContradiction (fun t => c9131 h h5 h9 t h4 h1)
  have h11 : p 5 6 := Classical.byContradiction (fun t => c10565 h t _x9)
  have h12 : ¬ p 3 5 := fun t => c1080 h h3 h8 h6 h0 h11 t
  have h13 : ¬ p 0 5 := fun t => c1120 h t h3 h10 h6 h7 h11
  have h14 : p 4 7 := Classical.byContradiction (fun t => c1659 h h9 h4 h5 h12 h1 t)
  have h15 : p 1 2 := Classical.byContradiction (fun t => c8904 h _x9 h13 h4 h1 t)
  have h16 : p 2 7 := Classical.byContradiction (fun t => c9402 h h9 h12 h13 h1 t)
  exact c252 h h3 h8 h15 h16 h14 h10
theorem c10567 (_x25 : ¬ p 4 7) (_x20 : ¬ p 3 5) (_x2 : p 0 2) (_x26 : ¬ p 5 6) (_x10 : p 1 4) (_x4 : p 0 4) (_x3 : ¬ p 0 3) : False := by
  have h0 : p 1 3 := Classical.byContradiction (fun t => c10566 h t)
  have h1 : p 4 6 := Classical.byContradiction (fun t => c10444 h t)
  have h2 : ¬ p 3 7 := fun t => c10225 h t
  have h3 : p 2 6 := Classical.byContradiction (fun t => c9032 h h2 _x25 t _x26 _x20)
  have h4 : ¬ p 3 6 := fun t => c202 h _x4 _x2 h3 t h0 _x10
  have h5 : p 2 3 := Classical.byContradiction (fun t => c9039 h t _x26 h4 _x25)
  have h6 : ¬ p 0 1 := fun t => c136 h _x4 t h0 h5 h3 h1
  have h7 : ¬ p 1 6 := fun t => c184 h _x4 _x2 h5 h0 t h1
  exact c9340 h h6 _x26 _x3 h2 h7
theorem c10568 (_x1 : ¬ p 0 1) (_x21 : ¬ p 3 6) (_x17 : p 2 6) (_x25 : p 4 7) (_x2 : p 0 2) (_x26 : ¬ p 5 6) (_x4 : p 0 4) (_x3 : ¬ p 0 3) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : p 1 6 := Classical.byContradiction (fun t => c9340 h _x1 _x26 _x3 h0 t)
  have h2 : p 1 7 := Classical.byContradiction (fun t => c9331 h t _x1 _x21 _x26 _x3)
  exact c948 h _x4 _x2 _x17 h1 h2 _x25
end A5.SixCert
