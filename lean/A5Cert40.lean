import A5Cert39
namespace A5.SixCert
variable {p : I → I → Prop} (h : NoHex p)
include h
theorem c8081 (_x7 : p 0 7) (_x14 : p 2 3) (_x10 : p 1 4) (_x1 : ¬ p 0 1) (_x22 : p 3 7) (_x25 : ¬ p 4 7) (_x4 : p 0 4) (_x20 : p 3 5) (_x17 : p 2 6) (_x6 : ¬ p 0 6) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 1 5 := fun t => c1266 h _x7 _x4 _x10 t _x20 _x22
  have h2 : ¬ p 4 6 := fun t => c1806 h _x7 _x4 t _x17 _x14 _x22
  exact c1447 h _x6 _x1 h1 h0 _x25 h2
theorem c8082 (_x16 : ¬ p 2 5) (_x22 : p 3 7) (_x25 : ¬ p 4 7) (_x26 : ¬ p 5 6) (_x4 : p 0 4) (_x3 : ¬ p 0 3) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 0 1 := fun t => c8080 h t _x22 _x25 _x26 _x4 _x3 _x6 _x15
  have h2 : p 1 4 := Classical.byContradiction (fun t => c1443 h _x6 h1 t _x25 h0 _x26)
  have h3 : ¬ p 1 6 := fun t => c8079 h t _x4 _x3 _x6 _x15
  have h4 : p 3 5 := Classical.byContradiction (fun t => c8071 h t _x3 _x6 _x15)
  have h5 : p 1 3 := Classical.byContradiction (fun t => c7670 h t _x15 h4 _x6)
  have h6 : p 2 6 := Classical.byContradiction (fun t => c7940 h t _x6 _x15)
  have h7 : p 2 3 := Classical.byContradiction (fun t => c405 h _x3 h1 h3 _x26 _x16 t)
  have h8 : ¬ p 0 7 := fun t => c8081 h t h7 h2 h1 _x22 _x25 _x4 h4 h6 _x6
  have h9 : p 0 2 := Classical.byContradiction (fun t => c7710 h _x26 _x6 h6 _x22 _x25 h8 t _x15 h4)
  have h10 : p 1 2 := Classical.byContradiction (fun t => c1045 h h8 _x6 h3 t _x16 h0)
  have h11 : p 4 5 := Classical.byContradiction (fun t => c1453 h h8 h1 h3 _x26 t _x25)
  exact c52 h _x4 h9 h10 h5 h4 h11
theorem c8083 (_x22 : p 3 7) (_x25 : ¬ p 4 7) (_x26 : ¬ p 5 6) (_x4 : p 0 4) (_x3 : ¬ p 0 3) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 3 5 := Classical.byContradiction (fun t => c8071 h t _x3 _x6 _x15)
  have h2 : p 1 3 := Classical.byContradiction (fun t => c7670 h t _x15 h1 _x6)
  have h3 : p 2 6 := Classical.byContradiction (fun t => c7940 h t _x6 _x15)
  have h4 : ¬ p 0 1 := fun t => c8080 h t _x22 _x25 _x26 _x4 _x3 _x6 _x15
  have h5 : p 1 4 := Classical.byContradiction (fun t => c1443 h _x6 h4 t _x25 h0 _x26)
  have h6 : p 2 5 := Classical.byContradiction (fun t => c8082 h t _x22 _x25 _x26 _x4 _x3 _x6 _x15)
  have h7 : ¬ p 0 2 := fun t => c82 h _x4 t h6 h1 h2 h5
  have h8 : ¬ p 0 7 := fun t => c1722 h t _x4 _x15 h6 h1 _x22
  exact c7710 h _x26 _x6 h3 _x22 _x25 h8 h7 _x15 h1
theorem c8084 (_x25 : ¬ p 4 7) (_x26 : ¬ p 5 6) (_x4 : p 0 4) (_x3 : ¬ p 0 3) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 1 6 := fun t => c8079 h t _x4 _x3 _x6 _x15
  have h2 : p 3 5 := Classical.byContradiction (fun t => c8071 h t _x3 _x6 _x15)
  have h3 : p 1 3 := Classical.byContradiction (fun t => c7670 h t _x15 h2 _x6)
  have h4 : p 2 6 := Classical.byContradiction (fun t => c7940 h t _x6 _x15)
  have h5 : ¬ p 3 7 := fun t => c8083 h t _x25 _x26 _x4 _x3 _x6 _x15
  have h6 : p 1 4 := Classical.byContradiction (fun t => c1339 h _x6 _x3 h5 _x25 t h1)
  have h7 : p 1 5 := Classical.byContradiction (fun t => c1411 h _x6 _x3 h5 h0 t h1)
  have h8 : p 4 5 := Classical.byContradiction (fun t => c1985 h _x6 _x3 h5 _x25 t _x26)
  have h9 : p 0 1 := Classical.byContradiction (fun t => c1383 h _x3 t h1 _x26 h0 h5)
  have h10 : ¬ p 2 3 := fun t => c42 h _x4 h9 h7 h2 t _x15
  have h11 : ¬ p 3 6 := fun t => c2132 h h7 h6 _x15 h4 t h2
  have h12 : ¬ p 1 7 := fun t => c8022 h h10 h8 h5 _x4 h7 _x26 t _x3 _x6
  have h13 : ¬ p 2 5 := fun t => c22 h _x4 h9 h3 h2 t _x15
  exact c2417 h h12 h1 h11 h10 h13 h0
theorem c8085 (_x22 : ¬ p 3 7) (_x26 : ¬ p 5 6) (_x4 : p 0 4) (_x3 : ¬ p 0 3) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 4 7 := Classical.byContradiction (fun t => c8084 h t _x26 _x4 _x3 _x6 _x15)
  have h2 : ¬ p 1 6 := fun t => c8079 h t _x4 _x3 _x6 _x15
  have h3 : p 3 5 := Classical.byContradiction (fun t => c8071 h t _x3 _x6 _x15)
  have h4 : p 1 3 := Classical.byContradiction (fun t => c7670 h t _x15 h3 _x6)
  have h5 : p 2 6 := Classical.byContradiction (fun t => c7940 h t _x6 _x15)
  have h6 : p 1 5 := Classical.byContradiction (fun t => c1411 h _x6 _x3 _x22 h0 t h2)
  have h7 : p 0 1 := Classical.byContradiction (fun t => c1383 h _x3 t h2 _x26 h0 _x22)
  have h8 : ¬ p 2 3 := fun t => c42 h _x4 h7 h6 h3 t _x15
  have h9 : ¬ p 2 5 := fun t => c22 h _x4 h7 h4 h3 t _x15
  have h10 : ¬ p 3 6 := fun t => c142 h _x4 h7 h4 t h5 _x15
  have h11 : p 1 2 := Classical.byContradiction (fun t => c2355 h h2 t h8 _x22 h0 _x26)
  have h12 : p 1 7 := Classical.byContradiction (fun t => c2417 h t h2 h10 h8 h9 h0)
  have h13 : p 0 7 := Classical.byContradiction (fun t => c1889 h t _x6 h10 h8 h9 h0)
  have h14 : p 0 2 := Classical.byContradiction (fun t => c1827 h _x6 t h8 _x22 h0 _x26)
  have h15 : ¬ p 4 5 := fun t => c846 h h13 h14 h11 h6 t h1
  have h16 : ¬ p 4 6 := fun t => c968 h h13 _x4 t h5 h11 h12
  exact c1989 h _x6 _x3 _x22 h0 h15 h16
theorem c8086 (_x26 : ¬ p 5 6) (_x4 : p 0 4) (_x3 : ¬ p 0 3) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 1 6 := fun t => c8079 h t _x4 _x3 _x6 _x15
  have h1 : p 3 5 := Classical.byContradiction (fun t => c8071 h t _x3 _x6 _x15)
  have h2 : p 1 3 := Classical.byContradiction (fun t => c7670 h t _x15 h1 _x6)
  have h3 : p 2 6 := Classical.byContradiction (fun t => c7940 h t _x6 _x15)
  have h4 : p 4 7 := Classical.byContradiction (fun t => c8084 h t _x26 _x4 _x3 _x6 _x15)
  have h5 : p 3 7 := Classical.byContradiction (fun t => c8085 h t _x26 _x4 _x3 _x6 _x15)
  have h6 : ¬ p 0 2 := fun t => c5619 h h4 h5 h2 _x26 t
  have h7 : p 0 7 := Classical.byContradiction (fun t => c7704 h h4 t h6 _x15 _x6 h1)
  have h8 : ¬ p 2 5 := fun t => c1722 h h7 _x4 _x15 t h1 h5
  have h9 : ¬ p 3 6 := fun t => c1798 h h7 _x4 _x15 h3 t h5
  have h10 : ¬ p 1 2 := fun t => c354 h h7 _x4 _x15 t h2 h5
  have h11 : p 1 5 := Classical.byContradiction (fun t => c431 h _x3 h6 h8 t h0 h9)
  have h12 : p 0 1 := Classical.byContradiction (fun t => c367 h _x3 t h10 h8 _x26 h9)
  exact c1204 h _x4 h12 h11 h1 h5 h4
theorem c8087 (_x25 : p 4 7) (_x4 : p 0 4) (_x3 : ¬ p 0 3) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 3 5 := Classical.byContradiction (fun t => c8071 h t _x3 _x6 _x15)
  have h2 : p 2 6 := Classical.byContradiction (fun t => c7940 h t _x6 _x15)
  have h3 : p 1 3 := Classical.byContradiction (fun t => c7670 h t _x15 h1 _x6)
  have h4 : p 5 6 := Classical.byContradiction (fun t => c8086 h t _x4 _x3 _x6 _x15)
  have h5 : ¬ p 1 4 := fun t => c2116 h t h3 h1 h4 h2 _x15
  have h6 : ¬ p 1 6 := fun t => c8079 h t _x4 _x3 _x6 _x15
  have h7 : ¬ p 3 7 := fun t => c2608 h h2 _x15 _x25 t h1 h4
  have h8 : p 1 5 := Classical.byContradiction (fun t => c1411 h _x6 _x3 h7 h0 t h6)
  have h9 : ¬ p 1 7 := fun t => c2478 h t h8 h4 h2 _x15 _x25
  have h10 : ¬ p 3 4 := fun t => c2104 h h8 h3 t _x15 h2 h4
  have h11 : p 0 7 := Classical.byContradiction (fun t => c1359 h t _x6 h6 h5 h10 h7)
  have h12 : p 0 5 := Classical.byContradiction (fun t => c1239 h t _x3 h10 h5 h9 h0)
  exact c1950 h h11 h12 h4 h2 _x15 _x25
theorem c8088 (_x4 : p 0 4) (_x3 : ¬ p 0 3) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 3 5 := Classical.byContradiction (fun t => c8071 h t _x3 _x6 _x15)
  have h2 : p 1 3 := Classical.byContradiction (fun t => c7670 h t _x15 h1 _x6)
  have h3 : p 2 6 := Classical.byContradiction (fun t => c7940 h t _x6 _x15)
  have h4 : ¬ p 1 6 := fun t => c8079 h t _x4 _x3 _x6 _x15
  have h5 : p 5 6 := Classical.byContradiction (fun t => c8086 h t _x4 _x3 _x6 _x15)
  have h6 : ¬ p 1 4 := fun t => c2116 h t h2 h1 h5 h3 _x15
  have h7 : ¬ p 4 7 := fun t => c8087 h t _x4 _x3 _x6 _x15
  have h8 : p 0 7 := Classical.byContradiction (fun t => c7727 h h3 h5 _x6 h7 t _x15 h1)
  have h9 : p 0 5 := Classical.byContradiction (fun t => c1499 h _x6 t h0 h7 h6 h4)
  have h10 : p 3 7 := Classical.byContradiction (fun t => c1339 h _x6 _x3 t h7 h6 h4)
  have h11 : ¬ p 0 2 := fun t => c1838 h h8 t h3 h5 h1 h10
  have h12 : ¬ p 2 7 := fun t => c1724 h h9 _x4 _x15 t h10 h1
  exact c955 h _x6 h11 h12 h7 h6 h4
theorem c8089 (_x12 : ¬ p 1 6) (_x2 : ¬ p 0 2) (_x22 : p 3 7) (_x25 : ¬ p 4 7) (_x10 : ¬ p 1 4) (_x26 : p 5 6) (_x4 : ¬ p 0 4) (_x9 : p 1 3) (_x17 : p 2 6) (_x6 : ¬ p 0 6) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 1 5 := Classical.byContradiction (fun t => c1483 h _x6 _x4 _x25 h0 t _x12)
  have h2 : p 2 7 := Classical.byContradiction (fun t => c955 h _x6 _x2 t _x25 _x10 _x12)
  exact c2394 h h1 _x9 _x22 h2 _x17 _x26
theorem c8090 (_x22 : p 3 7) (_x25 : ¬ p 4 7) (_x26 : p 5 6) (_x3 : ¬ p 0 3) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 3 5 := Classical.byContradiction (fun t => c8071 h t _x3 _x6 _x15)
  have h2 : p 2 6 := Classical.byContradiction (fun t => c7940 h t _x6 _x15)
  have h3 : p 0 7 := Classical.byContradiction (fun t => c7727 h h2 _x26 _x6 _x25 t _x15 h1)
  have h4 : p 1 3 := Classical.byContradiction (fun t => c7670 h t _x15 h1 _x6)
  have h5 : ¬ p 1 4 := fun t => c2116 h t h4 h1 _x26 h2 _x15
  have h6 : ¬ p 0 4 := fun t => c8088 h t _x3 _x6 _x15
  have h7 : ¬ p 0 2 := fun t => c1838 h h3 t h2 _x26 h1 _x22
  have h8 : p 1 6 := Classical.byContradiction (fun t => c8089 h t h7 _x22 _x25 h5 _x26 h6 h4 h2 _x6)
  have h9 : ¬ p 4 5 := fun t => c2114 h h8 h4 h1 t _x15 h2
  have h10 : ¬ p 0 1 := fun t => c1382 h h3 t h8 _x26 h1 _x22
  have h11 : p 2 5 := Classical.byContradiction (fun t => c815 h h7 h10 h5 _x25 h0 t)
  have h12 : p 2 7 := Classical.byContradiction (fun t => c811 h h7 h10 h5 h9 h0 t)
  exact c2392 h h8 h4 _x22 h12 h11 _x26
theorem c8091 (_x25 : ¬ p 4 7) (_x26 : p 5 6) (_x3 : ¬ p 0 3) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 3 5 := Classical.byContradiction (fun t => c8071 h t _x3 _x6 _x15)
  have h2 : p 2 6 := Classical.byContradiction (fun t => c7940 h t _x6 _x15)
  have h3 : p 1 3 := Classical.byContradiction (fun t => c7670 h t _x15 h1 _x6)
  have h4 : ¬ p 1 4 := fun t => c2116 h t h3 h1 _x26 h2 _x15
  have h5 : ¬ p 0 4 := fun t => c8088 h t _x3 _x6 _x15
  have h6 : ¬ p 3 7 := fun t => c8090 h t _x25 _x26 _x3 _x6 _x15
  have h7 : p 1 6 := Classical.byContradiction (fun t => c1339 h _x6 _x3 h6 _x25 h4 t)
  have h8 : p 1 5 := Classical.byContradiction (fun t => c1259 h h5 _x3 h6 h0 t h4)
  have h9 : ¬ p 4 5 := fun t => c2114 h h7 h3 h1 t _x15 h2
  have h10 : p 3 6 := Classical.byContradiction (fun t => c1999 h _x6 h5 h9 h0 h6 t)
  have h11 : p 4 6 := Classical.byContradiction (fun t => c1989 h _x6 _x3 h6 h0 h9 t)
  have h12 : p 0 1 := Classical.byContradiction (fun t => c1195 h _x3 t h4 h9 h0 h6)
  have h13 : ¬ p 0 2 := fun t => c392 h t h12 h8 h1 h10 h2
  have h14 : ¬ p 2 5 := fun t => c2122 h h8 h3 h10 h11 _x15 t
  exact c1663 h _x3 h13 h14 h9 _x25 h6
theorem c8092 (_x26 : p 5 6) (_x3 : ¬ p 0 3) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 0 4 := fun t => c8088 h t _x3 _x6 _x15
  have h2 : p 3 5 := Classical.byContradiction (fun t => c8071 h t _x3 _x6 _x15)
  have h3 : p 1 3 := Classical.byContradiction (fun t => c7670 h t _x15 h2 _x6)
  have h4 : p 2 6 := Classical.byContradiction (fun t => c7940 h t _x6 _x15)
  have h5 : ¬ p 1 4 := fun t => c2116 h t h3 h2 _x26 h4 _x15
  have h6 : p 4 7 := Classical.byContradiction (fun t => c8091 h t _x26 _x3 _x6 _x15)
  have h7 : ¬ p 3 7 := fun t => c2608 h h4 _x15 h6 t h2 _x26
  have h8 : p 1 5 := Classical.byContradiction (fun t => c1259 h h1 _x3 h7 h0 t h5)
  have h9 : ¬ p 1 7 := fun t => c2478 h t h8 _x26 h4 _x15 h6
  have h10 : ¬ p 3 4 := fun t => c2104 h h8 h3 t _x15 h4 _x26
  have h11 : p 4 6 := Classical.byContradiction (fun t => c1335 h _x6 _x3 h7 h9 h5 t)
  have h12 : p 3 6 := Classical.byContradiction (fun t => c1343 h _x6 h1 h5 h9 h7 t)
  have h13 : p 0 5 := Classical.byContradiction (fun t => c1239 h t _x3 h10 h5 h9 h0)
  have h14 : ¬ p 1 2 := fun t => c2064 h h3 t _x15 h11 _x26 h2
  have h15 : ¬ p 0 2 := fun t => c442 h h13 t h4 h12 h3 h8
  exact c297 h h1 h15 h14 h9 h7 h10
theorem c8093 (_x10 : ¬ p 1 4) (_x22 : ¬ p 3 7) (_x3 : ¬ p 0 3) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 5 6 := fun t => c8092 h t _x3 _x6 _x15
  have h2 : ¬ p 0 4 := fun t => c8088 h t _x3 _x6 _x15
  have h3 : p 3 4 := Classical.byContradiction (fun t => c1995 h _x6 h2 t _x22 h0 h1)
  have h4 : p 4 6 := Classical.byContradiction (fun t => c1991 h h2 _x3 _x22 h0 h1 t)
  have h5 : p 3 5 := Classical.byContradiction (fun t => c8071 h t _x3 _x6 _x15)
  have h6 : p 2 6 := Classical.byContradiction (fun t => c7940 h t _x6 _x15)
  have h7 : p 1 7 := Classical.byContradiction (fun t => c1467 h _x6 h2 _x10 t h0 h1)
  have h8 : p 1 5 := Classical.byContradiction (fun t => c1259 h h2 _x3 _x22 h0 t _x10)
  have h9 : ¬ p 2 7 := fun t => c2276 h h7 h8 h5 h3 _x15 t
  have h10 : ¬ p 1 6 := fun t => c2156 h t h8 h5 h3 _x15 h6
  have h11 : ¬ p 1 2 := fun t => c2082 h h8 t h6 h4 h3 h5
  exact c659 h _x6 _x3 _x22 h9 h11 h10
theorem c8094 (_x22 : ¬ p 3 7) (_x25 : p 4 7) (_x3 : ¬ p 0 3) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 5 6 := fun t => c8092 h t _x3 _x6 _x15
  have h2 : ¬ p 0 4 := fun t => c8088 h t _x3 _x6 _x15
  have h3 : p 3 5 := Classical.byContradiction (fun t => c8071 h t _x3 _x6 _x15)
  have h4 : p 1 3 := Classical.byContradiction (fun t => c7670 h t _x15 h3 _x6)
  have h5 : p 2 6 := Classical.byContradiction (fun t => c7940 h t _x6 _x15)
  have h6 : p 4 6 := Classical.byContradiction (fun t => c1991 h h2 _x3 _x22 h0 h1 t)
  have h7 : p 3 4 := Classical.byContradiction (fun t => c1995 h _x6 h2 t _x22 h0 h1)
  have h8 : p 1 4 := Classical.byContradiction (fun t => c8093 h t _x22 _x3 _x6 _x15)
  have h9 : ¬ p 2 5 := fun t => c2112 h h8 h4 h3 t h5 h6
  have h10 : p 2 7 := Classical.byContradiction (fun t => c1863 h _x6 _x3 _x22 t h9 h1)
  have h11 : ¬ p 1 7 := fun t => c2310 h t h4 h7 h6 h5 h10
  have h12 : ¬ p 1 6 := fun t => c2312 h t h4 h7 _x25 h10 h5
  have h13 : ¬ p 3 6 := fun t => c2316 h h8 h4 t h5 h10 _x25
  have h14 : p 0 5 := Classical.byContradiction (fun t => c1409 h t _x3 _x22 h11 h12 h1)
  have h15 : p 1 5 := Classical.byContradiction (fun t => c1407 h _x6 _x3 _x22 h11 t h1)
  have h16 : p 1 2 := Classical.byContradiction (fun t => c2357 h h11 t h9 h1 h13 _x22)
  exact c7677 h h15 h7 h16 h5 _x22 h1 h14 _x15 h3
theorem c8095 (_x11 : p 1 5) (_x5 : ¬ p 0 5) (_x10 : p 1 4) (_x22 : p 3 7) (_x25 : p 4 7) (_x9 : p 1 3) (_x20 : p 3 5) (_x3 : ¬ p 0 3) (_x17 : p 2 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 1 6 := fun t => c2324 h t _x9 _x22 _x25 _x15 _x17
  have h1 : ¬ p 1 2 := fun t => c2182 h _x11 t _x15 _x25 _x22 _x20
  have h2 : ¬ p 2 5 := fun t => c2242 h _x11 _x9 _x22 _x25 _x15 t
  have h3 : ¬ p 3 6 := fun t => c2132 h _x11 _x10 _x15 _x17 t _x20
  exact c465 h _x5 _x3 h3 h0 h1 h2
theorem c8096 (_x10 : p 1 4) (_x25 : p 4 7) (_x3 : ¬ p 0 3) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 3 5 := Classical.byContradiction (fun t => c8071 h t _x3 _x6 _x15)
  have h2 : p 1 3 := Classical.byContradiction (fun t => c7670 h t _x15 h1 _x6)
  have h3 : ¬ p 5 6 := fun t => c8092 h t _x3 _x6 _x15
  have h4 : p 3 7 := Classical.byContradiction (fun t => c8094 h t _x25 _x3 _x6 _x15)
  have h5 : ¬ p 0 2 := fun t => c5619 h _x25 h4 h2 h3 t
  have h6 : p 0 7 := Classical.byContradiction (fun t => c7704 h _x25 t h5 _x15 _x6 h1)
  have h7 : p 2 6 := Classical.byContradiction (fun t => c7940 h t _x6 _x15)
  have h8 : ¬ p 1 6 := fun t => c2324 h t h2 h4 _x25 _x15 h7
  have h9 : ¬ p 0 4 := fun t => c8088 h t _x3 _x6 _x15
  have h10 : ¬ p 0 5 := fun t => c1290 h h6 t h1 h2 _x10 _x25
  have h11 : ¬ p 1 5 := fun t => c8095 h t h10 _x10 h4 _x25 h2 h1 _x3 h7 _x15
  have h12 : p 2 7 := Classical.byContradiction (fun t => c1027 h _x6 h5 t h0 h11 h8)
  have h13 : ¬ p 4 6 := fun t => c2322 h _x10 h2 h4 h12 h7 t
  have h14 : ¬ p 2 5 := fun t => c2232 h _x10 h2 h1 t h12 _x25
  exact c743 h h9 h5 h14 h11 h8 h13
theorem c8097 (_x25 : p 4 7) (_x3 : ¬ p 0 3) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 5 6 := fun t => c8092 h t _x3 _x6 _x15
  have h2 : ¬ p 0 4 := fun t => c8088 h t _x3 _x6 _x15
  have h3 : p 3 5 := Classical.byContradiction (fun t => c8071 h t _x3 _x6 _x15)
  have h4 : p 1 3 := Classical.byContradiction (fun t => c7670 h t _x15 h3 _x6)
  have h5 : p 2 6 := Classical.byContradiction (fun t => c7940 h t _x6 _x15)
  have h6 : p 3 7 := Classical.byContradiction (fun t => c8094 h t _x25 _x3 _x6 _x15)
  have h7 : ¬ p 1 6 := fun t => c2324 h t h4 h6 _x25 _x15 h5
  have h8 : ¬ p 0 2 := fun t => c5619 h _x25 h6 h4 h1 t
  have h9 : ¬ p 1 4 := fun t => c8096 h t _x25 _x3 _x6 _x15
  have h10 : p 1 7 := Classical.byContradiction (fun t => c1467 h _x6 h2 h9 t h0 h1)
  have h11 : p 2 5 := Classical.byContradiction (fun t => c747 h h2 h8 t h1 h7 h9)
  exact c2230 h h10 h4 h3 h11 _x15 _x25
theorem c8098 (_x10 : ¬ p 1 4) (_x22 : p 3 7) (_x3 : ¬ p 0 3) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 0 4 := fun t => c8088 h t _x3 _x6 _x15
  have h2 : ¬ p 5 6 := fun t => c8092 h t _x3 _x6 _x15
  have h3 : ¬ p 4 7 := fun t => c8097 h t _x3 _x6 _x15
  have h4 : p 3 6 := Classical.byContradiction (fun t => c1983 h h1 _x3 t h2 h0 h3)
  have h5 : p 3 5 := Classical.byContradiction (fun t => c8071 h t _x3 _x6 _x15)
  have h6 : p 1 3 := Classical.byContradiction (fun t => c7670 h t _x15 h5 _x6)
  have h7 : p 2 6 := Classical.byContradiction (fun t => c7940 h t _x6 _x15)
  have h8 : p 0 1 := Classical.byContradiction (fun t => c1443 h _x6 t _x10 h3 h0 h2)
  have h9 : p 1 7 := Classical.byContradiction (fun t => c1467 h _x6 h1 _x10 t h0 h2)
  have h10 : ¬ p 0 2 := fun t => c624 h t h8 h9 _x22 h4 h7
  have h11 : ¬ p 1 6 := fun t => c8075 h h3 h9 h2 t _x3 _x6 _x15
  have h12 : p 0 7 := Classical.byContradiction (fun t => c7710 h h2 _x6 h7 _x22 h3 t h10 _x15 h5)
  have h13 : p 2 7 := Classical.byContradiction (fun t => c955 h _x6 h10 t h3 _x10 h11)
  exact c606 h h12 h8 h6 h4 h7 h13
theorem c8099 (_x22 : p 3 7) (_x3 : ¬ p 0 3) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 0 4 := fun t => c8088 h t _x3 _x6 _x15
  have h2 : ¬ p 5 6 := fun t => c8092 h t _x3 _x6 _x15
  have h3 : ¬ p 4 7 := fun t => c8097 h t _x3 _x6 _x15
  have h4 : p 3 6 := Classical.byContradiction (fun t => c1983 h h1 _x3 t h2 h0 h3)
  have h5 : p 3 5 := Classical.byContradiction (fun t => c8071 h t _x3 _x6 _x15)
  have h6 : p 2 6 := Classical.byContradiction (fun t => c7940 h t _x6 _x15)
  have h7 : p 1 4 := Classical.byContradiction (fun t => c8098 h t _x22 _x3 _x6 _x15)
  have h8 : ¬ p 1 5 := fun t => c2132 h t h7 _x15 h6 h4 h5
  have h9 : ¬ p 1 7 := fun t => c2326 h t h7 _x15 h6 h4 _x22
  exact c1479 h _x6 h1 h3 h9 h8 h2
theorem c8100 (_x3 : ¬ p 0 3) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 2 6 := Classical.byContradiction (fun t => c7940 h t _x6 _x15)
  have h2 : p 3 5 := Classical.byContradiction (fun t => c8071 h t _x3 _x6 _x15)
  have h3 : p 1 3 := Classical.byContradiction (fun t => c7670 h t _x15 h2 _x6)
  have h4 : ¬ p 0 4 := fun t => c8088 h t _x3 _x6 _x15
  have h5 : ¬ p 5 6 := fun t => c8092 h t _x3 _x6 _x15
  have h6 : ¬ p 4 7 := fun t => c8097 h t _x3 _x6 _x15
  have h7 : p 3 6 := Classical.byContradiction (fun t => c1983 h h4 _x3 t h5 h0 h6)
  have h8 : ¬ p 3 7 := fun t => c8099 h t _x3 _x6 _x15
  have h9 : p 4 5 := Classical.byContradiction (fun t => c1985 h _x6 _x3 h8 h6 t h5)
  have h10 : ¬ p 1 6 := fun t => c2114 h t h3 h2 h9 _x15 h1
  have h11 : ¬ p 1 5 := fun t => c2118 h t h3 h7 h1 _x15 h9
  exact c1483 h _x6 h4 h6 h0 h11 h10
theorem c8101 (_x11 : ¬ p 1 5) (_x21 : p 3 6) (_x19 : p 3 4) (_x26 : ¬ p 5 6) (_x4 : ¬ p 0 4) (_x25 : ¬ p 4 7) (_x20 : p 3 5) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 1 3 := Classical.byContradiction (fun t => c7670 h t _x15 _x20 _x6)
  have h2 : p 0 3 := Classical.byContradiction (fun t => c8100 h t _x6 _x15)
  have h3 : ¬ p 0 2 := fun t => c5541 h h2 t
  have h4 : p 2 6 := Classical.byContradiction (fun t => c7940 h t _x6 _x15)
  have h5 : p 1 6 := Classical.byContradiction (fun t => c1483 h _x6 _x4 _x25 h0 _x11 t)
  have h6 : p 1 7 := Classical.byContradiction (fun t => c1479 h _x6 _x4 _x25 t _x11 _x26)
  have h7 : ¬ p 4 5 := fun t => c2114 h h5 h1 _x20 t _x15 h4
  have h8 : ¬ p 2 7 := fun t => c2348 h h6 h5 _x21 _x19 _x15 t
  exact c1913 h _x6 h3 h8 _x25 h7 _x26
theorem c8102 (_x21 : p 3 6) (_x26 : ¬ p 5 6) (_x4 : ¬ p 0 4) (_x25 : ¬ p 4 7) (_x20 : p 3 5) (_x22 : ¬ p 3 7) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 3 4 := Classical.byContradiction (fun t => c1995 h _x6 _x4 t _x22 h0 _x26)
  have h2 : p 1 3 := Classical.byContradiction (fun t => c7670 h t _x15 _x20 _x6)
  have h3 : p 0 3 := Classical.byContradiction (fun t => c8100 h t _x6 _x15)
  have h4 : ¬ p 0 2 := fun t => c5541 h h3 t
  have h5 : p 2 6 := Classical.byContradiction (fun t => c7940 h t _x6 _x15)
  have h6 : p 1 5 := Classical.byContradiction (fun t => c8101 h t _x21 h1 _x26 _x4 _x25 _x20 _x6 _x15)
  have h7 : ¬ p 1 6 := fun t => c2156 h t h6 _x20 h1 _x15 h5
  have h8 : ¬ p 1 4 := fun t => c2132 h h6 t _x15 h5 _x21 _x20
  have h9 : ¬ p 4 5 := fun t => c2118 h h6 h2 _x21 h5 _x15 t
  have h10 : p 0 5 := Classical.byContradiction (fun t => c1499 h _x6 t h0 _x25 h8 h7)
  have h11 : p 1 2 := Classical.byContradiction (fun t => c721 h _x6 h4 t h8 h9 _x26)
  exact c7677 h h6 h1 h11 h5 _x22 _x26 h10 _x15 _x20
theorem c8103 (_x26 : ¬ p 5 6) (_x4 : ¬ p 0 4) (_x25 : ¬ p 4 7) (_x20 : p 3 5) (_x22 : ¬ p 3 7) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 1 3 := Classical.byContradiction (fun t => c7670 h t _x15 _x20 _x6)
  have h2 : p 0 3 := Classical.byContradiction (fun t => c8100 h t _x6 _x15)
  have h3 : ¬ p 0 2 := fun t => c5541 h h2 t
  have h4 : p 2 6 := Classical.byContradiction (fun t => c7940 h t _x6 _x15)
  have h5 : p 2 3 := Classical.byContradiction (fun t => c1827 h _x6 h3 t _x22 h0 _x26)
  have h6 : ¬ p 3 6 := fun t => c8102 h t _x26 _x4 _x25 _x20 _x22 _x6 _x15
  have h7 : p 4 5 := Classical.byContradiction (fun t => c1999 h _x6 _x4 t h0 _x22 h6)
  have h8 : p 0 5 := Classical.byContradiction (fun t => c2009 h t _x4 _x25 _x22 h6 _x26)
  have h9 : ¬ p 1 6 := fun t => c2114 h t h1 _x20 h7 _x15 h4
  have h10 : ¬ p 0 1 := fun t => c14 h h8 t h1 h5 _x15 h7
  exact c1455 h _x4 h10 h9 _x26 h0 _x25
theorem c8104 (_x4 : ¬ p 0 4) (_x25 : ¬ p 4 7) (_x20 : p 3 5) (_x22 : ¬ p 3 7) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 1 3 := Classical.byContradiction (fun t => c7670 h t _x15 _x20 _x6)
  have h2 : p 0 3 := Classical.byContradiction (fun t => c8100 h t _x6 _x15)
  have h3 : ¬ p 0 2 := fun t => c5541 h h2 t
  have h4 : p 2 6 := Classical.byContradiction (fun t => c7940 h t _x6 _x15)
  have h5 : p 5 6 := Classical.byContradiction (fun t => c8103 h t _x4 _x25 _x20 _x22 _x6 _x15)
  have h6 : ¬ p 1 4 := fun t => c2116 h t h1 _x20 h5 h4 _x15
  have h7 : p 0 7 := Classical.byContradiction (fun t => c7727 h h4 h5 _x6 _x25 t _x15 _x20)
  have h8 : ¬ p 2 7 := fun t => c1854 h h7 h2 _x20 h5 h4 t
  have h9 : p 1 6 := Classical.byContradiction (fun t => c955 h _x6 h3 h8 _x25 h6 t)
  have h10 : p 1 5 := Classical.byContradiction (fun t => c875 h _x4 h3 h8 h0 t h6)
  have h11 : ¬ p 4 5 := fun t => c2114 h h9 h1 _x20 t _x15 h4
  have h12 : ¬ p 1 7 := fun t => c1398 h h7 h2 _x20 h5 h9 t
  have h13 : p 3 6 := Classical.byContradiction (fun t => c1999 h _x6 _x4 h11 h0 _x22 t)
  have h14 : p 1 2 := Classical.byContradiction (fun t => c851 h _x4 h3 t h12 h0 h11)
  exact c7557 h h13 h14 h10 h8 h9 h3 _x15 _x6 _x20
theorem c8105 (_x21 : p 3 6) (_x4 : p 0 4) (_x25 : ¬ p 4 7) (_x20 : p 3 5) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 0 3 := Classical.byContradiction (fun t => c8100 h t _x6 _x15)
  have h2 : p 2 6 := Classical.byContradiction (fun t => c7940 h t _x6 _x15)
  have h3 : ¬ p 5 6 := fun t => c1588 h _x4 h1 _x20 t h2 _x15
  have h4 : p 1 3 := Classical.byContradiction (fun t => c7670 h t _x15 _x20 _x6)
  have h5 : ¬ p 1 6 := fun t => c212 h _x4 h1 h4 t h2 _x15
  have h6 : ¬ p 0 2 := fun t => c5541 h h1 t
  have h7 : ¬ p 0 5 := fun t => c1604 h t _x4 _x15 h2 _x21 _x20
  have h8 : ¬ p 0 1 := fun t => c142 h _x4 t h4 _x21 h2 _x15
  have h9 : p 4 6 := Classical.byContradiction (fun t => c1451 h h7 h8 h5 t _x25 h0)
  have h10 : p 1 4 := Classical.byContradiction (fun t => c1499 h _x6 h7 h0 _x25 t h5)
  have h11 : p 2 7 := Classical.byContradiction (fun t => c999 h h6 h8 h5 h3 h0 t)
  have h12 : ¬ p 2 5 := fun t => c2112 h h10 h4 _x20 t h2 h9
  have h13 : ¬ p 1 7 := fun t => c332 h _x4 h1 h4 t h11 _x15
  exact c1015 h _x6 h6 h12 h0 h13 h5
theorem c8106 (_x25 : ¬ p 4 7) (_x20 : p 3 5) (_x22 : ¬ p 3 7) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 1 3 := Classical.byContradiction (fun t => c7670 h t _x15 _x20 _x6)
  have h2 : p 0 3 := Classical.byContradiction (fun t => c8100 h t _x6 _x15)
  have h3 : ¬ p 0 2 := fun t => c5541 h h2 t
  have h4 : p 2 6 := Classical.byContradiction (fun t => c7940 h t _x6 _x15)
  have h5 : p 0 4 := Classical.byContradiction (fun t => c8104 h t _x25 _x20 _x22 _x6 _x15)
  have h6 : ¬ p 3 6 := fun t => c8105 h t h5 _x25 _x20 _x6 _x15
  have h7 : p 2 5 := Classical.byContradiction (fun t => c1831 h _x6 h3 t h0 _x22 h6)
  have h8 : ¬ p 4 6 := fun t => c1584 h h5 h2 _x20 h7 h4 t
  have h9 : ¬ p 0 1 := fun t => c22 h h5 t h1 _x20 h7 _x15
  have h10 : ¬ p 1 5 := fun t => c92 h h5 h2 h1 t h7 _x15
  exact c1447 h _x6 h9 h10 h0 _x25 h8
theorem c8107 (_x20 : p 3 5) (_x22 : ¬ p 3 7) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : p 0 3 := Classical.byContradiction (fun t => c8100 h t _x6 _x15)
  have h1 : ¬ p 0 2 := fun t => c5541 h h0 t
  have h2 : p 2 6 := Classical.byContradiction (fun t => c7940 h t _x6 _x15)
  have h3 : p 4 7 := Classical.byContradiction (fun t => c8106 h t _x20 _x22 _x6 _x15)
  have h4 : ¬ p 1 2 := fun t => c7875 h h3 h0 _x20 t _x6 _x15
  have h5 : p 0 7 := Classical.byContradiction (fun t => c7704 h h3 t h1 _x15 _x6 _x20)
  have h6 : ¬ p 1 7 := fun t => c7695 h t h2 _x22 h3 h1 _x15 _x6 _x20
  have h7 : ¬ p 3 6 := fun t => c1786 h h5 h0 t h2 _x15 h3
  exact c627 h _x6 h1 h4 h6 _x22 h7
theorem c8108 (_x7 : p 0 7) (_x1 : p 0 1) (_x8 : p 1 2) (_x16 : p 2 5) (_x25 : p 4 7) (_x22 : ¬ p 3 7) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 0 3 := Classical.byContradiction (fun t => c8100 h t _x6 _x15)
  have h2 : p 2 6 := Classical.byContradiction (fun t => c7940 h t _x6 _x15)
  have h3 : ¬ p 1 3 := fun t => c326 h _x7 h1 t _x8 _x15 _x25
  have h4 : ¬ p 4 6 := fun t => c914 h _x7 _x1 _x8 h2 t _x25
  have h5 : ¬ p 1 6 := fun t => c922 h _x7 _x1 t h2 _x15 _x25
  have h6 : ¬ p 4 5 := fun t => c798 h _x7 _x1 _x8 _x16 t _x25
  exact c2517 h h5 h3 _x22 h0 h6 h4
theorem c8109 (_x13 : ¬ p 1 7) (_x21 : ¬ p 3 6) (_x25 : p 4 7) (_x22 : ¬ p 3 7) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 0 3 := Classical.byContradiction (fun t => c8100 h t _x6 _x15)
  have h2 : ¬ p 0 2 := fun t => c5541 h h1 t
  have h3 : ¬ p 3 5 := fun t => c8107 h t _x22 _x6 _x15
  have h4 : p 2 7 := Classical.byContradiction (fun t => c1845 h _x6 h2 t h0 h3 _x21)
  have h5 : p 2 5 := Classical.byContradiction (fun t => c1831 h _x6 h2 t h0 _x22 _x21)
  have h6 : p 2 6 := Classical.byContradiction (fun t => c7940 h t _x6 _x15)
  have h7 : p 1 2 := Classical.byContradiction (fun t => c627 h _x6 h2 t _x13 _x22 _x21)
  have h8 : p 0 1 := Classical.byContradiction (fun t => c1389 h _x6 t _x13 h0 h3 _x21)
  have h9 : ¬ p 3 4 := fun t => c252 h h1 h8 h7 h4 _x25 t
  have h10 : ¬ p 0 7 := fun t => c8108 h t h8 h7 h5 _x25 _x22 _x6 _x15
  have h11 : p 1 4 := Classical.byContradiction (fun t => c1363 h h10 _x6 _x21 h9 t _x13)
  have h12 : p 4 5 := Classical.byContradiction (fun t => c2029 h h10 _x6 _x21 h9 t h0)
  have h13 : p 1 5 := Classical.byContradiction (fun t => c1435 h h10 _x6 _x21 h3 t _x13)
  have h14 : ¬ p 2 3 := fun t => c34 h h1 h8 h11 h12 h5 t
  have h15 : ¬ p 1 6 := fun t => c2476 h t h13 h12 _x25 h4 h6
  exact c631 h _x6 h2 h14 _x22 _x13 h15
theorem c8110 (_x1 : p 0 1) (_x7 : ¬ p 0 7) (_x8 : p 1 2) (_x21 : ¬ p 3 6) (_x25 : p 4 7) (_x22 : ¬ p 3 7) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 1 7 := Classical.byContradiction (fun t => c8109 h t _x21 _x25 _x22 _x6 _x15)
  have h2 : p 0 3 := Classical.byContradiction (fun t => c8100 h t _x6 _x15)
  have h3 : ¬ p 0 2 := fun t => c5541 h h2 t
  have h4 : ¬ p 3 5 := fun t => c8107 h t _x22 _x6 _x15
  have h5 : p 2 7 := Classical.byContradiction (fun t => c1845 h _x6 h3 t h0 h4 _x21)
  have h6 : p 2 5 := Classical.byContradiction (fun t => c1831 h _x6 h3 t h0 _x22 _x21)
  have h7 : ¬ p 2 3 := fun t => c286 h h2 _x1 h1 _x25 _x15 t
  have h8 : ¬ p 3 4 := fun t => c252 h h2 _x1 _x8 h5 _x25 t
  have h9 : p 5 6 := Classical.byContradiction (fun t => c1827 h _x6 h3 h7 _x22 h0 t)
  have h10 : p 4 6 := Classical.byContradiction (fun t => c2033 h _x7 _x6 t h8 h4 h0)
  exact c2430 h h1 _x8 h6 h9 h10 _x25
theorem c8111 (_x7 : ¬ p 0 7) (_x8 : p 1 2) (_x21 : ¬ p 3 6) (_x25 : p 4 7) (_x22 : ¬ p 3 7) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 0 3 := Classical.byContradiction (fun t => c8100 h t _x6 _x15)
  have h2 : ¬ p 0 2 := fun t => c5541 h h1 t
  have h3 : ¬ p 3 5 := fun t => c8107 h t _x22 _x6 _x15
  have h4 : p 2 7 := Classical.byContradiction (fun t => c1845 h _x6 h2 t h0 h3 _x21)
  have h5 : p 2 5 := Classical.byContradiction (fun t => c1831 h _x6 h2 t h0 _x22 _x21)
  have h6 : p 2 6 := Classical.byContradiction (fun t => c7940 h t _x6 _x15)
  have h7 : ¬ p 0 1 := fun t => c8110 h t _x7 _x8 _x21 _x25 _x22 _x6 _x15
  have h8 : p 1 6 := Classical.byContradiction (fun t => c1377 h _x7 h7 t _x21 h3 h0)
  have h9 : p 1 5 := Classical.byContradiction (fun t => c1375 h _x6 h7 t h0 _x22 _x21)
  have h10 : ¬ p 4 5 := fun t => c2476 h h8 h9 t _x25 h4 h6
  have h11 : ¬ p 4 6 := fun t => c2472 h h8 h9 h5 h4 _x25 t
  exact c2035 h _x7 _x6 h11 h10 h3 _x22
theorem c8112 (_x8 : p 1 2) (_x21 : ¬ p 3 6) (_x25 : p 4 7) (_x22 : ¬ p 3 7) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 1 7 := Classical.byContradiction (fun t => c8109 h t _x21 _x25 _x22 _x6 _x15)
  have h2 : p 0 3 := Classical.byContradiction (fun t => c8100 h t _x6 _x15)
  have h3 : ¬ p 0 2 := fun t => c5541 h h2 t
  have h4 : p 2 5 := Classical.byContradiction (fun t => c1831 h _x6 h3 t h0 _x22 _x21)
  have h5 : p 2 6 := Classical.byContradiction (fun t => c7940 h t _x6 _x15)
  have h6 : p 0 7 := Classical.byContradiction (fun t => c8111 h t _x8 _x21 _x25 _x22 _x6 _x15)
  have h7 : ¬ p 1 3 := fun t => c326 h h6 h2 t _x8 _x15 _x25
  have h8 : ¬ p 0 1 := fun t => c8108 h h6 t _x8 h4 _x25 _x22 _x6 _x15
  have h9 : p 5 6 := Classical.byContradiction (fun t => c1371 h _x6 h8 h7 _x22 h0 t)
  have h10 : p 1 5 := Classical.byContradiction (fun t => c1375 h _x6 h8 t h0 _x22 _x21)
  exact c2478 h h1 h10 h9 h5 _x15 _x25
theorem c8113 (_x21 : ¬ p 3 6) (_x25 : p 4 7) (_x22 : ¬ p 3 7) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 3 5 := fun t => c8107 h t _x22 _x6 _x15
  have h2 : p 0 3 := Classical.byContradiction (fun t => c8100 h t _x6 _x15)
  have h3 : ¬ p 0 2 := fun t => c5541 h h2 t
  have h4 : p 2 6 := Classical.byContradiction (fun t => c7940 h t _x6 _x15)
  have h5 : p 2 5 := Classical.byContradiction (fun t => c1831 h _x6 h3 t h0 _x22 _x21)
  have h6 : p 1 7 := Classical.byContradiction (fun t => c8109 h t _x21 _x25 _x22 _x6 _x15)
  have h7 : ¬ p 1 2 := fun t => c8112 h t _x21 _x25 _x22 _x6 _x15
  have h8 : p 1 5 := Classical.byContradiction (fun t => c413 h _x6 h3 h7 t h1 _x21)
  have h9 : ¬ p 5 6 := fun t => c2478 h h6 h8 t h4 _x15 _x25
  have h10 : p 2 3 := Classical.byContradiction (fun t => c1827 h _x6 h3 t _x22 h0 h9)
  have h11 : p 1 3 := Classical.byContradiction (fun t => c409 h _x6 h3 h7 t h1 h9)
  have h12 : ¬ p 3 4 := fun t => c2270 h h6 h8 h5 h10 t _x25
  have h13 : ¬ p 0 7 := fun t => c578 h t h2 h10 h5 h8 h6
  have h14 : ¬ p 4 5 := fun t => c2214 h h6 h11 h10 h5 t _x25
  exact c2029 h h13 _x6 _x21 h12 h14 h0
theorem c8114 (_x8 : ¬ p 1 2) (_x25 : p 4 7) (_x22 : ¬ p 3 7) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 0 3 := Classical.byContradiction (fun t => c8100 h t _x6 _x15)
  have h2 : p 2 6 := Classical.byContradiction (fun t => c7940 h t _x6 _x15)
  have h3 : p 3 6 := Classical.byContradiction (fun t => c8113 h t _x25 _x22 _x6 _x15)
  have h4 : ¬ p 0 7 := fun t => c1786 h t h1 h3 h2 _x15 _x25
  have h5 : ¬ p 3 5 := fun t => c8107 h t _x22 _x6 _x15
  have h6 : ¬ p 0 2 := fun t => c5541 h h1 t
  have h7 : p 1 5 := Classical.byContradiction (fun t => c533 h h4 h6 _x8 t h5 _x22)
  have h8 : p 1 3 := Classical.byContradiction (fun t => c529 h h4 h6 _x8 t h5 h0)
  have h9 : ¬ p 4 5 := fun t => c2118 h h7 h8 h3 h2 _x15 t
  have h10 : ¬ p 1 7 := fun t => c2314 h t h8 h3 h2 _x15 _x25
  have h11 : p 4 6 := Classical.byContradiction (fun t => c2035 h h4 _x6 t h9 h5 _x22)
  have h12 : p 0 4 := Classical.byContradiction (fun t => c851 h t h6 _x8 h10 h0 h9)
  have h13 : p 0 5 := Classical.byContradiction (fun t => c537 h t h6 _x8 h10 _x22 h5)
  exact c1164 h h13 h12 h11 h3 h8 h7
theorem c8115 (_x13 : ¬ p 1 7) (_x11 : p 1 5) (_x25 : p 4 7) (_x22 : ¬ p 3 7) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : p 2 6 := Classical.byContradiction (fun t => c7940 h t _x6 _x15)
  have h1 : p 1 2 := Classical.byContradiction (fun t => c8114 h t _x25 _x22 _x6 _x15)
  have h2 : p 3 6 := Classical.byContradiction (fun t => c8113 h t _x25 _x22 _x6 _x15)
  have h3 : p 0 3 := Classical.byContradiction (fun t => c8100 h t _x6 _x15)
  have h4 : ¬ p 0 5 := fun t => c468 h t h3 h2 h0 h1 _x11
  have h5 : ¬ p 3 5 := fun t => c8107 h t _x22 _x6 _x15
  have h6 : ¬ p 0 2 := fun t => c5541 h h3 t
  have h7 : p 1 6 := Classical.byContradiction (fun t => c1419 h _x6 h4 h5 _x22 _x13 t)
  have h8 : ¬ p 0 4 := fun t => c226 h t h3 h2 h7 h1 _x15
  have h9 : p 1 3 := Classical.byContradiction (fun t => c7901 h h4 h7 h8 _x13 _x25 h5 t h6 h1 _x6)
  have h10 : p 1 4 := Classical.byContradiction (fun t => c1267 h h4 h8 t _x13 _x22 h5)
  have h11 : ¬ p 4 5 := fun t => c2118 h _x11 h9 h2 h0 _x15 t
  have h12 : ¬ p 0 1 := fun t => c148 h h3 t h10 _x15 h0 h2
  exact c1215 h h8 h12 _x13 _x22 h5 h11
theorem c8116 (_x11 : p 1 5) (_x25 : p 4 7) (_x22 : ¬ p 3 7) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 1 2 := Classical.byContradiction (fun t => c8114 h t _x25 _x22 _x6 _x15)
  have h2 : p 0 3 := Classical.byContradiction (fun t => c8100 h t _x6 _x15)
  have h3 : p 2 6 := Classical.byContradiction (fun t => c7940 h t _x6 _x15)
  have h4 : p 3 6 := Classical.byContradiction (fun t => c8113 h t _x25 _x22 _x6 _x15)
  have h5 : ¬ p 0 7 := fun t => c1786 h t h2 h4 h3 _x15 _x25
  have h6 : ¬ p 3 5 := fun t => c8107 h t _x22 _x6 _x15
  have h7 : p 1 7 := Classical.byContradiction (fun t => c8115 h t _x11 _x25 _x22 _x6 _x15)
  have h8 : ¬ p 1 3 := fun t => c2314 h h7 t h4 h3 _x15 _x25
  have h9 : ¬ p 3 4 := fun t => c2290 h h7 h1 h3 h4 t _x25
  have h10 : ¬ p 5 6 := fun t => c2478 h h7 _x11 t h3 _x15 _x25
  have h11 : p 1 6 := Classical.byContradiction (fun t => c1429 h h5 _x6 t h8 h6 h0)
  have h12 : p 0 4 := Classical.byContradiction (fun t => c1995 h _x6 t h9 _x22 h0 h10)
  exact c226 h h12 h2 h4 h11 h1 _x15
theorem c8117 (_x25 : p 4 7) (_x22 : ¬ p 3 7) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 3 5 := fun t => c8107 h t _x22 _x6 _x15
  have h2 : p 0 3 := Classical.byContradiction (fun t => c8100 h t _x6 _x15)
  have h3 : ¬ p 0 2 := fun t => c5541 h h2 t
  have h4 : p 2 6 := Classical.byContradiction (fun t => c7940 h t _x6 _x15)
  have h5 : p 3 6 := Classical.byContradiction (fun t => c8113 h t _x25 _x22 _x6 _x15)
  have h6 : ¬ p 0 7 := fun t => c1786 h t h2 h5 h4 _x15 _x25
  have h7 : p 1 2 := Classical.byContradiction (fun t => c8114 h t _x25 _x22 _x6 _x15)
  have h8 : ¬ p 1 5 := fun t => c8116 h t _x25 _x22 _x6 _x15
  have h9 : p 1 6 := Classical.byContradiction (fun t => c1431 h h6 _x6 t h8 h1 _x22)
  have h10 : ¬ p 0 4 := fun t => c226 h t h2 h5 h9 h7 _x15
  have h11 : p 1 4 := Classical.byContradiction (fun t => c1265 h h6 h10 t h8 h1 _x22)
  have h12 : ¬ p 0 1 := fun t => c148 h h2 t h11 _x15 h4 h5
  have h13 : p 2 7 := Classical.byContradiction (fun t => c511 h h3 h12 h8 h1 _x22 t)
  have h14 : p 3 4 := Classical.byContradiction (fun t => c1209 h h10 h12 h8 h0 _x22 t)
  exact c2302 h h9 h7 h13 _x25 h14 h5
theorem c8118 (_x4 : ¬ p 0 4) (_x11 : ¬ p 1 5) (_x25 : ¬ p 4 7) (_x20 : ¬ p 3 5) (_x22 : ¬ p 3 7) (_x3 : p 0 3) (_x6 : ¬ p 0 6) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h2 : p 2 3 := Classical.byContradiction (fun t => c1639 h _x4 h1 t _x20 h0 _x25)
  have h3 : p 2 5 := Classical.byContradiction (fun t => c1659 h _x4 h1 t _x20 _x22 _x25)
  have h4 : p 0 1 := Classical.byContradiction (fun t => c1203 h _x4 t _x11 _x20 _x22 _x25)
  have h5 : p 5 6 := Classical.byContradiction (fun t => c2007 h _x6 _x4 _x25 _x22 _x20 t)
  have h6 : p 1 6 := Classical.byContradiction (fun t => c1483 h _x6 _x4 _x25 h0 _x11 t)
  exact c406 h _x3 h4 h6 h5 h3 h2
theorem c8119 (_x11 : ¬ p 1 5) (_x8 : p 1 2) (_x21 : p 3 6) (_x22 : ¬ p 3 7) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 4 7 := fun t => c8117 h t _x22 _x6 _x15
  have h2 : ¬ p 3 5 := fun t => c8107 h t _x22 _x6 _x15
  have h3 : p 0 3 := Classical.byContradiction (fun t => c8100 h t _x6 _x15)
  have h4 : ¬ p 0 2 := fun t => c5541 h h3 t
  have h5 : p 0 4 := Classical.byContradiction (fun t => c8118 h t _x11 h1 h2 _x22 h3 _x6)
  have h6 : ¬ p 1 6 := fun t => c226 h h5 h3 _x21 t _x8 _x15
  have h7 : p 0 7 := Classical.byContradiction (fun t => c1431 h t _x6 h6 _x11 h2 _x22)
  have h8 : p 2 3 := Classical.byContradiction (fun t => c425 h _x6 h4 t h2 _x11 h6)
  have h9 : p 4 6 := Classical.byContradiction (fun t => c2543 h h6 _x11 h2 _x22 h1 t)
  have h10 : p 2 7 := Classical.byContradiction (fun t => c1027 h _x6 h4 t h0 _x11 h6)
  exact c1808 h h7 h5 h9 _x21 h8 h10
theorem c8120 (_x8 : p 1 2) (_x21 : p 3 6) (_x22 : ¬ p 3 7) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 4 7 := fun t => c8117 h t _x22 _x6 _x15
  have h2 : ¬ p 3 5 := fun t => c8107 h t _x22 _x6 _x15
  have h3 : p 0 3 := Classical.byContradiction (fun t => c8100 h t _x6 _x15)
  have h4 : ¬ p 0 2 := fun t => c5541 h h3 t
  have h5 : p 2 6 := Classical.byContradiction (fun t => c7940 h t _x6 _x15)
  have h6 : p 1 5 := Classical.byContradiction (fun t => c8119 h t _x8 _x21 _x22 _x6 _x15)
  have h7 : ¬ p 0 5 := fun t => c468 h t h3 _x21 h5 _x8 h6
  have h8 : p 4 6 := Classical.byContradiction (fun t => c2015 h _x6 h7 h2 _x22 h1 t)
  have h9 : ¬ p 0 1 := fun t => c128 h h3 t _x8 _x15 h8 _x21
  have h10 : p 1 4 := Classical.byContradiction (fun t => c1197 h h7 h9 t h1 _x22 h2)
  have h11 : ¬ p 0 4 := fun t => c228 h t h3 _x21 h5 _x8 h10
  have h12 : p 2 3 := Classical.byContradiction (fun t => c1639 h h11 h4 t h2 h0 h1)
  have h13 : p 1 3 := Classical.byContradiction (fun t => c1183 h h11 h9 t h2 h0 h1)
  have h14 : p 5 6 := Classical.byContradiction (fun t => c2007 h _x6 h11 h1 _x22 h2 t)
  exact c2092 h h6 h13 h12 _x15 h8 h14
theorem c8121 (_x4 : ¬ p 0 4) (_x11 : p 1 5) (_x21 : p 3 6) (_x22 : ¬ p 3 7) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 1 2 := fun t => c8120 h t _x21 _x22 _x6 _x15
  have h2 : ¬ p 4 7 := fun t => c8117 h t _x22 _x6 _x15
  have h3 : ¬ p 3 5 := fun t => c8107 h t _x22 _x6 _x15
  have h4 : p 0 3 := Classical.byContradiction (fun t => c8100 h t _x6 _x15)
  have h5 : ¬ p 0 2 := fun t => c5541 h h4 t
  have h6 : p 2 6 := Classical.byContradiction (fun t => c7940 h t _x6 _x15)
  have h7 : p 2 3 := Classical.byContradiction (fun t => c1639 h _x4 h5 t h3 h0 h2)
  have h8 : p 2 5 := Classical.byContradiction (fun t => c1659 h _x4 h5 t h3 _x22 h2)
  have h9 : p 5 6 := Classical.byContradiction (fun t => c2007 h _x6 _x4 h2 _x22 h3 t)
  have h10 : p 1 3 := Classical.byContradiction (fun t => c291 h _x4 h5 h1 t _x22 h2)
  have h11 : ¬ p 0 1 := fun t => c388 h h4 t _x11 h8 h6 _x21
  have h12 : ¬ p 3 4 := fun t => c2104 h _x11 h10 t _x15 h6 h9
  have h13 : ¬ p 1 4 := fun t => c2128 h _x11 t _x15 h7 _x21 h9
  have h14 : ¬ p 4 5 := fun t => c2118 h _x11 h10 _x21 h6 _x15 t
  have h15 : p 2 7 := Classical.byContradiction (fun t => c803 h _x4 h11 h1 t h0 h14)
  have h16 : p 0 7 := Classical.byContradiction (fun t => c1189 h t h11 h13 h12 h3 h0)
  exact c1862 h h16 h4 _x21 h9 h8 h15
theorem c8122 (_x26 : p 5 6) (_x1 : ¬ p 0 1) (_x4 : p 0 4) (_x11 : p 1 5) (_x21 : p 3 6) (_x25 : ¬ p 4 7) (_x3 : p 0 3) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h2 : ¬ p 2 5 := fun t => c1596 h _x4 _x3 _x21 _x26 t _x15
  have h3 : ¬ p 1 4 := fun t => c1140 h _x4 _x3 _x21 _x26 _x11 t
  exact c815 h h1 _x1 h3 _x25 h0 h2
theorem c8123 (_x26 : ¬ p 5 6) (_x4 : p 0 4) (_x8 : ¬ p 1 2) (_x22 : ¬ p 3 7) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 3 5 := fun t => c8107 h t _x22 _x6 _x15
  have h2 : p 0 3 := Classical.byContradiction (fun t => c8100 h t _x6 _x15)
  have h3 : ¬ p 0 2 := fun t => c5541 h h2 t
  have h4 : p 1 7 := Classical.byContradiction (fun t => c1011 h _x6 h3 _x8 t h0 _x26)
  have h5 : p 2 7 := Classical.byContradiction (fun t => c1841 h _x6 h3 t _x22 h1 _x26)
  have h6 : p 1 3 := Classical.byContradiction (fun t => c409 h _x6 h3 _x8 t h1 _x26)
  exact c332 h _x4 h2 h6 h4 h5 _x15
theorem c8124 (_x11 : p 1 5) (_x21 : p 3 6) (_x22 : ¬ p 3 7) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 1 2 := fun t => c8120 h t _x21 _x22 _x6 _x15
  have h1 : ¬ p 4 7 := fun t => c8117 h t _x22 _x6 _x15
  have h2 : p 0 3 := Classical.byContradiction (fun t => c8100 h t _x6 _x15)
  have h3 : p 2 6 := Classical.byContradiction (fun t => c7940 h t _x6 _x15)
  have h4 : p 0 4 := Classical.byContradiction (fun t => c8121 h t _x11 _x21 _x22 _x6 _x15)
  have h5 : p 5 6 := Classical.byContradiction (fun t => c8123 h t h4 h0 _x22 _x6 _x15)
  have h6 : p 0 1 := Classical.byContradiction (fun t => c8122 h h5 t h4 _x11 _x21 h1 h2 _x15)
  exact c706 h h4 h6 _x11 h5 h3 _x15
theorem c8125 (_x21 : p 3 6) (_x22 : ¬ p 3 7) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 4 7 := fun t => c8117 h t _x22 _x6 _x15
  have h2 : ¬ p 3 5 := fun t => c8107 h t _x22 _x6 _x15
  have h3 : p 0 3 := Classical.byContradiction (fun t => c8100 h t _x6 _x15)
  have h4 : ¬ p 0 2 := fun t => c5541 h h3 t
  have h5 : p 2 6 := Classical.byContradiction (fun t => c7940 h t _x6 _x15)
  have h6 : ¬ p 1 2 := fun t => c8120 h t _x21 _x22 _x6 _x15
  have h7 : ¬ p 1 5 := fun t => c8124 h t _x21 _x22 _x6 _x15
  have h8 : p 0 4 := Classical.byContradiction (fun t => c847 h t h4 h6 h7 h0 h1)
  have h9 : p 0 7 := Classical.byContradiction (fun t => c533 h t h4 h6 h7 h2 _x22)
  have h10 : p 5 6 := Classical.byContradiction (fun t => c8123 h t h8 h6 _x22 _x6 _x15)
  have h11 : ¬ p 2 5 := fun t => c1596 h h8 h3 _x21 h10 t _x15
  have h12 : p 4 6 := Classical.byContradiction (fun t => c1903 h _x6 h4 h11 h0 h1 t)
  have h13 : p 1 4 := Classical.byContradiction (fun t => c2187 h t h6 h11 h2 _x22 h1)
  have h14 : ¬ p 1 7 := fun t => c1334 h h9 h3 _x21 h12 h13 t
  have h15 : ¬ p 0 1 := fun t => c148 h h3 t h13 _x15 h5 _x21
  exact c523 h h4 h15 h14 _x22 h2 h11
theorem c8126 (_x26 : p 5 6) (_x8 : p 1 2) (_x1 : p 0 1) (_x11 : ¬ p 1 5) (_x16 : p 2 5) (_x4 : p 0 4) (_x21 : ¬ p 3 6) (_x25 : ¬ p 4 7) (_x22 : ¬ p 3 7) (_x17 : p 2 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 4 5 := fun t => c684 h _x4 _x1 _x8 _x17 _x26 t
  have h1 : ¬ p 1 6 := fun t => c718 h _x4 _x1 t _x26 _x16 _x15
  exact c2547 h h1 _x11 h0 _x25 _x22 _x21
theorem c8127 (_x11 : ¬ p 1 5) (_x22 : ¬ p 3 7) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 0 3 := Classical.byContradiction (fun t => c8100 h t _x6 _x15)
  have h2 : ¬ p 0 2 := fun t => c5541 h h1 t
  have h3 : ¬ p 3 5 := fun t => c8107 h t _x22 _x6 _x15
  have h4 : ¬ p 3 6 := fun t => c8125 h t _x22 _x6 _x15
  have h5 : p 2 7 := Classical.byContradiction (fun t => c1845 h _x6 h2 t h0 h3 h4)
  have h6 : p 2 5 := Classical.byContradiction (fun t => c1831 h _x6 h2 t h0 _x22 h4)
  have h7 : ¬ p 4 7 := fun t => c8117 h t _x22 _x6 _x15
  have h8 : p 0 4 := Classical.byContradiction (fun t => c2011 h _x6 t h7 h0 h3 h4)
  have h9 : p 2 6 := Classical.byContradiction (fun t => c7940 h t _x6 _x15)
  have h10 : p 0 1 := Classical.byContradiction (fun t => c1375 h _x6 t _x11 h0 _x22 h4)
  have h11 : p 1 2 := Classical.byContradiction (fun t => c413 h _x6 h2 t _x11 h3 h4)
  have h12 : ¬ p 5 6 := fun t => c8126 h t h11 h10 _x11 h6 h8 h4 h7 _x22 h9 _x15
  have h13 : p 2 3 := Classical.byContradiction (fun t => c1827 h _x6 h2 t _x22 h0 h12)
  have h14 : p 1 4 := Classical.byContradiction (fun t => c2537 h _x11 t h7 _x22 h4 h12)
  have h15 : ¬ p 1 6 := fun t => c220 h h8 h1 h13 h9 t h14
  have h16 : ¬ p 1 7 := fun t => c340 h h8 h1 h13 h5 t h14
  have h17 : ¬ p 4 5 := fun t => c34 h h1 h10 h14 t h6 h13
  exact c2559 h h16 h15 h4 h3 h17 h7
theorem c8128 (_x1 : p 0 1) (_x22 : ¬ p 3 7) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 0 3 := Classical.byContradiction (fun t => c8100 h t _x6 _x15)
  have h2 : ¬ p 0 2 := fun t => c5541 h h1 t
  have h3 : ¬ p 3 6 := fun t => c8125 h t _x22 _x6 _x15
  have h4 : p 2 5 := Classical.byContradiction (fun t => c1831 h _x6 h2 t h0 _x22 h3)
  have h5 : ¬ p 4 7 := fun t => c8117 h t _x22 _x6 _x15
  have h6 : ¬ p 3 5 := fun t => c8107 h t _x22 _x6 _x15
  have h7 : p 0 4 := Classical.byContradiction (fun t => c2011 h _x6 t h5 h0 h6 h3)
  have h8 : p 1 5 := Classical.byContradiction (fun t => c8127 h t _x22 _x6 _x15)
  have h9 : ¬ p 1 3 := fun t => c92 h h7 h1 t h8 h4 _x15
  have h10 : p 2 6 := Classical.byContradiction (fun t => c7940 h t _x6 _x15)
  have h11 : ¬ p 3 4 := fun t => c40 h h1 _x1 h8 h4 _x15 t
  have h12 : ¬ p 4 6 := fun t => c700 h h7 _x1 h8 h4 h10 t
  have h13 : ¬ p 5 6 := fun t => c706 h h7 _x1 h8 t h10 _x15
  have h14 : p 0 7 := Classical.byContradiction (fun t => c2037 h t _x6 h13 h6 h11 h5)
  have h15 : p 1 7 := Classical.byContradiction (fun t => c2501 h t h9 h6 h13 h12 h5)
  have h16 : p 2 3 := Classical.byContradiction (fun t => c1755 h _x6 h2 t _x22 h5 h12)
  exact c578 h h14 h1 h16 h4 h8 h15
theorem c8129 (_x22 : ¬ p 3 7) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 0 3 := Classical.byContradiction (fun t => c8100 h t _x6 _x15)
  have h2 : ¬ p 0 2 := fun t => c5541 h h1 t
  have h3 : ¬ p 3 5 := fun t => c8107 h t _x22 _x6 _x15
  have h4 : ¬ p 4 7 := fun t => c8117 h t _x22 _x6 _x15
  have h5 : ¬ p 3 6 := fun t => c8125 h t _x22 _x6 _x15
  have h6 : p 0 4 := Classical.byContradiction (fun t => c2011 h _x6 t h4 h0 h3 h5)
  have h7 : p 2 5 := Classical.byContradiction (fun t => c1831 h _x6 h2 t h0 _x22 h5)
  have h8 : p 2 7 := Classical.byContradiction (fun t => c1845 h _x6 h2 t h0 h3 h5)
  have h9 : p 1 5 := Classical.byContradiction (fun t => c8127 h t _x22 _x6 _x15)
  have h10 : ¬ p 1 3 := fun t => c92 h h6 h1 t h9 h7 _x15
  have h11 : ¬ p 0 1 := fun t => c8128 h t _x22 _x6 _x15
  have h12 : p 1 7 := Classical.byContradiction (fun t => c1389 h _x6 h11 t h0 h3 h5)
  have h13 : p 1 4 := Classical.byContradiction (fun t => c1303 h _x6 h11 t h4 _x22 h5)
  have h14 : p 4 6 := Classical.byContradiction (fun t => c1299 h _x6 h11 h10 _x22 h4 t)
  have h15 : p 5 6 := Classical.byContradiction (fun t => c1371 h _x6 h11 h10 _x22 h0 t)
  exact c2462 h h12 h13 h14 h15 h7 h8
theorem c8130 (_x26 : p 5 6) (_x1 : ¬ p 0 1) (_x4 : p 0 4) (_x11 : p 1 5) (_x25 : ¬ p 4 7) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 3 7 := Classical.byContradiction (fun t => c8129 h t _x6 _x15)
  have h2 : p 0 3 := Classical.byContradiction (fun t => c8100 h t _x6 _x15)
  have h3 : ¬ p 0 2 := fun t => c5541 h h2 t
  have h4 : p 2 6 := Classical.byContradiction (fun t => c7940 h t _x6 _x15)
  have h5 : ¬ p 3 5 := fun t => c1588 h _x4 h2 t _x26 h4 _x15
  have h6 : ¬ p 3 6 := fun t => c8122 h _x26 _x1 _x4 _x11 t _x25 h2 _x15
  have h7 : p 2 7 := Classical.byContradiction (fun t => c1845 h _x6 h3 t h0 h5 h6)
  have h8 : p 1 7 := Classical.byContradiction (fun t => c1389 h _x6 _x1 t h0 h5 h6)
  have h9 : ¬ p 4 6 := fun t => c1794 h _x4 h2 h1 h7 h4 t
  have h10 : ¬ p 1 3 := fun t => c2394 h _x11 t h1 h7 h4 _x26
  have h11 : ¬ p 4 5 := fun t => c1256 h _x4 h2 h1 h8 _x11 t
  exact c1061 h _x6 _x1 h10 h5 h11 h9
theorem c8131 (_x13 : p 1 7) (_x20 : ¬ p 3 5) (_x10 : p 1 4) (_x26 : ¬ p 5 6) (_x1 : ¬ p 0 1) (_x4 : p 0 4) (_x11 : p 1 5) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : p 3 7 := Classical.byContradiction (fun t => c8129 h t _x6 _x15)
  have h1 : p 0 3 := Classical.byContradiction (fun t => c8100 h t _x6 _x15)
  have h2 : ¬ p 0 2 := fun t => c5541 h h1 t
  have h3 : p 2 6 := Classical.byContradiction (fun t => c7940 h t _x6 _x15)
  have h4 : ¬ p 1 2 := fun t => c346 h _x4 h1 h0 _x13 t _x15
  have h5 : ¬ p 3 6 := fun t => c2326 h _x13 _x10 _x15 h3 t h0
  have h6 : p 1 3 := Classical.byContradiction (fun t => c409 h _x6 h2 h4 t _x20 _x26)
  have h7 : p 2 5 := Classical.byContradiction (fun t => c365 h _x6 _x1 h4 t _x20 h5)
  exact c92 h _x4 h1 h6 _x11 h7 _x15
theorem c8132 (_x20 : ¬ p 3 5) (_x10 : p 1 4) (_x26 : ¬ p 5 6) (_x1 : ¬ p 0 1) (_x4 : p 0 4) (_x11 : p 1 5) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 0 3 := Classical.byContradiction (fun t => c8100 h t _x6 _x15)
  have h2 : ¬ p 0 2 := fun t => c5541 h h1 t
  have h3 : p 2 6 := Classical.byContradiction (fun t => c7940 h t _x6 _x15)
  have h4 : ¬ p 1 7 := fun t => c8131 h t _x20 _x10 _x26 _x1 _x4 _x11 _x6 _x15
  have h5 : p 1 2 := Classical.byContradiction (fun t => c1011 h _x6 h2 t h4 h0 _x26)
  have h6 : p 3 6 := Classical.byContradiction (fun t => c1389 h _x6 _x1 h4 h0 _x20 t)
  exact c228 h _x4 h1 h6 h3 h5 _x10
theorem c8133 (_x1 : ¬ p 0 1) (_x4 : p 0 4) (_x11 : p 1 5) (_x25 : ¬ p 4 7) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 3 7 := Classical.byContradiction (fun t => c8129 h t _x6 _x15)
  have h2 : p 0 3 := Classical.byContradiction (fun t => c8100 h t _x6 _x15)
  have h3 : ¬ p 0 2 := fun t => c5541 h h2 t
  have h4 : p 2 6 := Classical.byContradiction (fun t => c7940 h t _x6 _x15)
  have h5 : ¬ p 5 6 := fun t => c8130 h t _x1 _x4 _x11 _x25 _x6 _x15
  have h6 : p 1 4 := Classical.byContradiction (fun t => c1443 h _x6 _x1 t _x25 h0 h5)
  have h7 : p 3 5 := Classical.byContradiction (fun t => c8132 h t h6 h5 _x1 _x4 _x11 _x6 _x15)
  have h8 : p 0 7 := Classical.byContradiction (fun t => c7710 h h5 _x6 h4 h1 _x25 t h3 _x15 h7)
  exact c1266 h h8 _x4 h6 _x11 h7 h1
theorem c8134 (_x20 : p 3 5) (_x4 : p 0 4) (_x11 : p 1 5) (_x25 : ¬ p 4 7) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : p 2 6 := Classical.byContradiction (fun t => c7940 h t _x6 _x15)
  have h1 : p 0 1 := Classical.byContradiction (fun t => c8133 h t _x4 _x11 _x25 _x6 _x15)
  have h2 : ¬ p 5 6 := fun t => c706 h _x4 h1 _x11 t h0 _x15
  have h3 : p 3 7 := Classical.byContradiction (fun t => c8129 h t _x6 _x15)
  have h4 : p 0 3 := Classical.byContradiction (fun t => c8100 h t _x6 _x15)
  have h5 : ¬ p 0 2 := fun t => c5541 h h4 t
  have h6 : p 1 3 := Classical.byContradiction (fun t => c7670 h t _x15 _x20 _x6)
  have h7 : p 0 7 := Classical.byContradiction (fun t => c7710 h h2 _x6 h0 h3 _x25 t h5 _x15 _x20)
  have h8 : ¬ p 3 6 := fun t => c8105 h t _x4 _x25 _x20 _x6 _x15
  have h9 : ¬ p 2 3 := fun t => c42 h _x4 h1 _x11 _x20 t _x15
  have h10 : ¬ p 2 7 := fun t => c262 h _x4 h1 h6 h3 t _x15
  have h11 : ¬ p 4 5 := fun t => c1278 h h7 _x4 t _x11 h6 h3
  exact c2581 h h10 h9 h8 h2 h11 _x25
theorem c8135 (_x18 : p 2 7) (_x20 : ¬ p 3 5) (_x1 : p 0 1) (_x4 : p 0 4) (_x25 : ¬ p 4 7) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 3 7 := Classical.byContradiction (fun t => c8129 h t _x6 _x15)
  have h2 : p 0 3 := Classical.byContradiction (fun t => c8100 h t _x6 _x15)
  have h3 : p 2 6 := Classical.byContradiction (fun t => c7940 h t _x6 _x15)
  have h4 : ¬ p 4 6 := fun t => c1794 h _x4 h2 h1 _x18 h3 t
  have h5 : ¬ p 1 6 := fun t => c612 h h2 _x1 t h3 _x18 h1
  have h6 : ¬ p 1 3 := fun t => c262 h _x4 _x1 t h1 _x18 _x15
  exact c2503 h h5 h6 _x20 h0 _x25 h4
theorem c8136 (_x4 : p 0 4) (_x11 : p 1 5) (_x25 : ¬ p 4 7) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 3 7 := Classical.byContradiction (fun t => c8129 h t _x6 _x15)
  have h2 : p 0 3 := Classical.byContradiction (fun t => c8100 h t _x6 _x15)
  have h3 : ¬ p 0 2 := fun t => c5541 h h2 t
  have h4 : p 2 6 := Classical.byContradiction (fun t => c7940 h t _x6 _x15)
  have h5 : p 0 1 := Classical.byContradiction (fun t => c8133 h t _x4 _x11 _x25 _x6 _x15)
  have h6 : ¬ p 5 6 := fun t => c706 h _x4 h5 _x11 t h4 _x15
  have h7 : ¬ p 3 5 := fun t => c8134 h t _x4 _x11 _x25 _x6 _x15
  have h8 : ¬ p 2 7 := fun t => c8135 h t h7 h5 _x4 _x25 _x6 _x15
  have h9 : p 3 6 := Classical.byContradiction (fun t => c1845 h _x6 h3 h8 h0 h7 t)
  have h10 : p 4 5 := Classical.byContradiction (fun t => c1913 h _x6 h3 h8 _x25 t h6)
  have h11 : ¬ p 0 7 := fun t => c1798 h t _x4 _x15 h4 h9 h1
  have h12 : ¬ p 2 5 := fun t => c388 h h2 h5 _x11 t h4 h9
  have h13 : ¬ p 1 6 := fun t => c1136 h _x4 h2 h9 t _x11 h10
  have h14 : ¬ p 1 7 := fun t => c1256 h _x4 h2 h1 t _x11 h10
  exact c1013 h h11 h3 h12 h6 h13 h14
theorem c8137 (_x20 : ¬ p 3 5) (_x1 : p 0 1) (_x11 : p 1 5) (_x25 : ¬ p 4 7) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 0 4 := fun t => c8136 h t _x11 _x25 _x6 _x15
  have h2 : p 3 7 := Classical.byContradiction (fun t => c8129 h t _x6 _x15)
  have h3 : p 0 3 := Classical.byContradiction (fun t => c8100 h t _x6 _x15)
  have h4 : ¬ p 0 2 := fun t => c5541 h h3 t
  have h5 : p 2 6 := Classical.byContradiction (fun t => c7940 h t _x6 _x15)
  have h6 : p 2 3 := Classical.byContradiction (fun t => c1639 h h1 h4 t _x20 h0 _x25)
  have h7 : p 3 6 := Classical.byContradiction (fun t => c2011 h _x6 h1 _x25 h0 _x20 t)
  have h8 : ¬ p 5 6 := fun t => c394 h h3 _x1 _x11 t h5 h6
  have h9 : ¬ p 4 5 := fun t => c46 h h3 _x1 _x11 t _x15 h6
  have h10 : ¬ p 2 5 := fun t => c388 h h3 _x1 _x11 t h5 h7
  have h11 : ¬ p 1 4 := fun t => c148 h h3 _x1 t _x15 h5 h7
  have h12 : p 2 7 := Classical.byContradiction (fun t => c1913 h _x6 h4 t _x25 h9 h8)
  have h13 : p 4 6 := Classical.byContradiction (fun t => c1903 h _x6 h4 h10 h0 _x25 t)
  have h14 : p 1 3 := Classical.byContradiction (fun t => c1141 h _x6 h1 h11 t _x20 h8)
  have h15 : p 1 6 := Classical.byContradiction (fun t => c747 h h1 h4 h10 h8 t h11)
  exact c2320 h h15 h14 h2 h12 _x15 h13
theorem c8138 (_x21 : p 3 6) (_x1 : p 0 1) (_x11 : p 1 5) (_x25 : ¬ p 4 7) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 3 5 := Classical.byContradiction (fun t => c8137 h t _x1 _x11 _x25 _x6 _x15)
  have h2 : p 1 3 := Classical.byContradiction (fun t => c7670 h t _x15 h1 _x6)
  have h3 : ¬ p 0 4 := fun t => c8136 h t _x11 _x25 _x6 _x15
  have h4 : p 3 7 := Classical.byContradiction (fun t => c8129 h t _x6 _x15)
  have h5 : p 0 3 := Classical.byContradiction (fun t => c8100 h t _x6 _x15)
  have h6 : ¬ p 0 2 := fun t => c5541 h h5 t
  have h7 : p 2 6 := Classical.byContradiction (fun t => c7940 h t _x6 _x15)
  have h8 : ¬ p 1 4 := fun t => c2132 h _x11 t _x15 h7 _x21 h1
  have h9 : ¬ p 2 5 := fun t => c388 h h5 _x1 _x11 t h7 _x21
  have h10 : ¬ p 4 5 := fun t => c2118 h _x11 h2 _x21 h7 _x15 t
  have h11 : p 1 7 := Classical.byContradiction (fun t => c867 h h3 h6 h9 h0 t h8)
  have h12 : p 1 6 := Classical.byContradiction (fun t => c745 h _x6 h6 h9 h10 h8 t)
  have h13 : p 4 6 := Classical.byContradiction (fun t => c1903 h _x6 h6 h9 h0 _x25 t)
  have h14 : ¬ p 2 7 := fun t => c2402 h h11 _x11 h1 _x21 h7 t
  have h15 : ¬ p 3 4 := fun t => c2344 h h11 h12 h7 _x15 t h4
  have h16 : ¬ p 2 3 := fun t => c2350 h h11 h12 h13 _x15 t h4
  have h17 : p 5 6 := Classical.byContradiction (fun t => c1913 h _x6 h6 h14 _x25 h10 t)
  have h18 : p 0 7 := Classical.byContradiction (fun t => c1633 h t h6 h16 h15 h10 h0)
  exact c1382 h h18 _x1 h12 h17 h1 h4
theorem c8139 (_x18 : ¬ p 2 7) (_x1 : p 0 1) (_x11 : p 1 5) (_x25 : ¬ p 4 7) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 3 6 := fun t => c8138 h t _x1 _x11 _x25 _x6 _x15
  have h1 : p 3 5 := Classical.byContradiction (fun t => c8137 h t _x1 _x11 _x25 _x6 _x15)
  have h2 : p 1 3 := Classical.byContradiction (fun t => c7670 h t _x15 h1 _x6)
  have h3 : ¬ p 0 4 := fun t => c8136 h t _x11 _x25 _x6 _x15
  have h4 : p 0 3 := Classical.byContradiction (fun t => c8100 h t _x6 _x15)
  have h5 : ¬ p 0 2 := fun t => c5541 h h4 t
  have h6 : p 2 6 := Classical.byContradiction (fun t => c7940 h t _x6 _x15)
  have h7 : p 3 4 := Classical.byContradiction (fun t => c1773 h _x6 h5 _x18 _x25 t h0)
  have h8 : ¬ p 5 6 := fun t => c2104 h _x11 h2 h7 _x15 h6 t
  have h9 : ¬ p 2 5 := fun t => c40 h h4 _x1 _x11 t _x15 h7
  exact c1935 h _x6 h3 _x25 _x18 h9 h8
theorem c8140 (_x1 : p 0 1) (_x11 : p 1 5) (_x25 : ¬ p 4 7) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : p 3 7 := Classical.byContradiction (fun t => c8129 h t _x6 _x15)
  have h1 : p 0 3 := Classical.byContradiction (fun t => c8100 h t _x6 _x15)
  have h2 : ¬ p 0 2 := fun t => c5541 h h1 t
  have h3 : p 2 6 := Classical.byContradiction (fun t => c7940 h t _x6 _x15)
  have h4 : p 3 5 := Classical.byContradiction (fun t => c8137 h t _x1 _x11 _x25 _x6 _x15)
  have h5 : p 1 3 := Classical.byContradiction (fun t => c7670 h t _x15 h4 _x6)
  have h6 : p 2 7 := Classical.byContradiction (fun t => c8139 h t _x1 _x11 _x25 _x6 _x15)
  have h7 : ¬ p 1 4 := fun t => c2252 h _x11 t _x15 h6 h0 h4
  have h8 : ¬ p 1 6 := fun t => c612 h h1 _x1 t h3 h6 h0
  have h9 : ¬ p 2 5 := fun t => c508 h h1 _x1 _x11 t h6 h0
  have h10 : ¬ p 4 5 := fun t => c2238 h _x11 h5 h0 h6 _x15 t
  exact c745 h _x6 h2 h9 h10 h7 h8
theorem c8141 (_x16 : ¬ p 2 5) (_x18 : p 2 7) (_x11 : p 1 5) (_x25 : ¬ p 4 7) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 0 1 := fun t => c8140 h t _x11 _x25 _x6 _x15
  have h2 : ¬ p 0 4 := fun t => c8136 h t _x11 _x25 _x6 _x15
  have h3 : p 3 7 := Classical.byContradiction (fun t => c8129 h t _x6 _x15)
  have h4 : p 0 3 := Classical.byContradiction (fun t => c8100 h t _x6 _x15)
  have h5 : ¬ p 0 2 := fun t => c5541 h h4 t
  have h6 : p 4 6 := Classical.byContradiction (fun t => c1903 h _x6 h5 _x16 h0 _x25 t)
  have h7 : p 1 2 := Classical.byContradiction (fun t => c799 h h2 h1 t _x16 h0 _x25)
  have h8 : p 1 4 := Classical.byContradiction (fun t => c815 h h5 h1 t _x25 h0 _x16)
  have h9 : ¬ p 3 5 := fun t => c2252 h _x11 h8 _x15 _x18 h3 t
  have h10 : ¬ p 3 6 := fun t => c2300 h h8 h7 _x18 h3 t h6
  exact c2011 h _x6 h2 _x25 h0 h9 h10
theorem c8142 (_x20 : ¬ p 3 5) (_x18 : p 2 7) (_x11 : p 1 5) (_x25 : ¬ p 4 7) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 2 5 := Classical.byContradiction (fun t => c8141 h t _x18 _x11 _x25 _x6 _x15)
  have h2 : ¬ p 0 1 := fun t => c8140 h t _x11 _x25 _x6 _x15
  have h3 : ¬ p 0 4 := fun t => c8136 h t _x11 _x25 _x6 _x15
  have h4 : p 3 7 := Classical.byContradiction (fun t => c8129 h t _x6 _x15)
  have h5 : p 2 6 := Classical.byContradiction (fun t => c7940 h t _x6 _x15)
  have h6 : p 3 6 := Classical.byContradiction (fun t => c2011 h _x6 h3 _x25 h0 _x20 t)
  have h7 : p 1 3 := Classical.byContradiction (fun t => c1183 h h3 h2 t _x20 h0 _x25)
  have h8 : ¬ p 4 5 := fun t => c2118 h _x11 h7 h6 h5 _x15 t
  have h9 : ¬ p 1 7 := fun t => c2398 h t _x11 h1 h5 h6 h4
  have h10 : ¬ p 5 6 := fun t => c2394 h _x11 h7 h4 _x18 h5 t
  exact c1457 h _x6 h2 h9 _x25 h8 h10
theorem c8143 (_x18 : p 2 7) (_x11 : p 1 5) (_x25 : ¬ p 4 7) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 0 1 := fun t => c8140 h t _x11 _x25 _x6 _x15
  have h2 : p 3 7 := Classical.byContradiction (fun t => c8129 h t _x6 _x15)
  have h3 : p 2 6 := Classical.byContradiction (fun t => c7940 h t _x6 _x15)
  have h4 : p 3 5 := Classical.byContradiction (fun t => c8142 h t _x18 _x11 _x25 _x6 _x15)
  have h5 : p 1 3 := Classical.byContradiction (fun t => c7670 h t _x15 h4 _x6)
  have h6 : ¬ p 1 4 := fun t => c2252 h _x11 t _x15 _x18 h2 h4
  have h7 : ¬ p 5 6 := fun t => c2394 h _x11 h5 h2 _x18 h3 t
  exact c1443 h _x6 h1 h6 _x25 h0 h7
theorem c8144 (_x26 : ¬ p 5 6) (_x9 : p 1 3) (_x20 : p 3 5) (_x18 : ¬ p 2 7) (_x1 : ¬ p 0 1) (_x4 : ¬ p 0 4) (_x25 : ¬ p 4 7) (_x2 : ¬ p 0 2) (_x17 : p 2 6) (_x6 : ¬ p 0 6) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 1 4 := Classical.byContradiction (fun t => c1443 h _x6 _x1 t _x25 h0 _x26)
  have h2 : p 2 5 := Classical.byContradiction (fun t => c1935 h _x6 _x4 _x25 _x18 t _x26)
  have h3 : p 4 6 := Classical.byContradiction (fun t => c1919 h _x4 _x2 _x18 h0 _x26 t)
  exact c2112 h h1 _x9 _x20 h2 _x17 h3
theorem c8145 (_x20 : p 3 5) (_x11 : p 1 5) (_x25 : ¬ p 4 7) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 2 7 := fun t => c8143 h t _x11 _x25 _x6 _x15
  have h2 : ¬ p 0 1 := fun t => c8140 h t _x11 _x25 _x6 _x15
  have h3 : ¬ p 0 4 := fun t => c8136 h t _x11 _x25 _x6 _x15
  have h4 : p 3 7 := Classical.byContradiction (fun t => c8129 h t _x6 _x15)
  have h5 : p 0 3 := Classical.byContradiction (fun t => c8100 h t _x6 _x15)
  have h6 : ¬ p 0 2 := fun t => c5541 h h5 t
  have h7 : p 2 6 := Classical.byContradiction (fun t => c7940 h t _x6 _x15)
  have h8 : p 1 3 := Classical.byContradiction (fun t => c7670 h t _x15 _x20 _x6)
  have h9 : p 5 6 := Classical.byContradiction (fun t => c8144 h t h8 _x20 h1 h2 h3 _x25 h6 h7 _x6)
  have h10 : ¬ p 1 4 := fun t => c2116 h t h8 _x20 h9 h7 _x15
  have h11 : p 1 6 := Classical.byContradiction (fun t => c8089 h t h6 h4 _x25 h10 h9 h3 h8 h7 _x6)
  have h12 : p 4 5 := Classical.byContradiction (fun t => c811 h h6 h2 h10 t h0 h1)
  exact c2114 h h11 h8 _x20 h12 _x15 h7
theorem c8146 (_x11 : p 1 5) (_x25 : ¬ p 4 7) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 0 3 := Classical.byContradiction (fun t => c8100 h t _x6 _x15)
  have h2 : ¬ p 0 2 := fun t => c5541 h h1 t
  have h3 : p 2 6 := Classical.byContradiction (fun t => c7940 h t _x6 _x15)
  have h4 : ¬ p 0 4 := fun t => c8136 h t _x11 _x25 _x6 _x15
  have h5 : ¬ p 0 1 := fun t => c8140 h t _x11 _x25 _x6 _x15
  have h6 : ¬ p 2 7 := fun t => c8143 h t _x11 _x25 _x6 _x15
  have h7 : ¬ p 3 5 := fun t => c8145 h t _x11 _x25 _x6 _x15
  have h8 : p 3 6 := Classical.byContradiction (fun t => c2011 h _x6 h4 _x25 h0 h7 t)
  have h9 : p 1 3 := Classical.byContradiction (fun t => c1183 h h4 h5 t h7 h0 _x25)
  have h10 : p 3 4 := Classical.byContradiction (fun t => c1677 h h4 h2 h6 h0 h7 t)
  have h11 : ¬ p 4 5 := fun t => c2118 h _x11 h9 h8 h3 _x15 t
  have h12 : ¬ p 5 6 := fun t => c2104 h _x11 h9 h10 _x15 h3 t
  exact c1913 h _x6 h2 h6 _x25 h11 h12
theorem c8147 (_x20 : ¬ p 3 5) (_x18 : ¬ p 2 7) (_x1 : ¬ p 0 1) (_x25 : ¬ p 4 7) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 1 5 := fun t => c8146 h t _x25 _x6 _x15
  have h2 : p 0 3 := Classical.byContradiction (fun t => c8100 h t _x6 _x15)
  have h3 : ¬ p 0 2 := fun t => c5541 h h2 t
  have h4 : p 4 5 := Classical.byContradiction (fun t => c823 h h3 _x1 h1 t _x25 _x18)
  have h5 : p 1 6 := Classical.byContradiction (fun t => c1027 h _x6 h3 _x18 h0 h1 t)
  have h6 : p 4 6 := Classical.byContradiction (fun t => c1447 h _x6 _x1 h1 h0 _x25 t)
  have h7 : p 2 6 := Classical.byContradiction (fun t => c7940 h t _x6 _x15)
  have h8 : p 3 6 := Classical.byContradiction (fun t => c1845 h _x6 h3 _x18 h0 _x20 t)
  have h9 : p 1 3 := Classical.byContradiction (fun t => c499 h h3 _x1 t _x20 h0 _x18)
  have h10 : ¬ p 0 5 := fun t => c1590 h t h2 h8 h7 _x15 h4
  have h11 : ¬ p 0 4 := fun t => c212 h t h2 h9 h5 h7 _x15
  have h12 : p 1 2 := Classical.byContradiction (fun t => c899 h h10 h11 _x25 _x18 t h1)
  have h13 : p 2 5 := Classical.byContradiction (fun t => c819 h h11 _x1 h1 t _x18 _x25)
  exact c2072 h h9 h12 h13 h4 h6 h8
theorem c8148 (_x18 : ¬ p 2 7) (_x1 : ¬ p 0 1) (_x25 : ¬ p 4 7) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 1 5 := fun t => c8146 h t _x25 _x6 _x15
  have h2 : p 0 3 := Classical.byContradiction (fun t => c8100 h t _x6 _x15)
  have h3 : ¬ p 0 2 := fun t => c5541 h h2 t
  have h4 : p 2 6 := Classical.byContradiction (fun t => c7940 h t _x6 _x15)
  have h5 : p 1 6 := Classical.byContradiction (fun t => c1027 h _x6 h3 _x18 h0 h1 t)
  have h6 : p 4 5 := Classical.byContradiction (fun t => c823 h h3 _x1 h1 t _x25 _x18)
  have h7 : p 3 5 := Classical.byContradiction (fun t => c8147 h t _x18 _x1 _x25 _x6 _x15)
  have h8 : p 1 3 := Classical.byContradiction (fun t => c7670 h t _x15 h7 _x6)
  exact c2114 h h5 h8 h7 h6 _x15 h4
theorem c8149 (_x1 : ¬ p 0 1) (_x25 : ¬ p 4 7) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 1 5 := fun t => c8146 h t _x25 _x6 _x15
  have h2 : p 3 7 := Classical.byContradiction (fun t => c8129 h t _x6 _x15)
  have h3 : p 0 3 := Classical.byContradiction (fun t => c8100 h t _x6 _x15)
  have h4 : p 2 6 := Classical.byContradiction (fun t => c7940 h t _x6 _x15)
  have h5 : p 4 6 := Classical.byContradiction (fun t => c1447 h _x6 _x1 h1 h0 _x25 t)
  have h6 : p 2 7 := Classical.byContradiction (fun t => c8148 h t _x1 _x25 _x6 _x15)
  have h7 : ¬ p 0 4 := fun t => c1794 h t h3 h2 h6 h4 h5
  have h8 : p 1 6 := Classical.byContradiction (fun t => c1483 h _x6 h7 _x25 h0 h1 t)
  have h9 : ¬ p 1 3 := fun t => c2320 h h8 t h2 h6 _x15 h5
  have h10 : ¬ p 3 5 := fun t => c7670 h h9 _x15 t _x6
  exact c1183 h h7 _x1 h9 h10 h0 _x25
theorem c8150 (_x18 : p 2 7) (_x25 : ¬ p 4 7) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 0 1 := Classical.byContradiction (fun t => c8149 h t _x25 _x6 _x15)
  have h2 : ¬ p 1 5 := fun t => c8146 h t _x25 _x6 _x15
  have h3 : p 3 7 := Classical.byContradiction (fun t => c8129 h t _x6 _x15)
  have h4 : p 0 3 := Classical.byContradiction (fun t => c8100 h t _x6 _x15)
  have h5 : p 2 6 := Classical.byContradiction (fun t => c7940 h t _x6 _x15)
  have h6 : ¬ p 1 6 := fun t => c612 h h4 h1 t h5 _x18 h3
  have h7 : ¬ p 1 4 := fun t => c268 h h4 h1 t _x15 _x18 h3
  have h8 : p 0 4 := Classical.byContradiction (fun t => c1483 h _x6 t _x25 h0 h2 h6)
  have h9 : p 0 5 := Classical.byContradiction (fun t => c1499 h _x6 t h0 _x25 h7 h6)
  have h10 : p 3 5 := Classical.byContradiction (fun t => c8135 h _x18 t h1 h8 _x25 _x6 _x15)
  exact c1724 h h9 h8 _x15 _x18 h3 h10
theorem c8151 (_x25 : ¬ p 4 7) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 0 3 := Classical.byContradiction (fun t => c8100 h t _x6 _x15)
  have h2 : ¬ p 0 2 := fun t => c5541 h h1 t
  have h3 : p 2 6 := Classical.byContradiction (fun t => c7940 h t _x6 _x15)
  have h4 : ¬ p 1 5 := fun t => c8146 h t _x25 _x6 _x15
  have h5 : p 0 1 := Classical.byContradiction (fun t => c8149 h t _x25 _x6 _x15)
  have h6 : ¬ p 2 7 := fun t => c8150 h t _x25 _x6 _x15
  have h7 : p 1 6 := Classical.byContradiction (fun t => c1027 h _x6 h2 h6 h0 h4 t)
  have h8 : ¬ p 3 4 := fun t => c160 h h1 h5 h7 h3 _x15 t
  have h9 : p 3 6 := Classical.byContradiction (fun t => c1773 h _x6 h2 h6 _x25 h8 t)
  have h10 : ¬ p 1 4 := fun t => c148 h h1 h5 t _x15 h3 h9
  have h11 : p 0 4 := Classical.byContradiction (fun t => c875 h t h2 h6 h0 h4 h10)
  have h12 : p 2 3 := Classical.byContradiction (fun t => c2255 h h4 h10 h8 t h6 h0)
  exact c162 h h11 h5 h7 h9 h12 _x15
theorem c8152 (_x12 : p 1 6) (_x1 : p 0 1) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : p 4 7 := Classical.byContradiction (fun t => c8151 h t _x6 _x15)
  have h1 : p 0 3 := Classical.byContradiction (fun t => c8100 h t _x6 _x15)
  have h2 : p 3 7 := Classical.byContradiction (fun t => c8129 h t _x6 _x15)
  have h3 : ¬ p 1 2 := fun t => c248 h h1 _x1 t _x15 h0 h2
  have h4 : ¬ p 0 2 := fun t => c5541 h h1 t
  have h5 : p 2 6 := Classical.byContradiction (fun t => c7940 h t _x6 _x15)
  have h6 : ¬ p 4 6 := fun t => c1312 h h1 _x1 _x12 t h0 h2
  have h7 : ¬ p 1 3 := fun t => c2324 h _x12 t h2 h0 _x15 h5
  have h8 : ¬ p 3 4 := fun t => c160 h h1 _x1 _x12 h5 _x15 t
  exact c169 h _x6 h4 h3 h7 h8 h6
theorem c8153 (_x19 : ¬ p 3 4) (_x1 : p 0 1) (_x11 : ¬ p 1 5) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 0 3 := Classical.byContradiction (fun t => c8100 h t _x6 _x15)
  have h2 : p 3 7 := Classical.byContradiction (fun t => c8129 h t _x6 _x15)
  have h3 : ¬ p 0 2 := fun t => c5541 h h1 t
  have h4 : ¬ p 1 6 := fun t => c8152 h t _x1 _x6 _x15
  have h5 : p 2 7 := Classical.byContradiction (fun t => c1027 h _x6 h3 t h0 _x11 h4)
  have h6 : ¬ p 1 4 := fun t => c268 h h1 _x1 t _x15 h5 h2
  have h7 : p 4 7 := Classical.byContradiction (fun t => c8151 h t _x6 _x15)
  have h8 : ¬ p 1 2 := fun t => c248 h h1 _x1 t _x15 h7 h2
  have h9 : p 2 6 := Classical.byContradiction (fun t => c7940 h t _x6 _x15)
  have h10 : p 2 3 := Classical.byContradiction (fun t => c185 h _x6 h3 t _x19 h6 h4)
  have h11 : p 3 6 := Classical.byContradiction (fun t => c173 h _x6 h3 h8 h6 _x19 t)
  have h12 : ¬ p 1 7 := fun t => c286 h h1 _x1 t h7 _x15 h10
  have h13 : ¬ p 0 7 := fun t => c1786 h t h1 h11 h9 _x15 h7
  have h14 : ¬ p 0 4 := fun t => c1788 h t h1 h11 h9 h5 h7
  have h15 : p 3 5 := Classical.byContradiction (fun t => c1273 h h13 h14 _x19 t _x11 h12)
  exact c7704 h h7 h13 h3 _x15 _x6 h15
theorem c8154 (_x1 : p 0 1) (_x11 : ¬ p 1 5) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 4 7 := Classical.byContradiction (fun t => c8151 h t _x6 _x15)
  have h2 : p 3 7 := Classical.byContradiction (fun t => c8129 h t _x6 _x15)
  have h3 : p 0 3 := Classical.byContradiction (fun t => c8100 h t _x6 _x15)
  have h4 : ¬ p 0 2 := fun t => c5541 h h3 t
  have h5 : p 2 6 := Classical.byContradiction (fun t => c7940 h t _x6 _x15)
  have h6 : ¬ p 1 2 := fun t => c248 h h3 _x1 t _x15 h1 h2
  have h7 : ¬ p 1 6 := fun t => c8152 h t _x1 _x6 _x15
  have h8 : p 2 7 := Classical.byContradiction (fun t => c1027 h _x6 h4 t h0 _x11 h7)
  have h9 : p 3 4 := Classical.byContradiction (fun t => c8153 h t _x1 _x11 _x6 _x15)
  have h10 : ¬ p 1 7 := fun t => c280 h h3 _x1 t h8 _x15 h9
  have h11 : p 5 6 := Classical.byContradiction (fun t => c1011 h _x6 h4 h6 h10 h0 t)
  have h12 : p 2 5 := Classical.byContradiction (fun t => c1015 h _x6 h4 t h0 h10 h7)
  have h13 : ¬ p 3 6 := fun t => c2622 h h8 h12 h11 t h9 h1
  have h14 : ¬ p 3 5 := fun t => c2638 h h8 h5 h11 t h9 h1
  exact c413 h _x6 h4 h6 _x11 h14 h13
theorem c8155 (_x20 : p 3 5) (_x8 : ¬ p 1 2) (_x18 : p 2 7) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : p 4 7 := Classical.byContradiction (fun t => c8151 h t _x6 _x15)
  have h1 : p 3 7 := Classical.byContradiction (fun t => c8129 h t _x6 _x15)
  have h2 : p 0 3 := Classical.byContradiction (fun t => c8100 h t _x6 _x15)
  have h3 : ¬ p 0 2 := fun t => c5541 h h2 t
  have h4 : p 2 6 := Classical.byContradiction (fun t => c7940 h t _x6 _x15)
  have h5 : p 1 3 := Classical.byContradiction (fun t => c7670 h t _x15 _x20 _x6)
  have h6 : ¬ p 5 6 := fun t => c2608 h h4 _x15 h0 h1 _x20 t
  have h7 : p 0 7 := Classical.byContradiction (fun t => c7704 h h0 t h3 _x15 _x6 _x20)
  exact c7817 h _x18 h7 h2 _x20 h6 h5 h3 _x8 _x6 _x15
theorem c8156 (_x8 : ¬ p 1 2) (_x19 : p 3 4) (_x12 : ¬ p 1 6) (_x18 : p 2 7) (_x11 : ¬ p 1 5) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 4 7 := Classical.byContradiction (fun t => c8151 h t _x6 _x15)
  have h2 : p 0 3 := Classical.byContradiction (fun t => c8100 h t _x6 _x15)
  have h3 : ¬ p 0 2 := fun t => c5541 h h2 t
  have h4 : p 2 6 := Classical.byContradiction (fun t => c7940 h t _x6 _x15)
  have h5 : ¬ p 3 5 := fun t => c8155 h t _x8 _x18 _x6 _x15
  have h6 : p 3 6 := Classical.byContradiction (fun t => c413 h _x6 h3 _x8 _x11 h5 t)
  have h7 : ¬ p 0 7 := fun t => c1786 h t h2 h6 h4 _x15 h1
  have h8 : p 5 6 := Classical.byContradiction (fun t => c1009 h h7 h3 _x8 _x12 t h0)
  have h9 : p 2 5 := Classical.byContradiction (fun t => c1045 h h7 _x6 _x12 _x8 t h0)
  exact c2622 h _x18 h9 h8 h6 _x19 h1
theorem c8157 (_x21 : p 3 6) (_x8 : p 1 2) (_x12 : ¬ p 1 6) (_x18 : p 2 7) (_x11 : ¬ p 1 5) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 4 7 := Classical.byContradiction (fun t => c8151 h t _x6 _x15)
  have h2 : p 0 3 := Classical.byContradiction (fun t => c8100 h t _x6 _x15)
  have h3 : ¬ p 3 5 := fun t => c7875 h h1 h2 t _x8 _x6 _x15
  have h4 : p 2 6 := Classical.byContradiction (fun t => c7940 h t _x6 _x15)
  have h5 : ¬ p 0 7 := fun t => c1786 h t h2 _x21 h4 _x15 h1
  have h6 : ¬ p 0 4 := fun t => c1788 h t h2 _x21 h4 _x18 h1
  have h7 : p 1 3 := Classical.byContradiction (fun t => c1429 h h5 _x6 _x12 t h3 h0)
  have h8 : p 4 6 := Classical.byContradiction (fun t => c1473 h h5 h6 t _x12 _x11 h0)
  exact c2304 h h7 _x8 _x18 h1 h8 _x21
theorem c8158 (_x19 : p 3 4) (_x12 : ¬ p 1 6) (_x18 : p 2 7) (_x11 : ¬ p 1 5) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 0 1 := fun t => c8154 h t _x11 _x6 _x15
  have h2 : p 4 7 := Classical.byContradiction (fun t => c8151 h t _x6 _x15)
  have h3 : p 0 3 := Classical.byContradiction (fun t => c8100 h t _x6 _x15)
  have h4 : p 1 2 := Classical.byContradiction (fun t => c8156 h t _x19 _x12 _x18 _x11 _x6 _x15)
  have h5 : ¬ p 3 5 := fun t => c7875 h h2 h3 t h4 _x6 _x15
  have h6 : ¬ p 3 6 := fun t => c8157 h t h4 _x12 _x18 _x11 _x6 _x15
  have h7 : p 0 7 := Classical.byContradiction (fun t => c1377 h t h1 _x12 h6 h5 h0)
  have h8 : p 1 7 := Classical.byContradiction (fun t => c1389 h _x6 h1 t h0 h5 h6)
  exact c344 h h7 h3 _x19 _x15 h4 h8
theorem c8159 (_x8 : p 1 2) (_x12 : ¬ p 1 6) (_x18 : p 2 7) (_x11 : ¬ p 1 5) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 3 4 := fun t => c8158 h t _x12 _x18 _x11 _x6 _x15
  have h2 : ¬ p 0 1 := fun t => c8154 h t _x11 _x6 _x15
  have h3 : p 4 7 := Classical.byContradiction (fun t => c8151 h t _x6 _x15)
  have h4 : p 0 3 := Classical.byContradiction (fun t => c8100 h t _x6 _x15)
  have h5 : ¬ p 0 2 := fun t => c5541 h h4 t
  have h6 : ¬ p 3 5 := fun t => c7875 h h3 h4 t _x8 _x6 _x15
  have h7 : ¬ p 3 6 := fun t => c8157 h t _x8 _x12 _x18 _x11 _x6 _x15
  have h8 : p 2 3 := Classical.byContradiction (fun t => c425 h _x6 h5 t h6 _x11 _x12)
  have h9 : p 0 4 := Classical.byContradiction (fun t => c1153 h _x6 t h1 h6 _x11 _x12)
  have h10 : p 1 7 := Classical.byContradiction (fun t => c1389 h _x6 h2 t h0 h6 h7)
  exact c336 h h9 h4 h8 _x8 h10 h3
theorem c8160 (_x12 : ¬ p 1 6) (_x18 : p 2 7) (_x11 : ¬ p 1 5) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : p 4 7 := Classical.byContradiction (fun t => c8151 h t _x6 _x15)
  have h1 : p 0 3 := Classical.byContradiction (fun t => c8100 h t _x6 _x15)
  have h2 : ¬ p 0 2 := fun t => c5541 h h1 t
  have h3 : p 2 6 := Classical.byContradiction (fun t => c7940 h t _x6 _x15)
  have h4 : ¬ p 3 4 := fun t => c8158 h t _x12 _x18 _x11 _x6 _x15
  have h5 : ¬ p 1 2 := fun t => c8159 h t _x12 _x18 _x11 _x6 _x15
  have h6 : ¬ p 3 5 := fun t => c8155 h t h5 _x18 _x6 _x15
  have h7 : p 0 4 := Classical.byContradiction (fun t => c57 h t h2 h5 _x11 h6 h4)
  have h8 : p 3 6 := Classical.byContradiction (fun t => c413 h _x6 h2 h5 _x11 h6 t)
  exact c1788 h h7 h1 h8 h3 _x18 h0
theorem c8161 (_x8 : ¬ p 1 2) (_x9 : ¬ p 1 3) (_x11 : ¬ p 1 5) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 3 5 := fun t => c7670 h _x9 _x15 t _x6
  have h2 : p 4 7 := Classical.byContradiction (fun t => c8151 h t _x6 _x15)
  have h3 : p 0 3 := Classical.byContradiction (fun t => c8100 h t _x6 _x15)
  have h4 : ¬ p 0 2 := fun t => c5541 h h3 t
  have h5 : p 2 6 := Classical.byContradiction (fun t => c7940 h t _x6 _x15)
  have h6 : p 0 7 := Classical.byContradiction (fun t => c529 h t h4 _x8 _x9 h1 h0)
  have h7 : p 3 6 := Classical.byContradiction (fun t => c413 h _x6 h4 _x8 _x11 h1 t)
  exact c1786 h h6 h3 h7 h5 _x15 h2
theorem c8162 (_x12 : p 1 6) (_x11 : ¬ p 1 5) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 0 1 := fun t => c8154 h t _x11 _x6 _x15
  have h2 : p 4 7 := Classical.byContradiction (fun t => c8151 h t _x6 _x15)
  have h3 : p 3 7 := Classical.byContradiction (fun t => c8129 h t _x6 _x15)
  have h4 : p 0 3 := Classical.byContradiction (fun t => c8100 h t _x6 _x15)
  have h5 : ¬ p 0 2 := fun t => c5541 h h4 t
  have h6 : p 2 6 := Classical.byContradiction (fun t => c7940 h t _x6 _x15)
  have h7 : ¬ p 1 3 := fun t => c2324 h _x12 t h3 h2 _x15 h6
  have h8 : ¬ p 3 5 := fun t => c7670 h h7 _x15 t _x6
  have h9 : p 1 2 := Classical.byContradiction (fun t => c8161 h t h7 _x11 _x6 _x15)
  have h10 : ¬ p 3 6 := fun t => c2288 h _x12 h9 _x15 h2 h3 t
  have h11 : p 1 7 := Classical.byContradiction (fun t => c1389 h _x6 h1 t h0 h8 h10)
  have h12 : p 2 5 := Classical.byContradiction (fun t => c429 h _x6 h5 t _x11 h7 h10)
  have h13 : ¬ p 0 4 := fun t => c346 h t h4 h3 h11 h9 _x15
  have h14 : ¬ p 3 4 := fun t => c2344 h h11 _x12 h6 _x15 t h3
  have h15 : ¬ p 5 6 := fun t => c2494 h h11 _x12 t h12 _x15 h2
  exact c1089 h h13 h1 _x11 h15 h10 h14
theorem c8163 (_x11 : ¬ p 1 5) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 0 3 := Classical.byContradiction (fun t => c8100 h t _x6 _x15)
  have h2 : ¬ p 0 2 := fun t => c5541 h h1 t
  have h3 : ¬ p 1 6 := fun t => c8162 h t _x11 _x6 _x15
  have h4 : p 2 7 := Classical.byContradiction (fun t => c1027 h _x6 h2 t h0 _x11 h3)
  exact c8160 h h3 h4 _x11 _x6 _x15
theorem c8164 (_x21 : ¬ p 3 6) (_x5 : ¬ p 0 5) (_x8 : p 1 2) (_x12 : ¬ p 1 6) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 4 7 := Classical.byContradiction (fun t => c8151 h t _x6 _x15)
  have h2 : p 0 3 := Classical.byContradiction (fun t => c8100 h t _x6 _x15)
  have h3 : p 3 7 := Classical.byContradiction (fun t => c8129 h t _x6 _x15)
  have h4 : ¬ p 0 1 := fun t => c248 h h2 t _x8 _x15 h1 h3
  have h5 : p 1 5 := Classical.byContradiction (fun t => c8163 h t _x6 _x15)
  have h6 : ¬ p 3 5 := fun t => c2182 h h5 _x8 _x15 h1 h3 t
  have h7 : ¬ p 0 2 := fun t => c5541 h h2 t
  have h8 : p 2 6 := Classical.byContradiction (fun t => c7940 h t _x6 _x15)
  have h9 : p 2 5 := Classical.byContradiction (fun t => c403 h h7 h4 _x12 _x21 h6 t)
  have h10 : p 1 7 := Classical.byContradiction (fun t => c1389 h _x6 h4 t h0 h6 _x21)
  have h11 : ¬ p 1 3 := fun t => c2242 h h5 t h3 h1 _x15 h9
  have h12 : ¬ p 0 4 := fun t => c346 h t h2 h3 h10 _x8 _x15
  have h13 : ¬ p 4 6 := fun t => c2470 h h10 h5 h9 h8 t h1
  exact c1161 h _x5 h12 h13 _x12 h11 h6
theorem c8165 (_x8 : p 1 2) (_x18 : p 2 7) (_x12 : ¬ p 1 6) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 1 5 := Classical.byContradiction (fun t => c8163 h t _x6 _x15)
  have h2 : p 4 7 := Classical.byContradiction (fun t => c8151 h t _x6 _x15)
  have h3 : p 3 7 := Classical.byContradiction (fun t => c8129 h t _x6 _x15)
  have h4 : p 0 3 := Classical.byContradiction (fun t => c8100 h t _x6 _x15)
  have h5 : p 2 6 := Classical.byContradiction (fun t => c7940 h t _x6 _x15)
  have h6 : ¬ p 0 5 := fun t => c588 h t h4 h3 _x18 _x8 h1
  have h7 : p 3 6 := Classical.byContradiction (fun t => c8164 h t h6 _x8 _x12 _x6 _x15)
  have h8 : ¬ p 0 7 := fun t => c1786 h t h4 h7 h5 _x15 h2
  have h9 : ¬ p 1 4 := fun t => c2292 h t _x8 h5 h7 h3 h2
  have h10 : ¬ p 0 4 := fun t => c1788 h t h4 h7 h5 _x18 h2
  have h11 : ¬ p 5 6 := fun t => c2372 h h1 _x8 _x18 h3 h7 t
  exact c1465 h h8 h10 h9 _x12 h11 h0
theorem c8166 (_x7 : ¬ p 0 7) (_x18 : p 2 7) (_x12 : ¬ p 1 6) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 1 2 := fun t => c8165 h t _x18 _x12 _x6 _x15
  have h2 : ¬ p 3 5 := fun t => c8155 h t h1 _x18 _x6 _x15
  have h3 : p 1 5 := Classical.byContradiction (fun t => c8163 h t _x6 _x15)
  have h4 : p 4 7 := Classical.byContradiction (fun t => c8151 h t _x6 _x15)
  have h5 : p 3 7 := Classical.byContradiction (fun t => c8129 h t _x6 _x15)
  have h6 : p 1 3 := Classical.byContradiction (fun t => c1429 h _x7 _x6 _x12 t h2 h0)
  have h7 : p 2 5 := Classical.byContradiction (fun t => c1045 h _x7 _x6 _x12 h1 t h0)
  exact c2242 h h3 h6 h5 h4 _x15 h7
theorem c8167 (_x18 : p 2 7) (_x12 : ¬ p 1 6) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : p 1 5 := Classical.byContradiction (fun t => c8163 h t _x6 _x15)
  have h1 : p 4 7 := Classical.byContradiction (fun t => c8151 h t _x6 _x15)
  have h2 : p 3 7 := Classical.byContradiction (fun t => c8129 h t _x6 _x15)
  have h3 : p 0 3 := Classical.byContradiction (fun t => c8100 h t _x6 _x15)
  have h4 : ¬ p 0 2 := fun t => c5541 h h3 t
  have h5 : p 2 6 := Classical.byContradiction (fun t => c7940 h t _x6 _x15)
  have h6 : ¬ p 1 2 := fun t => c8165 h t _x18 _x12 _x6 _x15
  have h7 : ¬ p 3 5 := fun t => c8155 h t h6 _x18 _x6 _x15
  have h8 : p 0 7 := Classical.byContradiction (fun t => c8166 h t _x18 _x12 _x6 _x15)
  have h9 : ¬ p 3 6 := fun t => c1786 h h8 h3 t h5 _x15 h1
  have h10 : p 0 5 := Classical.byContradiction (fun t => c417 h t h4 h6 _x12 h9 h7)
  have h11 : ¬ p 5 6 := fun t => c1866 h h10 h3 h2 _x18 h5 t
  have h12 : ¬ p 4 5 := fun t => c1710 h h10 h3 h2 _x18 _x15 t
  have h13 : ¬ p 1 4 := fun t => c1258 h h10 h3 h2 h1 t h0
  exact c721 h _x6 h4 h6 h13 h12 h11
theorem c8168 (_x8 : ¬ p 1 2) (_x12 : ¬ p 1 6) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 2 7 := fun t => c8167 h t _x12 _x6 _x15
  have h2 : p 1 5 := Classical.byContradiction (fun t => c8163 h t _x6 _x15)
  have h3 : p 4 7 := Classical.byContradiction (fun t => c8151 h t _x6 _x15)
  have h4 : p 3 7 := Classical.byContradiction (fun t => c8129 h t _x6 _x15)
  have h5 : p 0 3 := Classical.byContradiction (fun t => c8100 h t _x6 _x15)
  have h6 : ¬ p 0 2 := fun t => c5541 h h5 t
  have h7 : p 2 6 := Classical.byContradiction (fun t => c7940 h t _x6 _x15)
  have h8 : p 0 5 := Classical.byContradiction (fun t => c1043 h _x6 t h0 h1 _x8 _x12)
  have h9 : ¬ p 2 5 := fun t => c1714 h h8 h5 h4 h3 _x15 t
  have h10 : ¬ p 1 4 := fun t => c1258 h h8 h5 h4 h3 t h2
  have h11 : p 0 7 := Classical.byContradiction (fun t => c1045 h t _x6 _x12 _x8 h9 h0)
  have h12 : p 1 7 := Classical.byContradiction (fun t => c1015 h _x6 h6 h9 h0 t _x12)
  have h13 : p 4 5 := Classical.byContradiction (fun t => c745 h _x6 h6 h9 t h10 _x12)
  have h14 : ¬ p 3 6 := fun t => c1786 h h11 h5 t h7 _x15 h3
  have h15 : ¬ p 5 6 := fun t => c1950 h h11 h8 t h7 _x15 h3
  have h16 : ¬ p 1 3 := fun t => c7750 h h4 h12 h1 h13 h5 t h2 h14 _x6 _x15
  exact c2375 h h16 _x8 h1 h0 h15 h14
theorem c8169 (_x12 : ¬ p 1 6) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 1 5 := Classical.byContradiction (fun t => c8163 h t _x6 _x15)
  have h2 : p 4 7 := Classical.byContradiction (fun t => c8151 h t _x6 _x15)
  have h3 : p 3 7 := Classical.byContradiction (fun t => c8129 h t _x6 _x15)
  have h4 : p 0 3 := Classical.byContradiction (fun t => c8100 h t _x6 _x15)
  have h5 : ¬ p 0 2 := fun t => c5541 h h4 t
  have h6 : p 2 6 := Classical.byContradiction (fun t => c7940 h t _x6 _x15)
  have h7 : ¬ p 2 7 := fun t => c8167 h t _x12 _x6 _x15
  have h8 : p 1 2 := Classical.byContradiction (fun t => c8168 h t _x12 _x6 _x15)
  have h9 : ¬ p 3 5 := fun t => c2182 h h1 h8 _x15 h2 h3 t
  have h10 : ¬ p 0 1 := fun t => c248 h h4 t h8 _x15 h2 h3
  have h11 : p 3 6 := Classical.byContradiction (fun t => c1845 h _x6 h5 h7 h0 h9 t)
  have h12 : p 1 3 := Classical.byContradiction (fun t => c499 h h5 h10 t h9 h0 h7)
  have h13 : ¬ p 0 7 := fun t => c1786 h t h4 h11 h6 _x15 h2
  have h14 : ¬ p 2 5 := fun t => c2242 h h1 h12 h3 h2 _x15 t
  have h15 : ¬ p 4 5 := fun t => c2118 h h1 h12 h11 h6 _x15 t
  have h16 : ¬ p 4 6 := fun t => c2296 h h12 h8 h6 t h2 h3
  exact c1963 h h13 _x6 h16 h15 h14 h7
theorem c8170 (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 2 6 := Classical.byContradiction (fun t => c7940 h t _x6 _x15)
  have h2 : p 0 3 := Classical.byContradiction (fun t => c8100 h t _x6 _x15)
  have h3 : ¬ p 0 2 := fun t => c5541 h h2 t
  have h4 : p 3 7 := Classical.byContradiction (fun t => c8129 h t _x6 _x15)
  have h5 : p 4 7 := Classical.byContradiction (fun t => c8151 h t _x6 _x15)
  have h6 : p 1 5 := Classical.byContradiction (fun t => c8163 h t _x6 _x15)
  have h7 : p 1 6 := Classical.byContradiction (fun t => c8169 h t _x6 _x15)
  have h8 : ¬ p 1 3 := fun t => c2324 h h7 t h4 h5 _x15 h1
  have h9 : ¬ p 0 1 := fun t => c8152 h h7 t _x6 _x15
  have h10 : ¬ p 3 5 := fun t => c7670 h h8 _x15 t _x6
  have h11 : p 2 7 := Classical.byContradiction (fun t => c499 h h3 h9 h8 h10 h0 t)
  have h12 : ¬ p 4 5 := fun t => c2476 h h7 h6 t h5 h11 h1
  have h13 : p 4 6 := Classical.byContradiction (fun t => c1061 h _x6 h9 h8 h10 h12 t)
  have h14 : ¬ p 0 4 := fun t => c1794 h t h2 h4 h11 h1 h13
  have h15 : ¬ p 2 5 := fun t => c2472 h h7 h6 t h11 h5 h13
  have h16 : p 1 2 := Classical.byContradiction (fun t => c51 h h14 h3 t h8 h10 h12)
  have h17 : p 3 4 := Classical.byContradiction (fun t => c19 h h3 h9 h8 t h12 h15)
  exact c2298 h h7 h16 h11 h4 h17 h13
theorem c8171 (_x8 : p 1 2) (_x3 : p 0 3) (_x25 : p 4 7) (_x18 : p 2 7) (_x12 : p 1 6) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h2 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h3 : ¬ p 0 4 := fun t => c972 h h2 t _x25 _x18 _x8 _x12
  have h4 : ¬ p 0 7 := fun t => c974 h t h2 _x12 _x8 _x15 _x25
  have h5 : ¬ p 3 7 := fun t => c660 h h2 _x3 t _x18 _x8 _x12
  have h6 : ¬ p 3 4 := fun t => c224 h h2 _x3 t _x15 _x8 _x12
  have h7 : p 2 5 := Classical.byContradiction (fun t => c1665 h h3 h1 t h0 h5 h6)
  have h8 : ¬ p 2 3 := fun t => c458 h h2 _x3 t h7 _x11 _x12
  have h9 : ¬ p 4 6 := fun t => c2472 h _x12 _x11 h7 _x18 _x25 t
  have h10 : p 4 5 := Classical.byContradiction (fun t => c1633 h h4 h1 h8 h6 t h0)
  have h11 : p 2 6 := Classical.byContradiction (fun t => c1805 h h4 h3 h9 t h8 h5)
  exact c2476 h _x12 _x11 h10 _x25 _x18 h11
theorem c8172 (_x16 : p 2 5) (_x23 : ¬ p 4 5) (_x19 : ¬ p 3 4) (_x3 : p 0 3) (_x18 : p 2 7) (_x12 : p 1 6) (_x11 : p 1 5) (_x6 : p 0 6) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h2 : ¬ p 0 7 := fun t => c1048 h t _x6 _x12 _x11 _x16 _x18
  have h3 : ¬ p 2 3 := fun t => c458 h _x6 _x3 t _x16 _x11 _x12
  exact c1633 h h2 h1 h3 _x19 _x23 h0
theorem c8173 (_x17 : p 2 6) (_x3 : p 0 3) (_x25 : p 4 7) (_x18 : p 2 7) (_x12 : p 1 6) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 1 2 := fun t => c8171 h t _x3 _x25 _x18 _x12 _x11 _x15
  have h2 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h3 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h4 : ¬ p 3 7 := fun t => c1796 h h3 _x3 t _x25 _x15 _x17
  have h5 : ¬ p 3 4 := fun t => c1784 h h3 _x3 t _x25 _x18 _x17
  have h6 : ¬ p 4 5 := fun t => c2476 h _x12 _x11 t _x25 _x18 _x17
  have h7 : ¬ p 2 5 := fun t => c8172 h t h6 h5 _x3 _x18 _x12 _x11 h3
  have h8 : p 0 4 := Classical.byContradiction (fun t => c1665 h t h2 h7 h0 h4 h5)
  have h9 : p 1 4 := Classical.byContradiction (fun t => c2193 h t h1 h7 h0 h4 h5)
  have h10 : p 0 7 := Classical.byContradiction (fun t => c1661 h t h2 h7 h6 h5 h4)
  exact c958 h h10 h8 h9 _x12 _x17 _x18
theorem c8174 (_x7 : p 0 7) (_x19 : ¬ p 3 4) (_x16 : ¬ p 2 5) (_x23 : ¬ p 4 5) (_x17 : ¬ p 2 6) (_x8 : ¬ p 1 2) (_x3 : p 0 3) (_x18 : p 2 7) (_x12 : p 1 6) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h2 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h3 : ¬ p 1 4 := fun t => c976 h _x7 h2 _x12 t _x15 _x18
  have h4 : p 3 7 := Classical.byContradiction (fun t => c2193 h h3 _x8 _x16 h0 t _x19)
  have h5 : ¬ p 3 5 := fun t => c1432 h _x7 h2 _x12 _x11 t h4
  have h6 : ¬ p 4 6 := fun t => c1792 h h2 _x3 h4 _x18 _x15 t
  have h7 : p 5 6 := Classical.byContradiction (fun t => c2085 h h3 _x8 _x17 t h5 _x19)
  have h8 : p 3 6 := Classical.byContradiction (fun t => c2079 h h3 _x8 _x17 t h5 _x23)
  have h9 : p 0 5 := Classical.byContradiction (fun t => c53 h t h1 _x8 h3 _x19 h5)
  have h10 : p 0 1 := Classical.byContradiction (fun t => c31 h h1 t h3 _x19 h5 _x16)
  have h11 : p 1 7 := Classical.byContradiction (fun t => c2433 h t _x8 _x17 h6 _x23 h0)
  exact c1388 h h9 h10 h11 h4 h8 h7
theorem c8175 (_x19 : ¬ p 3 4) (_x16 : ¬ p 2 5) (_x23 : ¬ p 4 5) (_x3 : p 0 3) (_x25 : p 4 7) (_x18 : p 2 7) (_x12 : p 1 6) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 2 6 := fun t => c8173 h t _x3 _x25 _x18 _x12 _x11 _x15
  have h2 : ¬ p 1 2 := fun t => c8171 h t _x3 _x25 _x18 _x12 _x11 _x15
  have h3 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h4 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h5 : ¬ p 0 7 := fun t => c8174 h t _x19 _x16 _x23 h1 h2 _x3 _x18 _x12 _x11 _x15
  have h6 : p 3 7 := Classical.byContradiction (fun t => c1661 h h5 h3 _x16 _x23 _x19 t)
  have h7 : p 1 4 := Classical.byContradiction (fun t => c841 h h5 h3 h2 t _x23 h0)
  exact c1340 h h4 _x3 h6 _x25 h7 _x12
theorem c8176 (_x19 : p 3 4) (_x23 : ¬ p 4 5) (_x3 : p 0 3) (_x25 : p 4 7) (_x18 : p 2 7) (_x12 : p 1 6) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 2 6 := fun t => c8173 h t _x3 _x25 _x18 _x12 _x11 _x15
  have h2 : ¬ p 1 2 := fun t => c8171 h t _x3 _x25 _x18 _x12 _x11 _x15
  have h3 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h4 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h5 : ¬ p 1 7 := fun t => c1328 h h4 _x3 _x19 _x25 t _x12
  have h6 : p 0 4 := Classical.byContradiction (fun t => c851 h t h3 h2 h5 h0 _x23)
  have h7 : p 4 6 := Classical.byContradiction (fun t => c2433 h h5 h2 h1 t _x23 h0)
  have h8 : ¬ p 3 5 := fun t => c1128 h h6 _x3 t _x11 _x12 h7
  have h9 : ¬ p 3 7 := fun t => c1792 h h4 _x3 t _x18 _x15 h7
  have h10 : ¬ p 0 5 := fun t => c1124 h t _x3 _x19 h7 _x12 _x11
  exact c537 h h10 h3 h2 h5 h9 h8
theorem c8177 (_x23 : ¬ p 4 5) (_x3 : p 0 3) (_x25 : p 4 7) (_x18 : p 2 7) (_x12 : p 1 6) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h1 : ¬ p 3 4 := fun t => c8176 h t _x23 _x3 _x25 _x18 _x12 _x11 _x15
  have h2 : ¬ p 2 5 := fun t => c8172 h t _x23 h1 _x3 _x18 _x12 _x11 h0
  exact c8175 h h1 h2 _x23 _x3 _x25 _x18 _x12 _x11 _x15
theorem c8178 (_x22 : ¬ p 3 7) (_x16 : ¬ p 2 5) (_x7 : ¬ p 0 7) (_x23 : p 4 5) (_x17 : ¬ p 2 6) (_x8 : ¬ p 1 2) (_x3 : p 0 3) (_x12 : p 1 6) (_x11 : p 1 5) (_x6 : p 0 6) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 3 4 := fun t => c1122 h _x6 _x3 t _x23 _x11 _x12
  have h2 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h3 : p 4 6 := Classical.byContradiction (fun t => c2625 h _x17 _x16 h0 _x22 h1 t)
  have h4 : p 0 4 := Classical.byContradiction (fun t => c1665 h t h2 _x16 h0 _x22 h1)
  have h5 : ¬ p 1 3 := fun t => c1110 h _x6 _x3 t _x11 _x23 h3
  have h6 : ¬ p 3 5 := fun t => c1128 h h4 _x3 t _x11 _x12 h3
  exact c529 h _x7 h2 _x8 h5 h6 h0
theorem c8179 (_x22 : p 3 7) (_x3 : p 0 3) (_x25 : p 4 7) (_x18 : p 2 7) (_x12 : p 1 6) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h2 : p 4 5 := Classical.byContradiction (fun t => c8177 h t _x3 _x25 _x18 _x12 _x11 _x15)
  have h3 : ¬ p 0 7 := fun t => c1504 h t h1 _x12 _x11 h2 _x25
  have h4 : ¬ p 1 4 := fun t => c1340 h h1 _x3 _x22 _x25 t _x12
  have h5 : ¬ p 5 6 := fun t => c1986 h h1 _x3 _x22 _x25 h2 t
  have h6 : ¬ p 4 6 := fun t => c1792 h h1 _x3 _x22 _x18 _x15 t
  have h7 : ¬ p 0 1 := fun t => c1208 h _x3 t _x11 h2 _x25 _x22
  exact c1441 h h3 h7 h4 h6 h5 h0
theorem c8180 (_x3 : p 0 3) (_x25 : p 4 7) (_x18 : p 2 7) (_x12 : p 1 6) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h1 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h2 : ¬ p 1 2 := fun t => c8171 h t _x3 _x25 _x18 _x12 _x11 _x15
  have h3 : ¬ p 2 6 := fun t => c8173 h t _x3 _x25 _x18 _x12 _x11 _x15
  have h4 : p 4 5 := Classical.byContradiction (fun t => c8177 h t _x3 _x25 _x18 _x12 _x11 _x15)
  have h5 : ¬ p 3 4 := fun t => c1122 h h0 _x3 t h4 _x11 _x12
  have h6 : ¬ p 0 7 := fun t => c1504 h t h0 _x12 _x11 h4 _x25
  have h7 : ¬ p 3 7 := fun t => c8179 h t _x3 _x25 _x18 _x12 _x11 _x15
  have h8 : p 4 6 := Classical.byContradiction (fun t => c1765 h h6 h1 h3 t h5 h7)
  have h9 : p 2 5 := Classical.byContradiction (fun t => c8178 h h7 t h6 h4 h3 h2 _x3 _x12 _x11 h0)
  exact c2472 h _x12 _x11 h9 _x18 _x25 h8
theorem c8181 (_x8 : ¬ p 1 2) (_x24 : ¬ p 4 6) (_x16 : p 2 5) (_x7 : ¬ p 0 7) (_x17 : ¬ p 2 6) (_x2 : ¬ p 0 2) (_x3 : ¬ p 0 3) (_x25 : p 4 7) (_x12 : p 1 6) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h2 : ¬ p 0 4 := fun t => c770 h h1 t _x15 _x16 _x11 _x12
  have h3 : p 1 3 := Classical.byContradiction (fun t => c207 h h2 _x3 t _x8 _x17 _x24)
  have h4 : p 1 7 := Classical.byContradiction (fun t => c967 h _x7 h2 _x24 _x17 _x8 t)
  have h5 : ¬ p 3 7 := fun t => c2242 h _x11 h3 t _x25 _x15 _x16
  have h6 : ¬ p 5 6 := fun t => c2494 h h4 _x12 t _x16 _x15 _x25
  exact c1839 h _x3 _x2 _x17 h6 h0 h5
theorem c8182 (_x16 : p 2 5) (_x23 : p 4 5) (_x25 : p 4 7) (_x18 : p 2 7) (_x12 : p 1 6) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h2 : ¬ p 0 7 := fun t => c1504 h t h1 _x12 _x11 _x23 _x25
  have h3 : ¬ p 2 6 := fun t => c2476 h _x12 _x11 _x23 _x25 _x18 t
  have h4 : ¬ p 0 2 := fun t => c738 h h1 t _x15 _x23 _x11 _x12
  have h5 : ¬ p 0 3 := fun t => c8180 h t _x25 _x18 _x12 _x11 _x15
  have h6 : ¬ p 0 4 := fun t => c770 h h1 t _x15 _x16 _x11 _x12
  have h7 : ¬ p 4 6 := fun t => c2472 h _x12 _x11 _x16 _x18 _x25 t
  have h8 : p 1 2 := Classical.byContradiction (fun t => c8181 h t h7 _x16 h2 h3 h4 h5 _x25 _x12 _x11 _x15)
  have h9 : ¬ p 5 6 := fun t => c2442 h _x12 h8 _x18 _x25 _x23 t
  have h10 : p 3 7 := Classical.byContradiction (fun t => c1991 h h6 h5 t h0 h9 h7)
  have h11 : p 2 3 := Classical.byContradiction (fun t => c1849 h h2 h5 t h3 h9 h0)
  exact c2170 h _x11 h8 h11 h10 _x25 _x23
theorem c8183 (_x23 : p 4 5) (_x25 : p 4 7) (_x18 : p 2 7) (_x12 : p 1 6) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 0 3 := fun t => c8180 h t _x25 _x18 _x12 _x11 _x15
  have h2 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h3 : ¬ p 0 2 := fun t => c738 h h2 t _x15 _x23 _x11 _x12
  have h4 : ¬ p 2 6 := fun t => c2476 h _x12 _x11 _x23 _x25 _x18 t
  have h5 : ¬ p 0 7 := fun t => c1504 h t h2 _x12 _x11 _x23 _x25
  have h6 : ¬ p 2 5 := fun t => c8182 h t _x23 _x25 _x18 _x12 _x11 _x15
  have h7 : p 3 6 := Classical.byContradiction (fun t => c1857 h h5 h1 t h4 h6 h0)
  have h8 : ¬ p 3 7 := fun t => c2548 h _x12 _x11 _x23 _x25 t h7
  have h9 : ¬ p 2 3 := fun t => c2158 h _x12 _x11 _x23 _x15 t h7
  have h10 : p 5 6 := Classical.byContradiction (fun t => c1839 h h1 h3 h4 t h0 h8)
  have h11 : ¬ p 1 2 := fun t => c2442 h _x12 t _x18 _x25 _x23 h10
  have h12 : ¬ p 1 7 := fun t => c2496 h t _x12 h10 _x23 _x15 _x18
  have h13 : p 0 1 := Classical.byContradiction (fun t => c487 h h1 t h11 h6 h0 h8)
  have h14 : p 1 3 := Classical.byContradiction (fun t => c565 h h5 h1 t h11 h6 h0)
  have h15 : p 0 5 := Classical.byContradiction (fun t => c575 h t h1 h9 h11 h12 h0)
  have h16 : p 4 6 := Classical.byContradiction (fun t => c7683 h t h7 h12 h11 h4 h10 h15 h5 h3 h14)
  exact c1066 h h15 h13 h14 h7 h16 _x23
theorem c8184 (_x24 : p 4 6) (_x22 : ¬ p 3 7) (_x8 : ¬ p 1 2) (_x17 : ¬ p 2 6) (_x16 : ¬ p 2 5) (_x23 : ¬ p 4 5) (_x3 : ¬ p 0 3) (_x25 : p 4 7) (_x18 : p 2 7) (_x12 : p 1 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 0 1 := Classical.byContradiction (fun t => c487 h _x3 t _x8 _x16 h0 _x22)
  have h2 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h3 : ¬ p 0 7 := fun t => c926 h t h1 _x12 _x24 _x15 _x18
  have h4 : ¬ p 0 2 := fun t => c928 h t h1 _x12 _x24 _x25 _x18
  have h5 : ¬ p 1 7 := fun t => c930 h h2 h1 t _x18 _x15 _x24
  have h6 : p 3 4 := Classical.byContradiction (fun t => c1661 h h3 h4 _x16 _x23 t _x22)
  have h7 : p 5 6 := Classical.byContradiction (fun t => c1839 h _x3 h4 _x17 t h0 _x22)
  have h8 : p 0 4 := Classical.byContradiction (fun t => c851 h t h4 _x8 h5 h0 _x23)
  have h9 : p 3 5 := Classical.byContradiction (fun t => c583 h h3 _x3 t _x16 _x8 h5)
  exact c1102 h h8 h1 _x12 h7 h9 h6
theorem c8185 (_x22 : ¬ p 3 7) (_x8 : ¬ p 1 2) (_x17 : ¬ p 2 6) (_x16 : ¬ p 2 5) (_x25 : p 4 7) (_x18 : p 2 7) (_x12 : p 1 6) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 4 5 := fun t => c8183 h t _x25 _x18 _x12 _x11 _x15
  have h2 : ¬ p 0 3 := fun t => c8180 h t _x25 _x18 _x12 _x11 _x15
  have h3 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h4 : p 0 1 := Classical.byContradiction (fun t => c487 h h2 t _x8 _x16 h0 _x22)
  have h5 : ¬ p 4 6 := fun t => c8184 h t _x22 _x8 _x17 _x16 h1 h2 _x25 _x18 _x12 _x15
  have h6 : p 3 4 := Classical.byContradiction (fun t => c2625 h _x17 _x16 h0 _x22 t h5)
  have h7 : p 1 7 := Classical.byContradiction (fun t => c2433 h t _x8 _x17 h5 h1 h0)
  have h8 : ¬ p 3 6 := fun t => c1318 h h3 h4 h7 _x25 h6 t
  have h9 : ¬ p 0 2 := fun t => c944 h h3 t _x15 _x25 h7 _x12
  have h10 : ¬ p 3 5 := fun t => c2276 h h7 _x11 t h6 _x15 _x18
  exact c7744 h h2 _x18 h9 h10 _x11 h8 h5 _x8 _x17 _x15
theorem c8186 (_x24 : ¬ p 4 6) (_x8 : ¬ p 1 2) (_x17 : ¬ p 2 6) (_x16 : ¬ p 2 5) (_x25 : p 4 7) (_x18 : p 2 7) (_x12 : p 1 6) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 3 7 := Classical.byContradiction (fun t => c8185 h t _x8 _x17 _x16 _x25 _x18 _x12 _x11 _x15)
  have h2 : ¬ p 4 5 := fun t => c8183 h t _x25 _x18 _x12 _x11 _x15
  have h3 : ¬ p 0 3 := fun t => c8180 h t _x25 _x18 _x12 _x11 _x15
  have h4 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h5 : p 1 7 := Classical.byContradiction (fun t => c2433 h t _x8 _x17 _x24 h2 h0)
  have h6 : ¬ p 0 4 := fun t => c964 h h4 t _x15 _x18 h5 _x12
  have h7 : p 3 5 := Classical.byContradiction (fun t => c1583 h h6 h3 t _x16 _x17 _x24)
  have h8 : p 0 7 := Classical.byContradiction (fun t => c1929 h t h6 _x24 _x17 _x16 h0)
  exact c1432 h h8 h4 _x12 _x11 h7 h1
theorem c8187 (_x8 : ¬ p 1 2) (_x17 : ¬ p 2 6) (_x16 : ¬ p 2 5) (_x25 : p 4 7) (_x18 : p 2 7) (_x12 : p 1 6) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 4 5 := fun t => c8183 h t _x25 _x18 _x12 _x11 _x15
  have h2 : ¬ p 0 3 := fun t => c8180 h t _x25 _x18 _x12 _x11 _x15
  have h3 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h4 : p 3 7 := Classical.byContradiction (fun t => c8185 h t _x8 _x17 _x16 _x25 _x18 _x12 _x11 _x15)
  have h5 : p 4 6 := Classical.byContradiction (fun t => c8186 h t _x8 _x17 _x16 _x25 _x18 _x12 _x11 _x15)
  have h6 : ¬ p 3 5 := fun t => c2544 h _x12 _x11 t h4 _x25 h5
  have h7 : ¬ p 1 3 := fun t => c2320 h _x12 t h4 _x18 _x15 h5
  have h8 : p 0 7 := Classical.byContradiction (fun t => c565 h t h2 h7 _x8 _x16 h0)
  have h9 : p 0 4 := Classical.byContradiction (fun t => c87 h t h2 h7 _x8 _x16 h1)
  have h10 : ¬ p 1 4 := fun t => c976 h h8 h3 _x12 t _x15 _x18
  have h11 : ¬ p 3 6 := fun t => c1800 h h3 h9 _x15 _x18 h4 t
  exact c2079 h h10 _x8 _x17 h11 h6 h1
theorem c8188 (_x17 : ¬ p 2 6) (_x16 : ¬ p 2 5) (_x25 : p 4 7) (_x18 : p 2 7) (_x12 : p 1 6) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 4 5 := fun t => c8183 h t _x25 _x18 _x12 _x11 _x15
  have h2 : ¬ p 0 3 := fun t => c8180 h t _x25 _x18 _x12 _x11 _x15
  have h3 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h4 : p 1 2 := Classical.byContradiction (fun t => c8187 h t _x17 _x16 _x25 _x18 _x12 _x11 _x15)
  have h5 : ¬ p 0 4 := fun t => c972 h h3 t _x25 _x18 h4 _x12
  have h6 : ¬ p 0 7 := fun t => c974 h t h3 _x12 h4 _x15 _x25
  have h7 : p 3 6 := Classical.byContradiction (fun t => c1591 h h5 h2 t _x17 _x16 h1)
  have h8 : p 4 6 := Classical.byContradiction (fun t => c1929 h h6 h5 t _x17 _x16 h0)
  have h9 : ¬ p 3 4 := fun t => c2302 h _x12 h4 _x18 _x25 t h7
  have h10 : ¬ p 1 3 := fun t => c2304 h t h4 _x18 _x25 h8 h7
  have h11 : ¬ p 0 1 := fun t => c916 h h3 t h4 _x18 _x25 h8
  exact c1177 h h6 h11 h10 h9 h1 h0
theorem c8189 (_x21 : p 3 6) (_x24 : p 4 6) (_x8 : p 1 2) (_x23 : ¬ p 4 5) (_x25 : p 4 7) (_x18 : p 2 7) (_x12 : p 1 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h2 : ¬ p 0 1 := fun t => c916 h h1 t _x8 _x18 _x25 _x24
  have h3 : ¬ p 0 4 := fun t => c972 h h1 t _x25 _x18 _x8 _x12
  have h4 : ¬ p 3 7 := fun t => c2288 h _x12 _x8 _x15 _x25 t _x21
  have h5 : ¬ p 1 3 := fun t => c2304 h t _x8 _x18 _x25 _x24 _x21
  exact c1187 h h3 h2 h5 h4 h0 _x23
theorem c8190 (_x24 : p 4 6) (_x8 : p 1 2) (_x25 : p 4 7) (_x18 : p 2 7) (_x12 : p 1 6) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h2 : ¬ p 0 7 := fun t => c974 h t h1 _x12 _x8 _x15 _x25
  have h3 : ¬ p 0 4 := fun t => c972 h h1 t _x25 _x18 _x8 _x12
  have h4 : ¬ p 4 5 := fun t => c8183 h t _x25 _x18 _x12 _x11 _x15
  have h5 : ¬ p 0 1 := fun t => c916 h h1 t _x8 _x18 _x25 _x24
  have h6 : ¬ p 5 6 := fun t => c2444 h _x11 _x8 _x18 _x25 _x24 t
  have h7 : ¬ p 3 6 := fun t => c8189 h t _x24 _x8 h4 _x25 _x18 _x12 _x15
  have h8 : p 1 3 := Classical.byContradiction (fun t => c1369 h h2 h5 t h7 h6 h0)
  have h9 : p 3 7 := Classical.byContradiction (fun t => c1997 h h2 h3 h4 h6 h7 t)
  exact c2320 h _x12 h8 h9 _x18 _x15 _x24
theorem c8191 (_x8 : p 1 2) (_x16 : ¬ p 2 5) (_x25 : p 4 7) (_x18 : p 2 7) (_x12 : p 1 6) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 4 5 := fun t => c8183 h t _x25 _x18 _x12 _x11 _x15
  have h2 : ¬ p 0 3 := fun t => c8180 h t _x25 _x18 _x12 _x11 _x15
  have h3 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h4 : ¬ p 0 4 := fun t => c972 h h3 t _x25 _x18 _x8 _x12
  have h5 : ¬ p 0 7 := fun t => c974 h t h3 _x12 _x8 _x15 _x25
  have h6 : ¬ p 4 6 := fun t => c8190 h t _x8 _x25 _x18 _x12 _x11 _x15
  have h7 : p 3 6 := Classical.byContradiction (fun t => c1977 h h5 h2 t h6 h1 h0)
  have h8 : ¬ p 3 7 := fun t => c2288 h _x12 _x8 _x15 _x25 t h7
  have h9 : ¬ p 3 4 := fun t => c2302 h _x12 _x8 _x18 _x25 t h7
  have h10 : p 2 3 := Classical.byContradiction (fun t => c1733 h h5 h4 h1 _x16 t h8)
  have h11 : p 5 6 := Classical.byContradiction (fun t => c1991 h h4 h2 h8 h0 t h6)
  have h12 : p 0 2 := Classical.byContradiction (fun t => c1665 h h4 t _x16 h0 h8 h9)
  have h13 : p 0 1 := Classical.byContradiction (fun t => c7973 h _x18 h10 t h7 h11 _x8 h8 _x12 _x25 h2)
  exact c396 h h12 h13 _x11 h11 h7 h10
theorem c8192 (_x9 : p 1 3) (_x8 : ¬ p 1 2) (_x17 : p 2 6) (_x16 : ¬ p 2 5) (_x23 : ¬ p 4 5) (_x3 : ¬ p 0 3) (_x25 : p 4 7) (_x18 : p 2 7) (_x12 : p 1 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h2 : ¬ p 3 7 := fun t => c2324 h _x12 _x9 t _x25 _x15 _x17
  have h3 : ¬ p 3 4 := fun t => c2312 h _x12 _x9 t _x25 _x18 _x17
  have h4 : p 0 1 := Classical.byContradiction (fun t => c487 h _x3 t _x8 _x16 h0 h2)
  have h5 : p 1 7 := Classical.byContradiction (fun t => c2189 h t _x8 _x16 _x23 h3 h2)
  exact c934 h h1 h4 h5 _x25 _x15 _x17
theorem c8193 (_x16 : ¬ p 2 5) (_x25 : p 4 7) (_x18 : p 2 7) (_x12 : p 1 6) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 4 5 := fun t => c8183 h t _x25 _x18 _x12 _x11 _x15
  have h2 : ¬ p 0 3 := fun t => c8180 h t _x25 _x18 _x12 _x11 _x15
  have h3 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h4 : p 2 6 := Classical.byContradiction (fun t => c8188 h t _x16 _x25 _x18 _x12 _x11 _x15)
  have h5 : ¬ p 1 2 := fun t => c8191 h t _x16 _x25 _x18 _x12 _x11 _x15
  have h6 : ¬ p 1 3 := fun t => c8192 h t h5 h4 _x16 h1 h2 _x25 _x18 _x12 _x15
  have h7 : p 3 7 := Classical.byContradiction (fun t => c7967 h h5 t h6 _x12 _x16 _x25 h2 h4 _x15)
  have h8 : p 0 7 := Classical.byContradiction (fun t => c565 h t h2 h6 h5 _x16 h0)
  have h9 : ¬ p 3 4 := fun t => c1816 h h8 h3 h4 _x15 t h7
  have h10 : ¬ p 0 1 := fun t => c922 h h8 t _x12 h4 _x15 _x25
  exact c11 h h2 h10 h5 _x16 h1 h9
theorem c8194 (_x25 : p 4 7) (_x18 : p 2 7) (_x12 : p 1 6) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h2 : ¬ p 0 3 := fun t => c8180 h t _x25 _x18 _x12 _x11 _x15
  have h3 : ¬ p 4 5 := fun t => c8183 h t _x25 _x18 _x12 _x11 _x15
  have h4 : p 2 5 := Classical.byContradiction (fun t => c8193 h t _x25 _x18 _x12 _x11 _x15)
  have h5 : ¬ p 0 7 := fun t => c1048 h t h1 _x12 _x11 h4 _x18
  have h6 : ¬ p 0 4 := fun t => c770 h h1 t _x15 h4 _x11 _x12
  have h7 : ¬ p 4 6 := fun t => c2472 h _x12 _x11 h4 _x18 _x25 t
  have h8 : p 3 6 := Classical.byContradiction (fun t => c1977 h h5 h2 t h7 h3 h0)
  have h9 : ¬ p 3 7 := fun t => c2400 h _x12 _x11 h4 _x18 t h8
  have h10 : p 5 6 := Classical.byContradiction (fun t => c1991 h h6 h2 h9 h0 t h7)
  have h11 : ¬ p 1 4 := fun t => c2464 h _x12 t _x25 _x18 h4 h10
  have h12 : ¬ p 1 7 := fun t => c2494 h t _x12 h10 h4 _x15 _x25
  have h13 : p 1 3 := Classical.byContradiction (fun t => c1225 h h5 h2 t h11 h3 h0)
  have h14 : p 0 1 := Classical.byContradiction (fun t => c1195 h h2 t h11 h3 h0 h9)
  have h15 : p 3 5 := Classical.byContradiction (fun t => c1249 h h5 h2 t h3 h11 h12)
  have h16 : p 0 5 := Classical.byContradiction (fun t => c1253 h t h2 h9 h12 h11 h3)
  have h17 : ¬ p 0 2 := fun t => c430 h h1 t h4 _x11 h13 h8
  have h18 : ¬ p 2 6 := fun t => c378 h h1 h14 h13 h15 h4 t
  exact c7656 h h7 h18 h17 h3 h9 h16 _x25 _x15 h15
theorem c8195 (_x16 : p 2 5) (_x3 : ¬ p 0 3) (_x22 : ¬ p 3 7) (_x1 : p 0 1) (_x23 : ¬ p 4 5) (_x18 : p 2 7) (_x12 : p 1 6) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 4 7 := fun t => c8194 h t _x18 _x12 _x11 _x15
  have h2 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h3 : ¬ p 0 7 := fun t => c1048 h t h2 _x12 _x11 _x16 _x18
  have h4 : ¬ p 0 4 := fun t => c770 h h2 t _x15 _x16 _x11 _x12
  have h5 : ¬ p 4 6 := fun t => c698 h h2 _x1 _x11 _x16 _x15 t
  have h6 : p 3 6 := Classical.byContradiction (fun t => c1977 h h3 _x3 t h5 _x23 h0)
  have h7 : p 5 6 := Classical.byContradiction (fun t => c1991 h h4 _x3 _x22 h0 t h5)
  have h8 : ¬ p 3 4 := fun t => c2152 h _x12 _x11 _x16 _x15 t h6
  have h9 : ¬ p 2 3 := fun t => c386 h h2 _x1 _x11 _x16 t h6
  have h10 : ¬ p 1 7 := fun t => c1002 h h2 _x1 t _x18 _x16 h7
  have h11 : ¬ p 1 3 := fun t => c5897 h h8 _x1 h9 _x3 h2 h3 _x16 h6 h10 t h1 h7
  exact c1235 h h4 _x3 h11 h10 h0 _x23
theorem c8196 (_x7 : ¬ p 0 7) (_x9 : ¬ p 1 3) (_x2 : p 0 2) (_x16 : ¬ p 2 5) (_x3 : ¬ p 0 3) (_x1 : p 0 1) (_x23 : ¬ p 4 5) (_x25 : ¬ p 4 7) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h2 : p 2 3 := Classical.byContradiction (fun t => c1685 h _x7 _x3 t _x16 _x23 _x25)
  have h3 : p 1 4 := Classical.byContradiction (fun t => c1225 h _x7 _x3 _x9 t _x23 h0)
  have h4 : ¬ p 3 6 := fun t => c146 h h1 _x1 h3 _x15 h2 t
  have h5 : ¬ p 5 6 := fun t => c734 h h1 _x2 _x15 h3 _x11 t
  exact c1981 h _x7 _x3 h4 h5 _x23 _x25
theorem c8197 (_x9 : ¬ p 1 3) (_x3 : ¬ p 0 3) (_x22 : ¬ p 3 7) (_x1 : p 0 1) (_x23 : ¬ p 4 5) (_x18 : p 2 7) (_x12 : p 1 6) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 4 7 := fun t => c8194 h t _x18 _x12 _x11 _x15
  have h2 : ¬ p 2 5 := fun t => c8195 h t _x3 _x22 _x1 _x23 _x18 _x12 _x11 _x15
  have h3 : p 0 2 := Classical.byContradiction (fun t => c1663 h _x3 t h2 _x23 h1 _x22)
  have h4 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h5 : p 1 2 := Classical.byContradiction (fun t => c2191 h _x9 t h2 _x23 h1 _x22)
  have h6 : p 0 7 := Classical.byContradiction (fun t => c8196 h t _x9 h3 h2 _x3 _x1 _x23 h1 _x11 _x15)
  have h7 : ¬ p 1 4 := fun t => c976 h h6 h4 _x12 t _x15 _x18
  have h8 : ¬ p 4 6 := fun t => c926 h h6 _x1 _x12 t _x15 _x18
  have h9 : ¬ p 5 6 := fun t => c1054 h h6 h4 t _x11 h5 _x18
  exact c2519 h h7 _x9 _x22 h0 h9 h8
theorem c8198 (_x7 : p 0 7) (_x19 : ¬ p 3 4) (_x9 : p 1 3) (_x16 : ¬ p 2 5) (_x22 : ¬ p 3 7) (_x1 : p 0 1) (_x25 : ¬ p 4 7) (_x18 : p 2 7) (_x12 : p 1 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h2 : ¬ p 1 4 := fun t => c976 h _x7 h1 _x12 t _x15 _x18
  have h3 : ¬ p 4 6 := fun t => c926 h _x7 _x1 _x12 t _x15 _x18
  have h4 : ¬ p 2 3 := fun t => c664 h _x7 h1 _x12 _x9 t _x18
  have h5 : p 1 2 := Classical.byContradiction (fun t => c2193 h h2 t _x16 h0 _x22 _x19)
  have h6 : p 3 6 := Classical.byContradiction (fun t => c2579 h _x16 h4 t h3 _x25 h0)
  exact c670 h _x7 h1 h6 _x9 h5 _x18
theorem c8199 (_x3 : ¬ p 0 3) (_x22 : ¬ p 3 7) (_x1 : p 0 1) (_x23 : ¬ p 4 5) (_x18 : p 2 7) (_x12 : p 1 6) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 4 7 := fun t => c8194 h t _x18 _x12 _x11 _x15
  have h1 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h2 : ¬ p 2 5 := fun t => c8195 h t _x3 _x22 _x1 _x23 _x18 _x12 _x11 _x15
  have h3 : p 0 2 := Classical.byContradiction (fun t => c1663 h _x3 t h2 _x23 h0 _x22)
  have h4 : p 1 3 := Classical.byContradiction (fun t => c8197 h t _x3 _x22 _x1 _x23 _x18 _x12 _x11 _x15)
  have h5 : ¬ p 3 4 := fun t => c194 h h1 h3 _x15 t h4 _x12
  have h6 : ¬ p 0 7 := fun t => c8198 h t h5 h4 h2 _x22 _x1 h0 _x18 _x12 _x15
  have h7 : p 2 3 := Classical.byContradiction (fun t => c1685 h h6 _x3 t h2 _x23 h0)
  have h8 : ¬ p 0 4 := fun t => c236 h h1 t _x15 h7 h4 _x12
  have h9 : ¬ p 3 5 := fun t => c426 h h1 h3 h7 t _x11 _x12
  have h10 : ¬ p 4 6 := fun t => c134 h h1 _x1 h4 h7 _x15 t
  have h11 : ¬ p 5 6 := fun t => c422 h h1 h3 h7 h4 _x11 t
  exact c2005 h h6 h8 h10 h11 h9 _x22
theorem c8200 (_x7 : ¬ p 0 7) (_x16 : ¬ p 2 5) (_x3 : p 0 3) (_x22 : ¬ p 3 7) (_x1 : p 0 1) (_x23 : ¬ p 4 5) (_x25 : ¬ p 4 7) (_x18 : p 2 7) (_x12 : p 1 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h2 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h3 : p 3 4 := Classical.byContradiction (fun t => c1661 h _x7 h1 _x16 _x23 t _x22)
  have h4 : ¬ p 1 2 := fun t => c224 h h2 _x3 h3 _x15 t _x12
  have h5 : ¬ p 2 6 := fun t => c160 h _x3 _x1 _x12 t _x15 h3
  have h6 : ¬ p 1 7 := fun t => c280 h _x3 _x1 t _x18 _x15 h3
  have h7 : p 1 4 := Classical.byContradiction (fun t => c841 h _x7 h1 h4 t _x23 h0)
  have h8 : p 3 6 := Classical.byContradiction (fun t => c2619 h h5 _x16 _x23 _x25 _x22 t)
  have h9 : p 5 6 := Classical.byContradiction (fun t => c1909 h _x7 h1 h5 t _x23 _x25)
  have h10 : p 0 5 := Classical.byContradiction (fun t => c849 h t h1 h4 h6 _x25 _x23)
  exact c1072 h h10 _x1 h7 h3 h8 h9
theorem c8201 (_x9 : p 1 3) (_x7 : p 0 7) (_x16 : ¬ p 2 5) (_x22 : ¬ p 3 7) (_x1 : p 0 1) (_x25 : ¬ p 4 7) (_x18 : p 2 7) (_x12 : p 1 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 3 4 := fun t => c258 h _x7 _x1 _x9 t _x15 _x18
  exact c8198 h _x7 h0 _x9 _x16 _x22 _x1 _x25 _x18 _x12 _x15
theorem c8202 (_x16 : ¬ p 2 5) (_x22 : ¬ p 3 7) (_x1 : p 0 1) (_x23 : ¬ p 4 5) (_x18 : p 2 7) (_x12 : p 1 6) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 0 3 := Classical.byContradiction (fun t => c8199 h t _x22 _x1 _x23 _x18 _x12 _x11 _x15)
  have h2 : ¬ p 4 7 := fun t => c8194 h t _x18 _x12 _x11 _x15
  have h3 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h4 : p 0 7 := Classical.byContradiction (fun t => c8200 h t _x16 h1 _x22 _x1 _x23 h2 _x18 _x12 _x15)
  have h5 : ¬ p 1 4 := fun t => c976 h h4 h3 _x12 t _x15 _x18
  have h6 : ¬ p 4 6 := fun t => c926 h h4 _x1 _x12 t _x15 _x18
  have h7 : ¬ p 1 3 := fun t => c8201 h t h4 _x16 _x22 _x1 h2 _x18 _x12 _x15
  have h8 : p 5 6 := Classical.byContradiction (fun t => c2519 h h5 h7 _x22 h0 t h6)
  have h9 : p 1 2 := Classical.byContradiction (fun t => c2191 h h7 t _x16 _x23 h2 _x22)
  exact c1054 h h4 h3 h8 _x11 h9 _x18
theorem c8203 (_x22 : ¬ p 3 7) (_x1 : p 0 1) (_x23 : ¬ p 4 5) (_x18 : p 2 7) (_x12 : p 1 6) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h1 : p 0 3 := Classical.byContradiction (fun t => c8199 h t _x22 _x1 _x23 _x18 _x12 _x11 _x15)
  have h2 : p 2 5 := Classical.byContradiction (fun t => c8202 h t _x22 _x1 _x23 _x18 _x12 _x11 _x15)
  have h3 : p 3 4 := Classical.byContradiction (fun t => c8172 h h2 _x23 t h1 _x18 _x12 _x11 h0)
  exact c40 h h1 _x1 _x11 h2 _x15 h3
theorem c8204 (_x3 : p 0 3) (_x22 : p 3 7) (_x1 : p 0 1) (_x18 : p 2 7) (_x12 : p 1 6) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 4 7 := fun t => c8194 h t _x18 _x12 _x11 _x15
  have h2 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h3 : ¬ p 2 5 := fun t => c508 h _x3 _x1 _x11 t _x18 _x22
  have h4 : ¬ p 2 6 := fun t => c612 h _x3 _x1 _x12 t _x18 _x22
  have h5 : ¬ p 1 2 := fun t => c660 h h2 _x3 _x22 _x18 t _x12
  have h6 : ¬ p 4 6 := fun t => c1792 h h2 _x3 _x22 _x18 _x15 t
  have h7 : ¬ p 1 4 := fun t => c268 h _x3 _x1 t _x15 _x18 _x22
  have h8 : p 1 7 := Classical.byContradiction (fun t => c2457 h t h7 h6 h4 h3 h0)
  have h9 : p 5 6 := Classical.byContradiction (fun t => c2439 h h7 h5 h4 t h0 h1)
  exact c1408 h h2 _x3 _x22 h8 _x11 h9
theorem c8205 (_x13 : p 1 7) (_x8 : ¬ p 1 2) (_x10 : ¬ p 1 4) (_x26 : p 5 6) (_x16 : ¬ p 2 5) (_x3 : ¬ p 0 3) (_x22 : p 3 7) (_x1 : p 0 1) (_x18 : p 2 7) (_x12 : p 1 6) (_x15 : p 2 4) : False := by
  have h0 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h1 : ¬ p 0 4 := fun t => c964 h h0 t _x15 _x18 _x13 _x12
  have h2 : ¬ p 3 5 := fun t => c1386 h h0 _x1 _x13 _x22 t _x26
  exact c107 h h1 _x3 h2 _x16 _x8 _x10
theorem c8206 (_x17 : p 2 6) (_x8 : ¬ p 1 2) (_x26 : p 5 6) (_x16 : ¬ p 2 5) (_x3 : ¬ p 0 3) (_x22 : p 3 7) (_x1 : p 0 1) (_x18 : p 2 7) (_x11 : p 1 5) (_x6 : p 0 6) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 0 7 := fun t => c990 h t _x1 _x11 _x26 _x17 _x18
  have h2 : ¬ p 1 3 := fun t => c608 h _x6 _x1 t _x22 _x18 _x17
  exact c565 h h1 _x3 h2 _x8 _x16 h0
theorem c8207 (_x8 : ¬ p 1 2) (_x10 : ¬ p 1 4) (_x26 : p 5 6) (_x16 : ¬ p 2 5) (_x22 : p 3 7) (_x1 : p 0 1) (_x18 : p 2 7) (_x12 : p 1 6) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 0 3 := fun t => c8204 h t _x22 _x1 _x18 _x12 _x11 _x15
  have h2 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h3 : ¬ p 1 7 := fun t => c8205 h t _x8 _x10 _x26 _x16 h1 _x22 _x1 _x18 _x12 _x15
  have h4 : ¬ p 2 6 := fun t => c8206 h t _x8 _x26 _x16 h1 _x22 _x1 _x18 _x11 h2
  have h5 : p 4 6 := Classical.byContradiction (fun t => c2457 h h3 _x10 t h4 _x16 h0)
  have h6 : ¬ p 0 7 := fun t => c926 h t _x1 _x12 h5 _x15 _x18
  have h7 : ¬ p 1 3 := fun t => c2320 h _x12 t _x22 _x18 _x15 h5
  exact c565 h h6 h1 h7 _x8 _x16 h0
theorem c8208 (_x10 : ¬ p 1 4) (_x26 : p 5 6) (_x16 : ¬ p 2 5) (_x1 : p 0 1) (_x23 : ¬ p 4 5) (_x18 : p 2 7) (_x12 : p 1 6) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 3 7 := Classical.byContradiction (fun t => c8203 h t _x1 _x23 _x18 _x12 _x11 _x15)
  have h2 : ¬ p 0 3 := fun t => c8204 h t h1 _x1 _x18 _x12 _x11 _x15
  have h3 : ¬ p 4 7 := fun t => c8194 h t _x18 _x12 _x11 _x15
  have h4 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h5 : p 1 2 := Classical.byContradiction (fun t => c8207 h t _x10 _x26 _x16 h1 _x1 _x18 _x12 _x11 _x15)
  have h6 : ¬ p 3 5 := fun t => c2370 h _x12 h5 _x18 h1 t _x26
  have h7 : ¬ p 0 7 := fun t => c1054 h t h4 _x26 _x11 h5 _x18
  have h8 : ¬ p 3 6 := fun t => c2372 h _x11 h5 _x18 h1 t _x26
  have h9 : p 2 3 := Classical.byContradiction (fun t => c1685 h h7 h2 t _x16 _x23 h3)
  have h10 : p 1 7 := Classical.byContradiction (fun t => c1249 h h7 h2 h6 _x23 _x10 t)
  have h11 : p 2 6 := Classical.byContradiction (fun t => c1857 h h7 h2 h8 t _x16 h0)
  exact c2406 h h10 _x11 _x26 h11 h9 h1
theorem c8209 (_x26 : p 5 6) (_x16 : ¬ p 2 5) (_x1 : p 0 1) (_x23 : ¬ p 4 5) (_x18 : p 2 7) (_x12 : p 1 6) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 3 7 := Classical.byContradiction (fun t => c8203 h t _x1 _x23 _x18 _x12 _x11 _x15)
  have h2 : ¬ p 0 3 := fun t => c8204 h t h1 _x1 _x18 _x12 _x11 _x15
  have h3 : ¬ p 4 7 := fun t => c8194 h t _x18 _x12 _x11 _x15
  have h4 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h5 : p 1 4 := Classical.byContradiction (fun t => c8208 h t _x26 _x16 _x1 _x23 _x18 _x12 _x11 _x15)
  have h6 : ¬ p 3 6 := fun t => c2328 h _x12 h5 _x15 _x18 h1 t
  have h7 : ¬ p 0 7 := fun t => c976 h t h4 _x12 h5 _x15 _x18
  have h8 : ¬ p 0 2 := fun t => c734 h h4 t _x15 h5 _x11 _x26
  have h9 : p 2 6 := Classical.byContradiction (fun t => c1857 h h7 h2 h6 t _x16 h0)
  have h10 : p 2 3 := Classical.byContradiction (fun t => c1685 h h7 h2 t _x16 _x23 h3)
  have h11 : p 3 4 := Classical.byContradiction (fun t => c1667 h h2 h8 _x16 h0 h3 t)
  exact c150 h h4 _x1 h5 h11 h10 h9
theorem c8210 (_x10 : p 1 4) (_x26 : ¬ p 5 6) (_x3 : ¬ p 0 3) (_x22 : p 3 7) (_x23 : ¬ p 4 5) (_x25 : ¬ p 4 7) (_x18 : p 2 7) (_x12 : p 1 6) (_x15 : p 2 4) : False := by
  have h0 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h1 : ¬ p 3 6 := fun t => c2328 h _x12 _x10 _x15 _x18 _x22 t
  have h2 : ¬ p 0 7 := fun t => c976 h t h0 _x12 _x10 _x15 _x18
  exact c1981 h h2 _x3 h1 _x26 _x23 _x25
theorem c8211 (_x7 : ¬ p 0 7) (_x26 : ¬ p 5 6) (_x16 : ¬ p 2 5) (_x3 : ¬ p 0 3) (_x22 : p 3 7) (_x1 : p 0 1) (_x23 : ¬ p 4 5) (_x25 : ¬ p 4 7) (_x18 : p 2 7) (_x12 : p 1 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 1 4 := fun t => c8210 h t _x26 _x3 _x22 _x23 _x25 _x18 _x12 _x15
  have h2 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h3 : p 2 3 := Classical.byContradiction (fun t => c1685 h _x7 _x3 t _x16 _x23 _x25)
  have h4 : p 1 3 := Classical.byContradiction (fun t => c1225 h _x7 _x3 t h1 _x23 h0)
  have h5 : p 3 6 := Classical.byContradiction (fun t => c1981 h _x7 _x3 t _x26 _x23 _x25)
  have h6 : ¬ p 0 4 := fun t => c236 h h2 t _x15 h3 h4 _x12
  have h7 : ¬ p 2 6 := fun t => c608 h h2 _x1 h4 _x22 _x18 t
  have h8 : ¬ p 0 2 := fun t => c644 h h2 t _x18 _x22 h4 _x12
  have h9 : ¬ p 1 2 := fun t => c7873 h _x25 h8 _x23 _x22 h4 _x26 t h7 _x15
  have h10 : ¬ p 1 7 := fun t => c618 h h2 _x1 t _x18 h3 h5
  exact c895 h _x7 h6 _x23 _x16 h9 h10
theorem c8212 (_x21 : p 3 6) (_x7 : p 0 7) (_x16 : ¬ p 2 5) (_x3 : ¬ p 0 3) (_x22 : p 3 7) (_x1 : p 0 1) (_x25 : ¬ p 4 7) (_x18 : p 2 7) (_x12 : p 1 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h2 : ¬ p 3 4 := fun t => c1820 h _x7 h1 _x21 t _x15 _x18
  have h3 : ¬ p 0 2 := fun t => c616 h t _x1 _x12 _x21 _x22 _x18
  exact c1667 h _x3 h3 _x16 h0 _x25 h2
theorem c8213 (_x16 : ¬ p 2 5) (_x1 : p 0 1) (_x23 : ¬ p 4 5) (_x18 : p 2 7) (_x12 : p 1 6) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 3 7 := Classical.byContradiction (fun t => c8203 h t _x1 _x23 _x18 _x12 _x11 _x15)
  have h2 : ¬ p 0 3 := fun t => c8204 h t h1 _x1 _x18 _x12 _x11 _x15
  have h3 : ¬ p 4 7 := fun t => c8194 h t _x18 _x12 _x11 _x15
  have h4 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h5 : ¬ p 5 6 := fun t => c8209 h t _x16 _x1 _x23 _x18 _x12 _x11 _x15
  have h6 : ¬ p 1 4 := fun t => c8210 h t h5 h2 h1 _x23 h3 _x18 _x12 _x15
  have h7 : p 0 7 := Classical.byContradiction (fun t => c8211 h t h5 _x16 h2 h1 _x1 _x23 h3 _x18 _x12 _x15)
  have h8 : ¬ p 4 6 := fun t => c926 h h7 _x1 _x12 t _x15 _x18
  have h9 : ¬ p 3 5 := fun t => c1432 h h7 h4 _x12 _x11 t h1
  have h10 : ¬ p 3 6 := fun t => c8212 h t h7 _x16 h2 h1 _x1 h3 _x18 _x12 _x15
  have h11 : p 0 2 := Classical.byContradiction (fun t => c1543 h h2 t _x16 _x23 h8 h10)
  have h12 : p 2 3 := Classical.byContradiction (fun t => c2579 h _x16 t h10 h8 h3 h0)
  have h13 : p 1 7 := Classical.byContradiction (fun t => c2529 h t h6 h8 h10 h9 h0)
  exact c632 h h4 h11 h12 h1 h13 _x12
theorem c8214 (_x1 : p 0 1) (_x23 : ¬ p 4 5) (_x18 : p 2 7) (_x12 : p 1 6) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h2 : p 3 7 := Classical.byContradiction (fun t => c8203 h t _x1 _x23 _x18 _x12 _x11 _x15)
  have h3 : ¬ p 0 3 := fun t => c8204 h t h2 _x1 _x18 _x12 _x11 _x15
  have h4 : p 2 5 := Classical.byContradiction (fun t => c8213 h t _x1 _x23 _x18 _x12 _x11 _x15)
  have h5 : ¬ p 0 7 := fun t => c1048 h t h1 _x12 _x11 h4 _x18
  have h6 : ¬ p 4 6 := fun t => c698 h h1 _x1 _x11 h4 _x15 t
  have h7 : ¬ p 3 6 := fun t => c2400 h _x12 _x11 h4 _x18 h2 t
  exact c1977 h h5 h3 h7 h6 _x23 h0
theorem c8215 (_x16 : p 2 5) (_x3 : ¬ p 0 3) (_x22 : p 3 7) (_x23 : ¬ p 4 5) (_x18 : p 2 7) (_x12 : p 1 6) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 0 1 := fun t => c8214 h t _x23 _x18 _x12 _x11 _x15
  have h2 : ¬ p 4 7 := fun t => c8194 h t _x18 _x12 _x11 _x15
  have h3 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h4 : ¬ p 0 7 := fun t => c1048 h t h3 _x12 _x11 _x16 _x18
  have h5 : ¬ p 0 4 := fun t => c770 h h3 t _x15 _x16 _x11 _x12
  have h6 : ¬ p 3 6 := fun t => c2400 h _x12 _x11 _x16 _x18 _x22 t
  have h7 : p 4 6 := Classical.byContradiction (fun t => c1977 h h4 _x3 h6 t _x23 h0)
  have h8 : p 5 6 := Classical.byContradiction (fun t => c1981 h h4 _x3 h6 t _x23 h2)
  have h9 : ¬ p 1 3 := fun t => c2320 h _x12 t _x22 _x18 _x15 h7
  have h10 : ¬ p 3 5 := fun t => c2606 h _x18 _x15 h7 h8 t _x22
  exact c1183 h h5 h1 h9 h10 h0 h2
theorem c8216 (_x21 : ¬ p 3 6) (_x7 : ¬ p 0 7) (_x16 : ¬ p 2 5) (_x3 : ¬ p 0 3) (_x22 : p 3 7) (_x1 : ¬ p 0 1) (_x23 : ¬ p 4 5) (_x25 : ¬ p 4 7) (_x18 : p 2 7) (_x12 : p 1 6) (_x11 : p 1 5) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 2 3 := Classical.byContradiction (fun t => c1685 h _x7 _x3 t _x16 _x23 _x25)
  have h2 : p 2 6 := Classical.byContradiction (fun t => c1857 h _x7 _x3 _x21 t _x16 h0)
  have h3 : p 5 6 := Classical.byContradiction (fun t => c1981 h _x7 _x3 _x21 t _x23 _x25)
  have h4 : ¬ p 3 5 := fun t => c2404 h _x12 _x11 t _x22 _x18 h2
  have h5 : ¬ p 1 7 := fun t => c2406 h t _x11 h3 h2 h1 _x22
  exact c1219 h _x3 _x1 h5 _x25 _x23 h4
theorem c8217 (_x7 : ¬ p 0 7) (_x3 : ¬ p 0 3) (_x22 : p 3 7) (_x23 : ¬ p 4 5) (_x18 : p 2 7) (_x12 : p 1 6) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 2 5 := fun t => c8215 h t _x3 _x22 _x23 _x18 _x12 _x11 _x15
  have h2 : ¬ p 0 1 := fun t => c8214 h t _x23 _x18 _x12 _x11 _x15
  have h3 : ¬ p 4 7 := fun t => c8194 h t _x18 _x12 _x11 _x15
  have h4 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h5 : p 3 6 := Classical.byContradiction (fun t => c8216 h t _x7 h1 _x3 _x22 h2 _x23 h3 _x18 _x12 _x11)
  have h6 : ¬ p 1 4 := fun t => c2328 h _x12 t _x15 _x18 _x22 h5
  have h7 : p 0 2 := Classical.byContradiction (fun t => c815 h t h2 h6 h3 h0 h1)
  have h8 : p 1 3 := Classical.byContradiction (fun t => c1225 h _x7 _x3 t h6 _x23 h0)
  exact c644 h h4 h7 _x18 _x22 h8 _x12
theorem c8218 (_x3 : ¬ p 0 3) (_x22 : p 3 7) (_x23 : ¬ p 4 5) (_x18 : p 2 7) (_x12 : p 1 6) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 0 1 := fun t => c8214 h t _x23 _x18 _x12 _x11 _x15
  have h2 : ¬ p 4 7 := fun t => c8194 h t _x18 _x12 _x11 _x15
  have h3 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h4 : p 0 7 := Classical.byContradiction (fun t => c8217 h t _x3 _x22 _x23 _x18 _x12 _x11 _x15)
  have h5 : ¬ p 1 4 := fun t => c976 h h4 h3 _x12 t _x15 _x18
  have h6 : ¬ p 3 5 := fun t => c1432 h h4 h3 _x12 _x11 t _x22
  exact c1199 h _x3 h1 h5 h2 h0 h6
theorem c8219 (_x7 : p 0 7) (_x2 : ¬ p 0 2) (_x1 : ¬ p 0 1) (_x18 : p 2 7) (_x12 : p 1 6) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 4 7 := fun t => c8194 h t _x18 _x12 _x11 _x15
  have h2 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h3 : ¬ p 2 5 := fun t => c1048 h _x7 h2 _x12 _x11 t _x18
  have h4 : ¬ p 1 4 := fun t => c976 h _x7 h2 _x12 t _x15 _x18
  exact c815 h _x2 _x1 h4 h1 h0 h3
theorem c8220 (_x22 : p 3 7) (_x23 : ¬ p 4 5) (_x18 : p 2 7) (_x12 : p 1 6) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 0 1 := fun t => c8214 h t _x23 _x18 _x12 _x11 _x15
  have h2 : ¬ p 4 7 := fun t => c8194 h t _x18 _x12 _x11 _x15
  have h3 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h4 : p 0 3 := Classical.byContradiction (fun t => c8218 h t _x22 _x23 _x18 _x12 _x11 _x15)
  have h5 : ¬ p 0 2 := fun t => c5541 h h4 t
  have h6 : ¬ p 1 2 := fun t => c660 h h3 h4 _x22 _x18 t _x12
  have h7 : ¬ p 0 7 := fun t => c8219 h t h5 h1 _x18 _x12 _x11 _x15
  have h8 : p 2 5 := Classical.byContradiction (fun t => c797 h h7 h1 h6 t _x23 h2)
  have h9 : p 1 4 := Classical.byContradiction (fun t => c841 h h7 h5 h6 t _x23 h0)
  have h10 : p 3 4 := Classical.byContradiction (fun t => c8172 h h8 _x23 t h4 _x18 _x12 _x11 h3)
  exact c2260 h _x11 h9 h10 _x22 _x18 h8
theorem c8221 (_x10 : p 1 4) (_x7 : ¬ p 0 7) (_x3 : p 0 3) (_x22 : ¬ p 3 7) (_x23 : ¬ p 4 5) (_x25 : ¬ p 4 7) (_x12 : p 1 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h2 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h3 : ¬ p 2 3 := fun t => c218 h h2 _x3 t _x15 _x10 _x12
  have h4 : p 3 4 := Classical.byContradiction (fun t => c1633 h _x7 h1 h3 t _x23 h0)
  have h5 : p 0 5 := Classical.byContradiction (fun t => c1641 h t h1 h3 _x22 _x25 _x23)
  have h6 : p 3 5 := Classical.byContradiction (fun t => c1637 h _x7 h1 h3 t _x23 _x25)
  exact c1172 h h2 h5 h6 h4 _x10 _x12
theorem c8222 (_x3 : p 0 3) (_x23 : ¬ p 4 5) (_x18 : p 2 7) (_x12 : p 1 6) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 3 7 := fun t => c8220 h t _x23 _x18 _x12 _x11 _x15
  have h2 : ¬ p 0 1 := fun t => c8214 h t _x23 _x18 _x12 _x11 _x15
  have h3 : ¬ p 4 7 := fun t => c8194 h t _x18 _x12 _x11 _x15
  have h4 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h5 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h6 : ¬ p 0 7 := fun t => c8219 h t h5 h2 _x18 _x12 _x11 _x15
  have h7 : ¬ p 1 4 := fun t => c8221 h t h6 _x3 h1 _x23 h3 _x12 _x15
  have h8 : p 2 5 := Classical.byContradiction (fun t => c815 h h5 h2 h7 h3 h0 t)
  have h9 : p 2 3 := Classical.byContradiction (fun t => c275 h h5 h2 h7 h3 h1 t)
  exact c458 h h4 _x3 h9 h8 _x11 _x12
theorem c8223 (_x19 : p 3 4) (_x14 : p 2 3) (_x4 : ¬ p 0 4) (_x16 : p 2 5) (_x10 : p 1 4) (_x3 : ¬ p 0 3) (_x22 : ¬ p 3 7) (_x12 : p 1 6) (_x11 : p 1 5) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 4 6 := fun t => c2150 h _x12 _x11 _x16 _x14 _x19 t
  have h2 : ¬ p 5 6 := fun t => c2134 h _x12 _x10 _x19 _x14 _x16 t
  exact c1991 h _x4 _x3 _x22 h0 h2 h1
theorem c8224 (_x26 : ¬ p 5 6) (_x19 : ¬ p 3 4) (_x14 : p 2 3) (_x5 : ¬ p 0 5) (_x4 : ¬ p 0 4) (_x16 : p 2 5) (_x7 : ¬ p 0 7) (_x10 : p 1 4) (_x22 : ¬ p 3 7) (_x23 : ¬ p 4 5) (_x11 : p 1 5) : False := by
  have h0 : p 4 6 := Classical.byContradiction (fun t => c2023 h _x7 _x5 _x26 t _x19 _x22)
  have h1 : p 3 6 := Classical.byContradiction (fun t => c1997 h _x7 _x4 _x23 _x26 t _x22)
  exact c2148 h _x11 _x10 h0 h1 _x14 _x16
theorem c8225 (_x2 : ¬ p 0 2) (_x23 : ¬ p 4 5) (_x18 : p 2 7) (_x12 : p 1 6) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h2 : ¬ p 3 7 := fun t => c8220 h t _x23 _x18 _x12 _x11 _x15
  have h3 : ¬ p 0 1 := fun t => c8214 h t _x23 _x18 _x12 _x11 _x15
  have h4 : ¬ p 0 3 := fun t => c8222 h t _x23 _x18 _x12 _x11 _x15
  have h5 : p 1 4 := Classical.byContradiction (fun t => c1195 h h4 h3 t _x23 h0 h2)
  have h6 : ¬ p 0 7 := fun t => c976 h t h1 _x12 h5 _x15 _x18
  have h7 : ¬ p 4 7 := fun t => c8194 h t _x18 _x12 _x11 _x15
  have h8 : p 2 5 := Classical.byContradiction (fun t => c1663 h h4 _x2 t _x23 h7 h2)
  have h9 : ¬ p 0 4 := fun t => c770 h h1 t _x15 h8 _x11 _x12
  have h10 : ¬ p 0 5 := fun t => c788 h h1 t h8 _x15 h5 _x12
  have h11 : p 2 3 := Classical.byContradiction (fun t => c1643 h h9 _x2 t h2 h0 _x23)
  have h12 : p 1 3 := Classical.byContradiction (fun t => c1187 h h9 h3 t h2 h0 _x23)
  have h13 : ¬ p 3 4 := fun t => c8223 h t h11 h9 h8 h5 h4 h2 _x12 _x11
  have h14 : p 1 7 := Classical.byContradiction (fun t => c1223 h h4 h3 t h0 _x23 h13)
  have h15 : p 5 6 := Classical.byContradiction (fun t => c8224 h t h13 h11 h10 h9 h8 h6 h5 h2 _x23 _x11)
  have h16 : ¬ p 3 5 := fun t => c2424 h h14 _x12 h15 t h11 _x18
  have h17 : ¬ p 3 6 := fun t => c2128 h _x11 h5 _x15 h11 t h15
  have h18 : ¬ p 4 6 := fun t => c2092 h _x11 h12 h11 _x15 t h15
  exact c2001 h h6 h9 h18 h17 h16 h0
theorem c8226 (_x23 : ¬ p 4 5) (_x18 : p 2 7) (_x12 : p 1 6) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 4 7 := fun t => c8194 h t _x18 _x12 _x11 _x15
  have h2 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h3 : ¬ p 0 1 := fun t => c8214 h t _x23 _x18 _x12 _x11 _x15
  have h4 : ¬ p 3 7 := fun t => c8220 h t _x23 _x18 _x12 _x11 _x15
  have h5 : ¬ p 0 3 := fun t => c8222 h t _x23 _x18 _x12 _x11 _x15
  have h6 : p 1 4 := Classical.byContradiction (fun t => c1195 h h5 h3 t _x23 h0 h4)
  have h7 : ¬ p 0 7 := fun t => c976 h t h2 _x12 h6 _x15 _x18
  have h8 : p 0 2 := Classical.byContradiction (fun t => c8225 h t _x23 _x18 _x12 _x11 _x15)
  have h9 : ¬ p 5 6 := fun t => c734 h h2 h8 _x15 h6 _x11 t
  have h10 : p 3 6 := Classical.byContradiction (fun t => c1981 h h7 h5 t h9 _x23 h1)
  have h11 : ¬ p 1 3 := fun t => c190 h h2 h8 _x15 h6 t h10
  have h12 : p 3 4 := Classical.byContradiction (fun t => c1177 h h7 h3 h11 t _x23 h0)
  have h13 : p 0 5 := Classical.byContradiction (fun t => c1185 h t h3 h11 h4 h1 _x23)
  have h14 : p 3 5 := Classical.byContradiction (fun t => c1181 h h7 h3 h11 t _x23 h1)
  exact c1172 h h2 h13 h14 h12 h6 _x12
theorem c8227 (_x26 : ¬ p 5 6) (_x19 : p 3 4) (_x22 : ¬ p 3 7) (_x10 : p 1 4) (_x3 : ¬ p 0 3) (_x1 : ¬ p 0 1) (_x18 : p 2 7) (_x12 : p 1 6) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h2 : p 4 5 := Classical.byContradiction (fun t => c8226 h t _x18 _x12 _x11 _x15)
  have h3 : ¬ p 0 2 := fun t => c738 h h1 t _x15 h2 _x11 _x12
  have h4 : ¬ p 4 7 := fun t => c8194 h t _x18 _x12 _x11 _x15
  have h5 : p 2 6 := Classical.byContradiction (fun t => c1839 h _x3 h3 t _x26 h0 _x22)
  have h6 : ¬ p 0 5 := fun t => c784 h h1 t _x11 _x10 _x15 h5
  have h7 : ¬ p 3 5 := fun t => c2156 h _x12 _x11 t _x19 _x15 h5
  have h8 : ¬ p 2 3 := fun t => c2160 h _x12 _x11 h2 _x19 t h5
  have h9 : p 4 6 := Classical.byContradiction (fun t => c1987 h h6 _x3 _x22 h4 t _x26)
  have h10 : p 1 7 := Classical.byContradiction (fun t => c527 h h3 _x1 t h0 h7 h8)
  exact c2474 h h10 _x11 h2 h9 h5 _x18
theorem c8228 (_x20 : ¬ p 3 5) (_x13 : ¬ p 1 7) (_x26 : p 5 6) (_x19 : p 3 4) (_x3 : ¬ p 0 3) (_x1 : ¬ p 0 1) (_x2 : ¬ p 0 2) (_x23 : p 4 5) (_x12 : p 1 6) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 2 3 := Classical.byContradiction (fun t => c527 h _x2 _x1 _x13 h0 _x20 t)
  have h2 : p 1 2 := Classical.byContradiction (fun t => c539 h _x3 _x2 t _x13 h0 _x20)
  exact c2042 h _x12 h2 h1 _x19 _x23 _x26
theorem c8229 (_x19 : p 3 4) (_x22 : ¬ p 3 7) (_x10 : p 1 4) (_x3 : ¬ p 0 3) (_x1 : ¬ p 0 1) (_x18 : p 2 7) (_x12 : p 1 6) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h1 : p 4 5 := Classical.byContradiction (fun t => c8226 h t _x18 _x12 _x11 _x15)
  have h2 : ¬ p 0 2 := fun t => c738 h h0 t _x15 h1 _x11 _x12
  have h3 : ¬ p 4 7 := fun t => c8194 h t _x18 _x12 _x11 _x15
  have h4 : p 5 6 := Classical.byContradiction (fun t => c8227 h t _x19 _x22 _x10 _x3 _x1 _x18 _x12 _x11 _x15)
  have h5 : ¬ p 1 7 := fun t => c2496 h t _x12 h4 h1 _x15 _x18
  have h6 : p 3 5 := Classical.byContradiction (fun t => c8228 h t h5 h4 _x19 _x3 _x1 h2 h1 _x12)
  have h7 : ¬ p 0 4 := fun t => c1154 h h0 t _x19 h6 _x11 _x12
  have h8 : ¬ p 1 2 := fun t => c2054 h _x12 t _x15 _x19 h6 h4
  have h9 : ¬ p 2 3 := fun t => c2126 h _x12 _x10 _x15 t h6 h4
  exact c243 h h7 _x1 h8 h9 _x22 h3
theorem c8230 (_x22 : ¬ p 3 7) (_x10 : p 1 4) (_x3 : ¬ p 0 3) (_x1 : ¬ p 0 1) (_x18 : p 2 7) (_x12 : p 1 6) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h2 : p 4 5 := Classical.byContradiction (fun t => c8226 h t _x18 _x12 _x11 _x15)
  have h3 : ¬ p 0 2 := fun t => c738 h h1 t _x15 h2 _x11 _x12
  have h4 : ¬ p 4 7 := fun t => c8194 h t _x18 _x12 _x11 _x15
  have h5 : ¬ p 3 4 := fun t => c8229 h t _x22 _x10 _x3 _x1 _x18 _x12 _x11 _x15
  have h6 : p 2 5 := Classical.byContradiction (fun t => c1667 h _x3 h3 t h0 h4 h5)
  have h7 : ¬ p 0 4 := fun t => c770 h h1 t _x15 h6 _x11 _x12
  have h8 : ¬ p 0 5 := fun t => c788 h h1 t h6 _x15 _x10 _x12
  have h9 : p 1 3 := Classical.byContradiction (fun t => c1179 h h8 _x1 t h5 h4 h0)
  have h10 : p 2 3 := Classical.byContradiction (fun t => c1635 h h8 h3 t h5 h4 h0)
  have h11 : ¬ p 4 6 := fun t => c2094 h _x12 h9 h10 h6 h2 t
  have h12 : ¬ p 5 6 := fun t => c2090 h _x12 h9 h10 _x15 h2 t
  exact c1991 h h7 _x3 _x22 h0 h12 h11
theorem c8231 (_x10 : p 1 4) (_x3 : ¬ p 0 3) (_x1 : ¬ p 0 1) (_x18 : p 2 7) (_x12 : p 1 6) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h2 : p 4 5 := Classical.byContradiction (fun t => c8226 h t _x18 _x12 _x11 _x15)
  have h3 : ¬ p 0 2 := fun t => c738 h h1 t _x15 h2 _x11 _x12
  have h4 : ¬ p 0 7 := fun t => c8219 h t h3 _x1 _x18 _x12 _x11 _x15
  have h5 : ¬ p 4 7 := fun t => c8194 h t _x18 _x12 _x11 _x15
  have h6 : p 3 7 := Classical.byContradiction (fun t => c8230 h t _x10 _x3 _x1 _x18 _x12 _x11 _x15)
  have h7 : ¬ p 1 3 := fun t => c2238 h _x11 t h6 _x18 _x15 h2
  have h8 : ¬ p 3 5 := fun t => c2252 h _x11 _x10 _x15 _x18 h6 t
  have h9 : ¬ p 3 6 := fun t => c2328 h _x12 _x10 _x15 _x18 h6 t
  have h10 : p 1 2 := Classical.byContradiction (fun t => c529 h h4 h3 t h7 h8 h0)
  have h11 : p 0 4 := Classical.byContradiction (fun t => c1183 h t _x1 h7 h8 h0 h5)
  have h12 : p 2 6 := Classical.byContradiction (fun t => c1833 h h4 h3 t h9 h8 h0)
  exact c774 h h1 h11 h2 _x11 h10 h12
theorem c8232 (_x22 : p 3 7) (_x20 : p 3 5) (_x16 : p 2 5) (_x10 : ¬ p 1 4) (_x18 : p 2 7) (_x12 : p 1 6) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h1 : ¬ p 0 4 := fun t => c770 h h0 t _x15 _x16 _x11 _x12
  have h2 : p 4 5 := Classical.byContradiction (fun t => c8226 h t _x18 _x12 _x11 _x15)
  have h3 : ¬ p 0 2 := fun t => c738 h h0 t _x15 h2 _x11 _x12
  have h4 : ¬ p 1 3 := fun t => c2238 h _x11 t _x22 _x18 _x15 h2
  have h5 : ¬ p 3 6 := fun t => c2400 h _x12 _x11 _x16 _x18 _x22 t
  have h6 : ¬ p 2 6 := fun t => c2404 h _x12 _x11 _x20 _x22 _x18 t
  exact c201 h h1 h3 h6 h5 h4 _x10
theorem c8233 (_x3 : ¬ p 0 3) (_x1 : ¬ p 0 1) (_x18 : p 2 7) (_x12 : p 1 6) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h2 : p 4 5 := Classical.byContradiction (fun t => c8226 h t _x18 _x12 _x11 _x15)
  have h3 : ¬ p 0 2 := fun t => c738 h h1 t _x15 h2 _x11 _x12
  have h4 : ¬ p 0 7 := fun t => c8219 h t h3 _x1 _x18 _x12 _x11 _x15
  have h5 : ¬ p 4 7 := fun t => c8194 h t _x18 _x12 _x11 _x15
  have h6 : ¬ p 1 4 := fun t => c8231 h t _x3 _x1 _x18 _x12 _x11 _x15
  have h7 : p 2 5 := Classical.byContradiction (fun t => c815 h h3 _x1 h6 h5 h0 t)
  have h8 : p 3 5 := Classical.byContradiction (fun t => c1199 h _x3 _x1 h6 h5 h0 t)
  have h9 : ¬ p 3 7 := fun t => c8232 h t h8 h7 h6 _x18 _x12 _x11 _x15
  have h10 : p 2 3 := Classical.byContradiction (fun t => c275 h h3 _x1 h6 h5 h9 t)
  have h11 : ¬ p 3 6 := fun t => c2158 h _x12 _x11 h2 _x15 h10 t
  have h12 : ¬ p 4 6 := fun t => c2154 h _x12 _x11 h8 h10 _x15 t
  exact c1301 h h4 _x1 h6 h12 h11 h9
theorem c8234 (_x10 : ¬ p 1 4) (_x1 : ¬ p 0 1) (_x18 : p 2 7) (_x12 : p 1 6) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h2 : p 4 5 := Classical.byContradiction (fun t => c8226 h t _x18 _x12 _x11 _x15)
  have h3 : p 0 3 := Classical.byContradiction (fun t => c8233 h t _x1 _x18 _x12 _x11 _x15)
  have h4 : ¬ p 3 4 := fun t => c1122 h h1 h3 t h2 _x11 _x12
  have h5 : ¬ p 0 2 := fun t => c738 h h1 t _x15 h2 _x11 _x12
  have h6 : ¬ p 0 7 := fun t => c8219 h t h5 _x1 _x18 _x12 _x11 _x15
  have h7 : ¬ p 4 7 := fun t => c8194 h t _x18 _x12 _x11 _x15
  have h8 : p 2 5 := Classical.byContradiction (fun t => c815 h h5 _x1 _x10 h7 h0 t)
  have h9 : p 3 5 := Classical.byContradiction (fun t => c1189 h h6 _x1 _x10 h4 t h0)
  have h10 : ¬ p 2 3 := fun t => c458 h h1 h3 t h8 _x11 _x12
  have h11 : ¬ p 3 7 := fun t => c8232 h t h9 h8 _x10 _x18 _x12 _x11 _x15
  exact c275 h h5 _x1 _x10 h7 h11 h10
theorem c8235 (_x1 : ¬ p 0 1) (_x18 : p 2 7) (_x12 : p 1 6) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h2 : p 4 5 := Classical.byContradiction (fun t => c8226 h t _x18 _x12 _x11 _x15)
  have h3 : ¬ p 0 2 := fun t => c738 h h1 t _x15 h2 _x11 _x12
  have h4 : ¬ p 4 7 := fun t => c8194 h t _x18 _x12 _x11 _x15
  have h5 : ¬ p 0 7 := fun t => c8219 h t h3 _x1 _x18 _x12 _x11 _x15
  have h6 : p 0 3 := Classical.byContradiction (fun t => c8233 h t _x1 _x18 _x12 _x11 _x15)
  have h7 : ¬ p 3 4 := fun t => c1122 h h1 h6 t h2 _x11 _x12
  have h8 : p 1 4 := Classical.byContradiction (fun t => c8234 h t _x1 _x18 _x12 _x11 _x15)
  have h9 : ¬ p 3 5 := fun t => c1130 h h1 h6 t h2 h8 _x12
  have h10 : ¬ p 2 3 := fun t => c218 h h1 h6 t _x15 h8 _x12
  have h11 : p 2 5 := Classical.byContradiction (fun t => c1657 h h5 h3 t h9 h7 h4)
  have h12 : p 0 4 := Classical.byContradiction (fun t => c1639 h t h3 h10 h9 h0 h4)
  exact c770 h h1 h12 _x15 h11 _x11 _x12
theorem c8236 (_x3 : p 0 3) (_x18 : p 2 7) (_x12 : p 1 6) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : p 4 5 := Classical.byContradiction (fun t => c8226 h t _x18 _x12 _x11 _x15)
  have h1 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h2 : p 0 1 := Classical.byContradiction (fun t => c8235 h t _x18 _x12 _x11 _x15)
  have h3 : ¬ p 2 6 := fun t => c702 h h1 h2 _x11 h0 _x15 t
  have h4 : ¬ p 0 7 := fun t => c822 h t h2 _x11 h0 _x15 _x18
  have h5 : ¬ p 0 2 := fun t => c738 h h1 t _x15 h0 _x11 _x12
  have h6 : ¬ p 4 7 := fun t => c8194 h t _x18 _x12 _x11 _x15
  have h7 : ¬ p 3 7 := fun t => c8204 h _x3 t h2 _x18 _x12 _x11 _x15
  have h8 : ¬ p 3 4 := fun t => c1122 h h1 _x3 t h0 _x11 _x12
  have h9 : p 4 6 := Classical.byContradiction (fun t => c1765 h h4 h5 h3 t h8 h7)
  have h10 : p 3 6 := Classical.byContradiction (fun t => c1761 h h4 h5 h3 t h8 h6)
  exact c1088 h _x3 h2 _x11 h0 h9 h10
theorem c8237 (_x19 : ¬ p 3 4) (_x18 : p 2 7) (_x12 : p 1 6) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 0 3 := fun t => c8236 h t _x18 _x12 _x11 _x15
  have h2 : p 4 5 := Classical.byContradiction (fun t => c8226 h t _x18 _x12 _x11 _x15)
  have h3 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h4 : p 0 1 := Classical.byContradiction (fun t => c8235 h t _x18 _x12 _x11 _x15)
  have h5 : ¬ p 2 6 := fun t => c702 h h3 h4 _x11 h2 _x15 t
  have h6 : ¬ p 0 7 := fun t => c822 h t h4 _x11 h2 _x15 _x18
  have h7 : ¬ p 0 2 := fun t => c738 h h3 t _x15 h2 _x11 _x12
  have h8 : ¬ p 4 7 := fun t => c8194 h t _x18 _x12 _x11 _x15
  have h9 : p 2 5 := Classical.byContradiction (fun t => c1667 h h1 h7 t h0 h8 _x19)
  have h10 : p 3 6 := Classical.byContradiction (fun t => c1761 h h6 h7 h5 t _x19 h8)
  have h11 : ¬ p 4 6 := fun t => c698 h h3 h4 _x11 h9 _x15 t
  have h12 : ¬ p 2 3 := fun t => c2158 h _x12 _x11 h2 _x15 t h10
  exact c1777 h h6 h1 h12 h5 h11 h8
theorem c8238 (_x18 : p 2 7) (_x12 : p 1 6) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h2 : ¬ p 4 7 := fun t => c8194 h t _x18 _x12 _x11 _x15
  have h3 : p 4 5 := Classical.byContradiction (fun t => c8226 h t _x18 _x12 _x11 _x15)
  have h4 : ¬ p 0 2 := fun t => c738 h h1 t _x15 h3 _x11 _x12
  have h5 : p 0 1 := Classical.byContradiction (fun t => c8235 h t _x18 _x12 _x11 _x15)
  have h6 : ¬ p 0 7 := fun t => c822 h t h5 _x11 h3 _x15 _x18
  have h7 : ¬ p 2 6 := fun t => c702 h h1 h5 _x11 h3 _x15 t
  have h8 : ¬ p 0 3 := fun t => c8236 h t _x18 _x12 _x11 _x15
  have h9 : p 3 4 := Classical.byContradiction (fun t => c8237 h t _x18 _x12 _x11 _x15)
  have h10 : ¬ p 3 6 := fun t => c1086 h h1 h5 _x11 h3 h9 t
  have h11 : p 3 5 := Classical.byContradiction (fun t => c1833 h h6 h4 h7 h10 t h0)
  have h12 : p 2 5 := Classical.byContradiction (fun t => c1857 h h6 h8 h10 h7 t h0)
  have h13 : ¬ p 0 4 := fun t => c1154 h h1 t h9 h11 _x11 _x12
  have h14 : ¬ p 4 6 := fun t => c1082 h h1 h5 _x11 h11 h9 t
  have h15 : ¬ p 1 7 := fun t => c2276 h t _x11 h11 h9 _x15 _x18
  have h16 : p 5 6 := Classical.byContradiction (fun t => c1911 h h13 h4 h7 t h0 h2)
  have h17 : ¬ p 1 3 := fun t => c5993 h h14 h12 h4 h6 h8 h1 h10 h15 t h2 h16
  exact c1351 h h6 h13 h14 h10 h17 h15
theorem c8239 (_x23 : p 4 5) (_x19 : p 3 4) (_x7 : ¬ p 0 7) (_x25 : ¬ p 4 7) (_x2 : ¬ p 0 2) (_x3 : ¬ p 0 3) (_x1 : p 0 1) (_x12 : p 1 6) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 2 7 := fun t => c8238 h t _x12 _x11 _x15
  have h2 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h3 : ¬ p 2 6 := fun t => c702 h h2 _x1 _x11 _x23 _x15 t
  have h4 : ¬ p 3 6 := fun t => c1086 h h2 _x1 _x11 _x23 _x19 t
  have h5 : p 0 4 := Classical.byContradiction (fun t => c1787 h t _x3 h4 h3 h1 _x25)
  have h6 : p 5 6 := Classical.byContradiction (fun t => c1847 h _x3 _x2 h1 h0 t h4)
  have h7 : p 2 5 := Classical.byContradiction (fun t => c1857 h _x7 _x3 h4 h3 t h0)
  exact c718 h h5 _x1 _x12 h6 h7 _x15
theorem c8240 (_x19 : p 3 4) (_x7 : ¬ p 0 7) (_x25 : ¬ p 4 7) (_x2 : ¬ p 0 2) (_x3 : ¬ p 0 3) (_x1 : p 0 1) (_x12 : p 1 6) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 2 7 := fun t => c8238 h t _x12 _x11 _x15
  have h2 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h3 : ¬ p 4 5 := fun t => c8239 h t _x19 _x7 _x25 _x2 _x3 _x1 _x12 _x11 _x15
  have h4 : p 3 5 := Classical.byContradiction (fun t => c1675 h _x3 _x2 h1 _x25 h3 t)
  have h5 : ¬ p 4 6 := fun t => c1082 h h2 _x1 _x11 h4 _x19 t
  have h6 : ¬ p 2 6 := fun t => c2156 h _x12 _x11 h4 _x19 _x15 t
  exact c1905 h _x7 _x2 h6 h5 h3 h0
theorem c8241 (_x7 : ¬ p 0 7) (_x25 : ¬ p 4 7) (_x2 : ¬ p 0 2) (_x3 : ¬ p 0 3) (_x1 : p 0 1) (_x12 : p 1 6) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 2 7 := fun t => c8238 h t _x12 _x11 _x15
  have h2 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h3 : ¬ p 3 4 := fun t => c8240 h t _x7 _x25 _x2 _x3 _x1 _x12 _x11 _x15
  have h4 : p 2 5 := Classical.byContradiction (fun t => c1667 h _x3 _x2 t h0 _x25 h3)
  have h5 : p 4 5 := Classical.byContradiction (fun t => c1679 h _x3 _x2 h1 h0 t h3)
  have h6 : ¬ p 4 6 := fun t => c698 h h2 _x1 _x11 h4 _x15 t
  have h7 : ¬ p 2 6 := fun t => c702 h h2 _x1 _x11 h5 _x15 t
  exact c1781 h _x7 _x3 h3 h6 h7 h1
theorem c8242 (_x19 : ¬ p 3 4) (_x25 : ¬ p 4 7) (_x2 : ¬ p 0 2) (_x3 : ¬ p 0 3) (_x1 : p 0 1) (_x12 : p 1 6) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 0 7 := Classical.byContradiction (fun t => c8241 h t _x25 _x2 _x3 _x1 _x12 _x11 _x15)
  have h2 : ¬ p 2 7 := fun t => c8238 h t _x12 _x11 _x15
  have h3 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h4 : p 2 5 := Classical.byContradiction (fun t => c1667 h _x3 _x2 t h0 _x25 _x19)
  have h5 : p 4 5 := Classical.byContradiction (fun t => c1679 h _x3 _x2 h2 h0 t _x19)
  have h6 : ¬ p 0 4 := fun t => c770 h h3 t _x15 h4 _x11 _x12
  have h7 : ¬ p 4 6 := fun t => c698 h h3 _x1 _x11 h4 _x15 t
  have h8 : ¬ p 2 6 := fun t => c702 h h3 _x1 _x11 h5 _x15 t
  have h9 : p 3 5 := Classical.byContradiction (fun t => c1677 h h6 _x2 h2 h0 t _x19)
  have h10 : p 5 6 := Classical.byContradiction (fun t => c1911 h h6 _x2 h8 t h0 _x25)
  have h11 : p 3 7 := Classical.byContradiction (fun t => c1793 h h6 _x3 t h2 h8 h7)
  exact c1382 h h1 _x1 _x12 h10 h9 h11
theorem c8243 (_x23 : p 4 5) (_x25 : ¬ p 4 7) (_x2 : ¬ p 0 2) (_x3 : ¬ p 0 3) (_x1 : p 0 1) (_x12 : p 1 6) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 3 4 := Classical.byContradiction (fun t => c8242 h t _x25 _x2 _x3 _x1 _x12 _x11 _x15)
  have h2 : p 0 7 := Classical.byContradiction (fun t => c8241 h t _x25 _x2 _x3 _x1 _x12 _x11 _x15)
  have h3 : ¬ p 2 7 := fun t => c8238 h t _x12 _x11 _x15
  have h4 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h5 : ¬ p 2 6 := fun t => c702 h h4 _x1 _x11 _x23 _x15 t
  have h6 : ¬ p 3 6 := fun t => c1086 h h4 _x1 _x11 _x23 h1 t
  have h7 : p 0 4 := Classical.byContradiction (fun t => c1787 h t _x3 h6 h5 h3 _x25)
  have h8 : p 0 5 := Classical.byContradiction (fun t => c1859 h t _x3 h6 h5 h3 h0)
  have h9 : p 5 6 := Classical.byContradiction (fun t => c1847 h _x3 _x2 h3 h0 t h6)
  have h10 : p 4 6 := Classical.byContradiction (fun t => c1775 h _x3 _x2 h3 _x25 t h6)
  have h11 : ¬ p 2 5 := fun t => c718 h h7 _x1 _x12 h9 t _x15
  have h12 : ¬ p 1 3 := fun t => c1150 h h4 h7 h1 t _x11 h9
  have h13 : ¬ p 1 7 := fun t => c1490 h h2 h8 _x23 h10 _x12 t
  exact c555 h _x3 _x2 h11 h0 h13 h12
theorem c8244 (_x25 : ¬ p 4 7) (_x2 : ¬ p 0 2) (_x3 : ¬ p 0 3) (_x1 : p 0 1) (_x12 : p 1 6) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 2 7 := fun t => c8238 h t _x12 _x11 _x15
  have h1 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h2 : p 0 7 := Classical.byContradiction (fun t => c8241 h t _x25 _x2 _x3 _x1 _x12 _x11 _x15)
  have h3 : p 3 4 := Classical.byContradiction (fun t => c8242 h t _x25 _x2 _x3 _x1 _x12 _x11 _x15)
  have h4 : ¬ p 4 5 := fun t => c8243 h t _x25 _x2 _x3 _x1 _x12 _x11 _x15
  have h5 : p 3 5 := Classical.byContradiction (fun t => c1675 h _x3 _x2 h0 _x25 h4 t)
  have h6 : ¬ p 3 7 := fun t => c1432 h h2 h1 _x12 _x11 h5 t
  have h7 : ¬ p 4 6 := fun t => c1082 h h1 _x1 _x11 h5 h3 t
  have h8 : ¬ p 2 6 := fun t => c2156 h _x12 _x11 h5 h3 _x15 t
  exact c1767 h _x3 _x2 h8 h7 _x25 h6
theorem c8245 (_x7 : p 0 7) (_x2 : ¬ p 0 2) (_x3 : ¬ p 0 3) (_x1 : p 0 1) (_x12 : p 1 6) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 4 7 := Classical.byContradiction (fun t => c8244 h t _x2 _x3 _x1 _x12 _x11 _x15)
  have h2 : ¬ p 2 7 := fun t => c8238 h t _x12 _x11 _x15
  have h3 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h4 : ¬ p 2 6 := fun t => c922 h _x7 _x1 _x12 t _x15 h1
  have h5 : ¬ p 4 5 := fun t => c1504 h _x7 h3 _x12 _x11 t h1
  have h6 : ¬ p 1 2 := fun t => c974 h _x7 h3 _x12 t _x15 h1
  have h7 : ¬ p 2 5 := fun t => c818 h _x7 _x1 _x11 t _x15 h1
  have h8 : p 3 4 := Classical.byContradiction (fun t => c1679 h _x3 _x2 h2 h0 h5 t)
  have h9 : ¬ p 3 6 := fun t => c1306 h _x7 _x1 _x12 t h8 h1
  have h10 : ¬ p 3 5 := fun t => c1202 h _x7 _x1 _x11 t h8 h1
  have h11 : p 0 5 := Classical.byContradiction (fun t => c1859 h t _x3 h9 h4 h2 h0)
  have h12 : p 1 7 := Classical.byContradiction (fun t => c2361 h t h6 h4 h9 h10 h0)
  have h13 : p 4 6 := Classical.byContradiction (fun t => c1543 h _x3 _x2 h7 h5 t h9)
  exact c1488 h h3 h11 _x11 h12 h1 h13
theorem c8246 (_x17 : ¬ p 2 6) (_x23 : ¬ p 4 5) (_x19 : p 3 4) (_x7 : ¬ p 0 7) (_x25 : p 4 7) (_x2 : ¬ p 0 2) (_x3 : ¬ p 0 3) (_x1 : p 0 1) (_x18 : ¬ p 2 7) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h2 : p 4 6 := Classical.byContradiction (fun t => c1905 h _x7 _x2 _x17 t _x23 h0)
  have h3 : ¬ p 2 5 := fun t => c698 h h1 _x1 _x11 t _x15 h2
  have h4 : ¬ p 3 5 := fun t => c1082 h h1 _x1 _x11 t _x19 h2
  have h5 : p 3 6 := Classical.byContradiction (fun t => c1857 h _x7 _x3 t _x17 h3 h0)
  have h6 : p 5 6 := Classical.byContradiction (fun t => c1853 h _x7 _x3 h4 t _x17 _x18)
  have h7 : ¬ p 1 2 := fun t => c126 h h1 _x1 t _x15 _x19 h5
  have h8 : ¬ p 1 7 := fun t => c2550 h t _x11 h6 h5 _x19 _x25
  have h9 : ¬ p 0 4 := fun t => c1090 h t _x1 _x11 h6 h5 _x19
  exact c895 h _x7 h9 _x23 h3 h7 h8
theorem c8247 (_x23 : ¬ p 4 5) (_x19 : p 3 4) (_x2 : ¬ p 0 2) (_x3 : ¬ p 0 3) (_x1 : p 0 1) (_x12 : p 1 6) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 0 7 := fun t => c8245 h t _x2 _x3 _x1 _x12 _x11 _x15
  have h2 : p 4 7 := Classical.byContradiction (fun t => c8244 h t _x2 _x3 _x1 _x12 _x11 _x15)
  have h3 : ¬ p 2 7 := fun t => c8238 h t _x12 _x11 _x15
  have h4 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h5 : p 2 6 := Classical.byContradiction (fun t => c8246 h t _x23 _x19 h1 h2 _x2 _x3 _x1 h3 _x11 _x15)
  have h6 : ¬ p 1 7 := fun t => c934 h h4 _x1 t h2 _x15 h5
  have h7 : ¬ p 1 3 := fun t => c138 h h4 _x1 t _x19 _x15 h5
  have h8 : ¬ p 3 5 := fun t => c2156 h _x12 _x11 t _x19 _x15 h5
  have h9 : p 1 4 := Classical.byContradiction (fun t => c1249 h h1 _x3 h8 _x23 t h6)
  have h10 : p 0 5 := Classical.byContradiction (fun t => c557 h t _x2 h3 h6 h7 h8)
  have h11 : p 2 5 := Classical.byContradiction (fun t => c555 h _x3 _x2 t h0 h6 h7)
  exact c788 h h4 h10 h11 _x15 h9 _x12
theorem c8248 (_x19 : p 3 4) (_x2 : ¬ p 0 2) (_x3 : ¬ p 0 3) (_x1 : p 0 1) (_x12 : p 1 6) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 0 7 := fun t => c8245 h t _x2 _x3 _x1 _x12 _x11 _x15
  have h2 : p 4 7 := Classical.byContradiction (fun t => c8244 h t _x2 _x3 _x1 _x12 _x11 _x15)
  have h3 : ¬ p 2 7 := fun t => c8238 h t _x12 _x11 _x15
  have h4 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h5 : p 4 5 := Classical.byContradiction (fun t => c8247 h t _x19 _x2 _x3 _x1 _x12 _x11 _x15)
  have h6 : ¬ p 2 6 := fun t => c702 h h4 _x1 _x11 h5 _x15 t
  have h7 : ¬ p 3 6 := fun t => c1086 h h4 _x1 _x11 h5 _x19 t
  have h8 : p 0 5 := Classical.byContradiction (fun t => c1859 h t _x3 h7 h6 h3 h0)
  have h9 : p 3 5 := Classical.byContradiction (fun t => c1833 h h1 _x2 h6 h7 t h0)
  have h10 : p 2 5 := Classical.byContradiction (fun t => c1857 h h1 _x3 h7 h6 t h0)
  have h11 : ¬ p 1 2 := fun t => c6 h h8 _x1 t _x15 _x19 h9
  have h12 : ¬ p 4 6 := fun t => c714 h h8 _x1 _x12 t _x15 h10
  exact c8181 h h11 h12 h10 h1 h6 _x2 _x3 h2 _x12 _x11 _x15
theorem c8249 (_x2 : ¬ p 0 2) (_x3 : ¬ p 0 3) (_x1 : p 0 1) (_x12 : p 1 6) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 2 7 := fun t => c8238 h t _x12 _x11 _x15
  have h2 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h3 : p 4 7 := Classical.byContradiction (fun t => c8244 h t _x2 _x3 _x1 _x12 _x11 _x15)
  have h4 : ¬ p 0 7 := fun t => c8245 h t _x2 _x3 _x1 _x12 _x11 _x15
  have h5 : ¬ p 3 4 := fun t => c8248 h t _x2 _x3 _x1 _x12 _x11 _x15
  have h6 : p 4 5 := Classical.byContradiction (fun t => c1679 h _x3 _x2 h1 h0 t h5)
  have h7 : ¬ p 2 6 := fun t => c702 h h2 _x1 _x11 h6 _x15 t
  have h8 : p 4 6 := Classical.byContradiction (fun t => c1781 h h4 _x3 h5 t h7 h1)
  have h9 : ¬ p 2 5 := fun t => c698 h h2 _x1 _x11 t _x15 h8
  have h10 : p 3 6 := Classical.byContradiction (fun t => c1857 h h4 _x3 t h7 h9 h0)
  have h11 : ¬ p 3 7 := fun t => c2548 h _x12 _x11 h6 h3 t h10
  have h12 : p 5 6 := Classical.byContradiction (fun t => c1839 h _x3 _x2 h7 t h0 h11)
  have h13 : p 0 4 := Classical.byContradiction (fun t => c1665 h t _x2 h9 h0 h11 h5)
  have h14 : ¬ p 1 7 := fun t => c1458 h h2 _x1 t h3 h6 h12
  have h15 : ¬ p 1 2 := fun t => c674 h h2 _x1 t _x15 h6 h12
  have h16 : ¬ p 3 5 := fun t => c1084 h h13 _x1 _x11 t h10 h8
  exact c539 h _x3 _x2 h15 h14 h0 h16
theorem c8250 (_x16 : p 2 5) (_x7 : ¬ p 0 7) (_x3 : ¬ p 0 3) (_x1 : p 0 1) (_x12 : p 1 6) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h2 : p 0 2 := Classical.byContradiction (fun t => c8249 h t _x3 _x1 _x12 _x11 _x15)
  have h3 : ¬ p 4 5 := fun t => c738 h h1 h2 _x15 t _x11 _x12
  have h4 : ¬ p 2 7 := fun t => c8238 h t _x12 _x11 _x15
  have h5 : ¬ p 0 4 := fun t => c770 h h1 t _x15 _x16 _x11 _x12
  have h6 : ¬ p 4 6 := fun t => c698 h h1 _x1 _x11 _x16 _x15 t
  have h7 : p 2 3 := Classical.byContradiction (fun t => c1691 h h5 _x3 t h4 h0 h3)
  have h8 : p 3 6 := Classical.byContradiction (fun t => c1977 h _x7 _x3 t h6 h3 h0)
  exact c386 h h1 _x1 _x11 _x16 h7 h8
theorem c8251 (_x7 : ¬ p 0 7) (_x13 : ¬ p 1 7) (_x3 : ¬ p 0 3) (_x1 : p 0 1) (_x12 : p 1 6) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h2 : p 0 2 := Classical.byContradiction (fun t => c8249 h t _x3 _x1 _x12 _x11 _x15)
  have h3 : ¬ p 4 5 := fun t => c738 h h1 h2 _x15 t _x11 _x12
  have h4 : ¬ p 2 7 := fun t => c8238 h t _x12 _x11 _x15
  have h5 : ¬ p 2 5 := fun t => c8250 h t _x7 _x3 _x1 _x12 _x11 _x15
  have h6 : p 3 4 := Classical.byContradiction (fun t => c1697 h _x7 _x3 t h3 h5 h4)
  have h7 : ¬ p 3 6 := fun t => c164 h h2 _x1 _x12 t h6 _x15
  have h8 : ¬ p 1 3 := fun t => c194 h h1 h2 _x15 h6 t _x12
  have h9 : p 4 6 := Classical.byContradiction (fun t => c1977 h _x7 _x3 h7 t h3 h0)
  have h10 : p 5 6 := Classical.byContradiction (fun t => c2389 h _x13 h8 h7 t h5 h4)
  exact c708 h h2 _x1 _x11 h10 h9 _x15
theorem c8252 (_x25 : p 4 7) (_x3 : ¬ p 0 3) (_x1 : p 0 1) (_x12 : p 1 6) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h2 : p 0 2 := Classical.byContradiction (fun t => c8249 h t _x3 _x1 _x12 _x11 _x15)
  have h3 : ¬ p 4 5 := fun t => c738 h h1 h2 _x15 t _x11 _x12
  have h4 : ¬ p 2 7 := fun t => c8238 h t _x12 _x11 _x15
  have h5 : ¬ p 1 7 := fun t => c944 h h1 h2 _x15 _x25 t _x12
  have h6 : p 0 7 := Classical.byContradiction (fun t => c8251 h t h5 _x3 _x1 _x12 _x11 _x15)
  have h7 : ¬ p 2 6 := fun t => c922 h h6 _x1 _x12 t _x15 _x25
  have h8 : ¬ p 1 2 := fun t => c974 h h6 h1 _x12 t _x15 _x25
  have h9 : p 4 6 := Classical.byContradiction (fun t => c2433 h h5 h8 h7 t h3 h0)
  have h10 : ¬ p 5 6 := fun t => c708 h h2 _x1 _x11 t h9 _x15
  have h11 : ¬ p 0 5 := fun t => c1486 h h6 t _x11 _x12 h9 _x25
  have h12 : p 1 4 := Classical.byContradiction (fun t => c2453 h h5 t h3 h10 h7 h4)
  have h13 : p 3 6 := Classical.byContradiction (fun t => c1859 h h11 _x3 t h7 h4 h0)
  have h14 : p 3 7 := Classical.byContradiction (fun t => c1865 h h11 _x3 t h4 h7 h10)
  exact c1302 h h6 _x1 h12 h9 h13 h14
theorem c8253 (_x24 : p 4 6) (_x3 : ¬ p 0 3) (_x1 : p 0 1) (_x12 : p 1 6) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 4 7 := fun t => c8252 h t _x3 _x1 _x12 _x11 _x15
  have h1 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h2 : p 0 2 := Classical.byContradiction (fun t => c8249 h t _x3 _x1 _x12 _x11 _x15)
  have h3 : ¬ p 4 5 := fun t => c738 h h1 h2 _x15 t _x11 _x12
  have h4 : ¬ p 2 7 := fun t => c8238 h t _x12 _x11 _x15
  have h5 : ¬ p 2 5 := fun t => c698 h h1 _x1 _x11 t _x15 _x24
  have h6 : ¬ p 0 5 := fun t => c740 h t h2 _x15 _x24 _x12 _x11
  have h7 : p 2 3 := Classical.byContradiction (fun t => c1689 h h6 _x3 t h4 h0 h3)
  have h8 : p 3 4 := Classical.byContradiction (fun t => c1699 h h6 _x3 t h0 h4 h5)
  exact c168 h h2 _x1 _x12 _x24 h8 h7
theorem c8254 (_x5 : ¬ p 0 5) (_x3 : ¬ p 0 3) (_x1 : p 0 1) (_x12 : p 1 6) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 4 6 := fun t => c8253 h t _x3 _x1 _x12 _x11 _x15
  have h2 : ¬ p 4 7 := fun t => c8252 h t _x3 _x1 _x12 _x11 _x15
  have h3 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h4 : p 0 2 := Classical.byContradiction (fun t => c8249 h t _x3 _x1 _x12 _x11 _x15)
  have h5 : ¬ p 4 5 := fun t => c738 h h3 h4 _x15 t _x11 _x12
  have h6 : ¬ p 2 7 := fun t => c8238 h t _x12 _x11 _x15
  have h7 : p 2 3 := Classical.byContradiction (fun t => c1689 h _x5 _x3 t h6 h2 h5)
  have h8 : p 3 6 := Classical.byContradiction (fun t => c1979 h _x5 _x3 t h1 h2 h0)
  have h9 : ¬ p 3 5 := fun t => c426 h h3 h4 h7 t _x11 _x12
  have h10 : ¬ p 2 5 := fun t => c386 h h3 _x1 _x11 t h7 h8
  have h11 : ¬ p 0 4 := fun t => c162 h t _x1 _x12 h8 h7 _x15
  exact c1703 h h11 _x3 h9 h10 h6 h2
theorem c8255 (_x14 : p 2 3) (_x16 : ¬ p 2 5) (_x5 : p 0 5) (_x24 : ¬ p 4 6) (_x25 : ¬ p 4 7) (_x2 : p 0 2) (_x18 : ¬ p 2 7) (_x12 : p 1 6) (_x11 : p 1 5) (_x6 : p 0 6) : False := by
  have h0 : ¬ p 3 5 := fun t => c426 h _x6 _x2 _x14 t _x11 _x12
  have h1 : ¬ p 3 6 := fun t => c428 h _x5 _x2 _x14 t _x12 _x11
  exact c2613 h _x18 _x16 h0 h1 _x24 _x25
theorem c8256 (_x16 : ¬ p 2 5) (_x7 : p 0 7) (_x5 : p 0 5) (_x24 : ¬ p 4 6) (_x25 : ¬ p 4 7) (_x2 : p 0 2) (_x3 : ¬ p 0 3) (_x12 : p 1 6) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h2 : ¬ p 4 5 := fun t => c738 h h1 _x2 _x15 t _x11 _x12
  have h3 : ¬ p 2 7 := fun t => c8238 h t _x12 _x11 _x15
  have h4 : ¬ p 2 3 := fun t => c8255 h t _x16 _x5 _x24 _x25 _x2 h3 _x12 _x11 h1
  have h5 : p 0 4 := Classical.byContradiction (fun t => c1691 h t _x3 h4 h3 h0 h2)
  have h6 : p 3 6 := Classical.byContradiction (fun t => c2579 h _x16 h4 t _x24 _x25 h0)
  have h7 : ¬ p 2 6 := fun t => c772 h _x5 h5 _x15 t _x12 _x11
  have h8 : ¬ p 3 7 := fun t => c1414 h _x7 _x5 _x11 _x12 h6 t
  exact c2589 h h7 h4 h8 h0 h2 _x24
theorem c8257 (_x7 : p 0 7) (_x3 : ¬ p 0 3) (_x1 : p 0 1) (_x12 : p 1 6) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 0 5 := Classical.byContradiction (fun t => c8254 h t _x3 _x1 _x12 _x11 _x15)
  have h2 : ¬ p 4 6 := fun t => c8253 h t _x3 _x1 _x12 _x11 _x15
  have h3 : ¬ p 4 7 := fun t => c8252 h t _x3 _x1 _x12 _x11 _x15
  have h4 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h5 : p 0 2 := Classical.byContradiction (fun t => c8249 h t _x3 _x1 _x12 _x11 _x15)
  have h6 : ¬ p 4 5 := fun t => c738 h h4 h5 _x15 t _x11 _x12
  have h7 : ¬ p 2 7 := fun t => c8238 h t _x12 _x11 _x15
  have h8 : p 2 5 := Classical.byContradiction (fun t => c8256 h t _x7 h1 h2 h3 h5 _x3 _x12 _x11 _x15)
  have h9 : ¬ p 0 4 := fun t => c770 h h4 t _x15 h8 _x11 _x12
  have h10 : p 2 3 := Classical.byContradiction (fun t => c1691 h h9 _x3 t h7 h0 h6)
  have h11 : ¬ p 3 6 := fun t => c402 h h1 _x1 _x12 t h10 h8
  have h12 : ¬ p 3 5 := fun t => c426 h h4 h5 h10 t _x11 _x12
  have h13 : ¬ p 1 3 := fun t => c476 h h4 h1 h8 h10 t _x12
  have h14 : p 2 6 := Classical.byContradiction (fun t => c2631 h h7 t h11 h12 h6 h3)
  have h15 : p 1 7 := Classical.byContradiction (fun t => c2505 h t h13 h11 h2 h6 h0)
  exact c1052 h _x7 h4 h14 h8 _x11 h15
theorem c8258 (_x3 : ¬ p 0 3) (_x1 : p 0 1) (_x12 : p 1 6) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h2 : p 0 2 := Classical.byContradiction (fun t => c8249 h t _x3 _x1 _x12 _x11 _x15)
  have h3 : ¬ p 4 5 := fun t => c738 h h1 h2 _x15 t _x11 _x12
  have h4 : ¬ p 4 7 := fun t => c8252 h t _x3 _x1 _x12 _x11 _x15
  have h5 : ¬ p 4 6 := fun t => c8253 h t _x3 _x1 _x12 _x11 _x15
  have h6 : p 0 5 := Classical.byContradiction (fun t => c8254 h t _x3 _x1 _x12 _x11 _x15)
  have h7 : ¬ p 0 7 := fun t => c8257 h t _x3 _x1 _x12 _x11 _x15
  have h8 : p 3 6 := Classical.byContradiction (fun t => c1977 h h7 _x3 t h5 h3 h0)
  have h9 : ¬ p 2 5 := fun t => c8250 h t h7 _x3 _x1 _x12 _x11 _x15
  have h10 : ¬ p 2 3 := fun t => c428 h h6 h2 t h8 _x12 _x11
  exact c1685 h h7 _x3 h10 h9 h3 h4
theorem c8259 (_x7 : ¬ p 0 7) (_x23 : ¬ p 4 5) (_x14 : ¬ p 2 3) (_x24 : ¬ p 4 6) (_x3 : p 0 3) (_x1 : p 0 1) (_x12 : p 1 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h2 : p 2 6 := Classical.byContradiction (fun t => c1905 h _x7 h1 t _x24 _x23 h0)
  have h3 : p 3 4 := Classical.byContradiction (fun t => c1633 h _x7 h1 _x14 t _x23 h0)
  exact c160 h _x3 _x1 _x12 h2 _x15 h3
theorem c8260 (_x23 : ¬ p 4 5) (_x21 : p 3 6) (_x14 : ¬ p 2 3) (_x5 : p 0 5) (_x24 : ¬ p 4 6) (_x1 : p 0 1) (_x12 : p 1 6) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 0 3 := Classical.byContradiction (fun t => c8258 h t _x1 _x12 _x11 _x15)
  have h2 : ¬ p 0 2 := fun t => c5541 h h1 t
  have h3 : p 0 7 := Classical.byContradiction (fun t => c8259 h t _x23 _x14 _x24 h1 _x1 _x12 _x15)
  have h4 : ¬ p 3 7 := fun t => c1414 h h3 _x5 _x11 _x12 _x21 t
  have h5 : p 2 6 := Classical.byContradiction (fun t => c2589 h t _x14 h4 h0 _x23 _x24)
  have h6 : p 0 4 := Classical.byContradiction (fun t => c1643 h t h2 _x14 h4 h0 _x23)
  exact c772 h _x5 h6 _x15 h5 _x12 _x11
theorem c8261 (_x14 : ¬ p 2 3) (_x16 : ¬ p 2 5) (_x5 : p 0 5) (_x25 : ¬ p 4 7) (_x24 : ¬ p 4 6) (_x1 : p 0 1) (_x12 : p 1 6) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 0 3 := Classical.byContradiction (fun t => c8258 h t _x1 _x12 _x11 _x15)
  have h2 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h3 : p 3 6 := Classical.byContradiction (fun t => c2579 h _x16 _x14 t _x24 _x25 h0)
  have h4 : p 4 5 := Classical.byContradiction (fun t => c8260 h t h3 _x14 _x5 _x24 _x1 _x12 _x11 _x15)
  have h5 : ¬ p 2 6 := fun t => c702 h h2 _x1 _x11 h4 _x15 t
  have h6 : ¬ p 3 4 := fun t => c1086 h h2 _x1 _x11 h4 t h3
  have h7 : ¬ p 1 4 := fun t => c1134 h _x5 h1 h3 _x12 t h4
  have h8 : ¬ p 1 2 := fun t => c792 h h2 _x5 h4 _x15 t _x12
  have h9 : ¬ p 0 4 := fun t => c1136 h t h1 h3 _x12 _x11 h4
  have h10 : p 3 5 := Classical.byContradiction (fun t => c2575 h h5 _x14 t h0 _x25 _x24)
  have h11 : p 3 7 := Classical.byContradiction (fun t => c2625 h h5 _x16 h0 t h6 _x24)
  have h12 : p 0 7 := Classical.byContradiction (fun t => c877 h t h9 h7 h8 _x16 h0)
  exact c1432 h h12 h2 _x12 _x11 h10 h11
theorem c8262 (_x21 : p 3 6) (_x13 : p 1 7) (_x7 : p 0 7) (_x10 : ¬ p 1 4) (_x17 : ¬ p 2 6) (_x14 : p 2 3) (_x5 : p 0 5) (_x25 : ¬ p 4 7) (_x3 : p 0 3) (_x11 : p 1 5) (_x6 : p 0 6) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 1 2 := fun t => c470 h _x6 _x5 _x11 t _x14 _x21
  have h2 : ¬ p 5 6 := fun t => c1406 h _x7 _x3 _x21 t _x11 _x13
  exact c2439 h _x10 h1 _x17 h2 h0 _x25
theorem c8263 (_x16 : ¬ p 2 5) (_x5 : p 0 5) (_x25 : ¬ p 4 7) (_x24 : ¬ p 4 6) (_x1 : p 0 1) (_x12 : p 1 6) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 0 3 := Classical.byContradiction (fun t => c8258 h t _x1 _x12 _x11 _x15)
  have h2 : ¬ p 0 2 := fun t => c5541 h h1 t
  have h3 : ¬ p 2 7 := fun t => c8238 h t _x12 _x11 _x15
  have h4 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h5 : p 2 3 := Classical.byContradiction (fun t => c8261 h t _x16 _x5 _x25 _x24 _x1 _x12 _x11 _x15)
  have h6 : ¬ p 4 5 := fun t => c46 h h1 _x1 _x11 t _x15 h5
  have h7 : ¬ p 2 6 := fun t => c460 h _x5 h1 h5 t _x12 _x11
  have h8 : ¬ p 1 4 := fun t => c218 h h4 h1 h5 _x15 t _x12
  have h9 : p 0 7 := Classical.byContradiction (fun t => c1905 h t h2 h7 _x24 h6 h0)
  have h10 : p 1 7 := Classical.byContradiction (fun t => c2457 h t h8 _x24 h7 _x16 h0)
  have h11 : ¬ p 3 6 := fun t => c8262 h t h10 h9 h8 h7 h5 _x5 _x25 h1 _x11 h4
  have h12 : p 3 5 := Classical.byContradiction (fun t => c2631 h h3 h7 h11 t h6 _x25)
  have h13 : p 3 7 := Classical.byContradiction (fun t => c2619 h h7 _x16 h6 _x25 t h11)
  exact c1432 h h9 h4 _x12 _x11 h12 h13
theorem c8266 (_x7 : p 0 7) (_x26 : p 5 6) (_x20 : p 3 5) (_x10 : ¬ p 1 4) (_x4 : ¬ p 0 4) (_x14 : ¬ p 2 3) (_x3 : p 0 3) (_x12 : p 1 6) (_x11 : p 1 5) (_x6 : p 0 6) : False := by
  have h0 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h1 : ¬ p 3 7 := fun t => c1432 h _x7 _x6 _x12 _x11 _x20 t
  have h2 : ¬ p 1 7 := fun t => c1398 h _x7 _x3 _x20 _x26 _x12 t
  exact c307 h _x4 h0 _x14 h1 h2 _x10
theorem c8267 (_x5 : p 0 5) (_x25 : ¬ p 4 7) (_x24 : ¬ p 4 6) (_x1 : p 0 1) (_x12 : p 1 6) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 0 3 := Classical.byContradiction (fun t => c8258 h t _x1 _x12 _x11 _x15)
  have h2 : ¬ p 0 2 := fun t => c5541 h h1 t
  have h3 : ¬ p 2 7 := fun t => c8238 h t _x12 _x11 _x15
  have h4 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h5 : p 2 5 := Classical.byContradiction (fun t => c8263 h t _x5 _x25 _x24 _x1 _x12 _x11 _x15)
  have h6 : ¬ p 2 3 := fun t => c458 h h4 h1 t h5 _x11 _x12
  have h7 : ¬ p 0 4 := fun t => c770 h h4 t _x15 h5 _x11 _x12
  have h8 : ¬ p 3 4 := fun t => c40 h h1 _x1 _x11 h5 _x15 t
  have h9 : ¬ p 1 4 := fun t => c788 h h4 _x5 h5 _x15 t _x12
  have h10 : p 3 5 := Classical.byContradiction (fun t => c1677 h h7 h2 h3 h0 t h8)
  have h11 : p 5 6 := Classical.byContradiction (fun t => c1919 h h7 h2 h3 h0 t _x24)
  have h12 : ¬ p 2 6 := fun t => c400 h h1 _x1 _x12 t h5 h10
  have h13 : ¬ p 1 2 := fun t => c464 h h4 h1 h10 h5 t _x12
  have h14 : ¬ p 0 7 := fun t => c8266 h t h11 h10 h9 h7 h6 h1 _x12 _x11 h4
  have h15 : p 1 7 := Classical.byContradiction (fun t => c949 h h14 h2 h12 _x24 h9 t)
  have h16 : p 3 7 := Classical.byContradiction (fun t => c349 h h14 h7 h9 h13 h6 t)
  exact c1386 h h4 _x1 h15 h16 h10 h11
theorem c8268 (_x25 : ¬ p 4 7) (_x24 : ¬ p 4 6) (_x1 : p 0 1) (_x12 : p 1 6) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 0 3 := Classical.byContradiction (fun t => c8258 h t _x1 _x12 _x11 _x15)
  have h2 : ¬ p 0 2 := fun t => c5541 h h1 t
  have h3 : ¬ p 2 7 := fun t => c8238 h t _x12 _x11 _x15
  have h4 : ¬ p 0 5 := fun t => c8267 h t _x25 _x24 _x1 _x12 _x11 _x15
  have h5 : p 5 6 := Classical.byContradiction (fun t => c1915 h h4 h2 h3 _x25 _x24 t)
  have h6 : p 2 6 := Classical.byContradiction (fun t => c1907 h h4 h2 t _x24 _x25 h0)
  have h7 : ¬ p 0 4 := fun t => c706 h t _x1 _x11 h5 h6 _x15
  have h8 : ¬ p 3 4 := fun t => c160 h h1 _x1 _x12 h6 _x15 t
  have h9 : ¬ p 2 3 := fun t => c394 h h1 _x1 _x11 h5 h6 t
  exact c1727 h h4 h7 h8 h9 h3 h0
theorem c8269 (_x17 : p 2 6) (_x5 : ¬ p 0 5) (_x25 : p 4 7) (_x1 : p 0 1) (_x12 : p 1 6) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : p 0 3 := Classical.byContradiction (fun t => c8258 h t _x1 _x12 _x11 _x15)
  have h1 : ¬ p 0 2 := fun t => c5541 h h0 t
  have h2 : ¬ p 2 7 := fun t => c8238 h t _x12 _x11 _x15
  have h3 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h4 : ¬ p 3 7 := fun t => c1796 h h3 h0 t _x25 _x15 _x17
  have h5 : ¬ p 3 4 := fun t => c160 h h0 _x1 _x12 _x17 _x15 t
  have h6 : ¬ p 4 5 := fun t => c702 h h3 _x1 _x11 t _x15 _x17
  exact c1669 h _x5 h1 h2 h4 h5 h6
theorem c8270 (_x19 : ¬ p 3 4) (_x16 : ¬ p 2 5) (_x4 : p 0 4) (_x17 : ¬ p 2 6) (_x5 : ¬ p 0 5) (_x25 : p 4 7) (_x24 : ¬ p 4 6) (_x2 : ¬ p 0 2) (_x1 : p 0 1) (_x11 : p 1 5) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 3 7 := Classical.byContradiction (fun t => c2625 h _x17 _x16 h0 t _x19 _x24)
  have h2 : p 3 5 := Classical.byContradiction (fun t => c1553 h _x5 _x2 _x17 _x24 _x19 t)
  exact c1204 h _x4 _x1 _x11 h2 h1 _x25
theorem c8271 (_x5 : ¬ p 0 5) (_x24 : ¬ p 4 6) (_x1 : p 0 1) (_x12 : p 1 6) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 4 7 := Classical.byContradiction (fun t => c8268 h t _x24 _x1 _x12 _x11 _x15)
  have h2 : p 0 3 := Classical.byContradiction (fun t => c8258 h t _x1 _x12 _x11 _x15)
  have h3 : ¬ p 0 2 := fun t => c5541 h h2 t
  have h4 : ¬ p 2 7 := fun t => c8238 h t _x12 _x11 _x15
  have h5 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h6 : ¬ p 2 6 := fun t => c8269 h t _x5 h1 _x1 _x12 _x11 _x15
  have h7 : p 0 4 := Classical.byContradiction (fun t => c1931 h _x5 t _x24 h6 h4 h0)
  have h8 : ¬ p 2 5 := fun t => c770 h h5 h7 _x15 t _x11 _x12
  have h9 : p 3 4 := Classical.byContradiction (fun t => c8270 h t h8 h7 h6 _x5 h1 _x24 h3 _x1 _x11)
  have h10 : ¬ p 1 2 := fun t => c224 h h5 h2 h9 _x15 t _x12
  have h11 : ¬ p 1 7 := fun t => c1328 h h5 h2 h9 h1 t _x12
  have h12 : ¬ p 4 5 := fun t => c1122 h h5 h2 h9 t _x11 _x12
  exact c2433 h h11 h10 h6 _x24 h12 h0
theorem c8272 (_x19 : p 3 4) (_x4 : p 0 4) (_x5 : p 0 5) (_x25 : p 4 7) (_x3 : p 0 3) (_x12 : p 1 6) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 2 6 := fun t => c772 h _x5 _x4 _x15 t _x12 _x11
  have h2 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h3 : ¬ p 1 2 := fun t => c224 h h2 _x3 _x19 _x15 t _x12
  have h4 : ¬ p 1 7 := fun t => c1328 h h2 _x3 _x19 _x25 t _x12
  have h5 : ¬ p 3 6 := fun t => c1156 h _x5 _x4 _x19 t _x12 _x11
  have h6 : ¬ p 3 5 := fun t => c1154 h h2 _x4 _x19 t _x11 _x12
  exact c2361 h h4 h3 h1 h5 h6 h0
theorem c8273 (_x4 : p 0 4) (_x24 : ¬ p 4 6) (_x1 : p 0 1) (_x12 : p 1 6) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 0 5 := Classical.byContradiction (fun t => c8271 h t _x24 _x1 _x12 _x11 _x15)
  have h2 : p 4 7 := Classical.byContradiction (fun t => c8268 h t _x24 _x1 _x12 _x11 _x15)
  have h3 : p 0 3 := Classical.byContradiction (fun t => c8258 h t _x1 _x12 _x11 _x15)
  have h4 : ¬ p 2 7 := fun t => c8238 h t _x12 _x11 _x15
  have h5 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h6 : ¬ p 2 6 := fun t => c772 h h1 _x4 _x15 t _x12 _x11
  have h7 : ¬ p 2 5 := fun t => c770 h h5 _x4 _x15 t _x11 _x12
  have h8 : ¬ p 3 4 := fun t => c8272 h t _x4 h1 h2 h3 _x12 _x11 _x15
  have h9 : p 3 7 := Classical.byContradiction (fun t => c2625 h h6 h7 h0 t h8 _x24)
  have h10 : p 3 5 := Classical.byContradiction (fun t => c2633 h h4 h6 _x24 h8 t h0)
  exact c1204 h _x4 _x1 _x11 h10 h9 h2
theorem c8274 (_x16 : ¬ p 2 5) (_x17 : ¬ p 2 6) (_x20 : p 3 5) (_x19 : ¬ p 3 4) (_x4 : ¬ p 0 4) (_x24 : ¬ p 4 6) (_x12 : p 1 6) (_x11 : p 1 5) (_x6 : p 0 6) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 0 7 := Classical.byContradiction (fun t => c1929 h t _x4 _x24 _x17 _x16 h0)
  have h2 : p 3 7 := Classical.byContradiction (fun t => c2625 h _x17 _x16 h0 t _x19 _x24)
  exact c1432 h h1 _x6 _x12 _x11 _x20 h2
theorem c8275 (_x17 : ¬ p 2 6) (_x19 : ¬ p 3 4) (_x24 : ¬ p 4 6) (_x1 : p 0 1) (_x12 : p 1 6) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 0 3 := Classical.byContradiction (fun t => c8258 h t _x1 _x12 _x11 _x15)
  have h2 : ¬ p 0 2 := fun t => c5541 h h1 t
  have h3 : ¬ p 2 7 := fun t => c8238 h t _x12 _x11 _x15
  have h4 : ¬ p 0 4 := fun t => c8273 h t _x24 _x1 _x12 _x11 _x15
  have h5 : p 3 5 := Classical.byContradiction (fun t => c1677 h h4 h2 h3 h0 t _x19)
  have h6 : p 5 6 := Classical.byContradiction (fun t => c1919 h h4 h2 h3 h0 t _x24)
  have h7 : p 0 5 := Classical.byContradiction (fun t => c8271 h t _x24 _x1 _x12 _x11 _x15)
  have h8 : p 4 7 := Classical.byContradiction (fun t => c8268 h t _x24 _x1 _x12 _x11 _x15)
  have h9 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h10 : p 2 5 := Classical.byContradiction (fun t => c8274 h t _x17 h5 _x19 h4 _x24 _x12 _x11 h9)
  have h11 : ¬ p 0 7 := fun t => c1966 h t h9 h6 h10 _x15 h8
  have h12 : ¬ p 1 7 := fun t => c834 h h7 _x1 t h8 _x15 h10
  have h13 : ¬ p 1 4 := fun t => c788 h h9 h7 h10 _x15 t _x12
  exact c949 h h11 h2 _x17 _x24 h13 h12
theorem c8276 (_x17 : p 2 6) (_x24 : ¬ p 4 6) (_x1 : p 0 1) (_x12 : p 1 6) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 0 4 := fun t => c8273 h t _x24 _x1 _x12 _x11 _x15
  have h2 : p 0 5 := Classical.byContradiction (fun t => c8271 h t _x24 _x1 _x12 _x11 _x15)
  have h3 : p 4 7 := Classical.byContradiction (fun t => c8268 h t _x24 _x1 _x12 _x11 _x15)
  have h4 : p 0 3 := Classical.byContradiction (fun t => c8258 h t _x1 _x12 _x11 _x15)
  have h5 : ¬ p 0 2 := fun t => c5541 h h4 t
  have h6 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h7 : ¬ p 3 7 := fun t => c1796 h h6 h4 t h3 _x15 _x17
  have h8 : ¬ p 4 5 := fun t => c702 h h6 _x1 _x11 t _x15 _x17
  have h9 : ¬ p 2 3 := fun t => c460 h h2 h4 t _x17 _x12 _x11
  exact c1643 h h1 h5 h9 h7 h0 h8
theorem c8277 (_x24 : ¬ p 4 6) (_x1 : p 0 1) (_x12 : p 1 6) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 0 3 := Classical.byContradiction (fun t => c8258 h t _x1 _x12 _x11 _x15)
  have h2 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h3 : p 4 7 := Classical.byContradiction (fun t => c8268 h t _x24 _x1 _x12 _x11 _x15)
  have h4 : ¬ p 2 6 := fun t => c8276 h t _x24 _x1 _x12 _x11 _x15
  have h5 : p 3 4 := Classical.byContradiction (fun t => c8275 h h4 t _x24 _x1 _x12 _x11 _x15)
  have h6 : ¬ p 1 2 := fun t => c224 h h2 h1 h5 _x15 t _x12
  have h7 : ¬ p 1 7 := fun t => c1328 h h2 h1 h5 h3 t _x12
  have h8 : ¬ p 4 5 := fun t => c1122 h h2 h1 h5 t _x11 _x12
  exact c2433 h h7 h6 h4 _x24 h8 h0
theorem c8278 (_x25 : p 4 7) (_x5 : ¬ p 0 5) (_x20 : ¬ p 3 5) (_x8 : ¬ p 1 2) (_x19 : p 3 4) (_x24 : p 4 6) (_x3 : p 0 3) (_x1 : p 0 1) (_x12 : p 1 6) (_x6 : p 0 6) : False := by
  have h0 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h1 : ¬ p 3 7 := fun t => c1312 h _x3 _x1 _x12 _x24 _x25 t
  have h2 : ¬ p 1 7 := fun t => c1328 h _x6 _x3 _x19 _x25 t _x12
  exact c537 h _x5 h0 _x8 h2 h1 _x20
theorem c8279 (_x19 : p 3 4) (_x1 : p 0 1) (_x12 : p 1 6) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : p 0 3 := Classical.byContradiction (fun t => c8258 h t _x1 _x12 _x11 _x15)
  have h1 : p 4 6 := Classical.byContradiction (fun t => c8277 h t _x1 _x12 _x11 _x15)
  have h2 : ¬ p 2 3 := fun t => c166 h h0 _x1 _x12 h1 _x15 t
  have h3 : ¬ p 0 2 := fun t => c5541 h h0 t
  have h4 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h5 : ¬ p 1 2 := fun t => c224 h h4 h0 _x19 _x15 t _x12
  have h6 : ¬ p 2 6 := fun t => c160 h h0 _x1 _x12 t _x15 _x19
  have h7 : ¬ p 4 5 := fun t => c1122 h h4 h0 _x19 t _x11 _x12
  have h8 : ¬ p 3 5 := fun t => c1082 h h4 _x1 _x11 t _x19 h1
  have h9 : ¬ p 5 6 := fun t => c1092 h h0 _x1 _x11 t h1 _x19
  have h10 : ¬ p 0 5 := fun t => c1124 h t h0 _x19 h1 _x12 _x11
  have h11 : ¬ p 4 7 := fun t => c8278 h t h10 h8 h5 _x19 h1 h0 _x1 _x12 h4
  have h12 : p 1 7 := Classical.byContradiction (fun t => c2437 h t h5 h6 h9 h7 h11)
  have h13 : p 0 7 := Classical.byContradiction (fun t => c1637 h t h3 h2 h8 h7 h11)
  exact c1326 h h13 h0 _x19 h1 _x12 h12
theorem c8280 (_x4 : p 0 4) (_x25 : ¬ p 4 7) (_x1 : p 0 1) (_x12 : p 1 6) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 3 4 := fun t => c8279 h t _x1 _x12 _x11 _x15
  have h2 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h3 : p 4 6 := Classical.byContradiction (fun t => c8277 h t _x1 _x12 _x11 _x15)
  have h4 : ¬ p 2 5 := fun t => c698 h h2 _x1 _x11 t _x15 h3
  have h5 : p 0 3 := Classical.byContradiction (fun t => c8258 h t _x1 _x12 _x11 _x15)
  have h6 : ¬ p 2 3 := fun t => c166 h h5 _x1 _x12 h3 _x15 t
  have h7 : ¬ p 0 2 := fun t => c5541 h h5 t
  have h8 : p 0 5 := Classical.byContradiction (fun t => c1635 h t h7 h6 h1 _x25 h0)
  have h9 : ¬ p 1 2 := fun t => c782 h h2 h8 _x11 t _x15 h3
  have h10 : p 1 3 := Classical.byContradiction (fun t => c2195 h t h9 h4 h0 _x25 h1)
  have h11 : ¬ p 2 6 := fun t => c772 h h8 _x4 _x15 t _x12 _x11
  have h12 : ¬ p 5 6 := fun t => c1112 h _x4 h5 h10 _x11 t h3
  exact c2571 h h11 h6 h1 _x25 h0 h12
theorem c8281 (_x25 : ¬ p 4 7) (_x1 : p 0 1) (_x12 : p 1 6) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 3 4 := fun t => c8279 h t _x1 _x12 _x11 _x15
  have h2 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h3 : p 4 6 := Classical.byContradiction (fun t => c8277 h t _x1 _x12 _x11 _x15)
  have h4 : ¬ p 2 5 := fun t => c698 h h2 _x1 _x11 t _x15 h3
  have h5 : p 0 3 := Classical.byContradiction (fun t => c8258 h t _x1 _x12 _x11 _x15)
  have h6 : ¬ p 2 3 := fun t => c166 h h5 _x1 _x12 h3 _x15 t
  have h7 : ¬ p 0 2 := fun t => c5541 h h5 t
  have h8 : p 0 5 := Classical.byContradiction (fun t => c1635 h t h7 h6 h1 _x25 h0)
  have h9 : ¬ p 1 2 := fun t => c782 h h2 h8 _x11 t _x15 h3
  have h10 : p 1 3 := Classical.byContradiction (fun t => c2195 h t h9 h4 h0 _x25 h1)
  have h11 : ¬ p 4 5 := fun t => c1110 h h2 h5 h10 _x11 t h3
  have h12 : p 0 7 := Classical.byContradiction (fun t => c1633 h t h7 h6 h1 h11 h0)
  have h13 : ¬ p 0 4 := fun t => c8280 h t _x25 _x1 _x12 _x11 _x15
  have h14 : p 3 5 := Classical.byContradiction (fun t => c1639 h h13 h7 h6 t h0 _x25)
  have h15 : p 3 7 := Classical.byContradiction (fun t => c1643 h h13 h7 h6 t h0 h11)
  exact c1432 h h12 h2 _x12 _x11 h14 h15
theorem c8282 (_x5 : p 0 5) (_x1 : p 0 1) (_x12 : p 1 6) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 3 4 := fun t => c8279 h t _x1 _x12 _x11 _x15
  have h2 : p 0 3 := Classical.byContradiction (fun t => c8258 h t _x1 _x12 _x11 _x15)
  have h3 : ¬ p 0 2 := fun t => c5541 h h2 t
  have h4 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h5 : p 4 6 := Classical.byContradiction (fun t => c8277 h t _x1 _x12 _x11 _x15)
  have h6 : ¬ p 2 5 := fun t => c698 h h4 _x1 _x11 t _x15 h5
  have h7 : p 4 7 := Classical.byContradiction (fun t => c8281 h t _x1 _x12 _x11 _x15)
  have h8 : ¬ p 3 7 := fun t => c1312 h h2 _x1 _x12 h5 h7 t
  have h9 : p 0 4 := Classical.byContradiction (fun t => c1665 h t h3 h6 h0 h8 h1)
  have h10 : ¬ p 2 3 := fun t => c166 h h2 _x1 _x12 h5 _x15 t
  have h11 : ¬ p 1 7 := fun t => c1488 h h4 _x5 _x11 t h7 h5
  have h12 : ¬ p 0 7 := fun t => c1486 h t _x5 _x11 _x12 h5 h7
  have h13 : ¬ p 1 2 := fun t => c782 h h4 _x5 _x11 t _x15 h5
  have h14 : ¬ p 2 6 := fun t => c772 h _x5 h9 _x15 t _x12 _x11
  have h15 : p 4 5 := Classical.byContradiction (fun t => c2161 h h11 h13 h10 h1 t h0)
  exact c8178 h h8 h6 h12 h15 h14 h13 h2 _x12 _x11 h4
end A5.SixCert
