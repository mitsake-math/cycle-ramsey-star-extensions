import A5Seven098
namespace A5.SevenCert
variable {p : Coloring} (h : Bad p)
include h
theorem c21328 (_x40 : p true 4 5) (_x39 : p true 3 6) (_x20 : ¬ p false 4 6) (_x14 : p false 2 5) : False := by
  have h0 : ¬ p false 0 6 := fun t => c21125 h t
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h3 : ¬ p false 2 6 := fun t => c21299 h t _x20 _x14
  have h4 : ¬ p true 1 3 := fun t => c21302 h t _x20 _x14
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h4)
  have h6 : ¬ p false 0 1 := fun t => c21326 h t _x20 _x14
  have h7 : p false 4 5 := Classical.byContradiction (fun t => c17367 h t h3 h0 h5 h6)
  have h8 : p true 0 1 := Classical.byContradiction (fun t => c1 h h6 t)
  have h9 : p true 2 6 := Classical.byContradiction (fun t => c15 h h3 t)
  have h10 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h11 : p true 2 4 := Classical.byContradiction (fun t => c21277 h t _x14)
  have h12 : p false 5 6 := Classical.byContradiction (fun t => c21256 h t _x14)
  have h13 : ¬ p false 0 2 := fun t => c17382 h _x40 t h3 h0 h5 h6
  have h14 : p true 0 2 := Classical.byContradiction (fun t => c2 h h13 t)
  have h15 : ¬ p true 0 3 := fun t => c21327 h t _x40 _x39 _x20 _x14
  have h16 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h15)
  have h17 : ¬ p true 1 6 := fun t => c17360 h t h16 h11 h14 _x40 _x14 h10 h9 h1 h6
  have h18 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h17)
  have h19 : ¬ p false 1 4 := fun t => c17364 h h2 t h18 h16 h12 h14 _x40 _x14 h10
  have h20 : ¬ p false 2 3 := fun t => c18986 h t h12 h18 h2 h7
  have h21 : p true 1 4 := Classical.byContradiction (fun t => c9 h h19 t)
  have h22 : p true 2 3 := Classical.byContradiction (fun t => c12 h h20 t)
  exact c177 h h14 h8 h21 h10 _x39 h22
theorem c21329 (_x26 : ¬ p true 0 5) (_x33 : ¬ p true 2 3) (_x30 : p true 1 4) (_x23 : p true 0 2) (_x24 : ¬ p true 0 3) (_x40 : ¬ p true 4 5) (_x22 : p true 0 1) (_x29 : ¬ p true 1 3) (_x34 : p true 2 4) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : ¬ p true 3 4 := fun t => c20878 h t
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h3 : p true 5 6 := Classical.byContradiction (fun t => c1709 h _x24 _x29 _x33 h1 _x26 h0 _x40 t)
  exact c14173 h _x30 _x26 _x23 _x40 _x34 _x33 _x24 _x22 h3 h2 h1 _x29
theorem c21330 (_x30 : p true 1 4) (_x23 : p true 0 2) (_x24 : ¬ p true 0 3) (_x40 : ¬ p true 4 5) (_x39 : p true 3 6) (_x22 : p true 0 1) (_x29 : ¬ p true 1 3) (_x36 : p true 2 6) (_x41 : p true 4 6) (_x34 : p true 2 4) : False := by
  have h0 : ¬ p true 3 4 := fun t => c20878 h t
  have h1 : ¬ p true 1 5 := fun t => c19482 h t
  have h2 : ¬ p true 2 3 := fun t => c177 h _x23 _x22 _x30 _x41 _x39 t
  have h3 : p true 0 5 := Classical.byContradiction (fun t => c21329 h t h2 _x30 _x23 _x24 _x40 _x22 _x29 _x34)
  have h4 : ¬ p true 5 6 := fun t => c397 h h3 _x22 _x30 _x34 _x36 t
  have h5 : ¬ p true 2 5 := fun t => c403 h h3 _x22 _x30 _x41 _x36 t
  exact c1707 h _x24 _x29 h2 h0 h1 h5 _x40 h4
theorem c21331 (_x24 : ¬ p true 0 3) (_x39 : p true 3 6) (_x20 : ¬ p false 4 6) (_x14 : p false 2 5) : False := by
  have h0 : ¬ p false 0 6 := fun t => c21125 h t
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h4 : ¬ p true 4 5 := fun t => c21328 h t _x39 _x20 _x14
  have h5 : ¬ p false 2 6 := fun t => c21299 h t _x20 _x14
  have h6 : ¬ p true 1 3 := fun t => c21302 h t _x20 _x14
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h6)
  have h8 : ¬ p false 0 1 := fun t => c21326 h t _x20 _x14
  have h9 : p false 4 5 := Classical.byContradiction (fun t => c17367 h t h5 h0 h7 h8)
  have h10 : ¬ p false 0 4 := fun t => c17144 h t h7 h8
  have h11 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t h8)
  have h12 : p true 0 1 := Classical.byContradiction (fun t => c1 h h8 t)
  have h13 : p true 2 6 := Classical.byContradiction (fun t => c15 h h5 t)
  have h14 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h15 : p true 2 4 := Classical.byContradiction (fun t => c21277 h t _x14)
  have h16 : p false 5 6 := Classical.byContradiction (fun t => c21256 h t _x14)
  have h17 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h18 : ¬ p false 0 2 := fun t => c18952 h h1 h2 h9 t h17
  have h19 : p true 0 2 := Classical.byContradiction (fun t => c2 h h18 t)
  have h20 : ¬ p true 1 4 := fun t => c21330 h t h19 _x24 h4 _x39 h12 h6 h13 h14 h15
  have h21 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h20)
  have h22 : ¬ p false 3 6 := fun t => c18987 h t h16 h21 h2 _x14
  have h23 : ¬ p false 0 5 := fun t => c19031 h h2 h21 t h17 _x14
  have h24 : p true 0 5 := Classical.byContradiction (fun t => c5 h h23 t)
  have h25 : p false 1 6 := Classical.byContradiction (fun t => c1126 h h8 h18 h10 h23 t h5 h22 _x20)
  have h26 : ¬ p false 2 3 := fun t => c834 h h25 h21 h2 t _x14 h16
  have h27 : p true 2 3 := Classical.byContradiction (fun t => c12 h h26 t)
  have h28 : ¬ p true 2 5 := fun t => c729 h h24 h11 h14 _x39 h27 t
  have h29 : ¬ p true 5 6 := fun t => c709 h h24 h11 h15 h27 _x39 t
  have h30 : ¬ p true 1 6 := fun t => c183 h h11 h12 t _x39 h27 h15
  have h31 : ¬ p true 1 2 := fun t => c145 h h11 h12 t h27 _x39 h14
  exact c17237 h h29 h28 h11 h27 h31 h30 h20 h6 h15 _x39 h19 h13 h3
theorem c21332 (_x26 : p true 0 5) (_x23 : p true 0 2) (_x11 : p false 1 6) (_x39 : p true 3 6) (_x20 : ¬ p false 4 6) (_x14 : p false 2 5) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h2 : ¬ p false 0 1 := fun t => c21326 h t _x20 _x14
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h h2 t)
  have h4 : ¬ p false 2 6 := fun t => c21299 h t _x20 _x14
  have h5 : p true 2 6 := Classical.byContradiction (fun t => c15 h h4 t)
  have h6 : p true 2 4 := Classical.byContradiction (fun t => c21277 h t _x14)
  have h7 : p true 0 3 := Classical.byContradiction (fun t => c21331 h t _x39 _x20 _x14)
  have h8 : ¬ p true 1 4 := fun t => c169 h h7 h3 t h6 h5 _x39
  have h9 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h8)
  have h10 : ¬ p true 1 3 := fun t => c21302 h t _x20 _x14
  have h11 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h12 : p false 5 6 := Classical.byContradiction (fun t => c21256 h t _x14)
  have h13 : ¬ p true 3 5 := fun t => c643 h _x26 _x23 h6 h11 _x39 t
  have h14 : ¬ p false 3 5 := fun t => c16734 h h1 _x11 _x23 h12 h7 h9 _x26 _x39 h11 h10 t h0 _x14 h3
  exact c17 h h14 h13
theorem c21333 (_x23 : p true 0 2) (_x33 : p true 2 3) (_x39 : p true 3 6) (_x20 : ¬ p false 4 6) (_x14 : p false 2 5) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h1 : ¬ p true 3 4 := fun t => c20878 h t
  have h2 : ¬ p true 1 5 := fun t => c19482 h t
  have h3 : p true 0 3 := Classical.byContradiction (fun t => c21331 h t _x39 _x20 _x14)
  have h4 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h5 : p true 2 4 := Classical.byContradiction (fun t => c21277 h t _x14)
  have h6 : ¬ p false 0 1 := fun t => c21326 h t _x20 _x14
  have h7 : p true 0 1 := Classical.byContradiction (fun t => c1 h h6 t)
  have h8 : ¬ p true 1 6 := fun t => c187 h h3 h7 t h4 h5 _x33
  have h9 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h8)
  have h10 : ¬ p true 1 2 := fun t => c149 h h3 h7 t h5 h4 _x39
  have h11 : ¬ p false 2 6 := fun t => c21299 h t _x20 _x14
  have h12 : p true 2 6 := Classical.byContradiction (fun t => c15 h h11 t)
  have h13 : ¬ p true 1 4 := fun t => c169 h h3 h7 t h5 h12 _x39
  have h14 : ¬ p true 4 5 := fun t => c21328 h t _x39 _x20 _x14
  have h15 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t h6)
  have h16 : ¬ p true 1 3 := fun t => c21302 h t _x20 _x14
  have h17 : ¬ p true 0 5 := fun t => c21332 h t _x23 h9 _x39 _x20 _x14
  have h18 : p true 5 6 := Classical.byContradiction (fun t => c21307 h t h10 h8 h14 h17 _x23 h15 h13 _x39 h16 h4)
  have h19 : ¬ p true 3 5 := fun t => c17239 h _x33 h1 h18 h2 h14 h16 t _x23 h0 h6
  have h20 : ¬ p true 2 5 := fun t => c705 h h15 h3 _x39 h18 t h5
  exact c18882 h h10 h14 h16 h17 _x39 _x33 h8 h20 h19 h4 _x23
theorem c21334 (_x33 : p true 2 3) (_x39 : p true 3 6) (_x20 : ¬ p false 4 6) (_x14 : p false 2 5) : False := by
  have h0 : ¬ p false 0 6 := fun t => c21125 h t
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h3 : p true 2 4 := Classical.byContradiction (fun t => c21277 h t _x14)
  have h4 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h5 : ¬ p false 0 1 := fun t => c21326 h t _x20 _x14
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c1 h h5 t)
  have h7 : p true 0 3 := Classical.byContradiction (fun t => c21331 h t _x39 _x20 _x14)
  have h8 : ¬ p true 1 2 := fun t => c149 h h7 h6 t h3 h4 _x39
  have h9 : ¬ p false 2 6 := fun t => c21299 h t _x20 _x14
  have h10 : p true 2 6 := Classical.byContradiction (fun t => c15 h h9 t)
  have h11 : ¬ p true 1 4 := fun t => c169 h h7 h6 t h3 h10 _x39
  have h12 : ¬ p true 4 5 := fun t => c21328 h t _x39 _x20 _x14
  have h13 : ¬ p true 1 3 := fun t => c21302 h t _x20 _x14
  have h14 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h13)
  have h15 : p false 4 5 := Classical.byContradiction (fun t => c17367 h t h9 h0 h14 h5)
  have h16 : ¬ p true 1 6 := fun t => c187 h h7 h6 t h4 h3 _x33
  have h17 : ¬ p true 0 2 := fun t => c21333 h t _x33 _x39 _x20 _x14
  have h18 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h17)
  have h19 : ¬ p false 0 5 := fun t => c18933 h t h1 h18 h14 h15
  have h20 : p true 0 5 := Classical.byContradiction (fun t => c5 h h19 t)
  have h21 : ¬ p true 3 5 := fun t => c735 h h2 h20 t _x33 h3 h4
  have h22 : ¬ p true 2 5 := fun t => c703 h h20 h7 _x39 h4 h3 t
  have h23 : ¬ p true 5 6 := fun t => c673 h h20 h7 _x33 h3 h4 t
  exact c1337 h h8 h13 h11 h16 h22 h21 h12 h23
theorem c21335 (_x2 : p false 0 2) (_x39 : p true 3 6) (_x20 : ¬ p false 4 6) (_x14 : p false 2 5) : False := by
  have h0 : ¬ p false 0 6 := fun t => c21125 h t
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h3 : p false 5 6 := Classical.byContradiction (fun t => c21256 h t _x14)
  have h4 : ¬ p false 2 6 := fun t => c21299 h t _x20 _x14
  have h5 : ¬ p true 1 3 := fun t => c21302 h t _x20 _x14
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h5)
  have h7 : ¬ p false 0 1 := fun t => c21326 h t _x20 _x14
  have h8 : p false 4 5 := Classical.byContradiction (fun t => c17367 h t h4 h0 h6 h7)
  have h9 : ¬ p true 2 3 := fun t => c21334 h t _x39 _x20 _x14
  have h10 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h9)
  have h11 : ¬ p false 1 6 := fun t => c18986 h h10 h3 t h2 h8
  have h12 : p true 0 1 := Classical.byContradiction (fun t => c1 h h7 t)
  have h13 : p true 2 6 := Classical.byContradiction (fun t => c15 h h4 t)
  have h14 : p true 2 4 := Classical.byContradiction (fun t => c21277 h t _x14)
  have h15 : p true 0 3 := Classical.byContradiction (fun t => c21331 h t _x39 _x20 _x14)
  have h16 : ¬ p true 1 4 := fun t => c169 h h15 h12 t h14 h13 _x39
  have h17 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h16)
  have h18 : ¬ p false 3 6 := fun t => c18987 h t h3 h17 h2 _x14
  have h19 : ¬ p false 0 4 := fun t => c17144 h t h6 h7
  have h20 : ¬ p false 0 3 := fun t => c100 h t _x2 _x14 h1 h17 h2
  have h21 : ¬ p false 0 5 := fun t => c18933 h t h2 _x2 h6 h8
  exact c21019 h h21 h11 h7 h20 h4 h10 h19 h18
theorem c21336 (_x39 : p true 3 6) (_x20 : ¬ p false 4 6) (_x14 : p false 2 5) : False := by
  have h0 : ¬ p false 0 6 := fun t => c21125 h t
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h2 : ¬ p false 2 6 := fun t => c21299 h t _x20 _x14
  have h3 : ¬ p true 1 3 := fun t => c21302 h t _x20 _x14
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h3)
  have h5 : ¬ p false 0 1 := fun t => c21326 h t _x20 _x14
  have h6 : p false 4 5 := Classical.byContradiction (fun t => c17367 h t h2 h0 h4 h5)
  have h7 : ¬ p false 0 4 := fun t => c17144 h t h4 h5
  have h8 : p true 0 1 := Classical.byContradiction (fun t => c1 h h5 t)
  have h9 : p true 2 6 := Classical.byContradiction (fun t => c15 h h2 t)
  have h10 : p true 2 4 := Classical.byContradiction (fun t => c21277 h t _x14)
  have h11 : p false 5 6 := Classical.byContradiction (fun t => c21256 h t _x14)
  have h12 : p true 0 3 := Classical.byContradiction (fun t => c21331 h t _x39 _x20 _x14)
  have h13 : ¬ p true 1 4 := fun t => c169 h h12 h8 t h10 h9 _x39
  have h14 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h13)
  have h15 : ¬ p false 3 6 := fun t => c18987 h t h11 h14 h1 _x14
  have h16 : ¬ p true 2 3 := fun t => c21334 h t _x39 _x20 _x14
  have h17 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h16)
  have h18 : ¬ p false 1 6 := fun t => c18986 h h17 h11 t h1 h6
  have h19 : ¬ p false 0 2 := fun t => c21335 h t _x39 _x20 _x14
  have h20 : p false 0 5 := Classical.byContradiction (fun t => c1126 h h5 h19 h7 t h18 h2 h15 _x20)
  exact c20907 h _x14 h2 h17 h18 _x20 h15 h14 h19 h20
theorem c21337 (_x26 : p true 0 5) (_x40 : ¬ p true 4 5) (_x33 : ¬ p true 2 3) (_x30 : p true 1 4) (_x39 : ¬ p true 3 6) (_x22 : p true 0 1) (_x29 : ¬ p true 1 3) (_x36 : p true 2 6) (_x41 : p true 4 6) (_x34 : p true 2 4) : False := by
  have h0 : ¬ p true 3 4 := fun t => c20878 h t
  have h1 : ¬ p true 1 5 := fun t => c19482 h t
  have h2 : ¬ p true 5 6 := fun t => c397 h _x26 _x22 _x30 _x34 _x36 t
  have h3 : ¬ p true 2 5 := fun t => c403 h _x26 _x22 _x30 _x41 _x36 t
  exact c1687 h _x29 _x33 h0 _x39 h1 h3 _x40 h2
theorem c21338 (_x40 : ¬ p true 4 5) (_x24 : p true 0 3) (_x30 : p true 1 4) (_x39 : ¬ p true 3 6) (_x22 : p true 0 1) (_x29 : ¬ p true 1 3) (_x36 : p true 2 6) (_x41 : p true 4 6) (_x34 : p true 2 4) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h1 : ¬ p true 3 4 := fun t => c20878 h t
  have h2 : ¬ p true 1 5 := fun t => c19482 h t
  have h3 : ¬ p true 2 3 := fun t => c175 h _x24 _x22 _x30 _x41 _x36 t
  have h4 : ¬ p true 0 5 := fun t => c21337 h t _x40 h3 _x30 _x39 _x22 _x29 _x36 _x41 _x34
  have h5 : ¬ p true 2 5 := fun t => c14413 h _x22 t h3 _x30 _x34 h4 _x41 _x24 _x36 h0 h1 _x29
  exact c1691 h _x29 h3 h1 _x39 h4 h2 h5 _x40
theorem c21339 (_x24 : p true 0 3) (_x23 : p true 0 2) (_x32 : p true 1 6) (_x30 : p true 1 4) (_x39 : ¬ p true 3 6) (_x25 : p true 0 4) (_x22 : p true 0 1) (_x29 : ¬ p true 1 3) (_x36 : p true 2 6) (_x41 : p true 4 6) (_x34 : p true 2 4) : False := by
  have h0 : ¬ p true 3 4 := fun t => c20878 h t
  have h1 : ¬ p true 2 3 := fun t => c175 h _x24 _x22 _x30 _x41 _x36 t
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c21338 h t _x24 _x30 _x39 _x22 _x29 _x36 _x41 _x34)
  have h3 : ¬ p true 5 6 := fun t => c401 h _x23 _x22 _x30 h2 t _x36
  have h4 : ¬ p true 0 5 := fun t => c419 h t _x22 _x32 _x36 _x34 h2
  exact c12319 h h3 _x23 _x29 _x32 _x39 h1 h4 _x25 h0 _x36 _x22 _x41
theorem c21340 (_x23 : p true 0 2) (_x20 : ¬ p false 4 6) (_x14 : p false 2 5) : False := by
  have h0 : ¬ p false 0 6 := fun t => c21125 h t
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h3 : ¬ p true 1 5 := fun t => c19482 h t
  have h4 : ¬ p true 3 4 := fun t => c20878 h t
  have h5 : ¬ p false 2 6 := fun t => c21299 h t _x20 _x14
  have h6 : ¬ p true 1 3 := fun t => c21302 h t _x20 _x14
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h6)
  have h8 : ¬ p false 0 1 := fun t => c21326 h t _x20 _x14
  have h9 : p false 4 5 := Classical.byContradiction (fun t => c17367 h t h5 h0 h7 h8)
  have h10 : ¬ p true 3 6 := fun t => c21336 h t _x20 _x14
  have h11 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h10)
  have h12 : ¬ p false 1 6 := fun t => c18957 h h11 h1 t h9 _x14
  have h13 : p true 1 6 := Classical.byContradiction (fun t => c11 h h12 t)
  have h14 : p false 5 6 := Classical.byContradiction (fun t => c21256 h t _x14)
  have h15 : ¬ p false 1 4 := fun t => c18987 h h11 h14 t h1 _x14
  have h16 : p true 1 4 := Classical.byContradiction (fun t => c9 h h15 t)
  have h17 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t h8)
  have h18 : p true 0 1 := Classical.byContradiction (fun t => c1 h h8 t)
  have h19 : p true 2 6 := Classical.byContradiction (fun t => c15 h h5 t)
  have h20 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h21 : p true 2 4 := Classical.byContradiction (fun t => c21277 h t _x14)
  have h22 : ¬ p true 0 3 := fun t => c21339 h t _x23 h13 h16 h10 h17 h18 h6 h19 h20 h21
  have h23 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h22)
  have h24 : ¬ p true 4 5 := fun t => c17360 h h13 h23 h21 _x23 t _x14 h20 h19 h2 h8
  have h25 : ¬ p true 2 5 := fun t => c17285 h h13 h21 h24 h10 h4 h22 h6 h3 t h20 h8
  have h26 : p true 0 5 := Classical.byContradiction (fun t => c1701 h h22 h6 h4 h10 t h3 h25 h24)
  have h27 : p true 5 6 := Classical.byContradiction (fun t => c1697 h h22 h6 h4 h10 h3 h25 h24 t)
  exact c397 h h26 h18 h16 h21 h19 h27
theorem c21341 (_x20 : ¬ p false 4 6) (_x14 : p false 2 5) : False := by
  have h0 : ¬ p false 0 6 := fun t => c21125 h t
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h3 : p true 2 4 := Classical.byContradiction (fun t => c21277 h t _x14)
  have h4 : p false 5 6 := Classical.byContradiction (fun t => c21256 h t _x14)
  have h5 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h6 : ¬ p false 2 6 := fun t => c21299 h t _x20 _x14
  have h7 : p true 2 6 := Classical.byContradiction (fun t => c15 h h6 t)
  have h8 : ¬ p true 1 3 := fun t => c21302 h t _x20 _x14
  have h9 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h8)
  have h10 : ¬ p false 0 1 := fun t => c21326 h t _x20 _x14
  have h11 : p true 0 1 := Classical.byContradiction (fun t => c1 h h10 t)
  have h12 : p false 4 5 := Classical.byContradiction (fun t => c17367 h t h6 h0 h9 h10)
  have h13 : ¬ p true 3 6 := fun t => c21336 h t _x20 _x14
  have h14 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h13)
  have h15 : ¬ p false 1 4 := fun t => c18987 h h14 h4 t h2 _x14
  have h16 : p true 1 4 := Classical.byContradiction (fun t => c9 h h15 t)
  have h17 : ¬ p true 0 2 := fun t => c21340 h t _x20 _x14
  have h18 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h17)
  have h19 : ¬ p true 4 5 := fun t => c17382 h t h18 h6 h0 h9 h10
  have h20 : ¬ p false 0 3 := fun t => c18952 h h1 h2 h12 h18 t
  have h21 : ¬ p true 0 3 := fun t => c21338 h h19 t h16 h13 h11 h8 h7 h5 h3
  exact c3 h h20 h21
theorem c21342 (_x14 : p false 2 5) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 0 6 := fun t => c21125 h t
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h3 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h4 : p false 5 6 := Classical.byContradiction (fun t => c21256 h t _x14)
  have h5 : p true 2 4 := Classical.byContradiction (fun t => c21277 h t _x14)
  have h6 : p false 4 6 := Classical.byContradiction (fun t => c21341 h t _x14)
  have h7 : ¬ p false 1 3 := fun t => c18978 h h6 h4 t h3 _x14
  have h8 : ¬ p false 2 3 := fun t => c18890 h h0 h6 t h4 h3
  have h9 : p true 1 3 := Classical.byContradiction (fun t => c8 h h7 t)
  have h10 : p true 2 3 := Classical.byContradiction (fun t => c12 h h8 t)
  have h11 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t h1 h9)
  have h12 : ¬ p false 1 6 := fun t => c19019 h h6 h3 t h11 _x14
  have h13 : p true 1 6 := Classical.byContradiction (fun t => c11 h h12 t)
  have h14 : ¬ p true 0 4 := fun t => c257 h h2 t h5 h10 h9 h13
  have h15 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h14)
  have h16 : p false 0 1 := Classical.byContradiction (fun t => c16879 h h14 t)
  exact c18995 h h15 h3 h11 _x14 h16
theorem c21343 (_x35 : ¬ p true 2 5) : False := by
  have h0 : ¬ p false 2 5 := fun t => c21342 h t
  exact c14 h h0 _x35
theorem c21344 (_x2 : p false 0 2) (_x3 : p false 0 3) (_x1 : p false 0 1) (_x18 : p false 3 6) (_x20 : p false 4 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h2 : ¬ p false 0 6 := fun t => c21125 h t
  have h3 : ¬ p false 2 6 := fun t => c19036 h _x20 t _x1 h1 _x3
  have h4 : ¬ p false 2 4 := fun t => c19027 h _x20 _x18 _x1 _x3 t
  have h5 : ¬ p false 5 6 := fun t => c536 h _x3 _x1 h0 t _x20 h1
  have h6 : ¬ p false 4 5 := fun t => c532 h _x3 _x1 h0 t _x20 _x18
  have h7 : ¬ p false 0 4 := fun t => c4881 h t _x3 _x1 _x2
  have h8 : ¬ p false 1 4 := fun t => c19034 h t _x20 _x2 _x3 _x18
  have h9 : ¬ p false 1 6 := fun t => c19030 h _x20 _x3 t _x2 h1
  exact c1830 h h7 h8 h4 h6 h2 h9 h3 h5
theorem c21345 (_x30 : p true 1 4) (_x23 : p true 0 2) (_x42 : p true 5 6) (_x40 : p true 4 5) (_x15 : ¬ p false 2 6) (_x13 : ¬ p false 2 4) (_x24 : ¬ p true 0 3) (_x39 : ¬ p true 3 6) (_x20 : p false 4 6) : False := by
  have h0 : ¬ p true 3 4 := fun t => c20878 h t
  have h1 : ¬ p true 1 5 := fun t => c19482 h t
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h3 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h4 : p true 2 5 := Classical.byContradiction (fun t => c21343 h t)
  have h5 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h6 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h7 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h8 : ¬ p true 0 1 := fun t => c399 h h2 t _x30 _x40 h4 h5
  have h9 : ¬ p true 1 6 := fun t => c455 h h2 _x23 h4 _x40 _x30 t
  have h10 : ¬ p true 1 2 := fun t => c431 h h2 _x23 t _x30 _x40 _x42
  have h11 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h9)
  have h12 : p true 2 3 := Classical.byContradiction (fun t => c1250 h h8 h10 h1 h9 _x24 t h0 _x39)
  have h13 : p true 3 5 := Classical.byContradiction (fun t => c1248 h h8 h10 h1 h9 _x24 h0 t _x39)
  have h14 : ¬ p true 1 3 := fun t => c20379 h h2 _x30 h12 h5 t _x23 h7
  have h15 : ¬ p true 0 4 := fun t => c725 h h2 t _x40 h13 h12 h5
  have h16 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h14)
  have h17 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h15)
  exact c16300 h _x40 h6 _x20 _x13 h2 h11 h3 h16 _x15 h4 h17
theorem c21346 (_x32 : ¬ p true 1 6) (_x22 : ¬ p true 0 1) (_x25 : p true 0 4) (_x26 : p true 0 5) (_x30 : ¬ p true 1 4) (_x23 : p true 0 2) (_x36 : p true 2 6) (_x34 : p true 2 4) (_x40 : p true 4 5) (_x24 : ¬ p true 0 3) (_x39 : ¬ p true 3 6) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : ¬ p true 3 4 := fun t => c20878 h t
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c21343 h t)
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c1243 h _x22 _x30 h0 _x32 _x24 h1 t _x39)
  have h5 : ¬ p true 1 2 := fun t => c14268 h _x40 _x23 _x24 _x22 h0 _x32 _x34 _x30 _x26 _x25 _x36 h2 h1 t
  exact c18089 h h4 _x30 h5 _x22 h2 _x32 _x23 _x25 _x34 h3 _x36 _x40
theorem c21347 (_x22 : ¬ p true 0 1) (_x25 : p true 0 4) (_x39 : ¬ p true 3 6) (_x26 : p true 0 5) (_x30 : ¬ p true 1 4) (_x23 : p true 0 2) (_x36 : p true 2 6) (_x34 : p true 2 4) (_x40 : p true 4 5) (_x24 : ¬ p true 0 3) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h1 : ¬ p true 1 5 := fun t => c19482 h t
  have h2 : ¬ p true 3 4 := fun t => c20878 h t
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c21343 h t)
  have h4 : p true 1 6 := Classical.byContradiction (fun t => c21346 h t _x22 _x25 _x26 _x30 _x23 _x36 _x34 _x40 _x24 _x39)
  have h5 : ¬ p true 1 2 := fun t => c485 h h0 _x25 _x40 h3 t h4
  have h6 : p true 2 3 := Classical.byContradiction (fun t => c1260 h _x22 h5 _x30 h1 _x24 t h2 _x39)
  have h7 : p true 3 5 := Classical.byContradiction (fun t => c1258 h _x22 h5 _x30 h1 _x24 h2 t _x39)
  exact c725 h h0 _x25 _x40 h7 h6 _x36
theorem c21348 (_x25 : p true 0 4) (_x26 : p true 0 5) (_x30 : ¬ p true 1 4) (_x23 : p true 0 2) (_x36 : p true 2 6) (_x34 : p true 2 4) (_x42 : p true 5 6) (_x40 : p true 4 5) (_x24 : ¬ p true 0 3) (_x39 : ¬ p true 3 6) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c21343 h t)
  have h1 : ¬ p true 1 5 := fun t => c19482 h t
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c21347 h t _x25 _x39 _x26 _x30 _x23 _x36 _x34 _x40 _x24)
  have h4 : ¬ p true 1 6 := fun t => c421 h _x25 h3 t _x36 h0 _x40
  have h5 : ¬ p true 1 2 := fun t => c383 h h2 h3 t _x34 _x40 _x42
  exact c17245 h _x26 _x34 _x24 _x42 h5 _x30 h4 _x40 h1 h0 _x36 h2 _x25
theorem c21349 (_x24 : ¬ p true 0 3) (_x1 : p false 0 1) (_x39 : ¬ p true 3 6) (_x20 : p false 4 6) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h3 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h4 : ¬ p false 4 5 := fun t => c532 h h3 _x1 h1 t _x20 h2
  have h5 : ¬ p false 5 6 := fun t => c536 h h3 _x1 h1 t _x20 h0
  have h6 : ¬ p false 2 4 := fun t => c19027 h _x20 h2 _x1 h3 t
  have h7 : ¬ p false 2 6 := fun t => c19036 h _x20 t _x1 h0 h3
  have h8 : p true 4 5 := Classical.byContradiction (fun t => c19 h h4 t)
  have h9 : p true 5 6 := Classical.byContradiction (fun t => c21 h h5 t)
  have h10 : p true 2 4 := Classical.byContradiction (fun t => c13 h h6 t)
  have h11 : p true 2 6 := Classical.byContradiction (fun t => c15 h h7 t)
  have h12 : ¬ p false 0 2 := fun t => c21344 h t h3 _x1 h2 _x20
  have h13 : p true 0 2 := Classical.byContradiction (fun t => c2 h h12 t)
  have h14 : ¬ p true 1 4 := fun t => c21345 h t h13 h9 h8 h7 h6 _x24 _x39 _x20
  have h15 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h14)
  have h16 : ¬ p false 0 5 := fun t => c582 h t h3 h2 _x20 h15 h1
  have h17 : p true 0 5 := Classical.byContradiction (fun t => c5 h h16 t)
  have h18 : ¬ p true 1 3 := fun t => c10284 h h17 t
  have h19 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h18)
  have h20 : ¬ p true 0 4 := fun t => c21348 h t h17 h14 h13 h11 h10 h9 h8 _x24 _x39
  have h21 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h20)
  have h22 : ¬ p false 3 5 := fun t => c528 h h21 _x1 h1 t h2 _x20
  have h23 : ¬ p false 2 3 := fun t => c19375 h h21 h2 t h19 _x20
  exact c1518 h h12 h23 h6 h7 h16 h22 h4 h5
theorem c21350 (_x4 : p false 0 4) (_x40 : p true 4 5) (_x36 : p true 2 6) (_x23 : p true 0 2) (_x24 : p true 0 3) (_x1 : p false 0 1) (_x18 : p false 3 6) (_x20 : p false 4 6) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h1 : ¬ p false 0 6 := fun t => c21125 h t
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h3 : ¬ p true 3 4 := fun t => c20878 h t
  have h4 : ¬ p true 1 5 := fun t => c19482 h t
  have h5 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h6 : p true 2 5 := Classical.byContradiction (fun t => c21343 h t)
  have h7 : ¬ p false 5 6 := fun t => c534 h _x4 _x1 h5 t _x18 h0
  have h8 : ¬ p false 3 5 := fun t => c528 h _x4 _x1 h5 t _x18 _x20
  have h9 : ¬ p false 2 3 := fun t => c19002 h _x20 _x18 t _x1 _x4
  have h10 : p true 5 6 := Classical.byContradiction (fun t => c21 h h7 t)
  have h11 : p true 3 5 := Classical.byContradiction (fun t => c17 h h8 t)
  have h12 : ¬ p true 1 3 := fun t => c6727 h h8 h1 t
  have h13 : p true 2 3 := Classical.byContradiction (fun t => c12 h h9 t)
  have h14 : ¬ p true 2 4 := fun t => c695 h h2 _x24 h11 _x40 t _x36
  have h15 : ¬ p true 4 6 := fun t => c665 h _x24 _x23 _x36 t _x40 h11
  have h16 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h12)
  have h17 : ¬ p true 0 4 := fun t => c681 h t _x24 h13 _x36 h10 _x40
  have h18 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h14)
  have h19 : ¬ p false 0 5 := fun t => c608 h t _x4 _x20 _x18 h16 h5
  have h20 : p true 0 5 := Classical.byContradiction (fun t => c5 h h19 t)
  have h21 : ¬ p true 1 6 := fun t => c21216 h t h14 h13 _x36 h20 h17 h12 h11 _x23 h15 _x24 h10
  have h22 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h21)
  have h23 : p true 1 2 := Classical.byContradiction (fun t => c1290 h t h12 h4 h21 h17 h14 h3 h15)
  have h24 : p true 0 1 := Classical.byContradiction (fun t => c1295 h t h12 h4 h21 h17 h14 h3 h15)
  exact c16156 h h18 h22 _x18 h11 _x40 h5 h23 _x36 h6 _x4 h24
theorem c21351 (_x13 : p false 2 4) (_x4 : ¬ p false 0 4) (_x19 : ¬ p false 4 5) (_x2 : ¬ p false 0 2) (_x1 : p false 0 1) (_x18 : p false 3 6) (_x20 : p false 4 6) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : ¬ p false 2 5 := fun t => c21342 h t
  have h3 : ¬ p false 0 6 := fun t => c21125 h t
  have h4 : ¬ p false 5 6 := fun t => c18891 h h1 _x18 t _x13 h0
  have h5 : ¬ p false 0 3 := fun t => c19027 h _x20 _x18 _x1 t _x13
  have h6 : ¬ p false 3 5 := fun t => c19014 h h1 _x20 _x18 _x13 t
  exact c1062 h _x2 h5 _x4 h3 h2 h6 _x19 h4
theorem c21352 (_x22 : p true 0 1) (_x42 : p true 5 6) (_x34 : p true 2 4) (_x25 : p true 0 4) (_x40 : p true 4 5) (_x36 : p true 2 6) (_x24 : p true 0 3) (_x39 : ¬ p true 3 6) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c21343 h t)
  have h3 : ¬ p true 3 5 := fun t => c695 h h1 _x24 t _x40 _x34 _x36
  have h4 : ¬ p true 1 4 := fun t => c395 h h1 _x22 t _x34 h2 _x42
  have h5 : ¬ p true 1 6 := fun t => c421 h _x25 _x22 t _x36 h2 _x40
  have h6 : ¬ p true 1 2 := fun t => c383 h h1 _x22 t _x34 _x40 _x42
  exact c17200 h _x24 h3 _x39 h6 _x42 h0 h4 h5 h2 _x40 _x36 h1 _x25
theorem c21353 (_x32 : ¬ p true 1 6) (_x22 : ¬ p true 0 1) (_x33 : ¬ p true 2 3) (_x42 : p true 5 6) (_x38 : ¬ p true 3 5) (_x40 : p true 4 5) (_x23 : p true 0 2) (_x39 : ¬ p true 3 6) : False := by
  have h0 : ¬ p true 3 4 := fun t => c20878 h t
  have h1 : ¬ p true 1 5 := fun t => c19482 h t
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h3 : p true 1 4 := Classical.byContradiction (fun t => c1242 h _x22 t h1 _x32 _x33 h0 _x38 _x39)
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c1247 h _x22 t h1 _x32 _x33 h0 _x38 _x39)
  exact c431 h h2 _x23 h4 h3 _x40 _x42
theorem c21354 (_x42 : p true 5 6) (_x34 : p true 2 4) (_x25 : p true 0 4) (_x40 : p true 4 5) (_x36 : p true 2 6) (_x23 : p true 0 2) (_x24 : p true 0 3) (_x39 : ¬ p true 3 6) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c21343 h t)
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h2 : ¬ p true 3 4 := fun t => c20878 h t
  have h3 : ¬ p true 1 5 := fun t => c19482 h t
  have h4 : ¬ p true 3 5 := fun t => c695 h h1 _x24 t _x40 _x34 _x36
  have h5 : ¬ p true 2 3 := fun t => c681 h _x25 _x24 t _x36 _x42 _x40
  have h6 : ¬ p true 0 1 := fun t => c21352 h t _x42 _x34 _x25 _x40 _x36 _x24 _x39
  have h7 : p true 1 6 := Classical.byContradiction (fun t => c21353 h t h6 h5 _x42 h4 _x40 _x23 _x39)
  have h8 : ¬ p true 1 4 := fun t => c457 h _x25 _x23 h0 _x42 h7 t
  have h9 : ¬ p true 1 2 := fun t => c485 h h1 _x25 _x40 h0 t h7
  exact c1257 h h6 h9 h8 h3 h5 h2 h4 _x39
theorem c21355 (_x19 : ¬ p false 4 5) (_x15 : ¬ p false 2 6) (_x2 : ¬ p false 0 2) (_x23 : p true 0 2) (_x1 : p false 0 1) (_x39 : ¬ p true 3 6) (_x20 : p false 4 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 2 5 := fun t => c21342 h t
  have h2 : ¬ p false 0 6 := fun t => c21125 h t
  have h3 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h4 : p true 2 5 := Classical.byContradiction (fun t => c21343 h t)
  have h5 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h6 : p true 0 3 := Classical.byContradiction (fun t => c21349 h t _x1 _x39 _x20)
  have h7 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h8 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h9 : ¬ p false 0 4 := fun t => c21350 h t h8 h5 _x23 h6 _x1 h7 _x20
  have h10 : p true 0 4 := Classical.byContradiction (fun t => c4 h h9 t)
  have h11 : ¬ p false 2 4 := fun t => c21351 h t h9 _x19 _x2 _x1 h7 _x20
  have h12 : p true 2 4 := Classical.byContradiction (fun t => c13 h h11 t)
  have h13 : ¬ p true 5 6 := fun t => c21354 h t h12 h10 h8 h5 _x23 h6 _x39
  have h14 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h13)
  have h15 : ¬ p false 2 3 := fun t => c18890 h h0 _x20 t h14 h3
  have h16 : ¬ p false 0 3 := fun t => c536 h t _x1 h0 h14 _x20 h3
  have h17 : p false 0 5 := Classical.byContradiction (fun t => c912 h h16 h9 t h2 h15 h11 h1 _x15)
  have h18 : ¬ p false 1 3 := fun t => c504 h h17 _x1 t h3 _x20 h14
  have h19 : ¬ p false 1 4 := fun t => c516 h h17 _x1 t h3 h7 h14
  have h20 : p true 1 3 := Classical.byContradiction (fun t => c8 h h18 t)
  have h21 : p true 1 4 := Classical.byContradiction (fun t => c9 h h19 t)
  exact c105 h h6 _x23 h4 h8 h21 h20
theorem c21356 (_x40 : p true 4 5) (_x3 : ¬ p false 0 3) (_x12 : ¬ p false 2 3) (_x15 : ¬ p false 2 6) (_x23 : p true 0 2) (_x24 : p true 0 3) (_x1 : p false 0 1) (_x18 : p false 3 6) (_x20 : p false 4 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 2 5 := fun t => c21342 h t
  have h2 : ¬ p false 0 6 := fun t => c21125 h t
  have h3 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h4 : p true 2 5 := Classical.byContradiction (fun t => c21343 h t)
  have h5 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h6 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h7 : ¬ p false 0 4 := fun t => c21350 h t _x40 h6 _x23 _x24 _x1 _x18 _x20
  have h8 : p true 0 4 := Classical.byContradiction (fun t => c4 h h7 t)
  have h9 : ¬ p true 5 6 := fun t => c681 h h8 _x24 h5 h6 t _x40
  have h10 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h9)
  have h11 : ¬ p false 2 4 := fun t => c18891 h h0 _x18 h10 t h3
  have h12 : p false 0 5 := Classical.byContradiction (fun t => c912 h _x3 h7 t h2 _x12 h11 h1 _x15)
  have h13 : ¬ p false 1 3 := fun t => c504 h h12 _x1 t h3 _x20 h10
  have h14 : ¬ p false 1 4 := fun t => c516 h h12 _x1 t h3 _x18 h10
  have h15 : p true 1 3 := Classical.byContradiction (fun t => c8 h h13 t)
  have h16 : p true 1 4 := Classical.byContradiction (fun t => c9 h h14 t)
  exact c105 h _x24 _x23 h4 _x40 h16 h15
theorem c21357 (_x21 : p false 5 6) (_x3 : ¬ p false 0 3) (_x12 : ¬ p false 2 3) (_x15 : ¬ p false 2 6) (_x23 : p true 0 2) (_x1 : p false 0 1) (_x18 : p false 3 6) (_x20 : p false 4 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 2 5 := fun t => c21342 h t
  have h2 : ¬ p false 0 6 := fun t => c21125 h t
  have h3 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h5 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h6 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h7 : ¬ p false 2 4 := fun t => c18891 h h0 _x18 _x21 t h3
  have h8 : ¬ p false 0 4 := fun t => c534 h t _x1 h0 _x21 _x18 h3
  have h9 : p false 0 5 := Classical.byContradiction (fun t => c912 h _x3 h8 t h2 _x12 h7 h1 _x15)
  have h10 : ¬ p false 1 3 := fun t => c504 h h9 _x1 t h3 _x20 _x21
  have h11 : ¬ p false 1 4 := fun t => c516 h h9 _x1 t h3 _x18 _x21
  have h12 : p true 1 3 := Classical.byContradiction (fun t => c8 h h10 t)
  have h13 : p true 1 4 := Classical.byContradiction (fun t => c9 h h11 t)
  exact c20379 h h4 h13 h5 h6 h12 _x23 _x18
theorem c21358 (_x4 : ¬ p false 0 4) (_x5 : ¬ p false 0 5) (_x42 : p true 5 6) (_x40 : ¬ p true 4 5) (_x3 : ¬ p false 0 3) (_x12 : ¬ p false 2 3) (_x15 : ¬ p false 2 6) (_x23 : p true 0 2) (_x24 : p true 0 3) (_x18 : p false 3 6) (_x20 : p false 4 6) : False := by
  have h0 : ¬ p false 2 5 := fun t => c21342 h t
  have h1 : ¬ p false 0 6 := fun t => c21125 h t
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h3 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h4 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h5 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h6 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h7 : p false 2 4 := Classical.byContradiction (fun t => c912 h _x3 _x4 _x5 h1 _x12 t h0 _x15)
  have h8 : p false 3 5 := Classical.byContradiction (fun t => c21221 h h4 h3 h6 _x23 h5 t _x40 _x24 _x42)
  exact c19014 h h2 _x20 _x18 h7 h8
theorem c21359 (_x30 : p true 1 4) (_x19 : p false 4 5) (_x15 : ¬ p false 2 6) (_x23 : p true 0 2) (_x24 : p true 0 3) (_x1 : p false 0 1) (_x18 : p false 3 6) (_x20 : p false 4 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c21343 h t)
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h3 : ¬ p true 3 4 := fun t => c20878 h t
  have h4 : ¬ p true 1 5 := fun t => c19482 h t
  have h5 : ¬ p false 2 3 := fun t => c18954 h h0 _x20 _x19 _x18 t
  have h6 : ¬ p false 0 3 := fun t => c532 h t _x1 h0 _x19 _x20 _x18
  have h7 : ¬ p false 5 6 := fun t => c21357 h t h6 h5 _x15 _x23 _x1 _x18 _x20
  have h8 : p true 5 6 := Classical.byContradiction (fun t => c21 h h7 t)
  have h9 : ¬ p true 4 5 := fun t => c21356 h t h6 h5 _x15 _x23 _x24 _x1 _x18 _x20
  have h10 : p true 2 3 := Classical.byContradiction (fun t => c12 h h5 t)
  have h11 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h12 : ¬ p true 1 3 := fun t => c20379 h h2 _x30 h10 h11 t _x23 _x18
  have h13 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h12)
  have h14 : ¬ p false 0 5 := fun t => c510 h t _x1 h13 _x18 _x20 _x19
  have h15 : p true 0 5 := Classical.byContradiction (fun t => c5 h h14 t)
  have h16 : p false 0 4 := Classical.byContradiction (fun t => c21358 h t h14 h8 h9 h6 h5 _x15 _x23 _x24 _x18 _x20)
  have h17 : ¬ p false 3 5 := fun t => c528 h h16 _x1 h0 t _x18 _x20
  have h18 : p true 3 5 := Classical.byContradiction (fun t => c17 h h17 t)
  have h19 : ¬ p true 0 4 := fun t => c21221 h h10 h15 t _x23 h11 h17 h9 _x24 h8
  have h20 : p true 2 4 := Classical.byContradiction (fun t => c21013 h _x24 h9 h19 h10 h11 h8 t _x23 h18 h12)
  have h21 : ¬ p true 4 6 := fun t => c645 h _x24 _x23 h20 t h8 h18
  have h22 : ¬ p true 1 6 := fun t => c239 h h2 _x24 h10 h20 _x30 t
  have h23 : ¬ p true 0 1 := fun t => c395 h h2 t _x30 h20 h1 h8
  exact c1293 h h23 h12 h4 h22 h19 h3 h9 h21
theorem c21360 (_x22 : ¬ p true 0 1) (_x41 : ¬ p true 4 6) (_x34 : p true 2 4) (_x25 : ¬ p true 0 4) (_x29 : ¬ p true 1 3) (_x38 : p true 3 5) (_x40 : ¬ p true 4 5) (_x36 : p true 2 6) (_x24 : p true 0 3) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c21343 h t)
  have h2 : ¬ p true 1 5 := fun t => c19482 h t
  have h3 : ¬ p true 3 4 := fun t => c20878 h t
  have h4 : ¬ p true 1 2 := fun t => c14138 h _x38 _x22 h1 _x24 _x34 _x25 _x36 h0 h3 _x29 t
  exact c1308 h _x22 h4 _x29 h2 _x25 h3 _x40 _x41
theorem c21361 (_x25 : ¬ p true 0 4) (_x29 : ¬ p true 1 3) (_x24 : p true 0 3) (_x36 : p true 2 6) (_x33 : p true 2 3) (_x23 : p true 0 2) (_x40 : ¬ p true 4 5) (_x42 : p true 5 6) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p true 3 4 := fun t => c20878 h t
  have h1 : ¬ p true 1 5 := fun t => c19482 h t
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c21343 h t)
  have h3 : p true 2 4 := Classical.byContradiction (fun t => c21013 h _x24 _x40 _x25 _x33 _x36 _x42 t _x23 _x38 _x29)
  have h4 : ¬ p true 4 6 := fun t => c645 h _x24 _x23 h3 t _x42 _x38
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c21360 h t h4 h3 _x25 _x29 _x38 _x40 _x36 _x24)
  have h6 : ¬ p true 1 6 := fun t => c301 h _x24 h5 t _x36 h2 _x38
  have h7 : ¬ p true 1 2 := fun t => c273 h _x24 h5 t _x36 _x42 _x38
  exact c1288 h h7 _x29 h1 h6 _x25 h0 _x40 h4
theorem c21362 (_x17 : ¬ p false 3 5) (_x42 : p true 5 6) (_x40 : ¬ p true 4 5) (_x19 : p false 4 5) (_x36 : p true 2 6) (_x23 : p true 0 2) (_x24 : p true 0 3) (_x1 : p false 0 1) (_x18 : p false 3 6) (_x20 : p false 4 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 0 6 := fun t => c21125 h t
  have h2 : ¬ p false 2 3 := fun t => c18954 h h0 _x20 _x19 _x18 t
  have h3 : p true 2 3 := Classical.byContradiction (fun t => c12 h h2 t)
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h5 : ¬ p true 1 3 := fun t => c6727 h _x17 h1 t
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h5)
  have h7 : ¬ p false 0 5 := fun t => c510 h t _x1 h6 _x18 _x20 _x19
  have h8 : p true 0 5 := Classical.byContradiction (fun t => c5 h h7 t)
  have h9 : ¬ p true 0 4 := fun t => c21221 h h3 h8 t _x23 _x36 _x17 _x40 _x24 _x42
  exact c21361 h h9 h5 _x24 _x36 h3 _x23 _x40 _x42 h4
theorem c21363 (_x15 : ¬ p false 2 6) (_x2 : ¬ p false 0 2) (_x23 : p true 0 2) (_x1 : p false 0 1) (_x39 : ¬ p true 3 6) (_x20 : p false 4 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 2 5 := fun t => c21342 h t
  have h2 : ¬ p false 0 6 := fun t => c21125 h t
  have h3 : p true 0 3 := Classical.byContradiction (fun t => c21349 h t _x1 _x39 _x20)
  have h4 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h5 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h6 : p false 4 5 := Classical.byContradiction (fun t => c21355 h t _x15 _x2 _x23 _x1 _x39 _x20)
  have h7 : ¬ p false 2 3 := fun t => c18954 h h0 _x20 h6 h4 t
  have h8 : ¬ p false 0 3 := fun t => c532 h t _x1 h0 h6 _x20 h4
  have h9 : ¬ p true 4 5 := fun t => c21356 h t h8 h7 _x15 _x23 h3 _x1 h4 _x20
  have h10 : ¬ p false 5 6 := fun t => c21357 h t h8 h7 _x15 _x23 _x1 h4 _x20
  have h11 : p true 5 6 := Classical.byContradiction (fun t => c21 h h10 t)
  have h12 : ¬ p true 1 4 := fun t => c21359 h t h6 _x15 _x23 h3 _x1 h4 _x20
  have h13 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h12)
  have h14 : p false 3 5 := Classical.byContradiction (fun t => c21362 h t h11 h9 h6 h5 _x23 h3 _x1 h4 _x20)
  have h15 : ¬ p false 2 4 := fun t => c19014 h h0 _x20 h4 t h14
  have h16 : ¬ p false 0 4 := fun t => c528 h t _x1 h0 h14 h4 _x20
  have h17 : ¬ p false 0 5 := fun t => c522 h t _x1 h13 _x20 h4 h14
  exact c912 h h8 h16 h17 h2 h7 h15 h1 _x15
theorem c21364 (_x2 : ¬ p false 0 2) (_x23 : p true 0 2) (_x1 : p false 0 1) (_x39 : ¬ p true 3 6) (_x20 : p false 4 6) : False := by
  have h0 : ¬ p false 2 5 := fun t => c21342 h t
  have h1 : ¬ p false 0 6 := fun t => c21125 h t
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h3 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h5 : p true 2 5 := Classical.byContradiction (fun t => c21343 h t)
  have h6 : ¬ p true 1 5 := fun t => c19482 h t
  have h7 : p true 0 3 := Classical.byContradiction (fun t => c21349 h t _x1 _x39 _x20)
  have h8 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h9 : p false 2 6 := Classical.byContradiction (fun t => c21363 h t _x2 _x23 _x1 _x39 _x20)
  have h10 : ¬ p false 3 5 := fun t => c19018 h h2 _x20 h9 t h3
  have h11 : ¬ p false 0 3 := fun t => c19036 h _x20 h9 _x1 h3 t
  have h12 : ¬ p false 0 4 := fun t => c18996 h h8 h9 t _x1 h3
  have h13 : ¬ p false 4 5 := fun t => c18953 h h2 h8 h3 h9 t
  have h14 : p true 3 5 := Classical.byContradiction (fun t => c17 h h10 t)
  have h15 : ¬ p true 1 3 := fun t => c6727 h h10 h1 t
  have h16 : p true 0 4 := Classical.byContradiction (fun t => c4 h h12 t)
  have h17 : ¬ p false 2 4 := fun t => c21351 h t h12 h13 _x2 _x1 h8 _x20
  have h18 : p false 5 6 := Classical.byContradiction (fun t => c1062 h _x2 h11 h12 h1 h0 h10 h13 t)
  have h19 : p true 4 5 := Classical.byContradiction (fun t => c19 h h13 t)
  have h20 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h15)
  have h21 : p true 2 4 := Classical.byContradiction (fun t => c13 h h17 t)
  have h22 : ¬ p false 2 3 := fun t => c18890 h h2 _x20 t h18 h3
  have h23 : ¬ p false 0 5 := fun t => c504 h t _x1 h20 h3 _x20 h18
  have h24 : ¬ p true 2 6 := fun t => c695 h h4 h7 h14 h19 h21 t
  have h25 : ¬ p true 4 6 := fun t => c691 h h4 h7 h14 h5 h21 t
  have h26 : p true 2 3 := Classical.byContradiction (fun t => c12 h h22 t)
  have h27 : p true 0 5 := Classical.byContradiction (fun t => c5 h h23 t)
  have h28 : ¬ p true 5 6 := fun t => c707 h h4 h16 h21 h26 h14 t
  have h29 : ¬ p true 0 1 := fun t => c20989 h t h27 h25 h7 h21 h28 h16 h19 _x23 h14 h15
  have h30 : p true 1 4 := Classical.byContradiction (fun t => c14771 h h5 h24 h6 h14 h4 h29 h28 h21 h16 h7 t h15)
  have h31 : p true 1 2 := Classical.byContradiction (fun t => c1402 h h29 t h15 h6 h24 _x39 h25 h28)
  exact c115 h h27 h7 h26 h31 h30 h19
theorem c21365 (_x15 : p false 2 6) (_x2 : p false 0 2) (_x1 : p false 0 1) (_x20 : p false 4 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h2 : ¬ p false 0 6 := fun t => c21125 h t
  have h3 : ¬ p false 3 5 := fun t => c19018 h h0 _x20 _x15 t h1
  have h4 : ¬ p false 1 3 := fun t => c160 h _x2 _x1 t h1 _x20 _x15
  have h5 : ¬ p true 1 3 := fun t => c6727 h h3 h2 t
  exact c8 h h4 h5
theorem c21366 (_x17 : ¬ p false 3 5) (_x2 : p false 0 2) (_x23 : p true 0 2) (_x24 : p true 0 3) (_x1 : p false 0 1) (_x18 : p false 3 6) (_x20 : p false 4 6) : False := by
  have h0 : ¬ p false 0 6 := fun t => c21125 h t
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h3 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h4 : ¬ p false 2 6 := fun t => c21365 h t _x2 _x1 _x20
  have h5 : p true 2 6 := Classical.byContradiction (fun t => c15 h h4 t)
  have h6 : ¬ p false 0 3 := fun t => c21344 h _x2 t _x1 _x18 _x20
  have h7 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h8 : ¬ p true 1 3 := fun t => c6727 h _x17 h0 t
  have h9 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h8)
  have h10 : ¬ p false 2 4 := fun t => c164 h _x2 _x1 h9 _x18 _x20 t
  have h11 : ¬ p false 0 4 := fun t => c19004 h _x20 _x18 _x2 h9 t
  have h12 : p true 2 4 := Classical.byContradiction (fun t => c13 h h10 t)
  have h13 : p true 0 4 := Classical.byContradiction (fun t => c4 h h11 t)
  have h14 : ¬ p true 4 5 := fun t => c695 h h1 _x24 h7 t h12 h5
  have h15 : ¬ p true 5 6 := fun t => c697 h h13 _x24 h7 t h5 h12
  have h16 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h14)
  have h17 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h15)
  have h18 : ¬ p false 2 3 := fun t => c68 h _x2 _x1 h2 h16 h3 t
  exact c21357 h h17 h6 h18 h4 _x23 _x1 _x18 _x20
theorem c21368 (_x12 : p false 2 3) (_x4 : ¬ p false 0 4) (_x13 : ¬ p false 2 4) (_x2 : p false 0 2) (_x1 : p false 0 1) (_x18 : p false 3 6) (_x20 : p false 4 6) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : ¬ p false 0 6 := fun t => c21125 h t
  have h3 : ¬ p false 2 6 := fun t => c21365 h t _x2 _x1 _x20
  have h4 : ¬ p false 5 6 := fun t => c18890 h h1 _x20 _x12 t h0
  have h5 : ¬ p false 1 4 := fun t => c176 h _x2 _x1 t _x20 _x18 _x12
  have h6 : ¬ p false 1 6 := fun t => c188 h _x2 _x1 t _x20 h0 _x12
  have h7 : ¬ p false 4 5 := fun t => c18954 h h1 _x20 t _x18 _x12
  exact c1830 h _x4 h5 _x13 h7 h2 h6 h3 h4
theorem c21369 (_x23 : p true 0 2) (_x1 : p false 0 1) (_x39 : ¬ p true 3 6) (_x20 : p false 4 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 2 5 := fun t => c21342 h t
  have h2 : ¬ p false 0 6 := fun t => c21125 h t
  have h3 : p true 0 3 := Classical.byContradiction (fun t => c21349 h t _x1 _x39 _x20)
  have h4 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h5 : p false 0 2 := Classical.byContradiction (fun t => c21364 h t _x23 _x1 _x39 _x20)
  have h6 : ¬ p false 0 3 := fun t => c21344 h h5 t _x1 h4 _x20
  have h7 : ¬ p false 2 6 := fun t => c21365 h t h5 _x1 _x20
  have h8 : p false 3 5 := Classical.byContradiction (fun t => c21366 h t h5 _x23 h3 _x1 h4 _x20)
  have h9 : ¬ p false 2 4 := fun t => c19014 h h0 _x20 h4 t h8
  have h10 : ¬ p false 0 4 := fun t => c528 h t _x1 h0 h8 h4 _x20
  have h11 : ¬ p false 2 3 := fun t => c21368 h t h10 h9 h5 _x1 h4 _x20
  have h12 : ¬ p true 4 5 := fun t => c21356 h t h6 h11 h7 _x23 h3 _x1 h4 _x20
  have h13 : p false 0 5 := Classical.byContradiction (fun t => c912 h h6 h10 t h2 h11 h9 h1 h7)
  have h14 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h12)
  have h15 : ¬ p false 1 4 := fun t => c522 h h13 _x1 t _x20 h4 h8
  have h16 : ¬ p true 1 4 := fun t => c21359 h t h14 h7 _x23 h3 _x1 h4 _x20
  exact c9 h h15 h16
theorem c21370 (_x17 : p false 3 5) (_x2 : p false 0 2) (_x24 : p true 0 3) (_x1 : p false 0 1) (_x18 : p false 3 6) (_x20 : p false 4 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 2 5 := fun t => c21342 h t
  have h2 : ¬ p false 0 6 := fun t => c21125 h t
  have h3 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h5 : ¬ p false 2 6 := fun t => c21365 h t _x2 _x1 _x20
  have h6 : ¬ p false 0 3 := fun t => c21344 h _x2 t _x1 _x18 _x20
  have h7 : ¬ p false 2 4 := fun t => c19014 h h0 _x20 _x18 t _x17
  have h8 : ¬ p false 0 4 := fun t => c528 h t _x1 h0 _x17 _x18 _x20
  have h9 : p true 2 4 := Classical.byContradiction (fun t => c13 h h7 t)
  have h10 : ¬ p false 2 3 := fun t => c21368 h t h8 h7 _x2 _x1 _x18 _x20
  have h11 : p true 2 3 := Classical.byContradiction (fun t => c12 h h10 t)
  have h12 : p false 0 5 := Classical.byContradiction (fun t => c912 h h6 h8 t h2 h10 h7 h1 h5)
  have h13 : ¬ p false 1 6 := fun t => c542 h h12 _x1 t _x20 h3 _x17
  have h14 : ¬ p false 1 4 := fun t => c522 h h12 _x1 t _x20 _x18 _x17
  have h15 : p true 1 6 := Classical.byContradiction (fun t => c11 h h13 t)
  have h16 : p true 1 4 := Classical.byContradiction (fun t => c9 h h14 t)
  exact c239 h h4 _x24 h11 h9 h16 h15
theorem c21371 (_x1 : p false 0 1) (_x39 : ¬ p true 3 6) (_x20 : p false 4 6) : False := by
  have h0 : ¬ p false 2 5 := fun t => c21342 h t
  have h1 : ¬ p false 0 6 := fun t => c21125 h t
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h3 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h4 : p true 0 3 := Classical.byContradiction (fun t => c21349 h t _x1 _x39 _x20)
  have h5 : ¬ p true 0 2 := fun t => c21369 h t _x1 _x39 _x20
  have h6 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h5)
  have h7 : ¬ p false 0 3 := fun t => c21344 h h6 t _x1 h3 _x20
  have h8 : ¬ p false 2 6 := fun t => c21365 h t h6 _x1 _x20
  have h9 : p true 2 6 := Classical.byContradiction (fun t => c15 h h8 t)
  have h10 : ¬ p false 3 5 := fun t => c21370 h t h6 h4 _x1 h3 _x20
  have h11 : p true 3 5 := Classical.byContradiction (fun t => c17 h h10 t)
  have h12 : ¬ p true 1 3 := fun t => c6727 h h10 h1 t
  have h13 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h12)
  have h14 : ¬ p false 2 4 := fun t => c164 h h6 _x1 h13 h3 _x20 t
  have h15 : ¬ p false 0 4 := fun t => c19004 h _x20 h3 h6 h13 t
  have h16 : p true 2 4 := Classical.byContradiction (fun t => c13 h h14 t)
  have h17 : p true 0 4 := Classical.byContradiction (fun t => c4 h h15 t)
  have h18 : ¬ p false 2 3 := fun t => c21368 h t h15 h14 h6 _x1 h3 _x20
  have h19 : ¬ p true 5 6 := fun t => c697 h h17 h4 h11 t h9 h16
  have h20 : p false 0 5 := Classical.byContradiction (fun t => c912 h h7 h15 t h1 h18 h14 h0 h8)
  have h21 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h19)
  exact c504 h h20 _x1 h13 h2 _x20 h21
theorem c21372 (_x15 : ¬ p false 2 6) (_x2 : p false 0 2) (_x39 : ¬ p true 3 6) (_x20 : p false 4 6) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h1 : ¬ p false 0 6 := fun t => c21125 h t
  have h2 : ¬ p false 2 5 := fun t => c21342 h t
  have h3 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h4 : ¬ p false 0 1 := fun t => c21371 h t _x39 _x20
  have h5 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h6 : ¬ p false 1 3 := fun t => c17286 h h2 _x15 h1 t h4
  have h7 : p true 1 3 := Classical.byContradiction (fun t => c8 h h6 t)
  have h8 : ¬ p true 0 5 := fun t => c10284 h t h7
  have h9 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t h1 h7)
  have h10 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h8)
  have h11 : ¬ p false 2 4 := fun t => c19014 h h3 _x20 h5 t h9
  have h12 : ¬ p false 0 4 := fun t => c18994 h h3 h0 _x2 h9 t
  have h13 : ¬ p false 1 4 := fun t => c18932 h h9 h0 t _x2 h10
  have h14 : ¬ p false 1 6 := fun t => c18937 h h9 h5 _x2 t h10
  have h15 : p false 4 5 := Classical.byContradiction (fun t => c17153 h t h3 h2 _x2 _x20 _x15 h1 h12 h4)
  have h16 : p false 2 3 := Classical.byContradiction (fun t => c1177 h h4 h6 h13 h14 t h11 h2 _x15)
  exact c18954 h h3 _x20 h15 h5 h16
theorem c21373 (_x21 : ¬ p false 5 6) (_x23 : ¬ p true 0 2) (_x39 : ¬ p true 3 6) (_x20 : p false 4 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 2 5 := fun t => c21342 h t
  have h2 : ¬ p false 0 6 := fun t => c21125 h t
  have h3 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h4 : p true 2 5 := Classical.byContradiction (fun t => c21343 h t)
  have h5 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h6 : ¬ p true 3 4 := fun t => c20878 h t
  have h7 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h8 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h9 : p false 2 6 := Classical.byContradiction (fun t => c21372 h t h8 _x39 _x20)
  have h10 : ¬ p false 4 5 := fun t => c18953 h h0 h7 h3 h9 t
  have h11 : p true 4 5 := Classical.byContradiction (fun t => c19 h h10 t)
  have h12 : ¬ p false 3 5 := fun t => c19018 h h0 _x20 h9 t h3
  have h13 : ¬ p true 1 3 := fun t => c6727 h h12 h2 t
  have h14 : p true 3 5 := Classical.byContradiction (fun t => c17 h h12 t)
  have h15 : ¬ p false 0 1 := fun t => c21371 h t _x39 _x20
  have h16 : ¬ p false 0 4 := fun t => c17073 h _x20 h1 h0 h5 h7 h9 t h15
  have h17 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t h15)
  have h18 : p true 0 1 := Classical.byContradiction (fun t => c1 h h15 t)
  have h19 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h20 : p false 0 3 := Classical.byContradiction (fun t => c1067 h h15 t h16 h2 h1 h12 h10 _x21)
  have h21 : ¬ p false 1 4 := fun t => c19034 h t _x20 h8 h20 h7
  have h22 : ¬ p false 1 6 := fun t => c19030 h _x20 h20 t h8 h3
  have h23 : p true 1 4 := Classical.byContradiction (fun t => c9 h h21 t)
  have h24 : p true 1 6 := Classical.byContradiction (fun t => c11 h h22 t)
  have h25 : ¬ p true 2 6 := fun t => c399 h h5 h18 h23 h11 h4 t
  have h26 : ¬ p true 1 2 := fun t => c467 h h5 h17 h23 t h4 h19
  have h27 : ¬ p true 2 4 := fun t => c395 h h5 h18 h23 t h4 h19
  have h28 : ¬ p true 0 3 := fun t => c575 h h5 t h14 h11 h23 h24
  exact c1455 h _x23 h26 h27 h25 h28 h13 h6 _x39
theorem c21374 (_x23 : ¬ p true 0 2) (_x39 : ¬ p true 3 6) (_x20 : p false 4 6) : False := by
  have h0 : ¬ p false 0 6 := fun t => c21125 h t
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c21343 h t)
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h5 : ¬ p true 1 5 := fun t => c19482 h t
  have h6 : ¬ p false 0 1 := fun t => c21371 h t _x39 _x20
  have h7 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t h6)
  have h8 : p true 0 1 := Classical.byContradiction (fun t => c1 h h6 t)
  have h9 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h10 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h11 : p false 2 6 := Classical.byContradiction (fun t => c21372 h t h10 _x39 _x20)
  have h12 : ¬ p false 3 5 := fun t => c19018 h h2 _x20 h11 t h1
  have h13 : ¬ p false 4 5 := fun t => c18953 h h2 h9 h1 h11 t
  have h14 : p true 3 5 := Classical.byContradiction (fun t => c17 h h12 t)
  have h15 : ¬ p true 1 3 := fun t => c6727 h h12 h0 t
  have h16 : p true 4 5 := Classical.byContradiction (fun t => c19 h h13 t)
  have h17 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h15)
  have h18 : ¬ p false 0 5 := fun t => c342 h t h10 h11 h9 h17 h2
  have h19 : p true 0 5 := Classical.byContradiction (fun t => c5 h h18 t)
  have h20 : p false 5 6 := Classical.byContradiction (fun t => c21373 h t _x23 _x39 _x20)
  have h21 : ¬ p false 2 3 := fun t => c18890 h h2 _x20 t h20 h1
  have h22 : ¬ p false 2 4 := fun t => c18891 h h2 h9 h20 t h1
  have h23 : ¬ p false 0 3 := fun t => c18982 h h2 t h9 h20 h10
  have h24 : p true 2 3 := Classical.byContradiction (fun t => c12 h h21 t)
  have h25 : p true 2 4 := Classical.byContradiction (fun t => c13 h h22 t)
  have h26 : p true 0 3 := Classical.byContradiction (fun t => c3 h h23 t)
  have h27 : ¬ p true 2 6 := fun t => c725 h h4 h7 h16 h14 h24 t
  have h28 : ¬ p true 1 2 := fun t => c25 h h7 h8 t h24 h14 h16
  have h29 : ¬ p true 4 6 := fun t => c675 h h4 h26 h24 h3 h16 t
  have h30 : ¬ p true 1 4 := fun t => c47 h h19 h8 t h25 h24 h14
  have h31 : ¬ p true 5 6 := fun t => c707 h h4 h7 h25 h24 h14 t
  exact c1387 h h28 h15 h30 h5 h27 _x39 h29 h31
theorem c21375 (_x33 : p true 2 3) (_x2 : p false 0 2) (_x17 : ¬ p false 3 5) (_x39 : ¬ p true 3 6) (_x20 : p false 4 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 1 5 := fun t => c19482 h t
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h3 : ¬ p false 0 6 := fun t => c21125 h t
  have h4 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h5 : ¬ p false 2 5 := fun t => c21342 h t
  have h6 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h7 : ¬ p false 0 1 := fun t => c21371 h t _x39 _x20
  have h8 : ¬ p true 1 3 := fun t => c6727 h _x17 h3 t
  have h9 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h8)
  have h10 : p false 2 6 := Classical.byContradiction (fun t => c17286 h h5 t h3 h9 h7)
  have h11 : ¬ p false 4 5 := fun t => c18953 h h0 h6 h4 h10 t
  have h12 : p true 4 5 := Classical.byContradiction (fun t => c19 h h11 t)
  have h13 : ¬ p false 0 4 := fun t => c17144 h t h9 h7
  have h14 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h15 : p true 0 2 := Classical.byContradiction (fun t => c21374 h t _x39 _x20)
  have h16 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t h7)
  have h17 : p true 0 1 := Classical.byContradiction (fun t => c1 h h7 t)
  have h18 : ¬ p true 2 6 := fun t => c725 h h2 h16 h12 h14 _x33 t
  have h19 : ¬ p true 1 4 := fun t => c57 h h15 h17 t h12 h14 _x33
  have h20 : ¬ p true 1 2 := fun t => c25 h h16 h17 t _x33 h14 h12
  have h21 : ¬ p true 4 6 := fun t => c627 h h2 h15 _x33 h14 h12 t
  have h22 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h19)
  have h23 : p true 5 6 := Classical.byContradiction (fun t => c1387 h h20 h8 h19 h1 h18 _x39 h21 t)
  have h24 : ¬ p false 0 3 := fun t => c224 h t _x2 h10 _x20 h22 h9
  have h25 : ¬ p true 2 4 := fun t => c707 h h2 h16 t _x33 h14 h23
  have h26 : ¬ p false 2 4 := fun t => c17969 h _x17 t h7 h3 h13 h4 h24 h5 h9 h10 h11
  exact c13 h h26 h25
theorem c21376 (_x2 : p false 0 2) (_x17 : ¬ p false 3 5) (_x39 : ¬ p true 3 6) (_x20 : p false 4 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 2 5 := fun t => c21342 h t
  have h2 : ¬ p false 0 6 := fun t => c21125 h t
  have h3 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h4 : p true 2 5 := Classical.byContradiction (fun t => c21343 h t)
  have h5 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h6 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h7 : ¬ p false 0 1 := fun t => c21371 h t _x39 _x20
  have h8 : ¬ p true 1 3 := fun t => c6727 h _x17 h2 t
  have h9 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h8)
  have h10 : p false 2 6 := Classical.byContradiction (fun t => c17286 h h1 t h2 h9 h7)
  have h11 : ¬ p false 4 5 := fun t => c18953 h h0 h6 h3 h10 t
  have h12 : p true 4 5 := Classical.byContradiction (fun t => c19 h h11 t)
  have h13 : ¬ p false 0 4 := fun t => c17144 h t h9 h7
  have h14 : p true 0 2 := Classical.byContradiction (fun t => c21374 h t _x39 _x20)
  have h15 : ¬ p true 2 3 := fun t => c21375 h t _x2 _x17 _x39 _x20
  have h16 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h15)
  have h17 : ¬ p false 5 6 := fun t => c18890 h h0 _x20 h16 t h3
  have h18 : p false 0 3 := Classical.byContradiction (fun t => c1067 h h7 t h13 h2 h1 _x17 h11 h17)
  have h19 : ¬ p false 1 4 := fun t => c19034 h t _x20 _x2 h18 h6
  have h20 : ¬ p false 1 6 := fun t => c19030 h _x20 h18 t _x2 h3
  have h21 : p true 1 4 := Classical.byContradiction (fun t => c9 h h19 t)
  have h22 : p true 1 6 := Classical.byContradiction (fun t => c11 h h20 t)
  exact c455 h h5 h14 h4 h12 h21 h22
theorem c21377 (_x17 : ¬ p false 3 5) (_x39 : ¬ p true 3 6) (_x20 : p false 4 6) : False := by
  have h0 : ¬ p false 0 6 := fun t => c21125 h t
  have h1 : ¬ p false 2 5 := fun t => c21342 h t
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h3 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h5 : ¬ p true 1 5 := fun t => c19482 h t
  have h6 : p true 0 2 := Classical.byContradiction (fun t => c21374 h t _x39 _x20)
  have h7 : ¬ p false 0 1 := fun t => c21371 h t _x39 _x20
  have h8 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t h7)
  have h9 : p true 0 1 := Classical.byContradiction (fun t => c1 h h7 t)
  have h10 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h11 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h12 : ¬ p true 1 3 := fun t => c6727 h _x17 h0 t
  have h13 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h12)
  have h14 : p false 2 6 := Classical.byContradiction (fun t => c17286 h h1 t h0 h13 h7)
  have h15 : ¬ p false 0 4 := fun t => c17144 h t h13 h7
  have h16 : ¬ p false 4 5 := fun t => c18953 h h2 h10 h3 h14 t
  have h17 : p true 4 5 := Classical.byContradiction (fun t => c19 h h16 t)
  have h18 : ¬ p false 0 2 := fun t => c21376 h t _x17 _x39 _x20
  have h19 : p false 5 6 := Classical.byContradiction (fun t => c1072 h h7 h18 h15 h0 h1 _x17 h16 t)
  have h20 : ¬ p false 2 3 := fun t => c18890 h h2 _x20 t h19 h3
  have h21 : ¬ p false 2 4 := fun t => c18891 h h2 h10 h19 t h3
  have h22 : p true 2 3 := Classical.byContradiction (fun t => c12 h h20 t)
  have h23 : p true 2 4 := Classical.byContradiction (fun t => c13 h h21 t)
  have h24 : ¬ p true 2 6 := fun t => c725 h h4 h8 h17 h11 h22 t
  have h25 : ¬ p true 1 4 := fun t => c57 h h6 h9 t h17 h11 h22
  have h26 : ¬ p true 1 2 := fun t => c25 h h8 h9 t h22 h11 h17
  have h27 : ¬ p true 4 6 := fun t => c627 h h4 h6 h22 h11 h17 t
  have h28 : ¬ p true 5 6 := fun t => c707 h h4 h8 h23 h22 h11 t
  exact c1387 h h26 h12 h25 h5 h24 _x39 h27 h28
theorem c21378 (_x33 : p true 2 3) (_x39 : ¬ p true 3 6) (_x20 : p false 4 6) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c21343 h t)
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h3 : ¬ p false 2 5 := fun t => c21342 h t
  have h4 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h5 : ¬ p false 0 6 := fun t => c21125 h t
  have h6 : ¬ p false 0 1 := fun t => c21371 h t _x39 _x20
  have h7 : p false 3 5 := Classical.byContradiction (fun t => c21377 h t _x39 _x20)
  have h8 : ¬ p false 2 6 := fun t => c19018 h h2 _x20 t h7 h4
  have h9 : ¬ p false 1 3 := fun t => c17286 h h3 h8 h5 t h6
  have h10 : p true 1 3 := Classical.byContradiction (fun t => c8 h h9 t)
  have h11 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h12 : ¬ p false 2 4 := fun t => c19014 h h2 _x20 h11 t h7
  have h13 : p true 2 4 := Classical.byContradiction (fun t => c13 h h12 t)
  have h14 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t h6)
  have h15 : p true 0 1 := Classical.byContradiction (fun t => c1 h h6 t)
  have h16 : ¬ p true 4 5 := fun t => c37 h h14 h15 h10 _x33 h0 t
  have h17 : ¬ p true 1 6 := fun t => c257 h h1 h14 h13 _x33 h10 t
  have h18 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h16)
  have h19 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h17)
  exact c9127 h h12 h4 _x20 h5 h11 h6 h7 h3 h8 h19 h2 h18
theorem c21379 (_x39 : ¬ p true 3 6) (_x20 : p false 4 6) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h1 : ¬ p false 2 5 := fun t => c21342 h t
  have h2 : ¬ p false 0 6 := fun t => c21125 h t
  have h3 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h4 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h5 : ¬ p false 0 1 := fun t => c21371 h t _x39 _x20
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c1 h h5 t)
  have h7 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t h5)
  have h8 : p true 0 2 := Classical.byContradiction (fun t => c21374 h t _x39 _x20)
  have h9 : p false 3 5 := Classical.byContradiction (fun t => c21377 h t _x39 _x20)
  have h10 : ¬ p false 2 6 := fun t => c19018 h h3 _x20 t h9 h0
  have h11 : ¬ p false 2 4 := fun t => c19014 h h3 _x20 h4 t h9
  have h12 : p true 2 6 := Classical.byContradiction (fun t => c15 h h10 t)
  have h13 : ¬ p false 1 3 := fun t => c17286 h h1 h10 h2 t h5
  have h14 : p true 2 4 := Classical.byContradiction (fun t => c13 h h11 t)
  have h15 : p true 1 3 := Classical.byContradiction (fun t => c8 h h13 t)
  have h16 : ¬ p true 0 5 := fun t => c10284 h t h15
  have h17 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h16)
  have h18 : ¬ p true 2 3 := fun t => c21378 h t _x39 _x20
  have h19 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h18)
  have h20 : ¬ p false 5 6 := fun t => c18890 h h3 _x20 h19 t h0
  have h21 : ¬ p false 0 4 := fun t => c18927 h h3 h0 h19 h17 t
  have h22 : ¬ p false 4 5 := fun t => c18954 h h3 _x20 t h4 h19
  have h23 : p true 5 6 := Classical.byContradiction (fun t => c21 h h20 t)
  have h24 : p true 4 5 := Classical.byContradiction (fun t => c19 h h22 t)
  have h25 : ¬ p true 0 3 := fun t => c21352 h h6 h23 h14 h7 h24 h12 t _x39
  have h26 : ¬ p false 0 3 := fun t => c17203 h t h3 h9 h1 h24 h8 _x20 h10 h2 h21 h5
  exact c3 h h26 h25
theorem c21380 (_x1 : ¬ p false 0 1) (_x40 : p true 4 5) (_x42 : p true 5 6) (_x15 : ¬ p false 2 6) (_x39 : p true 3 6) : False := by
  have h0 : ¬ p false 0 6 := fun t => c21125 h t
  have h1 : ¬ p false 2 5 := fun t => c21342 h t
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h4 : ¬ p false 1 3 := fun t => c17286 h h1 _x15 h0 t _x1
  have h5 : ¬ p true 1 3 := fun t => c513 h h3 h2 t _x39 _x42 _x40
  exact c8 h h4 h5
theorem c21381 (_x22 : p true 0 1) (_x25 : p true 0 4) (_x33 : ¬ p true 2 3) (_x1 : p false 0 1) (_x40 : p true 4 5) (_x12 : p false 2 3) (_x36 : p true 2 6) (_x20 : p false 4 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c21343 h t)
  have h3 : ¬ p true 1 5 := fun t => c19482 h t
  have h4 : ¬ p true 3 4 := fun t => c20878 h t
  have h5 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h6 : p true 3 6 := Classical.byContradiction (fun t => c21379 h t _x20)
  have h7 : ¬ p true 0 3 := fun t => c701 h _x25 t h6 _x36 h2 _x40
  have h8 : ¬ p false 5 6 := fun t => c18890 h h0 _x20 _x12 t h5
  have h9 : p true 5 6 := Classical.byContradiction (fun t => c21 h h8 t)
  have h10 : ¬ p true 1 6 := fun t => c421 h _x25 _x22 t _x36 h2 _x40
  have h11 : ¬ p true 1 4 := fun t => c399 h h1 _x22 t _x40 h2 _x36
  have h12 : ¬ p true 1 2 := fun t => c393 h _x25 _x22 t _x36 h9 _x40
  have h13 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h10)
  have h14 : p true 3 5 := Classical.byContradiction (fun t => c1241 h h12 h11 h3 h10 h7 _x33 h4 t)
  have h15 : ¬ p false 0 2 := fun t => c188 h t _x1 h13 _x20 h5 _x12
  have h16 : ¬ p true 0 2 := fun t => c661 h _x25 t _x36 h6 h14 _x40
  exact c2 h h15 h16
theorem c21382 (_x2 : p false 0 2) (_x25 : p true 0 4) (_x33 : ¬ p true 2 3) (_x19 : ¬ p false 4 5) (_x12 : p false 2 3) (_x17 : p false 3 5) (_x20 : p false 4 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h2 : ¬ p false 0 6 := fun t => c21125 h t
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c21343 h t)
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h5 : ¬ p true 3 4 := fun t => c20878 h t
  have h6 : ¬ p true 1 5 := fun t => c19482 h t
  have h7 : ¬ p false 2 6 := fun t => c19018 h h0 _x20 t _x17 h1
  have h8 : p true 2 6 := Classical.byContradiction (fun t => c15 h h7 t)
  have h9 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h10 : p true 3 6 := Classical.byContradiction (fun t => c21379 h t _x20)
  have h11 : ¬ p false 5 6 := fun t => c18890 h h0 _x20 _x12 t h1
  have h12 : p true 5 6 := Classical.byContradiction (fun t => c21 h h11 t)
  have h13 : p false 0 1 := Classical.byContradiction (fun t => c21380 h t h9 h12 h7 h10)
  have h14 : ¬ p true 0 1 := fun t => c21381 h t _x25 _x33 h13 h9 _x12 h8 _x20
  have h15 : ¬ p true 0 3 := fun t => c701 h _x25 t h10 h8 h3 h9
  have h16 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h15)
  have h17 : ¬ p false 3 6 := fun t => c21344 h _x2 h16 h13 t _x20
  have h18 : ¬ p false 0 4 := fun t => c18994 h h0 h1 _x2 _x17 t
  have h19 : ¬ p false 2 4 := fun t => c64 h _x2 h13 h0 _x17 h1 t
  have h20 : ¬ p false 1 6 := fun t => c188 h _x2 h13 t _x20 h1 _x12
  have h21 : ¬ p false 0 5 := fun t => c20009 h h19 h2 h17 h11 _x12 t h7 _x2 _x17 h18 _x19
  have h22 : p true 2 4 := Classical.byContradiction (fun t => c13 h h19 t)
  have h23 : p true 1 6 := Classical.byContradiction (fun t => c11 h h20 t)
  have h24 : p true 0 5 := Classical.byContradiction (fun t => c5 h h21 t)
  have h25 : ¬ p true 3 5 := fun t => c711 h h4 _x25 h22 h3 t h10
  have h26 : ¬ p true 1 4 := fun t => c497 h h4 h24 h3 h22 t h23
  have h27 : ¬ p true 1 2 := fun t => c477 h h24 _x25 h22 t h23 h12
  exact c1261 h h14 h27 h26 h6 h15 _x33 h5 h25
theorem c21383 (_x32 : p true 1 6) (_x38 : ¬ p true 3 5) (_x23 : p true 0 2) (_x22 : ¬ p true 0 1) (_x24 : ¬ p true 0 3) (_x25 : p true 0 4) (_x33 : ¬ p true 2 3) (_x40 : p true 4 5) (_x42 : p true 5 6) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c21343 h t)
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h2 : ¬ p true 3 4 := fun t => c20878 h t
  have h3 : ¬ p true 1 5 := fun t => c19482 h t
  have h4 : ¬ p true 1 2 := fun t => c441 h _x25 _x23 t _x32 _x42 _x40
  have h5 : ¬ p true 1 4 := fun t => c455 h h1 _x23 h0 _x40 t _x32
  exact c1261 h _x22 h4 h5 h3 _x24 _x33 h2 _x38
theorem c21384 (_x38 : ¬ p true 3 5) (_x23 : p true 0 2) (_x42 : p true 5 6) (_x22 : ¬ p true 0 1) (_x24 : ¬ p true 0 3) (_x25 : p true 0 4) (_x33 : ¬ p true 2 3) (_x40 : p true 4 5) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h1 : ¬ p true 1 5 := fun t => c19482 h t
  have h2 : ¬ p true 3 4 := fun t => c20878 h t
  have h3 : ¬ p true 1 6 := fun t => c21383 h t _x38 _x23 _x22 _x24 _x25 _x33 _x40 _x42
  have h4 : p true 1 4 := Classical.byContradiction (fun t => c1246 h _x22 t h1 h3 _x24 _x33 h2 _x38)
  have h5 : p true 1 2 := Classical.byContradiction (fun t => c1251 h _x22 t h1 h3 _x24 _x33 h2 _x38)
  exact c431 h h0 _x23 h5 h4 _x40 _x42
theorem c21385 (_x25 : p true 0 4) (_x33 : ¬ p true 2 3) (_x19 : ¬ p false 4 5) (_x12 : p false 2 3) (_x17 : p false 3 5) (_x20 : p false 4 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c21343 h t)
  have h3 : p true 3 6 := Classical.byContradiction (fun t => c21379 h t _x20)
  have h4 : ¬ p false 2 6 := fun t => c19018 h h0 _x20 t _x17 h1
  have h5 : ¬ p false 5 6 := fun t => c18890 h h0 _x20 _x12 t h1
  have h6 : p true 5 6 := Classical.byContradiction (fun t => c21 h h5 t)
  have h7 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h8 : p false 0 1 := Classical.byContradiction (fun t => c21380 h t h7 h6 h4 h3)
  have h9 : p true 2 6 := Classical.byContradiction (fun t => c15 h h4 t)
  have h10 : ¬ p true 0 3 := fun t => c701 h _x25 t h3 h9 h2 h7
  have h11 : ¬ p true 0 1 := fun t => c21381 h t _x25 _x33 h8 h7 _x12 h9 _x20
  have h12 : ¬ p false 0 2 := fun t => c21382 h t _x25 _x33 _x19 _x12 _x17 _x20
  have h13 : p true 0 2 := Classical.byContradiction (fun t => c2 h h12 t)
  have h14 : ¬ p true 3 5 := fun t => c661 h _x25 h13 h9 h3 t h7
  exact c21384 h h14 h13 h6 h11 h10 _x25 _x33 h7
theorem c21386 (_x32 : p true 1 6) (_x38 : ¬ p true 3 5) (_x24 : ¬ p true 0 3) (_x26 : p true 0 5) (_x34 : p true 2 4) (_x23 : p true 0 2) (_x33 : ¬ p true 2 3) (_x40 : p true 4 5) (_x36 : p true 2 6) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c21343 h t)
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h2 : ¬ p true 3 4 := fun t => c20878 h t
  have h3 : ¬ p true 1 5 := fun t => c19482 h t
  have h4 : ¬ p true 0 1 := fun t => c419 h _x26 t _x32 _x36 _x34 _x40
  have h5 : ¬ p true 1 4 := fun t => c455 h h1 _x23 h0 _x40 t _x32
  have h6 : ¬ p true 1 2 := fun t => c501 h h1 _x26 _x40 _x34 t _x32
  exact c1261 h h4 h6 h5 h3 _x24 _x33 h2 _x38
theorem c21387 (_x33 : ¬ p true 2 3) (_x19 : ¬ p false 4 5) (_x12 : p false 2 3) (_x17 : p false 3 5) (_x20 : p false 4 6) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h3 : p true 3 6 := Classical.byContradiction (fun t => c21379 h t _x20)
  have h4 : ¬ p false 2 6 := fun t => c19018 h h1 _x20 t _x17 h0
  have h5 : ¬ p false 5 6 := fun t => c18890 h h1 _x20 _x12 t h0
  have h6 : p true 5 6 := Classical.byContradiction (fun t => c21 h h5 t)
  have h7 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h8 : p false 0 1 := Classical.byContradiction (fun t => c21380 h t h7 h6 h4 h3)
  have h9 : p true 2 6 := Classical.byContradiction (fun t => c15 h h4 t)
  have h10 : ¬ p true 0 4 := fun t => c21385 h t _x33 _x19 _x12 _x17 _x20
  have h11 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h10)
  have h12 : ¬ p false 0 2 := fun t => c18994 h h1 h0 t _x17 h11
  have h13 : ¬ p false 2 4 := fun t => c62 h h11 h8 h1 _x17 _x12 t
  have h14 : ¬ p false 0 5 := fun t => c18927 h h1 h0 _x12 t h11
  have h15 : p true 0 2 := Classical.byContradiction (fun t => c2 h h12 t)
  have h16 : p true 2 4 := Classical.byContradiction (fun t => c13 h h13 t)
  have h17 : p true 0 5 := Classical.byContradiction (fun t => c5 h h14 t)
  have h18 : ¬ p true 0 3 := fun t => c641 h t h15 h16 h7 h6 h3
  have h19 : ¬ p true 3 5 := fun t => c639 h h2 h15 h16 h7 t h3
  have h20 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h18)
  have h21 : ¬ p true 1 6 := fun t => c21386 h t h19 h18 h17 h16 h15 _x33 h7 h9
  have h22 : ¬ p false 1 6 := fun t => c19001 h _x20 h20 t h11 _x12
  exact c11 h h22 h21
theorem c21388 (_x19 : ¬ p false 4 5) (_x12 : p false 2 3) (_x17 : p false 3 5) (_x20 : p false 4 6) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c21343 h t)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h4 : ¬ p false 5 6 := fun t => c18890 h h2 _x20 _x12 t h1
  have h5 : p true 5 6 := Classical.byContradiction (fun t => c21 h h4 t)
  have h6 : ¬ p false 2 6 := fun t => c19018 h h2 _x20 t _x17 h1
  have h7 : p true 3 6 := Classical.byContradiction (fun t => c21379 h t _x20)
  have h8 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h9 : p false 0 1 := Classical.byContradiction (fun t => c21380 h t h8 h5 h6 h7)
  have h10 : p true 2 3 := Classical.byContradiction (fun t => c21387 h t _x19 _x12 _x17 _x20)
  have h11 : ¬ p true 0 4 := fun t => c723 h h3 t h8 h0 h10 h7
  have h12 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h11)
  have h13 : ¬ p false 2 4 := fun t => c62 h h12 h9 h2 _x17 _x12 t
  have h14 : ¬ p false 0 5 := fun t => c18927 h h2 h1 _x12 t h12
  have h15 : p true 2 4 := Classical.byContradiction (fun t => c13 h h13 t)
  have h16 : p true 0 5 := Classical.byContradiction (fun t => c5 h h14 t)
  exact c739 h h3 h16 h8 h15 h10 h7
theorem c21390 (_x25 : ¬ p true 0 4) (_x19 : p false 4 5) (_x12 : p false 2 3) (_x17 : p false 3 5) : False := by
  have h0 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h1 : p false 0 1 := Classical.byContradiction (fun t => c16879 h _x25 t)
  exact c18899 h _x12 h0 h1 _x17 _x19
theorem c21391 (_x1 : p false 0 1) (_x33 : p true 2 3) (_x11 : ¬ p false 1 6) (_x18 : ¬ p false 3 6) (_x19 : p false 4 5) (_x21 : ¬ p false 5 6) (_x12 : p false 2 3) (_x15 : ¬ p false 2 6) (_x17 : p false 3 5) (_x39 : p true 3 6) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c21390 h t _x19 _x12 _x17)
  have h3 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h4 : ¬ p false 0 2 := fun t => c68 h t _x1 h1 _x19 h0 _x12
  have h5 : ¬ p false 0 5 := fun t => c18939 h _x12 h0 t _x19 _x1
  have h6 : ¬ p false 0 4 := fun t => c18899 h _x12 t _x1 _x17 _x19
  have h7 : p true 0 5 := Classical.byContradiction (fun t => c5 h h5 t)
  have h8 : p false 0 3 := Classical.byContradiction (fun t => c1115 h h4 t h6 h5 _x11 _x15 _x18 _x21)
  have h9 : ¬ p true 2 4 := fun t => c709 h h7 h2 t _x33 _x39 h3
  have h10 : ¬ p false 2 4 := fun t => c66 h h8 _x1 h1 _x19 t _x12
  exact c13 h h10 h9
theorem c21392 (_x33 : p true 2 3) (_x11 : ¬ p false 1 6) (_x18 : ¬ p false 3 6) (_x19 : p false 4 5) (_x21 : ¬ p false 5 6) (_x12 : p false 2 3) (_x15 : ¬ p false 2 6) (_x17 : p false 3 5) (_x39 : p true 3 6) : False := by
  have h0 : ¬ p false 0 6 := fun t => c21125 h t
  have h1 : ¬ p false 2 5 := fun t => c21342 h t
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c21343 h t)
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h4 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h5 : ¬ p false 0 1 := fun t => c21391 h t _x33 _x11 _x18 _x19 _x21 _x12 _x15 _x17 _x39
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c1 h h5 t)
  have h7 : ¬ p false 1 3 := fun t => c17286 h h1 _x15 h0 t h5
  have h8 : ¬ p true 1 3 := fun t => c275 h h3 h6 t _x33 h2 h4
  exact c8 h h7 h8
theorem c21393 (_x1 : ¬ p false 0 1) (_x12 : p false 2 3) (_x17 : p false 3 5) (_x20 : p false 4 6) : False := by
  have h0 : ¬ p false 0 6 := fun t => c21125 h t
  have h1 : ¬ p false 2 5 := fun t => c21342 h t
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h3 : ¬ p true 1 5 := fun t => c19482 h t
  have h4 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h5 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h6 : p true 2 5 := Classical.byContradiction (fun t => c21343 h t)
  have h7 : p true 3 6 := Classical.byContradiction (fun t => c21379 h t _x20)
  have h8 : ¬ p false 2 6 := fun t => c19018 h h5 _x20 t _x17 h4
  have h9 : ¬ p false 5 6 := fun t => c18890 h h5 _x20 _x12 t h4
  have h10 : p false 4 5 := Classical.byContradiction (fun t => c21388 h t _x12 _x17 _x20)
  have h11 : ¬ p false 3 6 := fun t => c18954 h h5 _x20 h10 t _x12
  have h12 : ¬ p false 1 6 := fun t => c19023 h _x20 _x12 h10 _x17 t
  have h13 : ¬ p true 2 3 := fun t => c21392 h t h12 h11 h10 h9 _x12 h8 _x17 h7
  have h14 : p true 0 4 := Classical.byContradiction (fun t => c21390 h t h10 _x12 _x17)
  have h15 : p true 1 6 := Classical.byContradiction (fun t => c11 h h12 t)
  have h16 : p true 5 6 := Classical.byContradiction (fun t => c21 h h9 t)
  have h17 : p true 2 6 := Classical.byContradiction (fun t => c15 h h8 t)
  have h18 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h19 : ¬ p true 4 5 := fun t => c17214 h t h7 _x17 h6 h10 _x20 h17 h2 _x1
  have h20 : ¬ p false 1 3 := fun t => c17286 h h1 h8 h0 t _x1
  have h21 : ¬ p true 2 4 := fun t => c427 h h14 h18 h15 h16 h6 t
  have h22 : p true 1 3 := Classical.byContradiction (fun t => c8 h h20 t)
  have h23 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h21)
  have h24 : ¬ p true 0 5 := fun t => c10284 h t h22
  have h25 : ¬ p true 0 2 := fun t => c285 h t h18 h22 h7 h16 h6
  have h26 : ¬ p true 3 5 := fun t => c279 h h2 h18 h22 t h6 h17
  have h27 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h24)
  have h28 : p true 1 2 := Classical.byContradiction (fun t => c1561 h h25 t h13 h21 h24 h3 h26 h19)
  have h29 : ¬ p false 0 3 := fun t => c18922 h h5 h4 h23 t h27
  have h30 : ¬ p true 0 3 := fun t => c269 h t h18 h28 h6 h16 h7
  exact c3 h h29 h30
theorem c21394 (_x12 : p false 2 3) (_x17 : p false 3 5) (_x20 : p false 4 6) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c21343 h t)
  have h4 : ¬ p true 3 4 := fun t => c20878 h t
  have h5 : ¬ p true 1 5 := fun t => c19482 h t
  have h6 : ¬ p false 2 6 := fun t => c19018 h h1 _x20 t _x17 h0
  have h7 : p true 3 6 := Classical.byContradiction (fun t => c21379 h t _x20)
  have h8 : ¬ p false 5 6 := fun t => c18890 h h1 _x20 _x12 t h0
  have h9 : p true 5 6 := Classical.byContradiction (fun t => c21 h h8 t)
  have h10 : p false 4 5 := Classical.byContradiction (fun t => c21388 h t _x12 _x17 _x20)
  have h11 : ¬ p false 3 6 := fun t => c18954 h h1 _x20 h10 t _x12
  have h12 : ¬ p false 1 6 := fun t => c19023 h _x20 _x12 h10 _x17 t
  have h13 : p true 1 6 := Classical.byContradiction (fun t => c11 h h12 t)
  have h14 : p true 0 4 := Classical.byContradiction (fun t => c21390 h t h10 _x12 _x17)
  have h15 : ¬ p true 2 3 := fun t => c21392 h t h12 h11 h10 h8 _x12 h6 _x17 h7
  have h16 : p false 0 1 := Classical.byContradiction (fun t => c21393 h t _x12 _x17 _x20)
  have h17 : ¬ p false 0 2 := fun t => c68 h t h16 h1 h10 h0 _x12
  have h18 : ¬ p false 0 5 := fun t => c18939 h _x12 h0 t h10 h16
  have h19 : ¬ p false 0 4 := fun t => c18899 h _x12 t h16 _x17 h10
  have h20 : p true 0 2 := Classical.byContradiction (fun t => c2 h h17 t)
  have h21 : p false 0 3 := Classical.byContradiction (fun t => c19101 h h1 h12 h18 t h17 h6 h8 _x12 h19 h10)
  have h22 : p true 0 5 := Classical.byContradiction (fun t => c5 h h18 t)
  have h23 : ¬ p true 1 4 := fun t => c457 h h14 h20 h3 h9 h13 t
  have h24 : ¬ p false 2 4 := fun t => c66 h h21 h16 h1 h10 t _x12
  have h25 : p true 2 4 := Classical.byContradiction (fun t => c13 h h24 t)
  have h26 : ¬ p true 3 5 := fun t => c711 h h2 h14 h25 h3 t h7
  have h27 : ¬ p true 0 3 := fun t => c705 h h14 t h7 h9 h3 h25
  have h28 : ¬ p true 0 1 := fun t => c427 h h14 t h13 h9 h3 h25
  have h29 : ¬ p true 1 2 := fun t => c477 h h22 h14 h25 t h13 h9
  exact c1261 h h28 h29 h23 h5 h27 h15 h4 h26
theorem c21395 (_x3 : p false 0 3) (_x1 : p false 0 1) (_x19 : p false 4 5) (_x17 : p false 3 5) (_x20 : p false 4 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h2 : ¬ p false 2 5 := fun t => c21342 h t
  have h3 : ¬ p false 0 6 := fun t => c21125 h t
  have h4 : ¬ p false 2 3 := fun t => c21394 h t _x17 _x20
  have h5 : ¬ p false 3 6 := fun t => c532 h _x3 _x1 h0 _x19 _x20 t
  have h6 : ¬ p false 5 6 := fun t => c536 h _x3 _x1 h0 t _x20 h1
  have h7 : ¬ p false 2 4 := fun t => c19026 h _x1 _x3 _x19 t _x17
  have h8 : ¬ p false 1 6 := fun t => c544 h _x3 _x1 t _x20 _x19 _x17
  have h9 : ¬ p false 0 2 := fun t => c18952 h h0 h1 _x19 t _x3
  exact c1570 h h9 h4 h7 h2 h3 h8 h5 h6
theorem c21396 (_x25 : p true 0 4) (_x22 : ¬ p true 0 1) (_x42 : p true 5 6) (_x24 : p true 0 3) (_x1 : p false 0 1) (_x33 : p true 2 3) (_x17 : p false 3 5) (_x39 : p true 3 6) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h2 : ¬ p true 1 5 := fun t => c19482 h t
  have h3 : ¬ p true 3 4 := fun t => c20878 h t
  have h4 : p true 2 5 := Classical.byContradiction (fun t => c21343 h t)
  have h5 : ¬ p true 4 5 := fun t => c723 h h0 _x25 t h4 _x33 _x39
  have h6 : ¬ p true 2 4 := fun t => c705 h _x25 _x24 _x39 _x42 h4 t
  have h7 : ¬ p true 4 6 := fun t => c677 h _x25 _x24 _x33 h4 _x42 t
  have h8 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h6)
  have h9 : ¬ p false 0 5 := fun t => c18931 h h1 _x1 _x17 h8 t
  have h10 : p true 0 5 := Classical.byContradiction (fun t => c5 h h9 t)
  have h11 : ¬ p true 1 3 := fun t => c10284 h h10 t
  have h12 : p true 1 2 := Classical.byContradiction (fun t => c1307 h _x22 t h11 h2 h6 h3 h5 h7)
  have h13 : p true 1 6 := Classical.byContradiction (fun t => c1292 h _x22 h11 h2 t h6 h3 h5 h7)
  exact c367 h h10 _x24 _x39 h13 h12 h4
theorem c21397 (_x34 : ¬ p true 2 4) (_x26 : p true 0 5) (_x23 : p true 0 2) (_x25 : ¬ p true 0 4) (_x22 : ¬ p true 0 1) (_x24 : p true 0 3) (_x33 : p true 2 3) (_x39 : p true 3 6) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c21343 h t)
  have h2 : ¬ p true 3 4 := fun t => c20878 h t
  have h3 : ¬ p true 1 5 := fun t => c19482 h t
  have h4 : ¬ p true 1 3 := fun t => c10284 h _x26 t
  have h5 : p true 4 6 := Classical.byContradiction (fun t => c21028 h _x22 _x25 h1 _x24 _x26 t _x34 _x39 h4)
  have h6 : p true 1 6 := Classical.byContradiction (fun t => c13442 h _x34 _x33 _x25 h3 _x22 _x39 _x26 t _x23 h2 h4)
  have h7 : ¬ p true 4 5 := fun t => c675 h h0 _x24 _x33 h1 t h5
  have h8 : ¬ p true 1 2 := fun t => c367 h _x26 _x24 _x39 h6 t h1
  exact c1311 h _x22 h8 h4 h3 _x25 _x34 h2 h7
theorem c21398 (_x26 : p true 0 5) (_x23 : p true 0 2) (_x25 : ¬ p true 0 4) (_x22 : ¬ p true 0 1) (_x24 : p true 0 3) (_x33 : p true 2 3) (_x39 : p true 3 6) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h1 : ¬ p true 1 5 := fun t => c19482 h t
  have h2 : ¬ p true 3 4 := fun t => c20878 h t
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c21343 h t)
  have h4 : ¬ p true 1 3 := fun t => c10284 h _x26 t
  have h5 : p true 2 4 := Classical.byContradiction (fun t => c21397 h t _x26 _x23 _x25 _x22 _x24 _x33 _x39)
  have h6 : ¬ p true 4 5 := fun t => c739 h h0 _x26 t h5 _x33 _x39
  have h7 : ¬ p true 4 6 := fun t => c703 h _x26 _x24 _x39 t h5 h3
  have h8 : p true 1 6 := Classical.byContradiction (fun t => c1293 h _x22 h4 h1 t _x25 h2 h6 h7)
  have h9 : p true 1 2 := Classical.byContradiction (fun t => c1308 h _x22 t h4 h1 _x25 h2 h6 h7)
  exact c367 h _x26 _x24 _x39 h8 h9 h3
theorem c21399 (_x22 : ¬ p true 0 1) (_x42 : p true 5 6) (_x24 : p true 0 3) (_x1 : p false 0 1) (_x17 : p false 3 5) (_x20 : p false 4 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 2 5 := fun t => c21342 h t
  have h2 : ¬ p false 0 6 := fun t => c21125 h t
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c21343 h t)
  have h4 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h5 : ¬ p false 2 3 := fun t => c21394 h t _x17 _x20
  have h6 : p true 2 3 := Classical.byContradiction (fun t => c12 h h5 t)
  have h7 : p true 3 6 := Classical.byContradiction (fun t => c21379 h t _x20)
  have h8 : ¬ p true 0 4 := fun t => c21396 h t _x22 _x42 _x24 _x1 h6 _x17 h7
  have h9 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h8)
  have h10 : ¬ p false 0 2 := fun t => c18994 h h0 h4 t _x17 h9
  have h11 : ¬ p false 3 6 := fun t => c528 h h9 _x1 h0 _x17 t _x20
  have h12 : p true 0 2 := Classical.byContradiction (fun t => c2 h h10 t)
  have h13 : ¬ p true 0 5 := fun t => c21398 h t h12 h8 _x22 _x24 h6 h7
  have h14 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h13)
  have h15 : ¬ p false 1 6 := fun t => c542 h h14 _x1 t _x20 h4 _x17
  have h16 : ¬ p false 2 4 := fun t => c18931 h h4 _x1 _x17 t h14
  have h17 : p true 1 6 := Classical.byContradiction (fun t => c11 h h15 t)
  have h18 : p false 5 6 := Classical.byContradiction (fun t => c1570 h h10 h5 h16 h1 h2 h15 h11 t)
  have h19 : ¬ p true 1 3 := fun t => c337 h _x24 h12 h3 _x42 h17 t
  have h20 : ¬ p false 1 3 := fun t => c504 h h14 _x1 t h4 _x20 h18
  exact c8 h h20 h19
theorem c21400 (_x42 : p true 5 6) (_x24 : p true 0 3) (_x1 : p false 0 1) (_x17 : p false 3 5) (_x20 : p false 4 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c21343 h t)
  have h4 : ¬ p true 3 4 := fun t => c20878 h t
  have h5 : ¬ p true 1 5 := fun t => c19482 h t
  have h6 : ¬ p false 2 3 := fun t => c21394 h t _x17 _x20
  have h7 : p true 2 3 := Classical.byContradiction (fun t => c12 h h6 t)
  have h8 : ¬ p false 2 6 := fun t => c19018 h h0 _x20 t _x17 h1
  have h9 : p true 2 6 := Classical.byContradiction (fun t => c15 h h8 t)
  have h10 : p true 3 6 := Classical.byContradiction (fun t => c21379 h t _x20)
  have h11 : p true 0 1 := Classical.byContradiction (fun t => c21399 h t _x42 _x24 _x1 _x17 _x20)
  have h12 : ¬ p true 1 2 := fun t => c269 h _x24 h11 t h3 _x42 h10
  have h13 : ¬ p true 1 3 := fun t => c275 h h2 h11 t h7 h3 _x42
  have h14 : ¬ p true 1 6 := fun t => c307 h _x24 h11 t _x42 h3 h7
  have h15 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h14)
  have h16 : ¬ p false 0 5 := fun t => c542 h t _x1 h15 _x20 h1 _x17
  have h17 : p true 0 5 := Classical.byContradiction (fun t => c5 h h16 t)
  have h18 : p true 0 4 := Classical.byContradiction (fun t => c16271 h h14 h5 t h7 h10 _x24 h17 h2 h12 h13 h9 h3)
  have h19 : ¬ p true 4 5 := fun t => c723 h h2 h18 t h3 h7 h10
  have h20 : ¬ p true 2 4 := fun t => c705 h h18 _x24 h10 _x42 h3 t
  have h21 : ¬ p true 4 6 := fun t => c677 h h18 _x24 h7 h3 _x42 t
  exact c1287 h h12 h13 h5 h14 h20 h4 h19 h21
theorem c21401 (_x5 : ¬ p false 0 5) (_x3 : ¬ p false 0 3) (_x1 : p false 0 1) (_x17 : p false 3 5) (_x20 : p false 4 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h2 : ¬ p false 2 5 := fun t => c21342 h t
  have h3 : ¬ p false 0 6 := fun t => c21125 h t
  have h4 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h5 : ¬ p true 5 6 := fun t => c21400 h t h4 _x1 _x17 _x20
  have h6 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h5)
  have h7 : ¬ p false 2 3 := fun t => c21394 h t _x17 _x20
  have h8 : ¬ p false 2 6 := fun t => c19018 h h0 _x20 t _x17 h1
  have h9 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h10 : ¬ p true 1 3 := fun t => c10284 h h9 t
  have h11 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h10)
  have h12 : ¬ p false 2 4 := fun t => c18980 h _x20 h6 h11 t _x17
  have h13 : ¬ p false 0 4 := fun t => c508 h t _x1 h11 _x17 h6 _x20
  exact c912 h _x3 h13 _x5 h3 h7 h12 h2 h8
theorem c21403 (_x1 : p false 0 1) (_x19 : p false 4 5) (_x17 : p false 3 5) (_x20 : p false 4 6) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c21343 h t)
  have h2 : ¬ p true 3 4 := fun t => c20878 h t
  have h3 : ¬ p true 1 5 := fun t => c19482 h t
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h5 : ¬ p false 2 3 := fun t => c21394 h t _x17 _x20
  have h6 : p true 2 3 := Classical.byContradiction (fun t => c12 h h5 t)
  have h7 : p true 3 6 := Classical.byContradiction (fun t => c21379 h t _x20)
  have h8 : ¬ p false 0 3 := fun t => c21395 h t _x1 _x19 _x17 _x20
  have h9 : p true 0 3 := Classical.byContradiction (fun t => c3 h h8 t)
  have h10 : ¬ p true 5 6 := fun t => c21400 h t h9 _x1 _x17 _x20
  have h11 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h10)
  have h12 : p false 0 5 := Classical.byContradiction (fun t => c21401 h t h8 _x1 _x17 _x20)
  have h13 : ¬ p false 1 6 := fun t => c542 h h12 _x1 t _x20 h0 _x17
  have h14 : ¬ p false 2 4 := fun t => c18931 h h0 _x1 _x17 t h12
  have h15 : ¬ p false 1 3 := fun t => c504 h h12 _x1 t h0 _x20 h11
  have h16 : p true 1 6 := Classical.byContradiction (fun t => c11 h h13 t)
  have h17 : p true 2 4 := Classical.byContradiction (fun t => c13 h h14 t)
  have h18 : p true 1 3 := Classical.byContradiction (fun t => c8 h h15 t)
  have h19 : ¬ p true 1 4 := fun t => c239 h h4 h9 h6 h17 t h16
  have h20 : ¬ p true 0 4 := fun t => c257 h h4 t h17 h6 h18 h16
  have h21 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h19)
  have h22 : ¬ p false 0 2 := fun t => c18916 h h21 h12 _x20 h11 t
  have h23 : p true 0 2 := Classical.byContradiction (fun t => c2 h h22 t)
  have h24 : ¬ p true 3 5 := fun t => c335 h h4 h23 h1 t h18 h16
  have h25 : ¬ p true 4 6 := fun t => c217 h h9 h23 h17 t h16 h18
  exact c15759 h h20 h2 h25 h3 h24 h7 h10 h23 h4 h18
theorem c21404 (_x1 : ¬ p false 0 1) (_x33 : p true 2 3) (_x15 : ¬ p false 2 6) (_x39 : p true 3 6) : False := by
  have h0 : ¬ p false 0 6 := fun t => c21125 h t
  have h1 : ¬ p false 2 5 := fun t => c21342 h t
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c21343 h t)
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h4 : ¬ p true 3 4 := fun t => c20878 h t
  have h5 : ¬ p true 1 5 := fun t => c19482 h t
  have h6 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h7 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h8 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h9 : ¬ p false 1 3 := fun t => c17286 h h1 _x15 h0 t _x1
  have h10 : p true 1 3 := Classical.byContradiction (fun t => c8 h h9 t)
  have h11 : ¬ p true 0 5 := fun t => c10284 h t h10
  have h12 : ¬ p true 2 4 := fun t => c163 h h8 h7 h10 _x39 h6 t
  have h13 : ¬ p true 3 5 := fun t => c279 h h3 h7 h10 t h2 h6
  have h14 : ¬ p true 5 6 := fun t => c275 h h3 h7 h10 _x33 h2 t
  have h15 : ¬ p true 4 6 := fun t => c157 h h8 h7 h10 _x33 h6 t
  have h16 : ¬ p true 1 4 := fun t => c253 h h3 h8 t h10 _x33 h6
  exact c1789 h h16 h12 h4 h15 h11 h5 h13 h14
theorem c21405 (_x29 : p true 1 3) (_x17 : p false 3 5) (_x20 : p false 4 6) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c21343 h t)
  have h3 : ¬ p true 3 4 := fun t => c20878 h t
  have h4 : ¬ p true 1 5 := fun t => c19482 h t
  have h5 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h6 : p true 3 6 := Classical.byContradiction (fun t => c21379 h t _x20)
  have h7 : ¬ p false 2 3 := fun t => c21394 h t _x17 _x20
  have h8 : p true 2 3 := Classical.byContradiction (fun t => c12 h h7 t)
  have h9 : ¬ p false 2 6 := fun t => c19018 h h1 _x20 t _x17 h0
  have h10 : p false 0 1 := Classical.byContradiction (fun t => c21404 h t h8 h9 h6)
  have h11 : ¬ p false 4 5 := fun t => c21403 h h10 t _x17 _x20
  have h12 : p true 4 5 := Classical.byContradiction (fun t => c19 h h11 t)
  have h13 : ¬ p true 0 4 := fun t => c723 h h5 t h12 h2 h8 h6
  have h14 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h13)
  have h15 : ¬ p false 0 2 := fun t => c18994 h h1 h0 t _x17 h14
  have h16 : p true 0 2 := Classical.byContradiction (fun t => c2 h h15 t)
  have h17 : p true 2 6 := Classical.byContradiction (fun t => c15 h h9 t)
  have h18 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h19 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h18)
  have h20 : ¬ p false 1 6 := fun t => c542 h h19 h10 t _x20 h0 _x17
  have h21 : ¬ p false 2 4 := fun t => c18931 h h0 h10 _x17 t h19
  have h22 : p true 1 6 := Classical.byContradiction (fun t => c11 h h20 t)
  have h23 : p true 2 4 := Classical.byContradiction (fun t => c13 h h21 t)
  have h24 : ¬ p true 5 6 := fun t => c791 h h22 _x29 h8 h23 h12 t
  have h25 : ¬ p true 4 6 := fun t => c16371 h h22 t h12 h1 _x29 h17 h2 h14
  have h26 : ¬ p true 3 5 := fun t => c335 h h5 h16 h2 t _x29 h22
  exact c15759 h h13 h3 h25 h4 h26 h6 h24 h16 h5 _x29
theorem c21406 (_x17 : p false 3 5) (_x20 : p false 4 6) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c21343 h t)
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h3 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h4 : ¬ p false 2 5 := fun t => c21342 h t
  have h5 : ¬ p false 0 6 := fun t => c21125 h t
  have h6 : p true 3 6 := Classical.byContradiction (fun t => c21379 h t _x20)
  have h7 : ¬ p false 2 6 := fun t => c19018 h h3 _x20 t _x17 h2
  have h8 : ¬ p false 2 3 := fun t => c21394 h t _x17 _x20
  have h9 : p true 2 3 := Classical.byContradiction (fun t => c12 h h8 t)
  have h10 : p false 0 1 := Classical.byContradiction (fun t => c21404 h t h9 h7 h6)
  have h11 : ¬ p false 4 5 := fun t => c21403 h h10 t _x17 _x20
  have h12 : p true 4 5 := Classical.byContradiction (fun t => c19 h h11 t)
  have h13 : ¬ p true 0 4 := fun t => c723 h h0 t h12 h1 h9 h6
  have h14 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h13)
  have h15 : ¬ p false 0 2 := fun t => c18994 h h3 h2 t _x17 h14
  have h16 : ¬ p false 3 6 := fun t => c528 h h14 h10 h3 _x17 t _x20
  have h17 : ¬ p true 1 3 := fun t => c21405 h t _x17 _x20
  have h18 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h17)
  have h19 : ¬ p false 5 6 := fun t => c508 h h14 h10 h18 _x17 t _x20
  have h20 : p true 5 6 := Classical.byContradiction (fun t => c21 h h19 t)
  have h21 : ¬ p true 0 3 := fun t => c21400 h h20 t h10 _x17 _x20
  have h22 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h21)
  have h23 : ¬ p false 1 6 := fun t => c572 h h14 h22 _x17 h3 t _x20
  have h24 : ¬ p false 2 4 := fun t => c19003 h h3 h22 h14 _x17 t
  exact c1570 h h15 h8 h24 h4 h5 h23 h16 h19
theorem c21407 (_x40 : p true 4 5) (_x34 : p true 2 4) (_x32 : p true 1 6) (_x25 : ¬ p true 0 4) (_x42 : p true 5 6) (_x33 : p true 2 3) (_x20 : p false 4 6) : False := by
  have h0 : ¬ p false 0 6 := fun t => c21125 h t
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h2 : ¬ p true 1 5 := fun t => c19482 h t
  have h3 : ¬ p false 3 5 := fun t => c21406 h t _x20
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c17 h h3 t)
  have h5 : ¬ p true 1 4 := fun t => c827 h _x32 t _x34 _x33 h4 _x42
  have h6 : ¬ p true 1 3 := fun t => c6727 h h3 h0 t
  have h7 : p true 3 6 := Classical.byContradiction (fun t => c21379 h t _x20)
  have h8 : ¬ p true 0 2 := fun t => c639 h h1 t _x34 _x40 h4 h7
  have h9 : ¬ p true 0 3 := fun t => c671 h h1 t _x33 _x34 _x40 _x42
  have h10 : ¬ p true 0 5 := fun t => c739 h h1 t _x40 _x34 _x33 h7
  have h11 : ¬ p true 1 2 := fun t => c759 h _x32 t _x34 _x40 h4 h7
  exact c911 h h8 h9 _x25 h10 h11 h6 h5 h2
theorem c21408 (_x3 : p false 0 3) (_x19 : p false 4 5) (_x13 : ¬ p false 2 4) (_x11 : ¬ p false 1 6) (_x4 : p false 0 4) (_x1 : p false 0 1) (_x20 : p false 4 6) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : ¬ p false 2 5 := fun t => c21342 h t
  have h3 : ¬ p false 0 6 := fun t => c21125 h t
  have h4 : ¬ p false 3 6 := fun t => c532 h _x3 _x1 h1 _x19 _x20 t
  have h5 : ¬ p false 5 6 := fun t => c536 h _x3 _x1 h1 t _x20 h0
  have h6 : ¬ p false 0 2 := fun t => c18952 h h1 h0 _x19 t _x3
  have h7 : ¬ p false 2 3 := fun t => c19012 h h1 _x3 t _x4 _x19
  exact c1570 h h6 h7 _x13 h2 h3 _x11 h4 h5
theorem c21409 (_x13 : ¬ p false 2 4) (_x11 : ¬ p false 1 6) (_x25 : ¬ p true 0 4) (_x42 : p true 5 6) (_x33 : p true 2 3) (_x1 : p false 0 1) (_x20 : p false 4 6) : False := by
  have h0 : ¬ p false 0 6 := fun t => c21125 h t
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c21343 h t)
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h3 : ¬ p true 1 5 := fun t => c19482 h t
  have h4 : ¬ p true 3 4 := fun t => c20878 h t
  have h5 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h6 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h7 : ¬ p false 3 5 := fun t => c21406 h t _x20
  have h8 : ¬ p true 1 3 := fun t => c6727 h h7 h0 t
  have h9 : p true 3 5 := Classical.byContradiction (fun t => c17 h h7 t)
  have h10 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h11 : ¬ p true 4 5 := fun t => c21407 h t h10 h5 _x25 _x42 _x33 _x20
  have h12 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h11)
  have h13 : ¬ p false 0 3 := fun t => c21408 h t h12 _x13 _x11 h6 _x1 _x20
  have h14 : p true 0 3 := Classical.byContradiction (fun t => c3 h h13 t)
  have h15 : ¬ p true 0 1 := fun t => c307 h h14 t h5 _x42 h1 _x33
  have h16 : ¬ p true 1 2 := fun t => c365 h h2 h14 h9 h1 t h5
  have h17 : ¬ p true 4 6 := fun t => c691 h h2 h14 h9 h1 h10 t
  exact c1308 h h15 h16 h8 h3 _x25 h4 h11 h17
theorem c21410 (_x24 : p true 0 3) (_x40 : ¬ p true 4 5) (_x32 : p true 1 6) (_x25 : ¬ p true 0 4) (_x42 : p true 5 6) (_x33 : p true 2 3) (_x17 : ¬ p false 3 5) : False := by
  have h0 : ¬ p false 0 6 := fun t => c21125 h t
  have h1 : ¬ p true 1 5 := fun t => c19482 h t
  have h2 : ¬ p true 3 4 := fun t => c20878 h t
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c21343 h t)
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h5 : ¬ p true 1 3 := fun t => c6727 h _x17 h0 t
  have h6 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h7 : ¬ p true 0 1 := fun t => c307 h _x24 t _x32 _x42 h3 _x33
  have h8 : ¬ p true 1 2 := fun t => c365 h h4 _x24 h6 h3 t _x32
  have h9 : p true 2 4 := Classical.byContradiction (fun t => c1311 h h7 h8 h5 h1 _x25 t h2 _x40)
  have h10 : p true 4 6 := Classical.byContradiction (fun t => c1308 h h7 h8 h5 h1 _x25 h2 _x40 t)
  exact c691 h h4 _x24 h6 h3 h9 h10
theorem c21411 (_x40 : ¬ p true 4 5) (_x13 : p false 2 4) (_x32 : p true 1 6) (_x25 : ¬ p true 0 4) (_x42 : p true 5 6) (_x33 : p true 2 3) (_x20 : p false 4 6) : False := by
  have h0 : ¬ p false 0 6 := fun t => c21125 h t
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c21343 h t)
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h5 : ¬ p true 1 5 := fun t => c19482 h t
  have h6 : ¬ p true 3 4 := fun t => c20878 h t
  have h7 : ¬ p false 3 5 := fun t => c21406 h t _x20
  have h8 : ¬ p true 1 3 := fun t => c6727 h h7 h0 t
  have h9 : p true 3 5 := Classical.byContradiction (fun t => c17 h h7 t)
  have h10 : p true 3 6 := Classical.byContradiction (fun t => c21379 h t _x20)
  have h11 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h12 : ¬ p true 0 3 := fun t => c21410 h t _x40 _x32 _x25 _x42 _x33 h7
  have h13 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h12)
  have h14 : ¬ p false 0 2 := fun t => c18952 h h2 h1 h11 t h13
  have h15 : ¬ p false 0 5 := fun t => c18922 h h2 h1 _x13 h13 t
  have h16 : p true 0 2 := Classical.byContradiction (fun t => c2 h h14 t)
  have h17 : p true 0 5 := Classical.byContradiction (fun t => c5 h h15 t)
  have h18 : ¬ p true 0 1 := fun t => c305 h h16 t _x32 h10 h9 h3
  have h19 : ¬ p true 1 2 := fun t => c381 h h4 h17 h9 _x33 t _x32
  have h20 : p true 2 4 := Classical.byContradiction (fun t => c1311 h h18 h19 h8 h5 _x25 t h6 _x40)
  have h21 : p true 4 6 := Classical.byContradiction (fun t => c1308 h h18 h19 h8 h5 _x25 h6 _x40 t)
  exact c643 h h17 h16 h20 h21 h10 h9
theorem c21412 (_x3 : p false 0 3) (_x41 : ¬ p true 4 6) (_x34 : ¬ p true 2 4) (_x13 : p false 2 4) (_x32 : p true 1 6) (_x25 : ¬ p true 0 4) (_x33 : p true 2 3) (_x20 : p false 4 6) : False := by
  have h0 : ¬ p false 0 6 := fun t => c21125 h t
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c21343 h t)
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h5 : ¬ p true 3 4 := fun t => c20878 h t
  have h6 : ¬ p true 1 5 := fun t => c19482 h t
  have h7 : ¬ p false 3 5 := fun t => c21406 h t _x20
  have h8 : ¬ p true 1 3 := fun t => c6727 h h7 h0 t
  have h9 : p true 3 5 := Classical.byContradiction (fun t => c17 h h7 t)
  have h10 : p true 3 6 := Classical.byContradiction (fun t => c21379 h t _x20)
  have h11 : ¬ p false 0 2 := fun t => c17407 h _x25 _x3 t
  have h12 : ¬ p false 0 5 := fun t => c18922 h h2 h1 _x13 _x3 t
  have h13 : p true 0 2 := Classical.byContradiction (fun t => c2 h h11 t)
  have h14 : p true 0 5 := Classical.byContradiction (fun t => c5 h h12 t)
  have h15 : ¬ p true 0 1 := fun t => c305 h h13 t _x32 h10 h9 h3
  have h16 : ¬ p true 1 2 := fun t => c381 h h4 h14 h9 _x33 t _x32
  exact c1310 h h15 h16 h8 h6 _x25 _x34 h5 _x41
theorem c21413 (_x11 : ¬ p false 1 6) (_x25 : ¬ p true 0 4) (_x42 : p true 5 6) (_x33 : p true 2 3) (_x1 : p false 0 1) (_x20 : p false 4 6) : False := by
  have h0 : ¬ p false 0 6 := fun t => c21125 h t
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c21343 h t)
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h4 : ¬ p true 3 4 := fun t => c20878 h t
  have h5 : ¬ p true 1 5 := fun t => c19482 h t
  have h6 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h7 : ¬ p false 3 5 := fun t => c21406 h t _x20
  have h8 : ¬ p true 1 3 := fun t => c6727 h h7 h0 t
  have h9 : p true 3 5 := Classical.byContradiction (fun t => c17 h h7 t)
  have h10 : p true 3 6 := Classical.byContradiction (fun t => c21379 h t _x20)
  have h11 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h12 : p false 2 4 := Classical.byContradiction (fun t => c21409 h t _x11 _x25 _x42 _x33 _x1 _x20)
  have h13 : p true 4 5 := Classical.byContradiction (fun t => c21411 h t h12 h11 _x25 _x42 _x33 _x20)
  have h14 : ¬ p true 1 4 := fun t => c843 h h11 t h13 h2 _x33 h10
  have h15 : ¬ p true 2 4 := fun t => c21407 h h13 t h11 _x25 _x42 _x33 _x20
  have h16 : ¬ p true 4 6 := fun t => c2393 h _x33 h2 h6 h14 h3 h1 h9 h10 h13 t
  have h17 : ¬ p false 0 3 := fun t => c21412 h t h16 h15 h12 h11 _x25 _x33 _x20
  have h18 : p true 0 3 := Classical.byContradiction (fun t => c3 h h17 t)
  have h19 : ¬ p true 0 1 := fun t => c307 h h18 t h11 _x42 h2 _x33
  have h20 : ¬ p true 1 2 := fun t => c365 h h3 h18 h9 h2 t h11
  exact c1310 h h19 h20 h8 h5 _x25 h15 h4 h16
theorem c21414 (_x32 : p true 1 6) (_x34 : ¬ p true 2 4) (_x41 : ¬ p true 4 6) (_x24 : p true 0 3) (_x25 : ¬ p true 0 4) (_x42 : p true 5 6) (_x33 : p true 2 3) (_x17 : ¬ p false 3 5) : False := by
  have h0 : ¬ p false 0 6 := fun t => c21125 h t
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c21343 h t)
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h3 : ¬ p true 3 4 := fun t => c20878 h t
  have h4 : ¬ p true 1 5 := fun t => c19482 h t
  have h5 : ¬ p true 1 3 := fun t => c6727 h _x17 h0 t
  have h6 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h7 : ¬ p true 0 1 := fun t => c307 h _x24 t _x32 _x42 h1 _x33
  have h8 : ¬ p true 1 2 := fun t => c365 h h2 _x24 h6 h1 t _x32
  exact c1310 h h7 h8 h5 h4 _x25 _x34 h3 _x41
theorem c21415 (_x24 : p true 0 3) (_x40 : p true 4 5) (_x25 : ¬ p true 0 4) (_x42 : p true 5 6) (_x33 : p true 2 3) (_x20 : p false 4 6) : False := by
  have h0 : ¬ p false 0 6 := fun t => c21125 h t
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h2 : ¬ p true 1 5 := fun t => c19482 h t
  have h3 : ¬ p true 3 4 := fun t => c20878 h t
  have h4 : p true 2 5 := Classical.byContradiction (fun t => c21343 h t)
  have h5 : ¬ p false 3 5 := fun t => c21406 h t _x20
  have h6 : ¬ p true 1 3 := fun t => c6727 h h5 h0 t
  have h7 : p true 3 6 := Classical.byContradiction (fun t => c21379 h t _x20)
  have h8 : ¬ p true 4 6 := fun t => c675 h h1 _x24 _x33 h4 _x40 t
  have h9 : ¬ p true 2 4 := fun t => c671 h h1 _x24 _x33 t _x40 _x42
  have h10 : ¬ p true 1 6 := fun t => c21414 h t h9 h8 _x24 _x25 _x42 _x33 h5
  have h11 : p true 0 1 := Classical.byContradiction (fun t => c1295 h t h6 h2 h10 _x25 h9 h3 h8)
  have h12 : p true 1 2 := Classical.byContradiction (fun t => c1290 h t h6 h2 h10 _x25 h9 h3 h8)
  exact c269 h _x24 h11 h12 h4 _x42 h7
theorem c21416 (_x40 : p true 4 5) (_x25 : ¬ p true 0 4) (_x42 : p true 5 6) (_x33 : p true 2 3) (_x1 : p false 0 1) (_x20 : p false 4 6) : False := by
  have h0 : ¬ p false 0 6 := fun t => c21125 h t
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h3 : ¬ p true 1 5 := fun t => c19482 h t
  have h4 : ¬ p true 3 4 := fun t => c20878 h t
  have h5 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h6 : p true 2 5 := Classical.byContradiction (fun t => c21343 h t)
  have h7 : p false 1 6 := Classical.byContradiction (fun t => c21413 h t _x25 _x42 _x33 _x1 _x20)
  have h8 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h9 : ¬ p false 3 5 := fun t => c21406 h t _x20
  have h10 : ¬ p true 1 3 := fun t => c6727 h h9 h0 t
  have h11 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h10)
  have h12 : p true 3 5 := Classical.byContradiction (fun t => c17 h h9 t)
  have h13 : p true 3 6 := Classical.byContradiction (fun t => c21379 h t _x20)
  have h14 : ¬ p true 0 3 := fun t => c21415 h t _x40 _x25 _x42 _x33 _x20
  have h15 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h14)
  have h16 : ¬ p false 2 6 := fun t => c19036 h _x20 t _x1 h1 h15
  have h17 : ¬ p false 0 2 := fun t => c17407 h _x25 h15 t
  have h18 : p false 2 4 := Classical.byContradiction (fun t => c16300 h _x40 h15 _x20 t h5 h7 h2 h11 h16 h6 h8)
  have h19 : p true 0 2 := Classical.byContradiction (fun t => c2 h h17 t)
  have h20 : ¬ p true 2 4 := fun t => c639 h h5 h19 t _x40 h12 h13
  have h21 : ¬ p true 4 6 := fun t => c627 h h5 h19 _x33 h12 _x40 t
  have h22 : ¬ p true 1 6 := fun t => c21412 h h15 h21 h20 h18 t _x25 _x33 _x20
  have h23 : p true 0 1 := Classical.byContradiction (fun t => c1295 h t h10 h3 h22 _x25 h20 h4 h21)
  have h24 : p true 1 2 := Classical.byContradiction (fun t => c1290 h t h10 h3 h22 _x25 h20 h4 h21)
  exact c267 h h5 h23 h24 h6 h12 h13
theorem c21417 (_x34 : ¬ p true 2 4) (_x26 : p true 0 5) (_x23 : p true 0 2) (_x40 : ¬ p true 4 5) (_x25 : ¬ p true 0 4) (_x42 : p true 5 6) (_x33 : p true 2 3) (_x20 : p false 4 6) : False := by
  have h0 : ¬ p false 0 6 := fun t => c21125 h t
  have h1 : ¬ p true 3 4 := fun t => c20878 h t
  have h2 : ¬ p true 1 5 := fun t => c19482 h t
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h4 : ¬ p false 3 5 := fun t => c21406 h t _x20
  have h5 : ¬ p true 1 3 := fun t => c6727 h h4 h0 t
  have h6 : p true 3 5 := Classical.byContradiction (fun t => c17 h h4 t)
  have h7 : p true 3 6 := Classical.byContradiction (fun t => c21379 h t _x20)
  have h8 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h9 : ¬ p true 1 6 := fun t => c21411 h _x40 h8 t _x25 _x42 _x33 _x20
  have h10 : p true 1 2 := Classical.byContradiction (fun t => c1291 h t h5 h2 h9 _x25 _x34 h1 _x40)
  have h11 : p true 0 1 := Classical.byContradiction (fun t => c13442 h _x34 _x33 _x25 h2 t h7 _x26 h9 _x23 h1 h5)
  exact c263 h h3 h11 h10 _x33 h6 _x42
theorem c21418 (_x32 : ¬ p true 1 6) (_x41 : ¬ p true 4 6) (_x40 : ¬ p true 4 5) (_x25 : ¬ p true 0 4) (_x42 : p true 5 6) (_x33 : p true 2 3) (_x17 : ¬ p false 3 5) : False := by
  have h0 : ¬ p false 0 6 := fun t => c21125 h t
  have h1 : ¬ p true 3 4 := fun t => c20878 h t
  have h2 : ¬ p true 1 5 := fun t => c19482 h t
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h4 : ¬ p true 1 3 := fun t => c6727 h _x17 h0 t
  have h5 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h6 : p true 1 2 := Classical.byContradiction (fun t => c1288 h t h4 h2 _x32 _x25 h1 _x40 _x41)
  have h7 : p true 0 1 := Classical.byContradiction (fun t => c1293 h t h4 h2 _x32 _x25 h1 _x40 _x41)
  exact c263 h h3 h7 h6 _x33 h5 _x42
theorem c21419 (_x3 : p false 0 3) (_x40 : ¬ p true 4 5) (_x11 : p false 1 6) (_x25 : ¬ p true 0 4) (_x42 : p true 5 6) (_x33 : p true 2 3) (_x20 : p false 4 6) : False := by
  have h0 : ¬ p false 0 6 := fun t => c21125 h t
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c21343 h t)
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h5 : ¬ p true 1 5 := fun t => c19482 h t
  have h6 : ¬ p true 3 4 := fun t => c20878 h t
  have h7 : ¬ p false 3 5 := fun t => c21406 h t _x20
  have h8 : ¬ p true 1 3 := fun t => c6727 h h7 h0 t
  have h9 : p true 3 5 := Classical.byContradiction (fun t => c17 h h7 t)
  have h10 : p true 3 6 := Classical.byContradiction (fun t => c21379 h t _x20)
  have h11 : ¬ p false 0 2 := fun t => c17407 h _x25 _x3 t
  have h12 : ¬ p false 0 5 := fun t => c568 h t _x3 h2 _x20 _x11 h1
  have h13 : p true 0 2 := Classical.byContradiction (fun t => c2 h h11 t)
  have h14 : p true 0 5 := Classical.byContradiction (fun t => c5 h h12 t)
  have h15 : p true 2 4 := Classical.byContradiction (fun t => c21417 h t h14 h13 _x40 _x25 _x42 _x33 _x20)
  have h16 : ¬ p true 4 6 := fun t => c643 h h14 h13 h15 t h10 h9
  have h17 : p true 1 6 := Classical.byContradiction (fun t => c21418 h t h16 _x40 _x25 _x42 _x33 h7)
  have h18 : ¬ p true 0 1 := fun t => c305 h h13 t h17 h10 h9 h3
  have h19 : ¬ p true 1 2 := fun t => c381 h h4 h14 h9 _x33 t h17
  exact c1308 h h18 h19 h8 h5 _x25 h6 _x40 h16
theorem c21420 (_x25 : ¬ p true 0 4) (_x42 : p true 5 6) (_x33 : p true 2 3) (_x1 : p false 0 1) (_x20 : p false 4 6) : False := by
  have h0 : ¬ p false 0 6 := fun t => c21125 h t
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c21343 h t)
  have h2 : ¬ p true 1 5 := fun t => c19482 h t
  have h3 : ¬ p true 3 4 := fun t => c20878 h t
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h5 : ¬ p false 3 5 := fun t => c21406 h t _x20
  have h6 : ¬ p true 1 3 := fun t => c6727 h h5 h0 t
  have h7 : p true 3 5 := Classical.byContradiction (fun t => c17 h h5 t)
  have h8 : p false 1 6 := Classical.byContradiction (fun t => c21413 h t _x25 _x42 _x33 _x1 _x20)
  have h9 : ¬ p true 4 5 := fun t => c21416 h t _x25 _x42 _x33 _x1 _x20
  have h10 : ¬ p false 0 3 := fun t => c21419 h t h9 h8 _x25 _x42 _x33 _x20
  have h11 : p true 0 3 := Classical.byContradiction (fun t => c3 h h10 t)
  have h12 : ¬ p true 1 6 := fun t => c21410 h h11 h9 t _x25 _x42 _x33 h5
  have h13 : p true 4 6 := Classical.byContradiction (fun t => c21418 h h12 t h9 _x25 _x42 _x33 h5)
  have h14 : ¬ p true 2 4 := fun t => c691 h h4 h11 h7 h1 t h13
  have h15 : p true 1 2 := Classical.byContradiction (fun t => c1291 h t h6 h2 h12 _x25 h14 h3 h9)
  have h16 : p true 0 1 := Classical.byContradiction (fun t => c1296 h t h6 h2 h12 _x25 h14 h3 h9)
  exact c263 h h4 h16 h15 _x33 h7 _x42
theorem c21421 (_x28 : p true 1 2) (_x32 : ¬ p true 1 6) (_x25 : p true 0 4) (_x42 : p true 5 6) (_x33 : p true 2 3) (_x20 : p false 4 6) : False := by
  have h0 : ¬ p false 0 6 := fun t => c21125 h t
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h2 : ¬ p true 1 5 := fun t => c19482 h t
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c21343 h t)
  have h4 : ¬ p true 3 4 := fun t => c20878 h t
  have h5 : ¬ p false 3 5 := fun t => c21406 h t _x20
  have h6 : p true 3 5 := Classical.byContradiction (fun t => c17 h h5 t)
  have h7 : p true 3 6 := Classical.byContradiction (fun t => c21379 h t _x20)
  have h8 : ¬ p true 2 4 := fun t => c711 h h1 _x25 t h3 h6 h7
  have h9 : ¬ p true 4 5 := fun t => c723 h h1 _x25 t h3 _x33 h7
  have h10 : ¬ p true 1 3 := fun t => c6727 h h5 h0 t
  have h11 : ¬ p true 0 1 := fun t => c263 h h1 t _x28 _x33 h6 _x42
  have h12 : ¬ p true 1 4 := fun t => c467 h h1 _x25 t _x28 h3 _x42
  have h13 : p true 4 6 := Classical.byContradiction (fun t => c1292 h h11 h10 h2 _x32 h8 h4 h9 t)
  have h14 : ¬ p true 0 2 := fun t => c629 h _x25 t _x33 h6 _x42 h13
  have h15 : ¬ p true 0 3 := fun t => c677 h _x25 t _x33 h3 _x42 h13
  have h16 : ¬ p true 0 5 := fun t => c729 h t _x25 h13 h7 _x33 h3
  exact c1061 h h11 h14 h15 h16 h12 h8 h4 h9
theorem c21422 (_x32 : ¬ p true 1 6) (_x25 : p true 0 4) (_x42 : p true 5 6) (_x33 : p true 2 3) (_x20 : p false 4 6) : False := by
  have h0 : ¬ p false 0 6 := fun t => c21125 h t
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h2 : ¬ p true 3 4 := fun t => c20878 h t
  have h3 : ¬ p true 1 5 := fun t => c19482 h t
  have h4 : p true 2 5 := Classical.byContradiction (fun t => c21343 h t)
  have h5 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h6 : ¬ p false 3 5 := fun t => c21406 h t _x20
  have h7 : p true 3 5 := Classical.byContradiction (fun t => c17 h h6 t)
  have h8 : p true 3 6 := Classical.byContradiction (fun t => c21379 h t _x20)
  have h9 : ¬ p true 2 4 := fun t => c711 h h1 _x25 t h4 h7 h8
  have h10 : ¬ p true 4 5 := fun t => c723 h h1 _x25 t h4 _x33 h8
  have h11 : ¬ p true 1 3 := fun t => c6727 h h6 h0 t
  have h12 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h13 : ¬ p true 1 2 := fun t => c21421 h t _x32 _x25 _x42 _x33 _x20
  have h14 : p true 4 6 := Classical.byContradiction (fun t => c1287 h h13 h11 h3 _x32 h9 h2 h10 t)
  have h15 : ¬ p true 0 2 := fun t => c629 h _x25 t _x33 h7 _x42 h14
  have h16 : ¬ p true 0 3 := fun t => c677 h _x25 t _x33 h4 _x42 h14
  have h17 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h15)
  have h18 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h16)
  exact c19030 h _x20 h18 h12 h17 h5
theorem c21423 (_x41 : p true 4 6) (_x19 : p false 4 5) (_x25 : p true 0 4) (_x42 : p true 5 6) (_x33 : p true 2 3) (_x38 : p true 3 5) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c21343 h t)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h3 : ¬ p true 0 2 := fun t => c629 h _x25 t _x33 _x38 _x42 _x41
  have h4 : ¬ p true 0 3 := fun t => c677 h _x25 t _x33 h0 _x42 _x41
  have h5 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h3)
  have h6 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h4)
  exact c18952 h h1 h2 _x19 h5 h6
theorem c21424 (_x22 : p true 0 1) (_x32 : p true 1 6) (_x19 : p false 4 5) (_x42 : p true 5 6) (_x33 : p true 2 3) (_x38 : p true 3 5) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c21343 h t)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h3 : ¬ p true 0 2 := fun t => c309 h t _x22 _x32 _x42 _x38 _x33
  have h4 : ¬ p true 0 3 := fun t => c307 h t _x22 _x32 _x42 h0 _x33
  have h5 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h3)
  have h6 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h4)
  exact c18952 h h1 h2 _x19 h5 h6
theorem c21425 (_x42 : p true 5 6) (_x33 : p true 2 3) (_x1 : p false 0 1) (_x20 : p false 4 6) : False := by
  have h0 : ¬ p false 0 6 := fun t => c21125 h t
  have h1 : ¬ p true 3 4 := fun t => c20878 h t
  have h2 : ¬ p true 1 5 := fun t => c19482 h t
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c21343 h t)
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h5 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h6 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h7 : ¬ p false 3 5 := fun t => c21406 h t _x20
  have h8 : ¬ p true 1 3 := fun t => c6727 h h7 h0 t
  have h9 : p true 3 5 := Classical.byContradiction (fun t => c17 h h7 t)
  have h10 : p true 3 6 := Classical.byContradiction (fun t => c21379 h t _x20)
  have h11 : p true 0 4 := Classical.byContradiction (fun t => c21420 h t _x42 _x33 _x1 _x20)
  have h12 : ¬ p true 4 5 := fun t => c723 h h4 h11 t h3 _x33 h10
  have h13 : ¬ p true 2 4 := fun t => c711 h h4 h11 t h3 h9 h10
  have h14 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h12)
  have h15 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h13)
  have h16 : p true 1 6 := Classical.byContradiction (fun t => c21422 h t h11 _x42 _x33 _x20)
  have h17 : ¬ p true 4 6 := fun t => c21423 h t h14 h11 _x42 _x33 h9
  have h18 : ¬ p true 0 1 := fun t => c21424 h t h16 h14 _x42 _x33 h9
  have h19 : p true 1 2 := Classical.byContradiction (fun t => c1307 h h18 t h8 h2 h13 h1 h12 h17)
  have h20 : ¬ p true 0 5 := fun t => c381 h h4 t h9 _x33 h19 h16
  have h21 : ¬ p true 0 3 := fun t => c365 h h4 t h9 h3 h19 h16
  have h22 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h20)
  have h23 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h21)
  exact c18922 h h6 h5 h15 h23 h22
theorem c21426 (_x25 : p true 0 4) (_x26 : p true 0 5) (_x24 : p true 0 3) (_x21 : p false 5 6) (_x33 : p true 2 3) (_x20 : p false 4 6) : False := by
  have h0 : ¬ p false 0 6 := fun t => c21125 h t
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c21343 h t)
  have h3 : ¬ p true 1 5 := fun t => c19482 h t
  have h4 : ¬ p true 3 4 := fun t => c20878 h t
  have h5 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h6 : ¬ p false 3 5 := fun t => c21406 h t _x20
  have h7 : ¬ p true 1 3 := fun t => c6727 h h6 h0 t
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h7)
  have h9 : p true 3 5 := Classical.byContradiction (fun t => c17 h h6 t)
  have h10 : p true 3 6 := Classical.byContradiction (fun t => c21379 h t _x20)
  have h11 : ¬ p true 4 5 := fun t => c723 h h5 _x25 t h2 _x33 h10
  have h12 : ¬ p true 2 4 := fun t => c711 h h5 _x25 t h2 h9 h10
  have h13 : ¬ p true 4 6 := fun t => c729 h _x26 _x25 t h10 _x33 h2
  have h14 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h11)
  have h15 : ¬ p false 2 6 := fun t => c18989 h _x21 h1 h14 t h8
  have h16 : p true 2 6 := Classical.byContradiction (fun t => c15 h h15 t)
  have h17 : ¬ p true 0 1 := fun t => c21026 h t h11 h16 h2 _x24 _x26 h13 h12 h10 h9 h7
  have h18 : p true 1 2 := Classical.byContradiction (fun t => c1307 h h17 t h7 h3 h12 h4 h11 h13)
  have h19 : p true 1 6 := Classical.byContradiction (fun t => c1292 h h17 h7 h3 t h12 h4 h11 h13)
  exact c381 h h5 _x26 h9 _x33 h18 h19
theorem c21427 (_x33 : p true 2 3) (_x1 : p false 0 1) (_x20 : p false 4 6) : False := by
  have h0 : ¬ p false 0 6 := fun t => c21125 h t
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h3 : ¬ p true 1 5 := fun t => c19482 h t
  have h4 : p true 2 5 := Classical.byContradiction (fun t => c21343 h t)
  have h5 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h6 : ¬ p false 3 5 := fun t => c21406 h t _x20
  have h7 : ¬ p true 1 3 := fun t => c6727 h h6 h0 t
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h7)
  have h9 : p true 3 5 := Classical.byContradiction (fun t => c17 h h6 t)
  have h10 : p true 3 6 := Classical.byContradiction (fun t => c21379 h t _x20)
  have h11 : ¬ p true 5 6 := fun t => c21425 h t _x33 _x1 _x20
  have h12 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h11)
  have h13 : ¬ p false 0 3 := fun t => c536 h t _x1 h2 h12 _x20 h1
  have h14 : ¬ p false 0 5 := fun t => c504 h t _x1 h8 h1 _x20 h12
  have h15 : p true 0 3 := Classical.byContradiction (fun t => c3 h h13 t)
  have h16 : p true 0 5 := Classical.byContradiction (fun t => c5 h h14 t)
  have h17 : ¬ p true 0 4 := fun t => c21426 h t h16 h15 h12 _x33 _x20
  have h18 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h17)
  have h19 : ¬ p false 0 2 := fun t => c18971 h h2 _x20 h18 h12 t
  have h20 : p true 0 2 := Classical.byContradiction (fun t => c2 h h19 t)
  have h21 : p true 0 1 := Classical.byContradiction (fun t => c21398 h h16 h20 h17 t h15 _x33 h10)
  have h22 : ¬ p false 2 6 := fun t => c19052 h h2 h12 h10 h5 t h8 h1 h9 h20
  have h23 : ¬ p true 1 6 := fun t => c305 h h20 h21 t h10 h9 h4
  have h24 : ¬ p true 1 2 := fun t => c267 h h5 h21 t h4 h9 h10
  have h25 : p true 2 6 := Classical.byContradiction (fun t => c15 h h22 t)
  exact c16271 h h23 h3 h17 _x33 h10 h15 h16 h5 h24 h7 h25 h4
theorem c21428 (_x40 : ¬ p true 4 5) (_x28 : ¬ p true 1 2) (_x32 : ¬ p true 1 6) (_x24 : p true 0 3) (_x36 : p true 2 6) (_x25 : ¬ p true 0 4) (_x42 : p true 5 6) (_x17 : ¬ p false 3 5) : False := by
  have h0 : ¬ p false 0 6 := fun t => c21125 h t
  have h1 : ¬ p true 1 5 := fun t => c19482 h t
  have h2 : ¬ p true 3 4 := fun t => c20878 h t
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c21343 h t)
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h5 : ¬ p true 1 3 := fun t => c6727 h _x17 h0 t
  have h6 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h7 : p true 2 4 := Classical.byContradiction (fun t => c21012 h _x32 _x24 _x40 _x25 _x36 _x42 t h6 h5)
  have h8 : p true 4 6 := Classical.byContradiction (fun t => c1288 h _x28 h5 h1 _x32 _x25 h2 _x40 t)
  exact c691 h h4 _x24 h6 h3 h7 h8
theorem c21429 (_x28 : ¬ p true 1 2) (_x23 : p true 0 2) (_x32 : ¬ p true 1 6) (_x24 : p true 0 3) (_x26 : p true 0 5) (_x36 : p true 2 6) (_x25 : ¬ p true 0 4) (_x42 : p true 5 6) (_x20 : p false 4 6) : False := by
  have h0 : ¬ p false 0 6 := fun t => c21125 h t
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c21343 h t)
  have h2 : ¬ p true 1 5 := fun t => c19482 h t
  have h3 : ¬ p true 3 4 := fun t => c20878 h t
  have h4 : ¬ p false 3 5 := fun t => c21406 h t _x20
  have h5 : ¬ p true 1 3 := fun t => c6727 h h4 h0 t
  have h6 : p true 3 5 := Classical.byContradiction (fun t => c17 h h4 t)
  have h7 : p true 3 6 := Classical.byContradiction (fun t => c21379 h t _x20)
  have h8 : p true 4 5 := Classical.byContradiction (fun t => c21428 h t _x28 _x32 _x24 _x36 _x25 _x42 h4)
  have h9 : ¬ p true 4 6 := fun t => c653 h _x24 _x23 h1 h8 t h7
  have h10 : ¬ p true 2 4 := fun t => c13328 h _x24 _x26 t h3 h1 h8 _x42 h7
  have h11 : ¬ p true 0 1 := fun t => c16432 h h9 h10 h2 h3 _x28 h7 h6 _x26 _x24 h5 h1 _x25 t
  exact c1300 h h11 _x28 h2 _x32 _x25 h10 h3 h9
theorem c21430 (_x32 : ¬ p true 1 6) (_x24 : p true 0 3) (_x25 : ¬ p true 0 4) (_x1 : p false 0 1) (_x20 : p false 4 6) : False := by
  have h0 : ¬ p false 0 6 := fun t => c21125 h t
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h4 : ¬ p true 1 5 := fun t => c19482 h t
  have h5 : ¬ p true 3 4 := fun t => c20878 h t
  have h6 : p true 2 5 := Classical.byContradiction (fun t => c21343 h t)
  have h7 : ¬ p true 2 3 := fun t => c21427 h t _x1 _x20
  have h8 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h7)
  have h9 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h10 : ¬ p false 0 5 := fun t => c18927 h h1 h2 h8 t h9
  have h11 : p true 0 5 := Classical.byContradiction (fun t => c5 h h10 t)
  have h12 : ¬ p false 3 5 := fun t => c21406 h t _x20
  have h13 : ¬ p true 1 3 := fun t => c6727 h h12 h0 t
  have h14 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h13)
  have h15 : ¬ p false 2 6 := fun t => c17592 h h9 h8 _x20 h14 t
  have h16 : p true 2 6 := Classical.byContradiction (fun t => c15 h h15 t)
  have h17 : ¬ p false 5 6 := fun t => c18890 h h1 _x20 h8 t h2
  have h18 : p true 5 6 := Classical.byContradiction (fun t => c21 h h17 t)
  have h19 : p true 3 5 := Classical.byContradiction (fun t => c17 h h12 t)
  have h20 : p true 3 6 := Classical.byContradiction (fun t => c21379 h t _x20)
  have h21 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h22 : ¬ p false 0 2 := fun t => c188 h t _x1 h21 _x20 h2 h8
  have h23 : p true 0 2 := Classical.byContradiction (fun t => c2 h h22 t)
  have h24 : p true 1 2 := Classical.byContradiction (fun t => c21429 h t h23 _x32 _x24 h11 h16 _x25 h18 _x20)
  have h25 : ¬ p true 0 1 := fun t => c273 h _x24 t h24 h16 h18 h19
  have h26 : ¬ p true 2 4 := fun t => c14138 h h19 h25 h6 _x24 t _x25 h16 h3 h5 h13 h24
  have h27 : p true 4 6 := Classical.byContradiction (fun t => c21028 h h25 _x25 h6 _x24 h11 t h26 h20 h13)
  have h28 : p true 4 5 := Classical.byContradiction (fun t => c1296 h h25 h13 h4 _x32 _x25 h26 h5 t)
  exact c653 h _x24 h23 h6 h28 h27 h20
theorem c21431 (_x40 : p true 4 5) (_x24 : p true 0 3) (_x25 : ¬ p true 0 4) (_x1 : p false 0 1) (_x20 : p false 4 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h2 : ¬ p false 0 6 := fun t => c21125 h t
  have h3 : ¬ p true 3 4 := fun t => c20878 h t
  have h4 : ¬ p false 2 5 := fun t => c21342 h t
  have h5 : p true 2 5 := Classical.byContradiction (fun t => c21343 h t)
  have h6 : ¬ p true 2 3 := fun t => c21427 h t _x1 _x20
  have h7 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h6)
  have h8 : ¬ p false 3 5 := fun t => c21406 h t _x20
  have h9 : ¬ p true 1 3 := fun t => c6727 h h8 h2 t
  have h10 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h9)
  have h11 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h12 : ¬ p false 2 6 := fun t => c17592 h h11 h7 _x20 h10 t
  have h13 : p true 2 6 := Classical.byContradiction (fun t => c15 h h12 t)
  have h14 : p true 3 5 := Classical.byContradiction (fun t => c17 h h8 t)
  have h15 : p true 1 6 := Classical.byContradiction (fun t => c21430 h t _x24 _x25 _x1 _x20)
  have h16 : ¬ p true 0 1 := fun t => c301 h _x24 t h15 h13 h5 h14
  have h17 : ¬ p false 0 5 := fun t => c18927 h h0 h1 h7 t h11
  have h18 : p true 0 5 := Classical.byContradiction (fun t => c5 h h17 t)
  have h19 : ¬ p false 5 6 := fun t => c18890 h h0 _x20 h7 t h1
  have h20 : p true 5 6 := Classical.byContradiction (fun t => c21 h h19 t)
  have h21 : p true 3 6 := Classical.byContradiction (fun t => c21379 h t _x20)
  have h22 : ¬ p true 2 4 := fun t => c13328 h _x24 h18 t h3 h5 _x40 h20 h21
  have h23 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h22)
  have h24 : p true 4 6 := Classical.byContradiction (fun t => c21028 h h16 _x25 h5 _x24 h18 t h22 h21 h9)
  have h25 : ¬ p false 0 2 := fun t => c4666 h _x20 h7 h23 h4 h10 h11 t _x1
  have h26 : ¬ p true 0 2 := fun t => c653 h _x24 t h5 _x40 h24 h21
  exact c2 h h25 h26
theorem c21432 (_x24 : p true 0 3) (_x25 : ¬ p true 0 4) (_x1 : p false 0 1) (_x20 : p false 4 6) : False := by
  have h0 : ¬ p false 0 6 := fun t => c21125 h t
  have h1 : ¬ p true 1 5 := fun t => c19482 h t
  have h2 : ¬ p true 3 4 := fun t => c20878 h t
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c21343 h t)
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h5 : ¬ p true 2 3 := fun t => c21427 h t _x1 _x20
  have h6 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h5)
  have h7 : ¬ p false 3 5 := fun t => c21406 h t _x20
  have h8 : ¬ p true 1 3 := fun t => c6727 h h7 h0 t
  have h9 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h8)
  have h10 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h11 : ¬ p false 2 6 := fun t => c17592 h h10 h6 _x20 h9 t
  have h12 : p true 2 6 := Classical.byContradiction (fun t => c15 h h11 t)
  have h13 : p true 3 5 := Classical.byContradiction (fun t => c17 h h7 t)
  have h14 : p true 1 6 := Classical.byContradiction (fun t => c21430 h t _x24 _x25 _x1 _x20)
  have h15 : ¬ p true 1 2 := fun t => c365 h h4 _x24 h13 h3 t h14
  have h16 : ¬ p true 0 1 := fun t => c301 h _x24 t h14 h12 h3 h13
  have h17 : ¬ p true 4 5 := fun t => c21431 h t _x24 _x25 _x1 _x20
  have h18 : p true 2 4 := Classical.byContradiction (fun t => c1311 h h16 h15 h8 h1 _x25 t h2 h17)
  have h19 : p true 4 6 := Classical.byContradiction (fun t => c1308 h h16 h15 h8 h1 _x25 h2 h17 t)
  exact c691 h h4 _x24 h13 h3 h18 h19
theorem c21433 (_x25 : ¬ p true 0 4) (_x1 : p false 0 1) (_x20 : p false 4 6) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : ¬ p false 2 5 := fun t => c21342 h t
  have h3 : ¬ p false 0 6 := fun t => c21125 h t
  have h4 : ¬ p true 2 3 := fun t => c21427 h t _x1 _x20
  have h5 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h4)
  have h6 : ¬ p false 3 5 := fun t => c21406 h t _x20
  have h7 : ¬ p true 1 3 := fun t => c6727 h h6 h3 t
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h7)
  have h9 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h10 : ¬ p false 2 6 := fun t => c17592 h h9 h5 _x20 h8 t
  have h11 : ¬ p false 3 6 := fun t => c19002 h _x20 t h5 _x1 h9
  have h12 : ¬ p false 0 5 := fun t => c18927 h h1 h0 h5 t h9
  have h13 : ¬ p true 0 3 := fun t => c21432 h t _x25 _x1 _x20
  have h14 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h13)
  have h15 : ¬ p false 1 6 := fun t => c19001 h _x20 h14 t h9 h5
  have h16 : ¬ p false 4 5 := fun t => c19012 h h1 h14 h5 h9 t
  exact c1871 h h12 h2 h6 h16 h3 h15 h10 h11
theorem c21434 (_x3 : p false 0 3) (_x1 : p false 0 1) (_x20 : p false 4 6) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c21343 h t)
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h3 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h4 : ¬ p false 2 5 := fun t => c21342 h t
  have h5 : ¬ p false 0 6 := fun t => c21125 h t
  have h6 : ¬ p false 3 5 := fun t => c21406 h t _x20
  have h7 : p true 3 5 := Classical.byContradiction (fun t => c17 h h6 t)
  have h8 : p true 3 6 := Classical.byContradiction (fun t => c21379 h t _x20)
  have h9 : p true 0 4 := Classical.byContradiction (fun t => c21433 h t _x1 _x20)
  have h10 : ¬ p true 2 4 := fun t => c711 h h0 h9 t h1 h7 h8
  have h11 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h10)
  have h12 : ¬ p true 2 3 := fun t => c21427 h t _x1 _x20
  have h13 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h12)
  have h14 : ¬ p false 2 6 := fun t => c19036 h _x20 t _x1 h2 _x3
  have h15 : ¬ p false 1 6 := fun t => c186 h _x3 _x1 t _x20 h11 h13
  have h16 : ¬ p false 3 6 := fun t => c19027 h _x20 t _x1 _x3 h11
  have h17 : ¬ p false 0 5 := fun t => c18922 h h3 h2 h11 _x3 t
  have h18 : ¬ p false 4 5 := fun t => c66 h _x3 _x1 h3 t h11 h13
  exact c1871 h h17 h4 h6 h18 h5 h15 h14 h16
theorem c21435 (_x36 : p true 2 6) (_x32 : p true 1 6) (_x1 : p false 0 1) (_x20 : p false 4 6) : False := by
  have h0 : ¬ p false 0 6 := fun t => c21125 h t
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c21343 h t)
  have h3 : ¬ p true 3 4 := fun t => c20878 h t
  have h4 : ¬ p true 1 5 := fun t => c19482 h t
  have h5 : ¬ p false 0 3 := fun t => c21434 h t _x1 _x20
  have h6 : p true 0 3 := Classical.byContradiction (fun t => c3 h h5 t)
  have h7 : ¬ p false 3 5 := fun t => c21406 h t _x20
  have h8 : p true 3 5 := Classical.byContradiction (fun t => c17 h h7 t)
  have h9 : ¬ p true 1 2 := fun t => c365 h h1 h6 h8 h2 t _x32
  have h10 : p true 3 6 := Classical.byContradiction (fun t => c21379 h t _x20)
  have h11 : p true 0 4 := Classical.byContradiction (fun t => c21433 h t _x1 _x20)
  have h12 : ¬ p true 2 4 := fun t => c711 h h1 h11 t h2 h8 h10
  have h13 : ¬ p true 1 3 := fun t => c6727 h h7 h0 t
  have h14 : ¬ p true 4 6 := fun t => c693 h h11 h6 h8 h2 _x36 t
  have h15 : ¬ p true 4 5 := fun t => c701 h h11 h6 h10 _x36 h2 t
  have h16 : ¬ p true 0 1 := fun t => c301 h h6 t _x32 _x36 h2 h8
  exact c1307 h h16 h9 h13 h4 h12 h3 h15 h14
theorem c21436 (_x15 : p false 2 6) (_x1 : p false 0 1) (_x20 : p false 4 6) : False := by
  have h0 : ¬ p false 0 6 := fun t => c21125 h t
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c21343 h t)
  have h3 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h4 : ¬ p false 2 5 := fun t => c21342 h t
  have h5 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h6 : ¬ p false 0 3 := fun t => c21434 h t _x1 _x20
  have h7 : ¬ p false 3 5 := fun t => c21406 h t _x20
  have h8 : p true 3 5 := Classical.byContradiction (fun t => c17 h h7 t)
  have h9 : p true 3 6 := Classical.byContradiction (fun t => c21379 h t _x20)
  have h10 : p true 0 4 := Classical.byContradiction (fun t => c21433 h t _x1 _x20)
  have h11 : ¬ p true 2 4 := fun t => c711 h h1 h10 t h2 h8 h9
  have h12 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h11)
  have h13 : ¬ p true 2 3 := fun t => c21427 h t _x1 _x20
  have h14 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h13)
  have h15 : ¬ p false 5 6 := fun t => c18890 h h3 _x20 h14 t h5
  have h16 : ¬ p true 1 3 := fun t => c6727 h h7 h0 t
  have h17 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h16)
  have h18 : ¬ p false 0 2 := fun t => c160 h t _x1 h17 h5 _x20 _x15
  have h19 : ¬ p false 4 5 := fun t => c798 h h3 h17 h14 _x15 _x20 t
  have h20 : ¬ p false 0 4 := fun t => c156 h t _x1 h17 h14 _x15 _x20
  exact c2460 h h20 h6 h18 h19 h7 h15 h4 _x15 h5 h12 h17
theorem c21437 (_x1 : p false 0 1) (_x20 : p false 4 6) : False := by
  have h0 : ¬ p false 0 6 := fun t => c21125 h t
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h3 : ¬ p true 1 5 := fun t => c19482 h t
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h5 : ¬ p true 3 4 := fun t => c20878 h t
  have h6 : p true 2 5 := Classical.byContradiction (fun t => c21343 h t)
  have h7 : ¬ p false 3 5 := fun t => c21406 h t _x20
  have h8 : ¬ p true 1 3 := fun t => c6727 h h7 h0 t
  have h9 : p true 3 5 := Classical.byContradiction (fun t => c17 h h7 t)
  have h10 : p true 3 6 := Classical.byContradiction (fun t => c21379 h t _x20)
  have h11 : ¬ p true 2 3 := fun t => c21427 h t _x1 _x20
  have h12 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h11)
  have h13 : ¬ p false 5 6 := fun t => c18890 h h1 _x20 h12 t h2
  have h14 : p true 5 6 := Classical.byContradiction (fun t => c21 h h13 t)
  have h15 : p true 0 4 := Classical.byContradiction (fun t => c21433 h t _x1 _x20)
  have h16 : ¬ p true 2 4 := fun t => c711 h h4 h15 t h6 h9 h10
  have h17 : ¬ p false 0 3 := fun t => c21434 h t _x1 _x20
  have h18 : p true 0 3 := Classical.byContradiction (fun t => c3 h h17 t)
  have h19 : ¬ p false 2 6 := fun t => c21436 h t _x1 _x20
  have h20 : p true 2 6 := Classical.byContradiction (fun t => c15 h h19 t)
  have h21 : ¬ p true 4 6 := fun t => c693 h h15 h18 h9 h6 h20 t
  have h22 : ¬ p true 4 5 := fun t => c701 h h15 h18 h10 h20 h6 t
  have h23 : ¬ p true 1 6 := fun t => c21435 h h20 t _x1 _x20
  have h24 : p true 0 1 := Classical.byContradiction (fun t => c1292 h t h8 h3 h23 h16 h5 h22 h21)
  have h25 : p true 1 2 := Classical.byContradiction (fun t => c2440 h h23 h3 t h21 h22 h20 h9 h5 h16 h6 h4)
  exact c269 h h18 h24 h25 h6 h14 h10
theorem c21438 (_x19 : ¬ p false 4 5) (_x36 : p true 2 6) (_x20 : p false 4 6) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h1 : ¬ p false 0 6 := fun t => c21125 h t
  have h2 : ¬ p false 2 5 := fun t => c21342 h t
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c21343 h t)
  have h4 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h5 : ¬ p false 3 5 := fun t => c21406 h t _x20
  have h6 : p true 3 5 := Classical.byContradiction (fun t => c17 h h5 t)
  have h7 : ¬ p false 0 1 := fun t => c21437 h t _x20
  have h8 : p true 3 6 := Classical.byContradiction (fun t => c21379 h t _x20)
  have h9 : ¬ p true 0 2 := fun t => c17225 h h8 h6 h3 t _x36 h0 h7
  have h10 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h9)
  have h11 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t h7)
  have h12 : ¬ p true 2 4 := fun t => c711 h h0 h11 t h3 h6 h8
  have h13 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h12)
  have h14 : ¬ p true 1 3 := fun t => c6727 h h5 h1 t
  have h15 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h14)
  have h16 : ¬ p false 0 4 := fun t => c17144 h t h15 h7
  have h17 : p false 2 6 := Classical.byContradiction (fun t => c17286 h h2 t h1 h15 h7)
  have h18 : p true 0 1 := Classical.byContradiction (fun t => c1 h h7 t)
  have h19 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h20 : p false 0 3 := Classical.byContradiction (fun t => c17969 h h5 h13 h7 h1 h16 h4 t h2 h15 h17 _x19)
  have h21 : ¬ p true 1 6 := fun t => c421 h h11 h18 t _x36 h3 h19
  have h22 : ¬ p false 1 6 := fun t => c19030 h _x20 h20 t h10 h4
  exact c11 h h22 h21
theorem c21439 (_x36 : p true 2 6) (_x20 : p false 4 6) : False := by
  have h0 : ¬ p false 2 5 := fun t => c21342 h t
  have h1 : ¬ p false 0 6 := fun t => c21125 h t
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h3 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h4 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h5 : p true 2 5 := Classical.byContradiction (fun t => c21343 h t)
  have h6 : ¬ p false 3 5 := fun t => c21406 h t _x20
  have h7 : ¬ p true 1 3 := fun t => c6727 h h6 h1 t
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h7)
  have h9 : ¬ p false 0 1 := fun t => c21437 h t _x20
  have h10 : p false 2 6 := Classical.byContradiction (fun t => c17286 h h0 t h1 h8 h9)
  have h11 : p true 3 5 := Classical.byContradiction (fun t => c17 h h6 t)
  have h12 : p true 3 6 := Classical.byContradiction (fun t => c21379 h t _x20)
  have h13 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t h9)
  have h14 : ¬ p true 2 4 := fun t => c711 h h2 h13 t h5 h11 h12
  have h15 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h14)
  have h16 : ¬ p false 5 6 := fun t => c804 h h3 h8 h4 h15 h10 t
  have h17 : p true 5 6 := Classical.byContradiction (fun t => c21 h h16 t)
  have h18 : p true 0 1 := Classical.byContradiction (fun t => c1 h h9 t)
  have h19 : ¬ p true 0 2 := fun t => c17225 h h12 h11 h5 t _x36 h2 h9
  have h20 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h19)
  have h21 : p false 4 5 := Classical.byContradiction (fun t => c21438 h t _x36 _x20)
  have h22 : ¬ p false 2 3 := fun t => c798 h h3 h8 t h10 _x20 h21
  have h23 : ¬ p false 0 3 := fun t => c18952 h h3 h4 h21 h20 t
  have h24 : p true 2 3 := Classical.byContradiction (fun t => c12 h h22 t)
  have h25 : p true 0 3 := Classical.byContradiction (fun t => c3 h h23 t)
  have h26 : ¬ p true 1 6 := fun t => c307 h h25 h18 t h17 h5 h24
  exact c21422 h h26 h13 h17 h24 _x20
theorem c21440 (_x33 : p true 2 3) (_x20 : p false 4 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 2 5 := fun t => c21342 h t
  have h2 : ¬ p false 0 6 := fun t => c21125 h t
  have h3 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h5 : p true 2 5 := Classical.byContradiction (fun t => c21343 h t)
  have h6 : ¬ p false 3 5 := fun t => c21406 h t _x20
  have h7 : ¬ p true 1 3 := fun t => c6727 h h6 h2 t
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h7)
  have h9 : ¬ p false 0 1 := fun t => c21437 h t _x20
  have h10 : p false 2 6 := Classical.byContradiction (fun t => c17286 h h1 t h2 h8 h9)
  have h11 : p true 3 5 := Classical.byContradiction (fun t => c17 h h6 t)
  have h12 : p true 3 6 := Classical.byContradiction (fun t => c21379 h t _x20)
  have h13 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t h9)
  have h14 : ¬ p true 2 4 := fun t => c711 h h4 h13 t h5 h11 h12
  have h15 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h14)
  have h16 : ¬ p false 5 6 := fun t => c804 h h0 h8 h3 h15 h10 t
  have h17 : p true 5 6 := Classical.byContradiction (fun t => c21 h h16 t)
  have h18 : p true 0 1 := Classical.byContradiction (fun t => c1 h h9 t)
  have h19 : ¬ p true 4 5 := fun t => c723 h h4 h13 t h5 _x33 h12
  have h20 : p true 1 6 := Classical.byContradiction (fun t => c21422 h t h13 h17 _x33 _x20)
  have h21 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h19)
  exact c21424 h h18 h20 h21 h17 _x33 h11
theorem c21441 (_x20 : p false 4 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 0 6 := fun t => c21125 h t
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h4 : ¬ p true 1 5 := fun t => c19482 h t
  have h5 : p true 2 5 := Classical.byContradiction (fun t => c21343 h t)
  have h6 : ¬ p false 2 5 := fun t => c21342 h t
  have h7 : p true 3 6 := Classical.byContradiction (fun t => c21379 h t _x20)
  have h8 : ¬ p false 3 5 := fun t => c21406 h t _x20
  have h9 : p true 3 5 := Classical.byContradiction (fun t => c17 h h8 t)
  have h10 : ¬ p true 1 3 := fun t => c6727 h h8 h1 t
  have h11 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h10)
  have h12 : ¬ p false 0 1 := fun t => c21437 h t _x20
  have h13 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t h12)
  have h14 : p false 2 6 := Classical.byContradiction (fun t => c17286 h h6 t h1 h11 h12)
  have h15 : ¬ p false 0 4 := fun t => c17144 h t h11 h12
  have h16 : ¬ p true 2 4 := fun t => c711 h h3 h13 t h5 h9 h7
  have h17 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h16)
  have h18 : ¬ p false 5 6 := fun t => c804 h h0 h11 h2 h17 h14 t
  have h19 : ¬ p true 2 6 := fun t => c21439 h t _x20
  have h20 : ¬ p true 2 3 := fun t => c21440 h t _x20
  have h21 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h20)
  have h22 : ¬ p false 4 5 := fun t => c798 h h0 h11 h21 h14 _x20 t
  have h23 : p true 4 5 := Classical.byContradiction (fun t => c19 h h22 t)
  have h24 : p false 0 3 := Classical.byContradiction (fun t => c17969 h h8 h17 h12 h1 h15 h2 t h6 h11 h14 h22)
  have h25 : p true 0 2 := Classical.byContradiction (fun t => c17116 h h23 h19 t h4 h10 h9 h5 h3 h7 h12)
  exact c17498 h _x20 h12 h6 h18 h24 h8 h17 h15 h25 h11 h14 h22
theorem c21442 (_x41 : ¬ p true 4 6) : False := by
  have h0 : ¬ p false 4 6 := fun t => c21441 h t
  exact c20 h h0 _x41
theorem c21443 (_x39 : p true 3 6) (_x38 : p true 3 5) (_x19 : ¬ p false 4 5) (_x32 : ¬ p true 1 6) (_x22 : p true 0 1) (_x25 : p true 0 4) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c21343 h t)
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h2 : ¬ p true 1 5 := fun t => c19482 h t
  have h3 : p true 4 6 := Classical.byContradiction (fun t => c21442 h t)
  have h4 : ¬ p false 0 6 := fun t => c21125 h t
  have h5 : ¬ p false 2 5 := fun t => c21342 h t
  have h6 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h7 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h8 : ¬ p true 1 3 := fun t => c507 h h1 _x22 t _x38 h7 h3
  have h9 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h8)
  have h10 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h11 : ¬ p true 0 2 := fun t => c649 h _x25 t h0 _x38 _x39 h3
  have h12 : ¬ p true 2 3 := fun t => c723 h h1 _x25 h7 h0 t _x39
  have h13 : ¬ p true 1 4 := fun t => c519 h h1 _x22 t h7 _x38 _x39
  have h14 : ¬ p true 2 4 := fun t => c711 h h1 _x25 t h0 _x38 _x39
  have h15 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h11)
  have h16 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h13)
  have h17 : p true 2 6 := Classical.byContradiction (fun t => c1190 h h8 h13 h2 _x32 h11 h12 h14 t)
  have h18 : ¬ p true 0 3 := fun t => c21196 h h13 _x25 h17 _x38 h3 h7 t
  have h19 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h14)
  have h20 : ¬ p false 0 1 := fun t => c18184 h _x38 h16 h9 t h15 _x25 h19 h5 h6 h17 _x19
  have h21 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h18)
  have h22 : p false 2 6 := Classical.byContradiction (fun t => c17286 h h5 t h4 h9 h20)
  exact c220 h h21 h15 h22 h10 h16 h6
theorem c21444 (_x36 : p true 2 6) (_x33 : ¬ p true 2 3) (_x39 : ¬ p true 3 6) (_x38 : p true 3 5) (_x40 : p true 4 5) (_x32 : ¬ p true 1 6) (_x22 : p true 0 1) (_x25 : p true 0 4) : False := by
  have h0 : p true 4 6 := Classical.byContradiction (fun t => c21442 h t)
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c21343 h t)
  have h3 : ¬ p true 1 5 := fun t => c19482 h t
  have h4 : ¬ p true 3 4 := fun t => c20878 h t
  have h5 : ¬ p true 1 2 := fun t => c387 h h1 _x22 t h2 _x40 h0
  have h6 : ¬ p true 0 3 := fun t => c693 h _x25 t _x38 h2 _x36 h0
  have h7 : ¬ p true 1 4 := fun t => c399 h h1 _x22 t _x40 h2 _x36
  exact c1240 h h5 h7 h3 _x32 h6 _x33 h4 _x39
theorem c21445 (_x24 : ¬ p true 0 3) (_x1 : ¬ p false 0 1) (_x33 : ¬ p true 2 3) (_x39 : ¬ p true 3 6) (_x29 : ¬ p true 1 3) (_x19 : ¬ p false 4 5) (_x32 : ¬ p true 1 6) (_x22 : p true 0 1) (_x12 : p false 2 3) : False := by
  have h0 : ¬ p false 2 5 := fun t => c21342 h t
  have h1 : ¬ p true 1 5 := fun t => c19482 h t
  have h2 : p true 4 6 := Classical.byContradiction (fun t => c21442 h t)
  have h3 : ¬ p true 3 4 := fun t => c20878 h t
  have h4 : p true 2 5 := Classical.byContradiction (fun t => c21343 h t)
  have h5 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h6 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h7 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h8 : ¬ p false 4 6 := fun t => c21441 h t
  have h9 : ¬ p false 0 6 := fun t => c21125 h t
  have h10 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h11 : p false 2 6 := Classical.byContradiction (fun t => c17286 h h0 t h9 h10 _x1)
  have h12 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h13 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h14 : ¬ p true 1 2 := fun t => c387 h h5 _x22 t h4 h13 h2
  have h15 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h16 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h17 : p true 1 4 := Classical.byContradiction (fun t => c1240 h h14 t h1 _x32 _x24 _x33 h3 _x39)
  have h18 : ¬ p false 0 5 := fun t => c360 h t h16 _x12 h11 h15 h6
  have h19 : p true 0 5 := Classical.byContradiction (fun t => c5 h h18 t)
  have h20 : p true 2 4 := Classical.byContradiction (fun t => c16448 h t _x24 h17 h19 h14 h3 h2 h6 _x29 h11 h4 _x22)
  have h21 : ¬ p true 5 6 := fun t => c395 h h5 _x22 h17 h20 h4 t
  have h22 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h21)
  have h23 : ¬ p false 0 2 := fun t => c18982 h h6 h16 h12 h22 t
  have h24 : ¬ p false 1 4 := fun t => c836 h h6 t h7 _x12 h11 h22
  exact c20620 h _x19 h24 h23 h18 h9 h22 h8 _x1 h12
theorem c21446 (_x1 : ¬ p false 0 1) (_x36 : ¬ p true 2 6) (_x33 : ¬ p true 2 3) (_x39 : ¬ p true 3 6) (_x38 : p true 3 5) (_x19 : ¬ p false 4 5) (_x32 : ¬ p true 1 6) (_x22 : p true 0 1) (_x12 : p false 2 3) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h1 : p true 4 6 := Classical.byContradiction (fun t => c21442 h t)
  have h2 : ¬ p true 1 5 := fun t => c19482 h t
  have h3 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h4 : p true 2 5 := Classical.byContradiction (fun t => c21343 h t)
  have h5 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h6 : ¬ p false 0 6 := fun t => c21125 h t
  have h7 : ¬ p false 2 5 := fun t => c21342 h t
  have h8 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h9 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h10 : ¬ p true 1 3 := fun t => c507 h h0 _x22 t _x38 h9 h1
  have h11 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h10)
  have h12 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h13 : p false 2 6 := Classical.byContradiction (fun t => c17286 h h7 t h6 h11 _x1)
  have h14 : ¬ p false 0 4 := fun t => c17144 h t h11 _x1
  have h15 : p true 0 3 := Classical.byContradiction (fun t => c21445 h t _x1 _x33 _x39 h10 _x19 _x32 _x22 _x12)
  have h16 : ¬ p true 2 4 := fun t => c691 h h0 h15 _x38 h4 t h1
  have h17 : ¬ p true 1 4 := fun t => c16447 h h15 t _x38 h5 h1 h0 h3 h11 h13 h4 _x22
  have h18 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h16)
  have h19 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h17)
  have h20 : p true 0 2 := Classical.byContradiction (fun t => c1190 h h10 h17 h2 _x32 t _x33 h16 _x36)
  have h21 : ¬ p false 5 6 := fun t => c18891 h h3 h8 t h18 h5
  have h22 : ¬ p false 3 5 := fun t => c856 h h12 h3 t h5 h18 h13
  have h23 : p false 0 3 := Classical.byContradiction (fun t => c17705 h h14 h7 h6 h5 t h21 h19 h4 h22 h20 h11 h13 _x19)
  have h24 : ¬ p false 0 2 := fun t => c220 h h23 t h13 h12 h19 h5
  exact c1072 h _x1 h24 h14 h6 h7 h22 _x19 h21
theorem c21447 (_x24 : p true 0 3) (_x1 : p false 0 1) (_x36 : ¬ p true 2 6) (_x33 : ¬ p true 2 3) (_x18 : p false 3 6) (_x38 : p true 3 5) (_x19 : ¬ p false 4 5) (_x32 : ¬ p true 1 6) (_x22 : p true 0 1) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h1 : p true 4 6 := Classical.byContradiction (fun t => c21442 h t)
  have h2 : ¬ p true 1 5 := fun t => c19482 h t
  have h3 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h4 : ¬ p false 0 6 := fun t => c21125 h t
  have h5 : p true 2 5 := Classical.byContradiction (fun t => c21343 h t)
  have h6 : ¬ p false 2 5 := fun t => c21342 h t
  have h7 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h8 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h9 : ¬ p false 0 4 := fun t => c18996 h _x18 h8 t _x1 h7
  have h10 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h11 : ¬ p true 1 3 := fun t => c507 h h0 _x22 t _x38 h10 h1
  have h12 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h11)
  have h13 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h14 : ¬ p true 2 4 := fun t => c691 h h0 _x24 _x38 h5 t h1
  have h15 : ¬ p true 1 4 := fun t => c16447 h _x24 t _x38 h7 h1 h0 h3 h12 h8 h5 _x22
  have h16 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h14)
  have h17 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h15)
  have h18 : p true 0 2 := Classical.byContradiction (fun t => c1190 h h11 h15 h2 _x32 t _x33 h14 _x36)
  have h19 : ¬ p false 0 3 := fun t => c180 h t _x1 h13 h8 h16 h7
  have h20 : ¬ p false 5 6 := fun t => c18891 h h3 _x18 t h16 h7
  have h21 : ¬ p false 3 5 := fun t => c856 h h13 h3 t h7 h16 h8
  exact c17705 h h9 h6 h4 h7 h19 h20 h17 h5 h21 h18 h12 h8 _x19
theorem c21448 (_x33 : ¬ p true 2 3) (_x38 : p true 3 5) (_x19 : ¬ p false 4 5) (_x32 : ¬ p true 1 6) (_x22 : p true 0 1) (_x25 : p true 0 4) (_x12 : p false 2 3) : False := by
  have h0 : p true 4 6 := Classical.byContradiction (fun t => c21442 h t)
  have h1 : ¬ p true 1 5 := fun t => c19482 h t
  have h2 : ¬ p true 3 4 := fun t => c20878 h t
  have h3 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h4 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h5 : p true 2 5 := Classical.byContradiction (fun t => c21343 h t)
  have h6 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h7 : ¬ p true 3 6 := fun t => c21443 h t _x38 _x19 _x32 _x22 _x25
  have h8 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h7)
  have h9 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h10 : ¬ p true 1 2 := fun t => c387 h h6 _x22 t h5 h9 h0
  have h11 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h12 : ¬ p true 2 6 := fun t => c21444 h t _x33 h7 _x38 h9 _x32 _x22 _x25
  have h13 : p false 0 1 := Classical.byContradiction (fun t => c21446 h t h12 _x33 h7 _x38 _x19 _x32 _x22 _x12)
  have h14 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h12)
  have h15 : ¬ p true 0 3 := fun t => c21447 h t h13 h12 _x33 h8 _x38 _x19 _x32 _x22
  have h16 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h15)
  have h17 : p true 1 4 := Classical.byContradiction (fun t => c1240 h h10 t h1 _x32 h15 _x33 h2 h7)
  have h18 : ¬ p false 5 6 := fun t => c294 h h16 h13 h3 t h14 _x12
  have h19 : ¬ p false 2 4 := fun t => c180 h h16 h13 h11 h14 t h4
  have h20 : p true 5 6 := Classical.byContradiction (fun t => c21 h h18 t)
  have h21 : p true 2 4 := Classical.byContradiction (fun t => c13 h h19 t)
  exact c395 h h6 _x22 h17 h21 h5 h20
theorem c21449 (_x38 : p true 3 5) (_x19 : ¬ p false 4 5) (_x32 : ¬ p true 1 6) (_x22 : p true 0 1) (_x25 : p true 0 4) (_x12 : p false 2 3) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c21343 h t)
  have h1 : ¬ p true 3 4 := fun t => c20878 h t
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h3 : p true 4 6 := Classical.byContradiction (fun t => c21442 h t)
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h5 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h6 : ¬ p true 1 2 := fun t => c387 h h4 _x22 t h0 h5 h3
  have h7 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h8 : ¬ p true 1 3 := fun t => c507 h h4 _x22 t _x38 h5 h3
  have h9 : ¬ p true 3 6 := fun t => c21443 h t _x38 _x19 _x32 _x22 _x25
  have h10 : p true 2 3 := Classical.byContradiction (fun t => c21448 h t _x38 _x19 _x32 _x22 _x25 _x12)
  have h11 : ¬ p true 2 6 := fun t => c725 h h4 _x25 h5 _x38 h10 t
  have h12 : ¬ p true 0 3 := fun t => c675 h h4 t h10 h0 h5 h3
  have h13 : ¬ p true 0 2 := fun t => c627 h h4 t h10 _x38 h5 h3
  have h14 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h11)
  have h15 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h12)
  have h16 : p true 2 4 := Classical.byContradiction (fun t => c1455 h h13 h6 t h11 h12 h8 h1 h9)
  have h17 : ¬ p false 0 5 := fun t => c360 h t h15 _x12 h14 h7 h2
  have h18 : ¬ p true 0 5 := fun t => c735 h h4 t _x38 h10 h16 h3
  exact c5 h h17 h18
theorem c21450 (_x33 : p true 2 3) (_x39 : ¬ p true 3 6) (_x19 : ¬ p false 4 5) (_x32 : ¬ p true 1 6) (_x22 : p true 0 1) (_x25 : p true 0 4) (_x12 : p false 2 3) : False := by
  have h0 : p true 4 6 := Classical.byContradiction (fun t => c21442 h t)
  have h1 : ¬ p true 3 4 := fun t => c20878 h t
  have h2 : ¬ p true 1 5 := fun t => c19482 h t
  have h3 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h5 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h6 : p true 2 5 := Classical.byContradiction (fun t => c21343 h t)
  have h7 : ¬ p false 4 6 := fun t => c21441 h t
  have h8 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h9 : ¬ p true 3 5 := fun t => c21449 h t _x19 _x32 _x22 _x25 _x12
  have h10 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h9)
  have h11 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h12 : ¬ p true 1 2 := fun t => c387 h h4 _x22 t h6 h11 h0
  have h13 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h14 : ¬ p true 0 3 := fun t => c675 h h4 t _x33 h6 h11 h0
  have h15 : ¬ p true 1 3 := fun t => c37 h _x25 _x22 t _x33 h6 h11
  have h16 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h14)
  have h17 : p true 1 4 := Classical.byContradiction (fun t => c1238 h h12 t h2 _x32 h14 h1 h9 _x39)
  have h18 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h15)
  have h19 : ¬ p true 2 6 := fun t => c399 h h4 _x22 h17 h11 h6 t
  have h20 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h19)
  have h21 : ¬ p false 2 4 := fun t => c856 h h13 h5 h10 h3 t h20
  have h22 : p true 2 4 := Classical.byContradiction (fun t => c13 h h21 t)
  have h23 : ¬ p true 5 6 := fun t => c395 h h4 _x22 h17 h22 h6 t
  have h24 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h23)
  have h25 : ¬ p false 0 1 := fun t => c294 h h16 t h5 h24 h20 _x12
  exact c20590 h h24 h20 h8 h18 h7 _x12 h13 h10 h6 h25
theorem c21451 (_x3 : p false 0 3) (_x21 : p false 5 6) (_x15 : p false 2 6) (_x18 : p false 3 6) (_x17 : p false 3 5) (_x19 : ¬ p false 4 5) (_x11 : p false 1 6) (_x12 : p false 2 3) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : ¬ p false 4 6 := fun t => c21441 h t
  have h3 : ¬ p false 0 6 := fun t => c21125 h t
  have h4 : ¬ p false 1 4 := fun t => c836 h h1 t h0 _x12 _x15 _x21
  have h5 : ¬ p false 0 5 := fun t => c360 h t _x3 _x12 _x15 _x11 h1
  have h6 : ¬ p false 0 2 := fun t => c340 h _x3 t _x15 _x11 h1 _x17
  have h7 : ¬ p false 0 1 := fun t => c294 h _x3 t h1 _x21 _x15 _x12
  exact c20620 h _x19 h4 h6 h5 h3 _x21 h2 h7 _x18
theorem c21452 (_x1 : ¬ p false 0 1) (_x3 : ¬ p false 0 3) (_x9 : ¬ p false 1 4) (_x13 : ¬ p false 2 4) (_x18 : p false 3 6) (_x17 : p false 3 5) (_x19 : ¬ p false 4 5) (_x11 : p false 1 6) : False := by
  have h0 : ¬ p false 0 6 := fun t => c21125 h t
  have h1 : ¬ p false 4 6 := fun t => c21441 h t
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c1029 h _x1 t _x3 h0 _x9 _x13 _x19 h1)
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c1019 h _x1 _x3 t h0 _x9 _x13 _x19 h1)
  exact c18937 h _x17 _x18 h2 _x11 h3
theorem c21453 (_x39 : ¬ p true 3 6) (_x19 : ¬ p false 4 5) (_x32 : ¬ p true 1 6) (_x22 : p true 0 1) (_x25 : p true 0 4) (_x12 : p false 2 3) : False := by
  have h0 : p true 4 6 := Classical.byContradiction (fun t => c21442 h t)
  have h1 : ¬ p true 1 5 := fun t => c19482 h t
  have h2 : ¬ p true 3 4 := fun t => c20878 h t
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c21343 h t)
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h5 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h6 : ¬ p false 0 6 := fun t => c21125 h t
  have h7 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h8 : ¬ p true 3 5 := fun t => c21449 h t _x19 _x32 _x22 _x25 _x12
  have h9 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h8)
  have h10 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h11 : ¬ p true 1 2 := fun t => c387 h h4 _x22 t h3 h10 h0
  have h12 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h13 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h14 : ¬ p true 2 3 := fun t => c21450 h t _x39 _x19 _x32 _x22 _x25 _x12
  have h15 : p true 1 4 := Classical.byContradiction (fun t => c1237 h h11 t h1 _x32 h14 h2 h8 _x39)
  have h16 : ¬ p true 2 6 := fun t => c399 h h4 _x22 h15 h10 h3 t
  have h17 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h16)
  have h18 : ¬ p false 2 4 := fun t => c856 h h12 h7 h9 h5 t h17
  have h19 : p true 2 4 := Classical.byContradiction (fun t => c13 h h18 t)
  have h20 : ¬ p true 5 6 := fun t => c395 h h4 _x22 h15 h19 h3 t
  have h21 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h20)
  have h22 : ¬ p false 1 4 := fun t => c836 h h7 t h5 _x12 h17 h21
  have h23 : ¬ p false 0 3 := fun t => c21451 h t h21 h17 h13 h9 _x19 h12 _x12
  have h24 : p false 0 1 := Classical.byContradiction (fun t => c21452 h t h23 h22 h18 h13 h9 _x19 h12)
  have h25 : ¬ p false 0 2 := fun t => c296 h t h24 h7 h21 h13 _x12
  have h26 : ¬ p false 0 5 := fun t => c18908 h h13 h17 h9 t h24
  exact c19098 h h7 _x12 h6 _x19 h21 h25 h26 h18 h23 h22
theorem c21454 (_x24 : p true 0 3) (_x34 : p true 2 4) (_x39 : p true 3 6) (_x38 : ¬ p true 3 5) (_x28 : ¬ p true 1 2) (_x40 : p true 4 5) (_x25 : p true 0 4) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h1 : p true 4 6 := Classical.byContradiction (fun t => c21442 h t)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c21343 h t)
  have h3 : ¬ p true 1 5 := fun t => c19482 h t
  have h4 : ¬ p true 2 3 := fun t => c723 h h0 _x25 _x40 h2 t _x39
  have h5 : ¬ p true 2 6 := fun t => c701 h _x25 _x24 _x39 t h2 _x40
  have h6 : ¬ p true 5 6 := fun t => c705 h _x25 _x24 _x39 t h2 _x34
  have h7 : ¬ p true 0 2 := fun t => c653 h _x24 t h2 _x40 h1 _x39
  have h8 : ¬ p true 0 5 := fun t => c703 h t _x24 _x39 h1 _x34 h2
  exact c1555 h h7 _x28 h4 h5 h8 h3 _x38 h6
theorem c21455 (_x15 : p false 2 6) (_x19 : ¬ p false 4 5) (_x32 : ¬ p true 1 6) (_x22 : p true 0 1) (_x25 : p true 0 4) (_x12 : p false 2 3) : False := by
  have h0 : p true 4 6 := Classical.byContradiction (fun t => c21442 h t)
  have h1 : ¬ p true 1 5 := fun t => c19482 h t
  have h2 : ¬ p true 3 4 := fun t => c20878 h t
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c21343 h t)
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h5 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h6 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h7 : ¬ p false 0 6 := fun t => c21125 h t
  have h8 : ¬ p false 4 6 := fun t => c21441 h t
  have h9 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h10 : p true 3 6 := Classical.byContradiction (fun t => c21453 h t _x19 _x32 _x22 _x25 _x12)
  have h11 : ¬ p true 2 3 := fun t => c723 h h4 _x25 h9 h3 t h10
  have h12 : ¬ p true 3 5 := fun t => c21449 h t _x19 _x32 _x22 _x25 _x12
  have h13 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h12)
  have h14 : ¬ p true 1 2 := fun t => c387 h h4 _x22 t h3 h9 h0
  have h15 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h16 : ¬ p false 2 4 := fun t => c856 h h15 h6 h13 h5 t _x15
  have h17 : p true 2 4 := Classical.byContradiction (fun t => c13 h h16 t)
  have h18 : ¬ p true 0 3 := fun t => c21454 h t h17 h10 h12 h14 h9 _x25
  have h19 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h18)
  have h20 : p true 1 4 := Classical.byContradiction (fun t => c1241 h h14 t h1 _x32 h18 h11 h2 h12)
  have h21 : ¬ p false 0 5 := fun t => c360 h t h19 _x12 _x15 h15 h6
  have h22 : ¬ p false 0 2 := fun t => c340 h h19 t _x15 h15 h6 h13
  have h23 : ¬ p true 5 6 := fun t => c395 h h4 _x22 h20 h17 h3 t
  have h24 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h23)
  have h25 : ¬ p false 1 4 := fun t => c836 h h6 t h5 _x12 _x15 h24
  have h26 : ¬ p false 0 1 := fun t => c294 h h19 t h6 h24 _x15 _x12
  exact c1024 h h26 h22 h21 h7 h25 h16 _x19 h8
theorem c21456 (_x19 : ¬ p false 4 5) (_x32 : ¬ p true 1 6) (_x22 : p true 0 1) (_x25 : p true 0 4) (_x12 : p false 2 3) : False := by
  have h0 : p true 4 6 := Classical.byContradiction (fun t => c21442 h t)
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c21343 h t)
  have h3 : ¬ p true 1 5 := fun t => c19482 h t
  have h4 : ¬ p true 3 4 := fun t => c20878 h t
  have h5 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h6 : ¬ p true 1 2 := fun t => c387 h h1 _x22 t h2 h5 h0
  have h7 : ¬ p true 3 5 := fun t => c21449 h t _x19 _x32 _x22 _x25 _x12
  have h8 : p true 3 6 := Classical.byContradiction (fun t => c21453 h t _x19 _x32 _x22 _x25 _x12)
  have h9 : ¬ p true 2 3 := fun t => c723 h h1 _x25 h5 h2 t h8
  have h10 : ¬ p false 2 6 := fun t => c21455 h t _x19 _x32 _x22 _x25 _x12
  have h11 : p true 2 6 := Classical.byContradiction (fun t => c15 h h10 t)
  have h12 : ¬ p true 0 3 := fun t => c701 h _x25 t h8 h11 h2 h5
  have h13 : ¬ p true 1 4 := fun t => c399 h h1 _x22 t h5 h2 h11
  exact c1241 h h6 h13 h3 _x32 h12 h9 h4 h7
theorem c21457 (_x40 : p true 4 5) (_x33 : ¬ p true 2 3) (_x39 : p true 3 6) (_x38 : ¬ p true 3 5) (_x28 : ¬ p true 1 2) (_x36 : p true 2 6) (_x32 : ¬ p true 1 6) (_x22 : p true 0 1) (_x25 : p true 0 4) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c21343 h t)
  have h2 : ¬ p true 1 5 := fun t => c19482 h t
  have h3 : ¬ p true 3 4 := fun t => c20878 h t
  have h4 : ¬ p true 0 3 := fun t => c701 h _x25 t _x39 _x36 h1 _x40
  have h5 : ¬ p true 1 4 := fun t => c399 h h0 _x22 t _x40 h1 _x36
  exact c1241 h _x28 h5 h2 _x32 h4 _x33 h3 _x38
theorem c21458 (_x24 : ¬ p true 0 3) (_x33 : ¬ p true 2 3) (_x38 : ¬ p true 3 5) (_x28 : ¬ p true 1 2) (_x42 : p true 5 6) (_x19 : p false 4 5) (_x32 : ¬ p true 1 6) (_x22 : p true 0 1) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : ¬ p true 3 4 := fun t => c20878 h t
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h3 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h4 : p true 2 5 := Classical.byContradiction (fun t => c21343 h t)
  have h5 : p true 4 6 := Classical.byContradiction (fun t => c21442 h t)
  have h6 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h7 : p true 1 4 := Classical.byContradiction (fun t => c1241 h _x28 t h0 _x32 _x24 _x33 h1 _x38)
  have h8 : ¬ p false 0 2 := fun t => c18952 h h2 h3 _x19 t h6
  have h9 : ¬ p true 0 2 := fun t => c405 h t _x22 h7 h5 _x42 h4
  exact c2 h h8 h9
theorem c21459 (_x30 : p true 1 4) (_x34 : ¬ p true 2 4) (_x40 : ¬ p true 4 5) (_x33 : ¬ p true 2 3) (_x38 : ¬ p true 3 5) (_x28 : ¬ p true 1 2) (_x42 : p true 5 6) (_x36 : p true 2 6) (_x22 : p true 0 1) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c21343 h t)
  have h1 : p true 4 6 := Classical.byContradiction (fun t => c21442 h t)
  have h2 : ¬ p true 1 5 := fun t => c19482 h t
  have h3 : ¬ p true 0 5 := fun t => c403 h t _x22 _x30 h1 _x36 h0
  have h4 : ¬ p true 0 2 := fun t => c405 h t _x22 _x30 h1 _x42 h0
  exact c1561 h h4 _x28 _x33 _x34 h3 h2 _x38 _x40
theorem c21460 (_x9 : p false 1 4) (_x18 : ¬ p false 3 6) (_x21 : ¬ p false 5 6) (_x12 : p false 2 3) (_x15 : ¬ p false 2 6) (_x19 : p false 4 5) (_x17 : p false 3 5) (_x13 : p false 2 4) : False := by
  have h0 : ¬ p false 4 6 := fun t => c21441 h t
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h3 : p false 0 2 := Classical.byContradiction (fun t => c18944 h h2 _x18 _x12 h1 _x13 _x9 h0 _x21 _x17 t _x19 _x15)
  have h4 : ¬ p false 0 1 := fun t => c56 h h3 t _x9 _x19 _x17 _x12
  have h5 : ¬ p false 0 3 := fun t => c92 h t h3 _x13 _x9 h2 _x17
  have h6 : ¬ p false 0 4 := fun t => c88 h t h3 _x12 _x17 h2 _x9
  have h7 : ¬ p false 0 5 := fun t => c18932 h _x17 h1 _x9 h3 t
  exact c17253 h h7 _x13 _x21 h5 _x17 _x19 h0 _x15 h6 h4
theorem c21461 (_x33 : ¬ p true 2 3) (_x39 : p true 3 6) (_x38 : ¬ p true 3 5) (_x32 : ¬ p true 1 6) (_x22 : p true 0 1) (_x25 : p true 0 4) (_x12 : p false 2 3) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h1 : p true 4 6 := Classical.byContradiction (fun t => c21442 h t)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c21343 h t)
  have h3 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h5 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h6 : p false 4 5 := Classical.byContradiction (fun t => c21456 h t _x32 _x22 _x25 _x12)
  have h7 : ¬ p false 5 6 := fun t => c18986 h _x12 t h5 h0 h6
  have h8 : p true 5 6 := Classical.byContradiction (fun t => c21 h h7 t)
  have h9 : ¬ p true 1 2 := fun t => c389 h _x25 _x22 t h2 h8 h1
  have h10 : ¬ p false 2 6 := fun t => c860 h h5 h3 h6 h0 _x12 t
  have h11 : p true 2 6 := Classical.byContradiction (fun t => c15 h h10 t)
  have h12 : ¬ p true 4 5 := fun t => c21457 h t _x33 _x39 _x38 h9 h11 _x32 _x22 _x25
  have h13 : p true 0 3 := Classical.byContradiction (fun t => c21458 h t _x33 _x38 h9 h8 h6 _x32 _x22)
  have h14 : ¬ p true 2 4 := fun t => c705 h _x25 h13 _x39 h8 h2 t
  have h15 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h14)
  have h16 : ¬ p false 3 6 := fun t => c858 h h5 h3 h6 h15 _x12 t
  have h17 : ¬ p true 1 4 := fun t => c21459 h t h14 h12 _x33 _x38 h9 h8 h11 _x22
  have h18 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h17)
  exact c21460 h h18 h16 h7 _x12 h10 h6 h4 h15
theorem c21462 (_x39 : p true 3 6) (_x38 : ¬ p true 3 5) (_x32 : ¬ p true 1 6) (_x22 : p true 0 1) (_x25 : p true 0 4) (_x12 : p false 2 3) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p true 4 6 := Classical.byContradiction (fun t => c21442 h t)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c21343 h t)
  have h3 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h4 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c21456 h t _x32 _x22 _x25 _x12)
  have h6 : ¬ p false 2 6 := fun t => c860 h h4 h0 h5 h3 _x12 t
  have h7 : p true 2 3 := Classical.byContradiction (fun t => c21461 h t _x39 _x38 _x32 _x22 _x25 _x12)
  have h8 : ¬ p true 0 5 := fun t => c729 h t _x25 h1 _x39 h7 h2
  have h9 : p false 0 1 := Classical.byContradiction (fun t => c21404 h t h7 h6 _x39)
  have h10 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h8)
  exact c18939 h _x12 h3 h10 h5 h9
theorem c21463 (_x38 : ¬ p true 3 5) (_x32 : ¬ p true 1 6) (_x22 : p true 0 1) (_x25 : p true 0 4) (_x12 : p false 2 3) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h3 : ¬ p true 1 5 := fun t => c19482 h t
  have h4 : ¬ p true 3 4 := fun t => c20878 h t
  have h5 : p true 4 6 := Classical.byContradiction (fun t => c21442 h t)
  have h6 : p true 2 5 := Classical.byContradiction (fun t => c21343 h t)
  have h7 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h8 : p false 4 5 := Classical.byContradiction (fun t => c21456 h t _x32 _x22 _x25 _x12)
  have h9 : ¬ p false 5 6 := fun t => c18986 h _x12 t h7 h0 h8
  have h10 : p true 5 6 := Classical.byContradiction (fun t => c21 h h9 t)
  have h11 : ¬ p true 1 2 := fun t => c389 h _x25 _x22 t h6 h10 h5
  have h12 : ¬ p true 3 6 := fun t => c21462 h t _x38 _x32 _x22 _x25 _x12
  have h13 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h12)
  have h14 : ¬ p false 2 4 := fun t => c858 h h7 h1 h8 t _x12 h13
  have h15 : p true 2 4 := Classical.byContradiction (fun t => c13 h h14 t)
  have h16 : ¬ p true 1 4 := fun t => c395 h h2 _x22 t h15 h6 h10
  have h17 : p true 0 3 := Classical.byContradiction (fun t => c1238 h h11 h16 h3 _x32 t h4 _x38 h12)
  have h18 : p true 2 3 := Classical.byContradiction (fun t => c1237 h h11 h16 h3 _x32 t h4 _x38 h12)
  exact c677 h _x25 h17 h18 h6 h10 h5
theorem c21464 (_x32 : ¬ p true 1 6) (_x22 : p true 0 1) (_x25 : p true 0 4) (_x12 : p false 2 3) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h2 : p true 4 6 := Classical.byContradiction (fun t => c21442 h t)
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c21343 h t)
  have h4 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c21456 h t _x32 _x22 _x25 _x12)
  have h6 : ¬ p false 2 6 := fun t => c860 h h4 h0 h5 h1 _x12 t
  have h7 : ¬ p false 5 6 := fun t => c18986 h _x12 t h4 h1 h5
  have h8 : p true 2 6 := Classical.byContradiction (fun t => c15 h h6 t)
  have h9 : p true 5 6 := Classical.byContradiction (fun t => c21 h h7 t)
  have h10 : p true 3 5 := Classical.byContradiction (fun t => c21463 h t _x32 _x22 _x25 _x12)
  have h11 : ¬ p true 0 3 := fun t => c693 h _x25 t h10 h3 h8 h2
  have h12 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h11)
  have h13 : ¬ p false 0 2 := fun t => c18952 h h0 h1 h5 t h12
  have h14 : p true 0 2 := Classical.byContradiction (fun t => c2 h h13 t)
  have h15 : ¬ p true 3 6 := fun t => c649 h _x25 h14 h3 h10 t h2
  exact c21090 h h9 _x22 _x32 h3 _x25 h11 h14 h15 h2
theorem c21465 (_x15 : ¬ p false 2 6) (_x19 : p false 4 5) (_x38 : p true 3 5) (_x32 : p true 1 6) (_x22 : p true 0 1) (_x12 : p false 2 3) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h1 : ¬ p false 0 6 := fun t => c21125 h t
  have h2 : ¬ p false 2 5 := fun t => c21342 h t
  have h3 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h4 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h5 : p true 4 6 := Classical.byContradiction (fun t => c21442 h t)
  have h6 : p true 2 5 := Classical.byContradiction (fun t => c21343 h t)
  have h7 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h8 : ¬ p true 0 3 := fun t => c301 h t _x22 _x32 h7 h6 _x38
  have h9 : ¬ p true 1 3 := fun t => c279 h h0 _x22 t _x38 h6 h7
  have h10 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h8)
  have h11 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h9)
  have h12 : p false 0 1 := Classical.byContradiction (fun t => c17286 h h2 _x15 h1 h11 t)
  have h13 : ¬ p false 0 5 := fun t => c18939 h _x12 h3 t _x19 h12
  have h14 : ¬ p false 2 4 := fun t => c66 h h10 h12 h4 _x19 t _x12
  have h15 : p true 0 5 := Classical.byContradiction (fun t => c5 h h13 t)
  have h16 : p true 2 4 := Classical.byContradiction (fun t => c13 h h14 t)
  exact c423 h h15 _x22 _x32 h5 h16 h6
theorem c21466 (_x5 : ¬ p false 0 5) (_x13 : p false 2 4) (_x2 : p false 0 2) (_x15 : p false 2 6) (_x19 : p false 4 5) (_x12 : p false 2 3) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h1 : ¬ p false 4 6 := fun t => c21441 h t
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h3 : ¬ p false 0 3 := fun t => c18952 h h2 h0 _x19 _x2 t
  have h4 : ¬ p false 0 1 := fun t => c68 h _x2 t h2 _x19 h0 _x12
  have h5 : ¬ p false 1 6 := fun t => c860 h t h2 _x19 h0 _x12 _x15
  have h6 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h7 : ¬ p true 1 3 := fun t => c10284 h h6 t
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h7)
  have h9 : p false 0 4 := Classical.byContradiction (fun t => c12252 h _x13 h5 _x19 t h0 _x5 h3 _x15 h2 h4 h1 h8)
  exact c84 h h9 _x2 _x12 h8 h2 _x19
theorem c21467 (_x19 : p false 4 5) (_x38 : p true 3 5) (_x22 : p true 0 1) (_x25 : p true 0 4) (_x12 : p false 2 3) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c21343 h t)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h3 : p true 4 6 := Classical.byContradiction (fun t => c21442 h t)
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h5 : ¬ p true 1 5 := fun t => c19482 h t
  have h6 : p true 1 6 := Classical.byContradiction (fun t => c21464 h t _x22 _x25 _x12)
  have h7 : p false 2 6 := Classical.byContradiction (fun t => c21465 h t _x19 _x38 h6 _x22 _x12)
  have h8 : ¬ p false 3 6 := fun t => c18953 h h2 t h1 h7 _x19
  have h9 : p true 3 6 := Classical.byContradiction (fun t => c18 h h8 t)
  have h10 : ¬ p true 0 2 := fun t => c649 h _x25 t h0 _x38 h9 h3
  have h11 : ¬ p true 2 4 := fun t => c711 h h4 _x25 t h0 _x38 h9
  have h12 : ¬ p true 4 5 := fun t => c541 h _x25 _x22 h6 h9 _x38 t
  have h13 : ¬ p true 1 2 := fun t => c267 h h4 _x22 t h0 _x38 h9
  have h14 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h10)
  have h15 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h11)
  have h16 : ¬ p false 0 3 := fun t => c18952 h h2 h1 _x19 h14 t
  have h17 : p true 0 3 := Classical.byContradiction (fun t => c3 h h16 t)
  have h18 : ¬ p true 2 6 := fun t => c693 h _x25 h17 _x38 h0 t h3
  have h19 : p false 0 5 := Classical.byContradiction (fun t => c21466 h t h15 h14 h7 _x19 _x12)
  have h20 : ¬ p false 1 3 := fun t => c94 h h19 h14 h15 h1 t h2
  have h21 : ¬ p false 1 4 := fun t => c86 h h19 h14 _x12 h1 t h2
  have h22 : p true 1 3 := Classical.byContradiction (fun t => c8 h h20 t)
  have h23 : p true 1 4 := Classical.byContradiction (fun t => c9 h h21 t)
  have h24 : ¬ p true 0 5 := fun t => c10284 h t h22
  have h25 : ¬ p true 5 6 := fun t => c21257 h t h18 h13 h10 h6 h22 h3 _x25 h11
  have h26 : p true 2 3 := Classical.byContradiction (fun t => c21267 h h25 h18 h10 h22 h3 t h11)
  exact c16852 h h26 h24 h5 h3 h17 h12 h9 h18 h25 h23 h4 _x22
theorem c21468 (_x38 : p true 3 5) (_x22 : p true 0 1) (_x25 : p true 0 4) (_x12 : p false 2 3) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h1 : ¬ p true 3 4 := fun t => c20878 h t
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h3 : p true 4 6 := Classical.byContradiction (fun t => c21442 h t)
  have h4 : p true 2 5 := Classical.byContradiction (fun t => c21343 h t)
  have h5 : p true 1 6 := Classical.byContradiction (fun t => c21464 h t _x22 _x25 _x12)
  have h6 : ¬ p false 4 5 := fun t => c21467 h t _x38 _x22 _x25 _x12
  have h7 : p true 4 5 := Classical.byContradiction (fun t => c19 h h6 t)
  have h8 : ¬ p true 1 2 := fun t => c485 h h0 _x25 h7 h4 t h5
  have h9 : ¬ p true 2 6 := fun t => c421 h _x25 _x22 h5 t h4 h7
  have h10 : ¬ p true 3 6 := fun t => c541 h _x25 _x22 h5 t _x38 h7
  have h11 : ¬ p true 0 2 := fun t => c425 h t _x22 h5 h3 h7 h4
  have h12 : ¬ p true 1 3 := fun t => c507 h h0 _x22 t _x38 h7 h3
  have h13 : ¬ p true 0 3 := fun t => c545 h t _x22 h5 h3 h7 _x38
  have h14 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h9)
  have h15 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h10)
  have h16 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h11)
  have h17 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h12)
  have h18 : p true 2 4 := Classical.byContradiction (fun t => c1455 h h11 h8 t h9 h13 h12 h1 h10)
  have h19 : ¬ p false 0 5 := fun t => c342 h t h16 h14 h15 h17 h2
  have h20 : ¬ p true 0 5 := fun t => c423 h t _x22 h5 h3 h18 h4
  exact c5 h h19 h20
theorem c21469 (_x34 : p true 2 4) (_x40 : p true 4 5) (_x38 : ¬ p true 3 5) (_x32 : p true 1 6) (_x22 : p true 0 1) (_x25 : p true 0 4) : False := by
  have h0 : p true 4 6 := Classical.byContradiction (fun t => c21442 h t)
  have h1 : ¬ p true 1 5 := fun t => c19482 h t
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c21343 h t)
  have h4 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h5 : ¬ p true 0 2 := fun t => c425 h t _x22 _x32 h0 _x40 h3
  have h6 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h5)
  have h7 : ¬ p true 2 6 := fun t => c421 h _x25 _x22 _x32 t h3 _x40
  have h8 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h7)
  have h9 : ¬ p true 1 2 := fun t => c485 h h2 _x25 _x40 h3 t _x32
  have h10 : ¬ p true 5 6 := fun t => c427 h _x25 _x22 _x32 t h3 _x34
  have h11 : ¬ p true 0 5 := fun t => c423 h t _x22 _x32 h0 _x34 h3
  have h12 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h11)
  have h13 : p true 2 3 := Classical.byContradiction (fun t => c1555 h h5 h9 t h7 h11 h1 _x38 h10)
  have h14 : ¬ p true 3 6 := fun t => c723 h h2 _x25 _x40 h3 h13 t
  have h15 : ¬ p true 1 3 := fun t => c37 h _x25 _x22 t h13 h3 _x40
  have h16 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h14)
  have h17 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h15)
  exact c342 h h12 h6 h8 h16 h17 h4
theorem c21470 (_x5 : p false 0 5) (_x34 : ¬ p true 2 4) (_x23 : ¬ p true 0 2) (_x36 : ¬ p true 2 6) (_x40 : p true 4 5) (_x22 : p true 0 1) (_x12 : p false 2 3) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c21343 h t)
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h4 : p true 4 6 := Classical.byContradiction (fun t => c21442 h t)
  have h5 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h6 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h7 : ¬ p false 1 4 := fun t => c86 h _x5 h6 _x12 h0 t h1
  have h8 : ¬ p false 0 3 := fun t => c18922 h h1 h0 h5 t _x5
  have h9 : ¬ p false 1 3 := fun t => c94 h _x5 h6 h5 h0 t h1
  have h10 : p true 1 4 := Classical.byContradiction (fun t => c9 h h7 t)
  have h11 : p true 0 3 := Classical.byContradiction (fun t => c3 h h8 t)
  have h12 : p true 1 3 := Classical.byContradiction (fun t => c8 h h9 t)
  have h13 : ¬ p true 2 3 := fun t => c55 h h11 _x22 h10 _x40 h2 t
  have h14 : ¬ p true 5 6 := fun t => c551 h h3 h11 h12 h10 _x40 t
  exact c21267 h h14 _x36 _x23 h12 h4 h13 _x34
theorem c21471 (_x40 : p true 4 5) (_x22 : p true 0 1) (_x25 : p true 0 4) (_x12 : p false 2 3) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c21343 h t)
  have h1 : p true 4 6 := Classical.byContradiction (fun t => c21442 h t)
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h3 : ¬ p true 3 4 := fun t => c20878 h t
  have h4 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h5 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h6 : ¬ p false 4 6 := fun t => c21441 h t
  have h7 : ¬ p true 3 5 := fun t => c21468 h t _x22 _x25 _x12
  have h8 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h7)
  have h9 : p true 1 6 := Classical.byContradiction (fun t => c21464 h t _x22 _x25 _x12)
  have h10 : ¬ p true 1 2 := fun t => c485 h h2 _x25 _x40 h0 t h9
  have h11 : ¬ p true 2 6 := fun t => c421 h _x25 _x22 h9 t h0 _x40
  have h12 : ¬ p true 0 2 := fun t => c425 h t _x22 h9 h1 _x40 h0
  have h13 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h11)
  have h14 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h12)
  have h15 : ¬ p false 0 4 := fun t => c18994 h h5 h4 h14 h8 t
  have h16 : ¬ p true 2 4 := fun t => c21469 h t _x40 h7 h9 _x22 _x25
  have h17 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h16)
  have h18 : ¬ p false 1 6 := fun t => c856 h t h5 h8 h4 h17 h13
  have h19 : ¬ p false 0 1 := fun t => c64 h h14 t h5 h8 h4 h17
  have h20 : ¬ p false 0 5 := fun t => c21470 h t h16 h12 h11 _x40 _x22 _x12
  have h21 : p true 0 5 := Classical.byContradiction (fun t => c5 h h20 t)
  have h22 : ¬ p true 1 3 := fun t => c10284 h h21 t
  have h23 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h22)
  have h24 : p true 3 6 := Classical.byContradiction (fun t => c17836 h h16 h3 h9 t _x25 h2 h7 h12 h22 h11 _x40)
  have h25 : p true 0 3 := Classical.byContradiction (fun t => c1456 h h12 h10 h16 h11 t h22 h3 h7)
  have h26 : ¬ p false 5 6 := fun t => c804 h h5 h23 h4 h17 h13 t
  have h27 : ¬ p true 1 4 := fun t => c579 h h21 h25 h24 h9 t _x40
  have h28 : p true 5 6 := Classical.byContradiction (fun t => c21 h h26 t)
  have h29 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h27)
  have h30 : ¬ p false 0 3 := fun t => c17288 h h24 h25 h17 t h9 h28 h8 h14 _x40 h19
  have h31 : ¬ p false 3 6 := fun t => c832 h h5 h29 h17 h13 t h8
  exact c1118 h h19 h30 h15 h20 h18 h31 h6 h26
theorem c21472 (_x2 : p false 0 2) (_x5 : ¬ p false 0 5) (_x13 : p false 2 4) (_x19 : p false 4 5) (_x12 : p false 2 3) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h2 : ¬ p false 0 6 := fun t => c21125 h t
  have h3 : ¬ p false 2 5 := fun t => c21342 h t
  have h4 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h5 : ¬ p true 1 3 := fun t => c10284 h h4 t
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h5)
  have h7 : ¬ p false 0 1 := fun t => c68 h _x2 t h0 _x19 h1 _x12
  have h8 : ¬ p false 2 6 := fun t => c21466 h _x5 _x13 _x2 t _x19 _x12
  exact c17286 h h3 h8 h2 h6 h7
theorem c21473 (_x15 : ¬ p false 2 6) (_x5 : ¬ p false 0 5) (_x13 : p false 2 4) (_x19 : p false 4 5) (_x17 : p false 3 5) (_x22 : p true 0 1) (_x12 : p false 2 3) : False := by
  have h0 : ¬ p false 0 6 := fun t => c21125 h t
  have h1 : ¬ p false 2 5 := fun t => c21342 h t
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c21343 h t)
  have h3 : p true 4 6 := Classical.byContradiction (fun t => c21442 h t)
  have h4 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h5 : ¬ p false 4 6 := fun t => c21441 h t
  have h6 : ¬ p false 0 2 := fun t => c21472 h t _x5 _x13 _x19 _x12
  have h7 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h8 : ¬ p true 1 3 := fun t => c10284 h h7 t
  have h9 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h8)
  have h10 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h11 : p false 0 1 := Classical.byContradiction (fun t => c17286 h h1 _x15 h0 h9 t)
  have h12 : ¬ p true 1 4 := fun t => c403 h h7 _x22 t h3 h10 h2
  have h13 : ¬ p false 0 3 := fun t => c66 h t h11 h4 _x19 _x13 _x12
  have h14 : ¬ p false 0 4 := fun t => c18899 h _x12 t h11 _x17 _x19
  have h15 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h12)
  have h16 : p false 1 6 := Classical.byContradiction (fun t => c19718 h _x15 h5 h6 _x19 _x5 h13 h14 t h9 _x13)
  have h17 : ¬ p false 5 6 := fun t => c826 h h16 h15 _x13 _x12 _x17 t
  have h18 : ¬ p false 3 6 := fun t => c858 h h16 h4 _x19 _x13 _x12 t
  exact c1112 h h6 h13 h14 _x5 _x15 h18 h5 h17
theorem c21474 (_x1 : p false 0 1) (_x21 : ¬ p false 5 6) (_x18 : ¬ p false 3 6) (_x11 : ¬ p false 1 6) (_x5 : ¬ p false 0 5) (_x13 : p false 2 4) (_x19 : p false 4 5) (_x17 : p false 3 5) (_x12 : p false 2 3) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 4 6 := fun t => c21441 h t
  have h2 : ¬ p false 0 2 := fun t => c21472 h t _x5 _x13 _x19 _x12
  have h3 : ¬ p false 0 3 := fun t => c66 h t _x1 h0 _x19 _x13 _x12
  have h4 : ¬ p false 0 4 := fun t => c18899 h _x12 t _x1 _x17 _x19
  exact c1113 h h2 h3 h4 _x5 _x11 _x18 h1 _x21
theorem c21475 (_x5 : ¬ p false 0 5) (_x13 : p false 2 4) (_x19 : p false 4 5) (_x17 : p false 3 5) (_x22 : p true 0 1) (_x12 : p false 2 3) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : ¬ p false 4 6 := fun t => c21441 h t
  have h3 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h4 : ¬ p true 1 3 := fun t => c10284 h h3 t
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h4)
  have h6 : ¬ p false 0 2 := fun t => c21472 h t _x5 _x13 _x19 _x12
  have h7 : p false 2 6 := Classical.byContradiction (fun t => c21473 h t _x5 _x13 _x19 _x17 _x22 _x12)
  have h8 : ¬ p false 1 6 := fun t => c860 h t h1 _x19 h0 _x12 h7
  have h9 : ¬ p false 3 6 := fun t => c18953 h h1 t h0 h7 _x19
  have h10 : ¬ p false 5 6 := fun t => c18989 h t h0 _x19 h7 h5
  have h11 : ¬ p false 0 1 := fun t => c21474 h t h10 h9 h8 _x5 _x13 _x19 _x17 _x12
  have h12 : ¬ p false 0 4 := fun t => c16454 h _x13 h10 _x17 h9 h0 h2 h1 h5 h7 t h11
  exact c1123 h h11 h6 h12 _x5 h8 h9 h2 h10
theorem c21476 (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) (_x4 : ¬ p false 0 4) (_x5 : p false 0 5) (_x13 : p false 2 4) (_x40 : ¬ p true 4 5) (_x17 : p false 3 5) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 0 6 := fun t => c21125 h t
  have h2 : ¬ p false 2 5 := fun t => c21342 h t
  have h3 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h4 : ¬ p false 0 3 := fun t => c18922 h h0 h3 _x13 t _x5
  have h5 : p true 0 3 := Classical.byContradiction (fun t => c3 h h4 t)
  have h6 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h7 : p false 2 6 := Classical.byContradiction (fun t => c17286 h h2 t h1 _x8 _x1)
  have h8 : ¬ p false 5 6 := fun t => c18989 h t h3 h6 h7 _x8
  exact c21249 h _x13 h7 _x4 _x5 _x17 _x40 h5 h8
theorem c21477 (_x21 : p false 5 6) (_x34 : ¬ p true 2 4) (_x29 : p true 1 3) (_x25 : p true 0 4) : False := by
  have h0 : p true 4 6 := Classical.byContradiction (fun t => c21442 h t)
  have h1 : ¬ p true 2 3 := fun t => c21258 h _x29 h0 t _x25 _x34 _x21
  exact c21269 h _x29 h1 _x25 _x34 _x21
theorem c21478 (_x34 : ¬ p true 2 4) (_x22 : p true 0 1) (_x25 : p true 0 4) (_x12 : p false 2 3) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : p true 4 6 := Classical.byContradiction (fun t => c21442 h t)
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c21343 h t)
  have h4 : ¬ p true 1 5 := fun t => c19482 h t
  have h5 : ¬ p true 4 5 := fun t => c21471 h t _x22 _x25 _x12
  have h6 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h5)
  have h7 : ¬ p true 3 5 := fun t => c21468 h t _x22 _x25 _x12
  have h8 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h7)
  have h9 : p true 1 6 := Classical.byContradiction (fun t => c21464 h t _x22 _x25 _x12)
  have h10 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h11 : p false 0 5 := Classical.byContradiction (fun t => c21475 h t h10 h6 h8 _x22 _x12)
  have h12 : ¬ p false 0 4 := fun t => c18927 h h1 h0 _x12 h11 t
  have h13 : ¬ p false 0 1 := fun t => c18939 h _x12 h0 h11 h6 t
  have h14 : ¬ p false 0 3 := fun t => c18922 h h1 h0 h10 t h11
  have h15 : p true 0 3 := Classical.byContradiction (fun t => c3 h h14 t)
  have h16 : ¬ p false 1 3 := fun t => c21476 h t h13 h12 h11 h10 h5 h8
  have h17 : p true 1 3 := Classical.byContradiction (fun t => c8 h h16 t)
  have h18 : ¬ p true 0 5 := fun t => c10284 h t h17
  have h19 : ¬ p false 5 6 := fun t => c21477 h t _x34 h17 _x25
  have h20 : p true 5 6 := Classical.byContradiction (fun t => c21 h h19 t)
  have h21 : ¬ p true 0 2 := fun t => c337 h h15 t h3 h20 h9 h17
  have h22 : ¬ p true 1 2 := fun t => c389 h _x25 _x22 t h3 h20 h2
  have h23 : ¬ p true 2 3 := fun t => c307 h h15 _x22 h9 h20 h3 t
  exact c1561 h h21 h22 h23 _x34 h18 h4 h7 h5
theorem c21480 (_x24 : p true 0 3) (_x33 : ¬ p true 2 3) (_x29 : p true 1 3) (_x42 : ¬ p true 5 6) (_x34 : p true 2 4) (_x40 : ¬ p true 4 5) (_x38 : ¬ p true 3 5) (_x32 : p true 1 6) (_x25 : p true 0 4) : False := by
  have h0 : p true 4 6 := Classical.byContradiction (fun t => c21442 h t)
  have h1 : ¬ p true 1 5 := fun t => c19482 h t
  have h2 : ¬ p true 0 2 := fun t => c217 h _x24 t _x34 h0 _x32 _x29
  exact c19113 h _x42 _x40 h1 _x32 _x24 _x25 _x38 h0 _x29 h2 _x33
theorem c21481 (_x29 : p true 1 3) (_x34 : p true 2 4) (_x40 : ¬ p true 4 5) (_x38 : ¬ p true 3 5) (_x32 : p true 1 6) (_x22 : p true 0 1) (_x25 : p true 0 4) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c21343 h t)
  have h1 : ¬ p true 1 5 := fun t => c19482 h t
  have h2 : ¬ p true 3 4 := fun t => c20878 h t
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h4 : p true 4 6 := Classical.byContradiction (fun t => c21442 h t)
  have h5 : ¬ p true 0 5 := fun t => c423 h t _x22 _x32 h4 _x34 h0
  have h6 : ¬ p true 5 6 := fun t => c427 h _x25 _x22 _x32 t h0 _x34
  have h7 : ¬ p true 2 3 := fun t => c155 h h3 _x22 _x29 t _x34 h4
  have h8 : ¬ p true 0 3 := fun t => c21480 h t h7 _x29 h6 _x34 _x40 _x38 _x32 _x25
  have h9 : p true 3 6 := Classical.byContradiction (fun t => c1694 h h8 h7 h2 t h5 h1 _x40 h6)
  have h10 : ¬ p true 2 6 := fun t => c163 h _x25 _x22 _x29 h9 t _x34
  have h11 : ¬ p true 0 2 := fun t => c165 h t _x22 _x29 h9 h4 _x34
  have h12 : ¬ p true 1 2 := fun t => c255 h h3 _x25 _x34 t _x29 h9
  exact c11167 h _x40 h6 h7 h11 h10 h9 _x25 h4 _x22 h12 _x29
theorem c21482 (_x22 : p true 0 1) (_x25 : p true 0 4) (_x12 : p false 2 3) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h1 : ¬ p false 2 5 := fun t => c21342 h t
  have h2 : ¬ p false 0 6 := fun t => c21125 h t
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c21343 h t)
  have h4 : p true 4 6 := Classical.byContradiction (fun t => c21442 h t)
  have h5 : p true 1 6 := Classical.byContradiction (fun t => c21464 h t _x22 _x25 _x12)
  have h6 : ¬ p true 3 5 := fun t => c21468 h t _x22 _x25 _x12
  have h7 : ¬ p true 4 5 := fun t => c21471 h t _x22 _x25 _x12
  have h8 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h7)
  have h9 : p true 2 4 := Classical.byContradiction (fun t => c21478 h t _x22 _x25 _x12)
  have h10 : ¬ p true 5 6 := fun t => c427 h _x25 _x22 h5 t h3 h9
  have h11 : ¬ p true 0 5 := fun t => c423 h t _x22 h5 h4 h9 h3
  have h12 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h10)
  have h13 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h11)
  have h14 : ¬ p false 0 1 := fun t => c18939 h _x12 h0 h13 h8 t
  have h15 : ¬ p true 1 3 := fun t => c21481 h t h9 h7 h6 h5 _x22 _x25
  have h16 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h15)
  have h17 : p false 2 6 := Classical.byContradiction (fun t => c17286 h h1 t h2 h16 h14)
  exact c18989 h h12 h0 h8 h17 h16
theorem c21483 (_x19 : p false 4 5) (_x21 : p false 5 6) (_x32 : p true 1 6) (_x34 : p true 2 4) (_x25 : p true 0 4) (_x12 : p false 2 3) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h3 : p true 4 6 := Classical.byContradiction (fun t => c21442 h t)
  have h4 : p true 2 5 := Classical.byContradiction (fun t => c21343 h t)
  have h5 : ¬ p true 3 4 := fun t => c20878 h t
  have h6 : ¬ p true 1 5 := fun t => c19482 h t
  have h7 : ¬ p true 0 1 := fun t => c21482 h t _x25 _x12
  have h8 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h7)
  have h9 : ¬ p false 0 2 := fun t => c68 h t h8 h0 _x19 h1 _x12
  have h10 : ¬ p false 0 5 := fun t => c18939 h _x12 h1 t _x19 h8
  have h11 : p true 0 2 := Classical.byContradiction (fun t => c2 h h9 t)
  have h12 : p true 0 5 := Classical.byContradiction (fun t => c5 h h10 t)
  have h13 : ¬ p true 1 2 := fun t => c487 h h12 _x25 h3 _x32 t h4
  have h14 : ¬ p true 1 4 := fun t => c497 h h2 h12 h4 _x34 t _x32
  have h15 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h14)
  have h16 : ¬ p false 3 6 := fun t => c18895 h t _x21 h15 _x19 _x12
  have h17 : p true 3 6 := Classical.byContradiction (fun t => c18 h h16 t)
  have h18 : ¬ p true 3 5 := fun t => c649 h _x25 h11 h4 t h17 h3
  have h19 : ¬ p true 2 3 := fun t => c729 h h12 _x25 h3 h17 t h4
  have h20 : ¬ p true 0 3 := fun t => c703 h h12 t h17 h3 _x34 h4
  exact c1261 h h7 h13 h14 h6 h20 h19 h5 h18
theorem c21484 (_x24 : ¬ p true 0 3) (_x30 : ¬ p true 1 4) (_x26 : p true 0 5) (_x38 : ¬ p true 3 5) (_x28 : ¬ p true 1 2) (_x40 : p true 4 5) (_x34 : p true 2 4) (_x22 : ¬ p true 0 1) : False := by
  have h0 : ¬ p true 3 4 := fun t => c20878 h t
  have h1 : ¬ p true 1 5 := fun t => c19482 h t
  have h2 : p true 2 3 := Classical.byContradiction (fun t => c1261 h _x22 _x28 _x30 h1 _x24 t h0 _x38)
  exact c21139 h _x22 _x38 h2 _x30 _x40 _x26 _x34 _x24
theorem c21485 (_x26 : p true 0 5) (_x38 : ¬ p true 3 5) (_x40 : p true 4 5) (_x21 : p false 5 6) (_x32 : p true 1 6) (_x34 : p true 2 4) (_x22 : ¬ p true 0 1) (_x25 : p true 0 4) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h1 : p true 4 6 := Classical.byContradiction (fun t => c21442 h t)
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c21343 h t)
  have h4 : ¬ p true 3 4 := fun t => c20878 h t
  have h5 : ¬ p true 1 5 := fun t => c19482 h t
  have h6 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h7 : ¬ p true 1 2 := fun t => c485 h h2 _x25 _x40 h3 t _x32
  have h8 : ¬ p true 1 4 := fun t => c497 h h2 _x26 h3 _x34 t _x32
  have h9 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h8)
  have h10 : ¬ p false 2 6 := fun t => c18981 h _x21 h0 h6 t h9
  have h11 : p true 2 6 := Classical.byContradiction (fun t => c15 h h10 t)
  have h12 : p true 0 3 := Classical.byContradiction (fun t => c21484 h t h8 _x26 _x38 h7 _x40 _x34 _x22)
  have h13 : ¬ p true 3 6 := fun t => c701 h _x25 h12 t h11 h3 _x40
  have h14 : ¬ p true 2 3 := fun t => c675 h h2 h12 t h3 _x40 h1
  exact c1257 h _x22 h7 h8 h5 h14 h4 _x38 h13
theorem c21486 (_x38 : ¬ p true 3 5) (_x21 : p false 5 6) (_x32 : p true 1 6) (_x8 : p false 1 3) (_x34 : p true 2 4) (_x25 : p true 0 4) (_x12 : p false 2 3) : False := by
  have h0 : ¬ p true 3 4 := fun t => c20878 h t
  have h1 : ¬ p true 1 5 := fun t => c19482 h t
  have h2 : ¬ p false 2 5 := fun t => c21342 h t
  have h3 : ¬ p false 4 6 := fun t => c21441 h t
  have h4 : p true 2 5 := Classical.byContradiction (fun t => c21343 h t)
  have h5 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h6 : ¬ p false 4 5 := fun t => c21483 h t _x21 _x32 _x34 _x25 _x12
  have h7 : p true 4 5 := Classical.byContradiction (fun t => c19 h h6 t)
  have h8 : ¬ p true 1 2 := fun t => c485 h h5 _x25 h7 h4 t _x32
  have h9 : ¬ p true 0 1 := fun t => c21482 h t _x25 _x12
  have h10 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h9)
  have h11 : ¬ p true 0 5 := fun t => c21485 h t _x38 h7 _x21 _x32 _x34 h9 _x25
  have h12 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h11)
  have h13 : ¬ p false 3 6 := fun t => c18897 h t _x21 h10 _x12 h12
  have h14 : ¬ p false 2 6 := fun t => c276 h h12 h10 _x8 _x12 t _x21
  have h15 : p true 3 6 := Classical.byContradiction (fun t => c18 h h13 t)
  have h16 : ¬ p true 2 3 := fun t => c723 h h5 _x25 h7 h4 t h15
  have h17 : ¬ p true 0 3 := fun t => c21454 h t _x34 h15 _x38 h8 h7 _x25
  have h18 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h17)
  have h19 : p true 1 4 := Classical.byContradiction (fun t => c1261 h h9 h8 t h1 h17 h16 h0 _x38)
  have h20 : ¬ p false 0 2 := fun t => c5002 h h13 h3 h2 h14 h18 t h10
  have h21 : ¬ p true 0 2 := fun t => c455 h h5 t h4 h7 h19 _x32
  exact c2 h h20 h21
theorem c21487 (_x21 : p false 5 6) (_x32 : p true 1 6) (_x8 : p false 1 3) (_x34 : p true 2 4) (_x25 : p true 0 4) (_x12 : p false 2 3) : False := by
  have h0 : p true 4 6 := Classical.byContradiction (fun t => c21442 h t)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c21343 h t)
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h4 : ¬ p true 0 1 := fun t => c21482 h t _x25 _x12
  have h5 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h4)
  have h6 : ¬ p false 4 5 := fun t => c21483 h t _x21 _x32 _x34 _x25 _x12
  have h7 : p true 4 5 := Classical.byContradiction (fun t => c19 h h6 t)
  have h8 : p true 3 5 := Classical.byContradiction (fun t => c21486 h t _x21 _x32 _x8 _x34 _x25 _x12)
  have h9 : ¬ p true 3 6 := fun t => c711 h h3 _x25 _x34 h2 h8 t
  have h10 : ¬ p true 0 3 := fun t => c691 h h3 t h8 h2 _x34 h0
  have h11 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h9)
  have h12 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h10)
  have h13 : ¬ p false 0 2 := fun t => c296 h t h5 h1 _x21 h11 _x12
  have h14 : ¬ p false 0 5 := fun t => c18897 h h11 _x21 h5 _x12 t
  have h15 : ¬ p false 2 6 := fun t => c294 h h12 h5 h1 _x21 t _x12
  have h16 : p true 0 2 := Classical.byContradiction (fun t => c2 h h13 t)
  have h17 : p true 0 5 := Classical.byContradiction (fun t => c5 h h14 t)
  have h18 : p true 2 6 := Classical.byContradiction (fun t => c15 h h15 t)
  have h19 : ¬ p true 1 4 := fun t => c455 h h3 h16 h2 h7 t _x32
  exact c21347 h h4 _x25 h9 h17 h19 h16 h18 _x34 h7 h10
theorem c21488 (_x38 : p true 3 5) (_x40 : p true 4 5) (_x42 : p true 5 6) (_x32 : p true 1 6) (_x8 : p false 1 3) (_x34 : p true 2 4) (_x22 : ¬ p true 0 1) (_x25 : p true 0 4) : False := by
  have h0 : p true 4 6 := Classical.byContradiction (fun t => c21442 h t)
  have h1 : ¬ p true 3 4 := fun t => c20878 h t
  have h2 : ¬ p true 1 5 := fun t => c19482 h t
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c21343 h t)
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h5 : ¬ p false 4 6 := fun t => c21441 h t
  have h6 : ¬ p false 2 5 := fun t => c21342 h t
  have h7 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h8 : ¬ p true 1 2 := fun t => c485 h h4 _x25 _x40 h3 t _x32
  have h9 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h10 : ¬ p true 3 6 := fun t => c711 h h4 _x25 _x34 h3 _x38 t
  have h11 : ¬ p true 0 3 := fun t => c691 h h4 t _x38 h3 _x34 h0
  have h12 : ¬ p true 2 3 := fun t => c707 h h4 _x25 _x34 t _x38 _x42
  have h13 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h10)
  have h14 : p true 1 4 := Classical.byContradiction (fun t => c1260 h _x22 h8 t h2 h11 h12 h1 h10)
  have h15 : ¬ p true 0 2 := fun t => c455 h h4 t h3 _x40 h14 _x32
  have h16 : ¬ p true 0 5 := fun t => c497 h h4 t h3 _x34 h14 _x32
  have h17 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h15)
  have h18 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h16)
  have h19 : p false 2 6 := Classical.byContradiction (fun t => c12544 h _x38 h6 t _x25 h17 h9 h5)
  exact c342 h h18 h17 h19 h13 _x8 h7
theorem c21489 (_x2 : p false 0 2) (_x3 : p false 0 3) (_x5 : p false 0 5) (_x17 : p false 3 5) (_x8 : p false 1 3) (_x1 : p false 0 1) (_x12 : p false 2 3) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : ¬ p false 2 5 := fun t => c21342 h t
  have h3 : ¬ p false 2 4 := fun t => c18931 h h0 _x1 _x17 t _x5
  have h4 : ¬ p false 4 5 := fun t => c18939 h _x12 h0 _x5 t _x1
  have h5 : ¬ p false 1 4 := fun t => c86 h _x5 _x2 _x12 h0 t h1
  exact c20096 h h3 h5 _x3 h4 _x8 _x2 _x1 _x12 _x17 _x5 h2
theorem c21490 (_x24 : ¬ p true 0 3) (_x5 : p false 0 5) (_x40 : p true 4 5) (_x32 : p true 1 6) (_x8 : p false 1 3) (_x34 : p true 2 4) (_x25 : p true 0 4) (_x12 : p false 2 3) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c21343 h t)
  have h2 : ¬ p true 3 4 := fun t => c20878 h t
  have h3 : ¬ p true 1 5 := fun t => c19482 h t
  have h4 : ¬ p true 0 1 := fun t => c21482 h t _x25 _x12
  have h5 : ¬ p false 5 6 := fun t => c21487 h t _x32 _x8 _x34 _x25 _x12
  have h6 : p true 5 6 := Classical.byContradiction (fun t => c21 h h5 t)
  have h7 : ¬ p true 3 5 := fun t => c21488 h t _x40 h6 _x32 _x8 _x34 h4 _x25
  have h8 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h7)
  have h9 : ¬ p true 1 2 := fun t => c485 h h0 _x25 _x40 h1 t _x32
  have h10 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h4)
  have h11 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h12 : ¬ p false 0 2 := fun t => c21489 h t h11 _x5 h8 _x8 h10 _x12
  have h13 : p true 0 2 := Classical.byContradiction (fun t => c2 h h12 t)
  have h14 : p true 2 3 := Classical.byContradiction (fun t => c21064 h _x32 h7 t _x25 h13 h6 _x40 _x24 _x34 h1)
  have h15 : ¬ p true 1 4 := fun t => c455 h h0 h13 h1 _x40 t _x32
  have h16 : ¬ p true 3 6 := fun t => c723 h h0 _x25 _x40 h1 h14 t
  exact c1258 h h4 h9 h15 h3 _x24 h2 h7 h16
theorem c21491 (_x5 : p false 0 5) (_x40 : p true 4 5) (_x32 : p true 1 6) (_x8 : p false 1 3) (_x34 : p true 2 4) (_x25 : p true 0 4) (_x12 : p false 2 3) : False := by
  have h0 : p true 4 6 := Classical.byContradiction (fun t => c21442 h t)
  have h1 : ¬ p true 3 4 := fun t => c20878 h t
  have h2 : ¬ p true 1 5 := fun t => c19482 h t
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c21343 h t)
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h5 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h6 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h7 : ¬ p false 0 6 := fun t => c21125 h t
  have h8 : ¬ p true 0 1 := fun t => c21482 h t _x25 _x12
  have h9 : ¬ p false 5 6 := fun t => c21487 h t _x32 _x8 _x34 _x25 _x12
  have h10 : p true 5 6 := Classical.byContradiction (fun t => c21 h h9 t)
  have h11 : ¬ p true 3 5 := fun t => c21488 h t _x40 h10 _x32 _x8 _x34 h8 _x25
  have h12 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h11)
  have h13 : ¬ p true 1 2 := fun t => c485 h h4 _x25 _x40 h3 t _x32
  have h14 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h8)
  have h15 : ¬ p false 0 4 := fun t => c18927 h h6 h5 _x12 _x5 t
  have h16 : ¬ p false 4 5 := fun t => c18939 h _x12 h5 _x5 t h14
  have h17 : ¬ p false 2 4 := fun t => c18931 h h5 h14 h12 t _x5
  have h18 : p true 0 3 := Classical.byContradiction (fun t => c21490 h t _x5 _x40 _x32 _x8 _x34 _x25 _x12)
  have h19 : ¬ p true 2 3 := fun t => c675 h h4 h18 t h3 _x40 h0
  have h20 : ¬ p true 3 6 := fun t => c705 h _x25 h18 t h10 h3 _x34
  have h21 : p true 1 4 := Classical.byContradiction (fun t => c1257 h h8 h13 t h2 h19 h1 h11 h20)
  have h22 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h20)
  have h23 : ¬ p true 0 2 := fun t => c455 h h4 t h3 _x40 h21 _x32
  have h24 : ¬ p false 2 6 := fun t => c18908 h h22 t h12 _x5 h14
  have h25 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h23)
  have h26 : ¬ p false 1 4 := fun t => c86 h _x5 h25 _x12 h5 t h6
  have h27 : ¬ p false 1 6 := fun t => c18937 h h12 h22 h25 t _x5
  exact c1830 h h15 h26 h17 h16 h7 h27 h24 h9
theorem c21492 (_x40 : p true 4 5) (_x32 : p true 1 6) (_x8 : p false 1 3) (_x34 : p true 2 4) (_x25 : p true 0 4) (_x12 : p false 2 3) : False := by
  have h0 : p true 4 6 := Classical.byContradiction (fun t => c21442 h t)
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c21343 h t)
  have h3 : ¬ p true 3 4 := fun t => c20878 h t
  have h4 : ¬ p true 1 5 := fun t => c19482 h t
  have h5 : ¬ p false 5 6 := fun t => c21487 h t _x32 _x8 _x34 _x25 _x12
  have h6 : p true 5 6 := Classical.byContradiction (fun t => c21 h h5 t)
  have h7 : ¬ p true 0 1 := fun t => c21482 h t _x25 _x12
  have h8 : ¬ p true 1 2 := fun t => c485 h h1 _x25 _x40 h2 t _x32
  have h9 : ¬ p true 3 5 := fun t => c21488 h t _x40 h6 _x32 _x8 _x34 h7 _x25
  have h10 : ¬ p false 0 5 := fun t => c21491 h t _x40 _x32 _x8 _x34 _x25 _x12
  have h11 : p true 0 5 := Classical.byContradiction (fun t => c5 h h10 t)
  have h12 : ¬ p true 1 4 := fun t => c497 h h1 h11 h2 _x34 t _x32
  have h13 : p true 0 3 := Classical.byContradiction (fun t => c21484 h t h12 h11 h9 h8 _x40 _x34 h7)
  have h14 : ¬ p true 2 3 := fun t => c675 h h1 h13 t h2 _x40 h0
  have h15 : ¬ p true 3 6 := fun t => c705 h _x25 h13 t h6 h2 _x34
  exact c1257 h h7 h8 h12 h4 h14 h3 h9 h15
theorem c21493 (_x24 : p true 0 3) (_x38 : ¬ p true 3 5) (_x28 : ¬ p true 1 2) (_x30 : ¬ p true 1 4) (_x26 : p true 0 5) (_x42 : p true 5 6) (_x34 : p true 2 4) (_x22 : ¬ p true 0 1) (_x25 : p true 0 4) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c21343 h t)
  have h1 : p true 4 6 := Classical.byContradiction (fun t => c21442 h t)
  have h2 : ¬ p true 3 4 := fun t => c20878 h t
  have h3 : ¬ p true 1 5 := fun t => c19482 h t
  have h4 : ¬ p true 3 6 := fun t => c705 h _x25 _x24 t _x42 h0 _x34
  have h5 : ¬ p true 2 3 := fun t => c673 h _x26 _x24 t _x34 h1 _x42
  exact c1257 h _x22 _x28 _x30 h3 h5 h2 _x38 h4
theorem c21494 (_x38 : ¬ p true 3 5) (_x28 : ¬ p true 1 2) (_x25 : p true 0 4) (_x30 : ¬ p true 1 4) (_x26 : p true 0 5) (_x42 : p true 5 6) (_x34 : p true 2 4) (_x22 : ¬ p true 0 1) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c21343 h t)
  have h1 : p true 4 6 := Classical.byContradiction (fun t => c21442 h t)
  have h2 : ¬ p true 1 5 := fun t => c19482 h t
  have h3 : ¬ p true 3 4 := fun t => c20878 h t
  have h4 : ¬ p true 0 3 := fun t => c21493 h t _x38 _x28 _x30 _x26 _x42 _x34 _x22 _x25
  have h5 : p true 2 3 := Classical.byContradiction (fun t => c1261 h _x22 _x28 _x30 h2 h4 t h3 _x38)
  have h6 : p true 3 6 := Classical.byContradiction (fun t => c1258 h _x22 _x28 _x30 h2 h4 h3 _x38 t)
  exact c729 h _x26 _x25 h1 h6 h5 h0
theorem c21495 (_x28 : ¬ p true 1 2) (_x30 : ¬ p true 1 4) (_x25 : p true 0 4) (_x22 : ¬ p true 0 1) (_x26 : p true 0 5) (_x42 : p true 5 6) (_x34 : p true 2 4) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : ¬ p true 3 4 := fun t => c20878 h t
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h3 : p true 4 6 := Classical.byContradiction (fun t => c21442 h t)
  have h4 : p true 2 5 := Classical.byContradiction (fun t => c21343 h t)
  have h5 : p true 3 5 := Classical.byContradiction (fun t => c21494 h t _x28 _x25 _x30 _x26 _x42 _x34 _x22)
  have h6 : ¬ p true 3 6 := fun t => c711 h h2 _x25 _x34 h4 h5 t
  have h7 : ¬ p true 0 3 := fun t => c691 h h2 t h5 h4 _x34 h3
  have h8 : ¬ p true 2 3 := fun t => c707 h h2 _x25 _x34 t h5 _x42
  exact c1260 h _x22 _x28 _x30 h0 h7 h8 h1 h6
theorem c21496 (_x32 : p true 1 6) (_x8 : p false 1 3) (_x34 : p true 2 4) (_x25 : p true 0 4) (_x12 : p false 2 3) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h2 : ¬ p true 0 1 := fun t => c21482 h t _x25 _x12
  have h3 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h2)
  have h4 : ¬ p false 5 6 := fun t => c21487 h t _x32 _x8 _x34 _x25 _x12
  have h5 : p true 5 6 := Classical.byContradiction (fun t => c21 h h4 t)
  have h6 : ¬ p true 4 5 := fun t => c21492 h t _x32 _x8 _x34 _x25 _x12
  have h7 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h6)
  have h8 : ¬ p false 0 2 := fun t => c68 h t h3 h0 h7 h1 _x12
  have h9 : ¬ p false 0 5 := fun t => c18939 h _x12 h1 t h7 h3
  have h10 : p true 0 2 := Classical.byContradiction (fun t => c2 h h8 t)
  have h11 : p true 0 5 := Classical.byContradiction (fun t => c5 h h9 t)
  have h12 : ¬ p true 1 4 := fun t => c445 h h11 h10 _x34 t _x32 h5
  have h13 : ¬ p true 1 2 := fun t => c477 h h11 _x25 _x34 t _x32 h5
  exact c21495 h h13 h12 _x25 h2 h11 h5 _x34
theorem c21498 (_x15 : p false 2 6) (_x28 : p true 1 2) (_x42 : p true 5 6) (_x26 : p true 0 5) (_x29 : ¬ p true 1 3) (_x32 : ¬ p true 1 6) (_x34 : p true 2 4) (_x25 : p true 0 4) (_x12 : p false 2 3) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : ¬ p true 3 4 := fun t => c20878 h t
  have h3 : p true 4 6 := Classical.byContradiction (fun t => c21442 h t)
  have h4 : p true 2 5 := Classical.byContradiction (fun t => c21343 h t)
  have h5 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h6 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h7 : ¬ p true 0 1 := fun t => c21482 h t _x25 _x12
  have h8 : ¬ p true 0 3 := fun t => c13854 h h3 t _x42 h1 h7 _x26 _x32 _x15 h5 h2 _x29 _x28
  have h9 : ¬ p false 4 5 := fun t => c860 h h6 h1 t h0 _x12 _x15
  have h10 : ¬ p true 4 5 := fun t => c14304 h t h4 h7 h8 h3 _x34 _x25 _x42 h5 h2 _x28
  exact c19 h h9 h10
theorem c21499 (_x42 : p true 5 6) (_x30 : ¬ p true 1 4) (_x26 : p true 0 5) (_x29 : ¬ p true 1 3) (_x32 : ¬ p true 1 6) (_x34 : p true 2 4) (_x25 : p true 0 4) (_x12 : p false 2 3) : False := by
  have h0 : ¬ p false 2 5 := fun t => c21342 h t
  have h1 : ¬ p false 4 6 := fun t => c21441 h t
  have h2 : p true 4 6 := Classical.byContradiction (fun t => c21442 h t)
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c21343 h t)
  have h4 : ¬ p true 3 4 := fun t => c20878 h t
  have h5 : ¬ p true 1 5 := fun t => c19482 h t
  have h6 : ¬ p true 0 1 := fun t => c21482 h t _x25 _x12
  have h7 : p true 1 2 := Classical.byContradiction (fun t => c21495 h t _x30 _x25 h6 _x26 _x42 _x34)
  have h8 : ¬ p false 2 6 := fun t => c21498 h t h7 _x42 _x26 _x29 _x32 _x34 _x25 _x12
  have h9 : p true 2 6 := Classical.byContradiction (fun t => c15 h h8 t)
  have h10 : p true 0 3 := Classical.byContradiction (fun t => c14254 h h0 t h1 _x26 _x25 _x42 h8 h4 h7)
  have h11 : ¬ p true 3 5 := fun t => c693 h _x25 h10 t h3 h9 h2
  have h12 : ¬ p true 3 6 := fun t => c705 h _x25 h10 t _x42 h3 _x34
  exact c12616 h h12 h11 _x30 _x32 h6 h5 _x42 h3 h4 _x25 h2
theorem c21500 (_x24 : p true 0 3) (_x36 : p true 2 6) (_x40 : p true 4 5) (_x30 : ¬ p true 1 4) (_x26 : p true 0 5) (_x32 : ¬ p true 1 6) (_x34 : p true 2 4) (_x22 : ¬ p true 0 1) (_x25 : p true 0 4) : False := by
  have h0 : p true 4 6 := Classical.byContradiction (fun t => c21442 h t)
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c21343 h t)
  have h3 : ¬ p true 3 4 := fun t => c20878 h t
  have h4 : ¬ p true 1 5 := fun t => c19482 h t
  have h5 : ¬ p true 3 5 := fun t => c693 h _x25 _x24 t h2 _x36 h0
  have h6 : ¬ p true 3 6 := fun t => c703 h _x26 _x24 t h0 _x34 h2
  have h7 : ¬ p true 2 3 := fun t => c675 h h1 _x24 t h2 _x40 h0
  exact c1242 h _x22 _x30 h4 _x32 h7 h3 h5 h6
theorem c21501 (_x24 : ¬ p true 0 3) (_x30 : ¬ p true 1 4) (_x34 : p true 2 4) (_x32 : ¬ p true 1 6) (_x25 : p true 0 4) (_x36 : p true 2 6) (_x22 : ¬ p true 0 1) (_x26 : p true 0 5) (_x40 : p true 4 5) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c21343 h t)
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h2 : ¬ p true 1 5 := fun t => c19482 h t
  have h3 : p true 4 6 := Classical.byContradiction (fun t => c21442 h t)
  have h4 : ¬ p true 3 4 := fun t => c20878 h t
  have h5 : ¬ p true 1 2 := fun t => c14264 h _x40 _x22 h0 _x24 h2 _x32 _x34 _x30 _x26 _x25 _x36 h1 h4 t
  have h6 : p true 3 6 := Classical.byContradiction (fun t => c8147 h _x24 _x30 _x32 h4 _x22 h5 _x36 t _x25 h3 _x26)
  exact c17243 h h6 _x26 _x34 _x24 h5 _x30 _x32 _x40 h2 h0 _x36 h1 _x25
theorem c21502 (_x36 : p true 2 6) (_x40 : p true 4 5) (_x25 : p true 0 4) (_x30 : ¬ p true 1 4) (_x26 : p true 0 5) (_x32 : ¬ p true 1 6) (_x34 : p true 2 4) (_x22 : ¬ p true 0 1) : False := by
  have h0 : ¬ p true 0 3 := fun t => c21500 h t _x36 _x40 _x30 _x26 _x32 _x34 _x22 _x25
  exact c21501 h h0 _x30 _x34 _x32 _x25 _x36 _x22 _x26 _x40
theorem c21503 (_x30 : ¬ p true 1 4) (_x26 : p true 0 5) (_x29 : ¬ p true 1 3) (_x32 : ¬ p true 1 6) (_x34 : p true 2 4) (_x25 : p true 0 4) (_x12 : p false 2 3) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h2 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h3 : ¬ p true 0 1 := fun t => c21482 h t _x25 _x12
  have h4 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h5 : ¬ p true 5 6 := fun t => c21499 h t _x30 _x26 _x29 _x32 _x34 _x25 _x12
  have h6 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h5)
  have h7 : ¬ p false 4 5 := fun t => c18986 h _x12 h6 h2 h1 t
  have h8 : ¬ p false 2 6 := fun t => c836 h h0 h4 h1 _x12 t h6
  have h9 : p true 4 5 := Classical.byContradiction (fun t => c19 h h7 t)
  have h10 : p true 2 6 := Classical.byContradiction (fun t => c15 h h8 t)
  exact c21502 h h10 h9 _x25 _x30 _x26 _x32 _x34 h3
theorem c21504 (_x24 : ¬ p true 0 3) (_x40 : p true 4 5) (_x36 : p true 2 6) (_x28 : ¬ p true 1 2) (_x26 : p true 0 5) (_x32 : ¬ p true 1 6) (_x34 : p true 2 4) (_x22 : ¬ p true 0 1) (_x25 : p true 0 4) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c21343 h t)
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h2 : ¬ p true 3 4 := fun t => c20878 h t
  have h3 : ¬ p true 1 5 := fun t => c19482 h t
  have h4 : p true 2 3 := Classical.byContradiction (fun t => c21137 h t _x28 _x32 _x22 _x25 _x26 _x36 _x34 _x24)
  have h5 : ¬ p true 3 6 := fun t => c723 h h1 _x25 _x40 h0 h4 t
  have h6 : ¬ p true 3 5 := fun t => c725 h h1 _x25 _x40 t h4 _x36
  exact c1248 h _x22 _x28 h3 _x32 _x24 h2 h6 h5
theorem c21505 (_x40 : p true 4 5) (_x36 : p true 2 6) (_x25 : p true 0 4) (_x28 : ¬ p true 1 2) (_x26 : p true 0 5) (_x32 : ¬ p true 1 6) (_x34 : p true 2 4) (_x22 : ¬ p true 0 1) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : ¬ p true 3 4 := fun t => c20878 h t
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c21343 h t)
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h4 : p true 4 6 := Classical.byContradiction (fun t => c21442 h t)
  have h5 : p true 0 3 := Classical.byContradiction (fun t => c21504 h t _x40 _x36 _x28 _x26 _x32 _x34 _x22 _x25)
  have h6 : ¬ p true 3 5 := fun t => c693 h _x25 h5 t h2 _x36 h4
  have h7 : ¬ p true 3 6 := fun t => c703 h _x26 h5 t h4 _x34 h2
  have h8 : ¬ p true 2 3 := fun t => c675 h h3 h5 t h2 _x40 h4
  exact c1247 h _x22 _x28 h0 _x32 h8 h1 h6 h7
theorem c21506 (_x24 : p true 0 3) (_x42 : p true 5 6) (_x36 : p true 2 6) (_x28 : ¬ p true 1 2) (_x26 : p true 0 5) (_x32 : ¬ p true 1 6) (_x34 : p true 2 4) (_x22 : ¬ p true 0 1) (_x25 : p true 0 4) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c21343 h t)
  have h1 : p true 4 6 := Classical.byContradiction (fun t => c21442 h t)
  have h2 : ¬ p true 3 4 := fun t => c20878 h t
  have h3 : ¬ p true 1 5 := fun t => c19482 h t
  have h4 : ¬ p true 3 5 := fun t => c693 h _x25 _x24 t h0 _x36 h1
  have h5 : ¬ p true 3 6 := fun t => c705 h _x25 _x24 t _x42 h0 _x34
  have h6 : ¬ p true 2 3 := fun t => c673 h _x26 _x24 t _x34 h1 _x42
  exact c1247 h _x22 _x28 h3 _x32 h6 h2 h4 h5
theorem c21507 (_x36 : p true 2 6) (_x28 : ¬ p true 1 2) (_x26 : p true 0 5) (_x32 : ¬ p true 1 6) (_x34 : p true 2 4) (_x25 : p true 0 4) (_x12 : p false 2 3) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c21343 h t)
  have h2 : p true 4 6 := Classical.byContradiction (fun t => c21442 h t)
  have h3 : ¬ p true 3 4 := fun t => c20878 h t
  have h4 : ¬ p true 1 5 := fun t => c19482 h t
  have h5 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h6 : ¬ p true 0 1 := fun t => c21482 h t _x25 _x12
  have h7 : ¬ p true 4 5 := fun t => c21505 h t _x36 _x25 _x28 _x26 _x32 _x34 h6
  have h8 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h7)
  have h9 : ¬ p false 5 6 := fun t => c18986 h _x12 t h5 h0 h8
  have h10 : p true 5 6 := Classical.byContradiction (fun t => c21 h h9 t)
  have h11 : ¬ p true 0 3 := fun t => c21506 h t h10 _x36 _x28 _x26 _x32 _x34 h6 _x25
  have h12 : p true 2 3 := Classical.byContradiction (fun t => c21137 h t _x28 _x32 h6 _x25 _x26 _x36 _x34 h11)
  have h13 : ¬ p true 3 6 := fun t => c729 h _x26 _x25 h2 t h12 h1
  have h14 : ¬ p true 3 5 := fun t => c21423 h h2 h8 _x25 h10 h12 t
  exact c1248 h h6 _x28 h4 _x32 h11 h3 h14 h13
theorem c21508 (_x39 : ¬ p true 3 6) (_x42 : p true 5 6) (_x24 : ¬ p true 0 3) (_x28 : ¬ p true 1 2) (_x32 : ¬ p true 1 6) (_x34 : p true 2 4) (_x22 : ¬ p true 0 1) (_x25 : p true 0 4) : False := by
  have h0 : ¬ p true 3 4 := fun t => c20878 h t
  have h1 : ¬ p true 1 5 := fun t => c19482 h t
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h3 : p true 2 3 := Classical.byContradiction (fun t => c1250 h _x22 _x28 h1 _x32 _x24 t h0 _x39)
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c1248 h _x22 _x28 h1 _x32 _x24 h0 t _x39)
  exact c707 h h2 _x25 _x34 h3 h4 _x42
theorem c21509 (_x24 : ¬ p true 0 3) (_x15 : p false 2 6) (_x28 : ¬ p true 1 2) (_x32 : ¬ p true 1 6) (_x34 : p true 2 4) (_x25 : p true 0 4) (_x12 : p false 2 3) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c21343 h t)
  have h4 : ¬ p true 3 4 := fun t => c20878 h t
  have h5 : ¬ p true 1 5 := fun t => c19482 h t
  have h6 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h7 : ¬ p false 4 5 := fun t => c860 h h6 h1 t h0 _x12 _x15
  have h8 : p true 4 5 := Classical.byContradiction (fun t => c19 h h7 t)
  have h9 : ¬ p true 0 1 := fun t => c21482 h t _x25 _x12
  have h10 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h9)
  have h11 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h12 : ¬ p false 5 6 := fun t => c294 h h11 h10 h1 t _x15 _x12
  have h13 : p true 5 6 := Classical.byContradiction (fun t => c21 h h12 t)
  have h14 : p true 3 6 := Classical.byContradiction (fun t => c21508 h t h13 _x24 _x28 _x32 _x34 h9 _x25)
  have h15 : ¬ p true 3 5 := fun t => c711 h h2 _x25 _x34 h3 t h14
  have h16 : ¬ p true 2 3 := fun t => c723 h h2 _x25 h8 h3 t h14
  exact c1251 h h9 _x28 h5 _x32 _x24 h16 h4 h15
theorem c21510 (_x26 : p true 0 5) (_x29 : ¬ p true 1 3) (_x32 : ¬ p true 1 6) (_x34 : p true 2 4) (_x25 : p true 0 4) (_x12 : p false 2 3) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : p true 4 6 := Classical.byContradiction (fun t => c21442 h t)
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h4 : p true 2 5 := Classical.byContradiction (fun t => c21343 h t)
  have h5 : ¬ p true 3 4 := fun t => c20878 h t
  have h6 : ¬ p true 1 5 := fun t => c19482 h t
  have h7 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h8 : ¬ p true 0 1 := fun t => c21482 h t _x25 _x12
  have h9 : p true 1 4 := Classical.byContradiction (fun t => c21503 h t _x26 _x29 _x32 _x34 _x25 _x12)
  have h10 : ¬ p true 1 2 := fun t => c495 h h3 _x26 h4 t h9 h2
  have h11 : ¬ p true 2 6 := fun t => c21507 h t h10 _x26 _x32 _x34 _x25 _x12
  have h12 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h11)
  have h13 : ¬ p false 4 5 := fun t => c860 h h7 h1 t h0 _x12 h12
  have h14 : p true 4 5 := Classical.byContradiction (fun t => c19 h h13 t)
  have h15 : p true 0 3 := Classical.byContradiction (fun t => c21509 h t h12 h10 _x32 _x34 _x25 _x12)
  have h16 : ¬ p true 3 5 := fun t => c691 h h3 h15 t h4 _x34 h2
  have h17 : ¬ p true 3 6 := fun t => c703 h _x26 h15 t h2 _x34 h4
  have h18 : ¬ p true 2 3 := fun t => c675 h h3 h15 t h4 h14 h2
  exact c1247 h h8 h10 h6 _x32 h18 h5 h16 h17
theorem c21511 (_x24 : p true 0 3) (_x30 : p true 1 4) (_x5 : p false 0 5) (_x32 : ¬ p true 1 6) (_x34 : p true 2 4) (_x25 : p true 0 4) (_x12 : p false 2 3) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h1 : p true 4 6 := Classical.byContradiction (fun t => c21442 h t)
  have h2 : ¬ p true 3 4 := fun t => c20878 h t
  have h3 : ¬ p true 1 5 := fun t => c19482 h t
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h5 : p true 2 5 := Classical.byContradiction (fun t => c21343 h t)
  have h6 : ¬ p true 0 1 := fun t => c21482 h t _x25 _x12
  have h7 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h6)
  have h8 : ¬ p false 4 5 := fun t => c18939 h _x12 h0 _x5 t h7
  have h9 : p true 4 5 := Classical.byContradiction (fun t => c19 h h8 t)
  have h10 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h11 : ¬ p true 3 5 := fun t => c691 h h4 _x24 t h5 _x34 h1
  have h12 : ¬ p true 2 3 := fun t => c675 h h4 _x24 t h5 h9 h1
  have h13 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h11)
  have h14 : ¬ p false 2 6 := fun t => c298 h _x5 h7 h10 t _x12 h13
  have h15 : p true 2 6 := Classical.byContradiction (fun t => c15 h h14 t)
  have h16 : ¬ p true 3 6 := fun t => c701 h _x25 _x24 t h15 h5 h9
  have h17 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h16)
  have h18 : p true 1 2 := Classical.byContradiction (fun t => c1247 h h6 t h3 _x32 h12 h2 h11 h16)
  have h19 : ¬ p false 5 6 := fun t => c18897 h h17 t h7 _x12 _x5
  have h20 : ¬ p true 5 6 := fun t => c467 h h4 _x25 _x30 h18 h5 t
  exact c21 h h19 h20
theorem c21512 (_x30 : p true 1 4) (_x5 : p false 0 5) (_x32 : ¬ p true 1 6) (_x34 : p true 2 4) (_x25 : p true 0 4) (_x12 : p false 2 3) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c21343 h t)
  have h3 : ¬ p true 3 4 := fun t => c20878 h t
  have h4 : ¬ p true 1 5 := fun t => c19482 h t
  have h5 : ¬ p true 0 1 := fun t => c21482 h t _x25 _x12
  have h6 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h5)
  have h7 : ¬ p false 4 5 := fun t => c18939 h _x12 h0 _x5 t h6
  have h8 : p true 4 5 := Classical.byContradiction (fun t => c19 h h7 t)
  have h9 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h10 : ¬ p true 0 3 := fun t => c21511 h t _x30 _x5 _x32 _x34 _x25 _x12
  have h11 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h10)
  have h12 : ¬ p false 5 6 := fun t => c18920 h t h11 h9 _x12 _x5
  have h13 : p true 5 6 := Classical.byContradiction (fun t => c21 h h12 t)
  have h14 : ¬ p true 1 2 := fun t => c467 h h1 _x25 _x30 t h2 h13
  have h15 : p true 3 6 := Classical.byContradiction (fun t => c21508 h t h13 h10 h14 _x32 _x34 h5 _x25)
  have h16 : ¬ p true 3 5 := fun t => c711 h h1 _x25 _x34 h2 t h15
  have h17 : ¬ p true 2 3 := fun t => c723 h h1 _x25 h8 h2 t h15
  exact c1251 h h5 h14 h4 _x32 h10 h17 h3 h16
theorem c21513 (_x24 : ¬ p true 0 3) (_x5 : p false 0 5) (_x32 : ¬ p true 1 6) (_x34 : p true 2 4) (_x25 : p true 0 4) (_x12 : p false 2 3) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 3 4 := fun t => c20878 h t
  have h2 : p true 4 6 := Classical.byContradiction (fun t => c21442 h t)
  have h3 : ¬ p true 1 5 := fun t => c19482 h t
  have h4 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h5 : p true 2 5 := Classical.byContradiction (fun t => c21343 h t)
  have h6 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h7 : ¬ p true 1 4 := fun t => c21512 h t _x5 _x32 _x34 _x25 _x12
  have h8 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h7)
  have h9 : ¬ p false 0 2 := fun t => c86 h _x5 t _x12 h4 h8 h0
  have h10 : p true 0 2 := Classical.byContradiction (fun t => c2 h h9 t)
  have h11 : ¬ p true 0 1 := fun t => c21482 h t _x25 _x12
  have h12 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h11)
  have h13 : ¬ p false 4 5 := fun t => c18939 h _x12 h4 _x5 t h12
  have h14 : p true 4 5 := Classical.byContradiction (fun t => c19 h h13 t)
  have h15 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h16 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h17 : ¬ p false 5 6 := fun t => c18920 h t h16 h15 _x12 _x5
  have h18 : ¬ p false 2 6 := fun t => c360 h _x5 h16 _x12 t h15 h0
  have h19 : p true 5 6 := Classical.byContradiction (fun t => c21 h h17 t)
  have h20 : p true 2 6 := Classical.byContradiction (fun t => c15 h h18 t)
  have h21 : ¬ p true 1 2 := fun t => c14304 h h14 h5 h11 _x24 h2 _x34 _x25 h19 h6 h1 t
  have h22 : ¬ p true 3 5 := fun t => c17347 h t _x24 _x32 h7 h21 h19 h3 h10 h14 h20 h6 _x25
  exact c18091 h _x24 h22 h7 h21 h11 h6 _x32 h10 _x25 h5 h4 h20 h14
theorem c21514 (_x5 : p false 0 5) (_x32 : ¬ p true 1 6) (_x34 : p true 2 4) (_x25 : p true 0 4) (_x12 : p false 2 3) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c21343 h t)
  have h4 : p true 4 6 := Classical.byContradiction (fun t => c21442 h t)
  have h5 : ¬ p true 3 4 := fun t => c20878 h t
  have h6 : ¬ p true 1 5 := fun t => c19482 h t
  have h7 : ¬ p true 0 1 := fun t => c21482 h t _x25 _x12
  have h8 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h7)
  have h9 : ¬ p false 4 5 := fun t => c18939 h _x12 h0 _x5 t h8
  have h10 : p true 4 5 := Classical.byContradiction (fun t => c19 h h9 t)
  have h11 : ¬ p true 1 4 := fun t => c21512 h t _x5 _x32 _x34 _x25 _x12
  have h12 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h11)
  have h13 : ¬ p false 0 2 := fun t => c86 h _x5 t _x12 h0 h12 h1
  have h14 : p true 0 2 := Classical.byContradiction (fun t => c2 h h13 t)
  have h15 : p true 0 3 := Classical.byContradiction (fun t => c21513 h t _x5 _x32 _x34 _x25 _x12)
  have h16 : ¬ p true 3 5 := fun t => c691 h h2 h15 t h3 _x34 h4
  have h17 : ¬ p true 2 3 := fun t => c675 h h2 h15 t h3 h10 h4
  have h18 : ¬ p true 3 6 := fun t => c653 h h15 h14 h3 h10 h4 t
  exact c1242 h h7 h11 h6 _x32 h17 h5 h16 h18
theorem c21515 (_x32 : ¬ p true 1 6) (_x34 : p true 2 4) (_x12 : p false 2 3) (_x25 : p true 0 4) : False := by
  have h0 : ¬ p false 0 5 := fun t => c21514 h t _x32 _x34 _x25 _x12
  have h1 : p true 0 5 := Classical.byContradiction (fun t => c5 h h0 t)
  have h2 : ¬ p true 1 3 := fun t => c10284 h h1 t
  exact c21510 h h1 h2 _x32 _x34 _x25 _x12
theorem c21516 (_x30 : ¬ p true 1 4) (_x28 : ¬ p true 1 2) (_x40 : p true 4 5) (_x33 : ¬ p true 2 3) (_x38 : ¬ p true 3 5) (_x34 : p true 2 4) (_x22 : ¬ p true 0 1) (_x25 : p true 0 4) : False := by
  have h0 : ¬ p true 3 4 := fun t => c20878 h t
  have h1 : ¬ p true 1 5 := fun t => c19482 h t
  have h2 : p true 0 3 := Classical.byContradiction (fun t => c1261 h _x22 _x28 _x30 h1 t _x33 h0 _x38)
  have h3 : p true 3 6 := Classical.byContradiction (fun t => c1257 h _x22 _x28 _x30 h1 _x33 h0 _x38 t)
  exact c21454 h h2 _x34 h3 _x38 _x28 _x40 _x25
theorem c21517 (_x24 : p true 0 3) (_x23 : ¬ p true 0 2) (_x40 : p true 4 5) (_x29 : p true 1 3) (_x32 : p true 1 6) (_x34 : p true 2 4) (_x25 : p true 0 4) : False := by
  have h0 : p true 4 6 := Classical.byContradiction (fun t => c21442 h t)
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c21343 h t)
  have h3 : ¬ p true 1 5 := fun t => c19482 h t
  have h4 : ¬ p true 1 2 := fun t => c485 h h1 _x25 _x40 h2 t _x32
  have h5 : ¬ p true 2 3 := fun t => c257 h h1 _x25 _x34 t _x29 _x32
  have h6 : ¬ p true 3 5 := fun t => c811 h _x32 _x29 t h2 _x34 h0
  have h7 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h8 : ¬ p true 2 6 := fun t => c233 h _x25 _x24 _x29 _x32 t _x34
  have h9 : ¬ p true 5 6 := fun t => c561 h _x25 _x24 _x29 _x32 t _x40
  exact c1555 h _x23 h4 h5 h8 h7 h3 h6 h9
theorem c21518 (_x21 : p false 5 6) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x5 : p false 0 5) (_x17 : p false 3 5) (_x1 : p false 0 1) (_x12 : p false 2 3) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : ¬ p false 1 4 := fun t => c86 h _x5 _x2 _x12 h0 t h1
  have h3 : ¬ p false 4 5 := fun t => c18939 h _x12 h0 _x5 t _x1
  have h4 : ¬ p false 0 4 := fun t => c18927 h h1 h0 _x12 _x5 t
  have h5 : ¬ p false 2 4 := fun t => c18931 h h0 _x1 _x17 t _x5
  have h6 : ¬ p false 2 6 := fun t => c294 h _x3 _x1 h1 _x21 t _x12
  exact c20094 h _x21 h5 h6 h2 h4 h3 _x2 _x1 _x12 _x17 _x5
theorem c21519 (_x34 : p true 2 4) (_x25 : p true 0 4) (_x12 : p false 2 3) : False := by
  have h0 : p true 4 6 := Classical.byContradiction (fun t => c21442 h t)
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c21343 h t)
  have h4 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h5 : ¬ p false 0 6 := fun t => c21125 h t
  have h6 : ¬ p true 0 1 := fun t => c21482 h t _x25 _x12
  have h7 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h6)
  have h8 : p true 1 6 := Classical.byContradiction (fun t => c21515 h t _x34 _x12 _x25)
  have h9 : ¬ p false 1 3 := fun t => c21496 h h8 t _x34 _x25 _x12
  have h10 : p true 1 3 := Classical.byContradiction (fun t => c8 h h9 t)
  have h11 : ¬ p true 0 5 := fun t => c10284 h t h10
  have h12 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t h5 h10)
  have h13 : ¬ p true 3 5 := fun t => c811 h h8 h10 t h3 _x34 h0
  have h14 : ¬ p true 2 3 := fun t => c257 h h1 _x25 _x34 t h10 h8
  have h15 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h11)
  have h16 : ¬ p false 2 4 := fun t => c18931 h h2 h7 h12 t h15
  have h17 : ¬ p false 0 4 := fun t => c18927 h h4 h2 _x12 h15 t
  have h18 : ¬ p false 4 5 := fun t => c18939 h _x12 h2 h15 t h7
  have h19 : p true 4 5 := Classical.byContradiction (fun t => c19 h h18 t)
  have h20 : ¬ p true 1 2 := fun t => c485 h h1 _x25 h19 h3 t h8
  have h21 : p true 1 4 := Classical.byContradiction (fun t => c21516 h t h20 h19 h14 h13 _x34 h6 _x25)
  have h22 : ¬ p true 0 2 := fun t => c455 h h1 t h3 h19 h21 h8
  have h23 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h22)
  have h24 : ¬ p false 1 4 := fun t => c86 h h15 h23 _x12 h2 t h4
  have h25 : ¬ p true 0 3 := fun t => c21517 h t h22 h19 h10 h8 _x34 _x25
  have h26 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h25)
  have h27 : ¬ p false 5 6 := fun t => c21518 h t h26 h23 h15 h12 h7 _x12
  have h28 : p true 5 6 := Classical.byContradiction (fun t => c21 h h27 t)
  have h29 : ¬ p true 3 6 := fun t => c825 h h21 h10 t h28 h3 _x34
  have h30 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h29)
  have h31 : ¬ p false 2 6 := fun t => c18908 h h30 t h12 h15 h7
  have h32 : ¬ p false 1 6 := fun t => c328 h h15 h23 _x12 h30 t h4
  exact c1830 h h17 h24 h16 h18 h5 h32 h31 h27
theorem c21520 (_x29 : p true 1 3) (_x13 : p false 2 4) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 0 6 := fun t => c21125 h t
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h2 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h3 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t h0 _x29)
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  exact c18931 h h1 _x1 h3 _x13 h4
theorem c21521 (_x5 : p false 0 5) (_x25 : p true 0 4) (_x12 : p false 2 3) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : ¬ p false 2 5 := fun t => c21342 h t
  have h3 : ¬ p false 0 6 := fun t => c21125 h t
  have h4 : p true 2 5 := Classical.byContradiction (fun t => c21343 h t)
  have h5 : p true 4 6 := Classical.byContradiction (fun t => c21442 h t)
  have h6 : ¬ p true 0 1 := fun t => c21482 h t _x25 _x12
  have h7 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h6)
  have h8 : ¬ p true 2 4 := fun t => c21519 h t _x25 _x12
  have h9 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h8)
  have h10 : ¬ p true 1 3 := fun t => c21520 h t h9 h7
  have h11 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h10)
  have h12 : ¬ p false 0 4 := fun t => c18927 h h1 h0 _x12 _x5 t
  have h13 : ¬ p false 4 5 := fun t => c18939 h _x12 h0 _x5 t h7
  have h14 : ¬ p false 0 3 := fun t => c18922 h h1 h0 h9 t _x5
  have h15 : ¬ p false 3 5 := fun t => c18931 h h0 h7 t h9 _x5
  have h16 : ¬ p false 0 2 := fun t => c94 h _x5 t h9 h0 h11 h1
  have h17 : p true 4 5 := Classical.byContradiction (fun t => c19 h h13 t)
  have h18 : p true 0 3 := Classical.byContradiction (fun t => c3 h h14 t)
  have h19 : p false 5 6 := Classical.byContradiction (fun t => c1062 h h16 h14 h12 h3 h2 h15 h13 t)
  have h20 : p true 0 2 := Classical.byContradiction (fun t => c2 h h16 t)
  have h21 : ¬ p true 3 6 := fun t => c653 h h18 h20 h4 h17 h5 t
  have h22 : ¬ p false 3 6 := fun t => c18897 h t h19 h7 _x12 _x5
  exact c18 h h22 h21
theorem c21522 (_x3 : p false 0 3) (_x39 : ¬ p true 3 6) (_x23 : p true 0 2) (_x40 : p true 4 5) (_x36 : ¬ p true 2 6) (_x24 : p true 0 3) (_x34 : ¬ p true 2 4) (_x1 : p false 0 1) (_x25 : p true 0 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c21343 h t)
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h4 : ¬ p true 3 4 := fun t => c20878 h t
  have h5 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h6 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h7 : ¬ p true 1 3 := fun t => c21520 h t h6 _x1
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h7)
  have h9 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h10 : ¬ p false 5 6 := fun t => c804 h h0 h8 h1 h6 h9 t
  have h11 : p true 5 6 := Classical.byContradiction (fun t => c21 h h10 t)
  have h12 : ¬ p false 1 6 := fun t => c180 h _x3 _x1 t h9 h6 h1
  have h13 : ¬ p false 1 4 := fun t => c168 h _x3 _x1 t h6 h9 h5
  have h14 : p true 1 6 := Classical.byContradiction (fun t => c11 h h12 t)
  have h15 : p true 1 4 := Classical.byContradiction (fun t => c9 h h13 t)
  have h16 : ¬ p true 1 2 := fun t => c485 h h3 _x25 _x40 h2 t h14
  exact c17525 h h14 h16 h15 h4 _x39 h11 _x24 _x34 _x25 _x23 h7 _x36
theorem c21523 (_x19 : ¬ p false 4 5) (_x24 : p true 0 3) (_x17 : ¬ p false 3 5) (_x34 : ¬ p true 2 4) (_x1 : p false 0 1) (_x25 : p true 0 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p true 4 6 := Classical.byContradiction (fun t => c21442 h t)
  have h2 : ¬ p false 0 6 := fun t => c21125 h t
  have h3 : ¬ p false 2 5 := fun t => c21342 h t
  have h4 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h5 : p true 2 5 := Classical.byContradiction (fun t => c21343 h t)
  have h6 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h7 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h8 : ¬ p true 1 3 := fun t => c21520 h t h7 _x1
  have h9 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h8)
  have h10 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h11 : ¬ p true 2 6 := fun t => c693 h _x25 _x24 h10 h5 t h1
  have h12 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h11)
  have h13 : ¬ p false 5 6 := fun t => c804 h h0 h9 h4 h7 h12 t
  have h14 : p true 5 6 := Classical.byContradiction (fun t => c21 h h13 t)
  have h15 : ¬ p true 2 3 := fun t => c677 h _x25 _x24 t h5 h14 h1
  have h16 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h17 : p true 0 2 := Classical.byContradiction (fun t => c21204 h _x34 h15 h8 t h11 h10 h1 h16 _x24 h14)
  have h18 : ¬ p true 3 6 := fun t => c649 h _x25 h17 h5 h10 t h1
  have h19 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h18)
  have h20 : ¬ p false 0 4 := fun t => c17706 h t h19 h4 h9 h12
  have h21 : ¬ p false 0 3 := fun t => c21522 h t h18 h17 h16 h11 _x24 _x34 _x1 _x25
  have h22 : ¬ p false 1 4 := fun t => c17705 h h20 h3 h2 h4 h21 h13 t h5 _x17 h17 h9 h12 _x19
  have h23 : ¬ p false 1 6 := fun t => c17504 h h4 h3 h19 t h13 _x1 h21 _x17 h7 h20 h9 h12 _x19
  have h24 : p true 1 4 := Classical.byContradiction (fun t => c9 h h22 t)
  have h25 : p true 1 6 := Classical.byContradiction (fun t => c11 h h23 t)
  exact c455 h h6 h17 h5 h16 h24 h25
theorem c21524 (_x24 : p true 0 3) (_x17 : ¬ p false 3 5) (_x25 : p true 0 4) (_x12 : p false 2 3) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c21343 h t)
  have h3 : p true 4 6 := Classical.byContradiction (fun t => c21442 h t)
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h5 : ¬ p true 2 4 := fun t => c21519 h t _x25 _x12
  have h6 : ¬ p true 0 1 := fun t => c21482 h t _x25 _x12
  have h7 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h6)
  have h8 : ¬ p true 2 6 := fun t => c693 h _x25 _x24 h4 h2 t h3
  have h9 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h8)
  have h10 : p false 4 5 := Classical.byContradiction (fun t => c21523 h t _x24 _x17 h5 h7 _x25)
  have h11 : ¬ p false 0 2 := fun t => c68 h t h7 h1 h10 h0 _x12
  have h12 : ¬ p false 3 6 := fun t => c18953 h h1 t h0 h9 h10
  have h13 : p true 0 2 := Classical.byContradiction (fun t => c2 h h11 t)
  have h14 : p true 3 6 := Classical.byContradiction (fun t => c18 h h12 t)
  exact c649 h _x25 h13 h2 h4 h14 h3
theorem c21525 (_x15 : p false 2 6) (_x18 : p false 3 6) (_x23 : p true 0 2) (_x40 : p true 4 5) (_x3 : p false 0 3) (_x13 : p false 2 4) (_x1 : p false 0 1) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c21343 h t)
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h3 : ¬ p false 1 6 := fun t => c180 h _x3 _x1 t _x15 _x13 h0
  have h4 : ¬ p false 1 4 := fun t => c168 h _x3 _x1 t _x13 _x15 _x18
  have h5 : p true 1 6 := Classical.byContradiction (fun t => c11 h h3 t)
  have h6 : p true 1 4 := Classical.byContradiction (fun t => c9 h h4 t)
  exact c455 h h2 _x23 h1 _x40 h6 h5
theorem c21526 (_x23 : p true 0 2) (_x40 : p true 4 5) (_x24 : ¬ p true 0 3) (_x38 : p true 3 5) (_x26 : p true 0 5) (_x13 : p false 2 4) (_x22 : ¬ p true 0 1) (_x25 : p true 0 4) : False := by
  have h0 : p true 4 6 := Classical.byContradiction (fun t => c21442 h t)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h3 : ¬ p false 2 5 := fun t => c21342 h t
  have h4 : ¬ p false 4 6 := fun t => c21441 h t
  have h5 : ¬ p true 3 4 := fun t => c20878 h t
  have h6 : ¬ p true 1 5 := fun t => c19482 h t
  have h7 : p true 2 5 := Classical.byContradiction (fun t => c21343 h t)
  have h8 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h9 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h10 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h11 : ¬ p true 3 6 := fun t => c649 h _x25 _x23 h7 _x38 t h0
  have h12 : ¬ p true 2 3 := fun t => c627 h h8 _x23 t _x38 _x40 h0
  have h13 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h11)
  have h14 : ¬ p false 5 6 := fun t => c18891 h h1 h13 t _x13 h2
  have h15 : p true 5 6 := Classical.byContradiction (fun t => c21 h h14 t)
  have h16 : ¬ p false 2 6 := fun t => c21525 h t h13 _x23 _x40 h9 _x13 h10
  have h17 : ¬ p true 1 2 := fun t => c14254 h h3 _x24 h4 _x26 _x25 h15 h16 h5 t
  have h18 : p true 1 6 := Classical.byContradiction (fun t => c1250 h _x22 h17 h6 t _x24 h12 h5 h11)
  have h19 : p true 1 4 := Classical.byContradiction (fun t => c1260 h _x22 h17 t h6 _x24 h12 h5 h11)
  exact c455 h h8 _x23 h7 _x40 h19 h18
theorem c21527 (_x17 : ¬ p false 3 5) (_x25 : p true 0 4) (_x12 : p false 2 3) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 4 6 := fun t => c21441 h t
  have h2 : ¬ p false 2 5 := fun t => c21342 h t
  have h3 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h4 : p true 4 6 := Classical.byContradiction (fun t => c21442 h t)
  have h5 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h6 : p true 2 5 := Classical.byContradiction (fun t => c21343 h t)
  have h7 : ¬ p true 3 4 := fun t => c20878 h t
  have h8 : ¬ p false 0 5 := fun t => c21521 h t _x25 _x12
  have h9 : p true 0 5 := Classical.byContradiction (fun t => c5 h h8 t)
  have h10 : ¬ p true 0 1 := fun t => c21482 h t _x25 _x12
  have h11 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h10)
  have h12 : ¬ p true 2 4 := fun t => c21519 h t _x25 _x12
  have h13 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h12)
  have h14 : ¬ p true 1 3 := fun t => c21520 h t h13 h11
  have h15 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h14)
  have h16 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h17 : ¬ p true 0 3 := fun t => c21524 h t _x17 _x25 _x12
  have h18 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h17)
  have h19 : ¬ p false 4 5 := fun t => c66 h h18 h11 h0 t h13 _x12
  have h20 : p true 4 5 := Classical.byContradiction (fun t => c19 h h19 t)
  have h21 : ¬ p true 0 2 := fun t => c21526 h t h20 h17 h16 h9 h13 h10 _x25
  have h22 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h21)
  have h23 : p false 2 6 := Classical.byContradiction (fun t => c18180 h t _x12 h15 h16 h11 h22 _x25 h13 h2)
  have h24 : ¬ p false 1 4 := fun t => c18058 h h11 h13 h1 t h3 h18 h2 h22 h23 h19
  have h25 : ¬ p false 1 6 := fun t => c180 h h18 h11 t h23 h13 h3
  have h26 : p true 1 4 := Classical.byContradiction (fun t => c9 h h24 t)
  have h27 : p true 1 6 := Classical.byContradiction (fun t => c11 h h25 t)
  have h28 : ¬ p true 1 2 := fun t => c495 h h5 h9 h6 t h26 h4
  have h29 : ¬ p true 3 6 := fun t => c593 h h9 _x25 h26 h27 t h16
  have h30 : ¬ p true 2 6 := fun t => c473 h h9 _x25 h26 h27 t h6
  exact c1455 h h21 h28 h12 h30 h17 h14 h7 h29
theorem c21528 (_x39 : ¬ p true 3 6) (_x40 : p true 4 5) (_x24 : ¬ p true 0 3) (_x23 : p true 0 2) (_x26 : p true 0 5) (_x13 : p false 2 4) (_x22 : ¬ p true 0 1) (_x25 : p true 0 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h2 : ¬ p false 2 5 := fun t => c21342 h t
  have h3 : ¬ p false 4 6 := fun t => c21441 h t
  have h4 : ¬ p true 3 4 := fun t => c20878 h t
  have h5 : ¬ p true 1 5 := fun t => c19482 h t
  have h6 : p true 2 5 := Classical.byContradiction (fun t => c21343 h t)
  have h7 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h8 : ¬ p true 3 5 := fun t => c21526 h _x23 _x40 _x24 t _x26 _x13 _x22 _x25
  have h9 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h10 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h11 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h12 : ¬ p false 5 6 := fun t => c18891 h h0 h11 t _x13 h1
  have h13 : ¬ p false 2 6 := fun t => c21525 h t h11 _x23 _x40 h9 _x13 h10
  have h14 : p true 5 6 := Classical.byContradiction (fun t => c21 h h12 t)
  have h15 : ¬ p true 1 2 := fun t => c14254 h h2 _x24 h3 _x26 _x25 h14 h13 h4 t
  have h16 : p true 1 4 := Classical.byContradiction (fun t => c1258 h _x22 h15 t h5 _x24 h4 h8 _x39)
  have h17 : p true 1 6 := Classical.byContradiction (fun t => c1248 h _x22 h15 h5 t _x24 h4 h8 _x39)
  exact c455 h h7 _x23 h6 _x40 h16 h17
theorem c21529 (_x24 : ¬ p true 0 3) (_x25 : p true 0 4) (_x12 : p false 2 3) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c21343 h t)
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h4 : ¬ p true 3 4 := fun t => c20878 h t
  have h5 : ¬ p true 1 5 := fun t => c19482 h t
  have h6 : ¬ p true 0 1 := fun t => c21482 h t _x25 _x12
  have h7 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h6)
  have h8 : ¬ p true 2 4 := fun t => c21519 h t _x25 _x12
  have h9 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h8)
  have h10 : p false 3 5 := Classical.byContradiction (fun t => c21527 h t _x25 _x12)
  have h11 : ¬ p false 0 2 := fun t => c64 h t h7 h0 h10 h1 h9
  have h12 : p true 0 2 := Classical.byContradiction (fun t => c2 h h11 t)
  have h13 : ¬ p false 0 5 := fun t => c21521 h t _x25 _x12
  have h14 : p true 0 5 := Classical.byContradiction (fun t => c5 h h13 t)
  have h15 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h16 : ¬ p false 4 5 := fun t => c66 h h15 h7 h0 t h9 _x12
  have h17 : p true 4 5 := Classical.byContradiction (fun t => c19 h h16 t)
  have h18 : ¬ p true 3 5 := fun t => c21526 h h12 h17 _x24 t h14 h9 h6 _x25
  have h19 : p true 3 6 := Classical.byContradiction (fun t => c21528 h t h17 _x24 h12 h14 h9 h6 _x25)
  have h20 : ¬ p true 2 3 := fun t => c723 h h3 _x25 h17 h2 t h19
  have h21 : ¬ p true 5 6 := fun t => c21384 h h18 h12 t h6 _x24 _x25 h20 h17
  have h22 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h21)
  have h23 : ¬ p false 1 6 := fun t => c18979 h h22 h1 t h9 h10
  have h24 : p true 1 6 := Classical.byContradiction (fun t => c11 h h23 t)
  have h25 : ¬ p true 1 2 := fun t => c485 h h3 _x25 h17 h2 t h24
  have h26 : ¬ p true 1 4 := fun t => c455 h h3 h12 h2 h17 t h24
  exact c1261 h h6 h25 h26 h5 _x24 h20 h4 h18
theorem c21531 (_x30 : ¬ p true 1 4) (_x40 : p true 4 5) (_x24 : p true 0 3) (_x4 : ¬ p false 0 4) (_x17 : p false 3 5) (_x5 : ¬ p false 0 5) (_x13 : p false 2 4) (_x22 : ¬ p true 0 1) (_x25 : p true 0 4) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h3 : ¬ p false 4 6 := fun t => c21441 h t
  have h4 : p true 2 5 := Classical.byContradiction (fun t => c21343 h t)
  have h5 : p true 4 6 := Classical.byContradiction (fun t => c21442 h t)
  have h6 : ¬ p true 3 4 := fun t => c20878 h t
  have h7 : ¬ p true 1 5 := fun t => c19482 h t
  have h8 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h9 : ¬ p false 0 2 := fun t => c64 h t h8 h2 _x17 h1 _x13
  have h10 : p true 0 2 := Classical.byContradiction (fun t => c2 h h9 t)
  have h11 : ¬ p true 3 6 := fun t => c653 h _x24 h10 h4 _x40 h5 t
  have h12 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h11)
  have h13 : ¬ p false 5 6 := fun t => c18891 h h2 h12 t _x13 h1
  have h14 : ¬ p true 2 3 := fun t => c675 h h0 _x24 t h4 _x40 h5
  have h15 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h16 : ¬ p false 2 6 := fun t => c832 h h2 h15 _x13 t h12 _x17
  have h17 : p true 2 6 := Classical.byContradiction (fun t => c15 h h16 t)
  have h18 : ¬ p true 1 2 := fun t => c14246 h h4 _x24 h3 _x13 _x4 _x5 _x25 h13 h2 h16 h6 t
  have h19 : ¬ p true 3 5 := fun t => c693 h _x25 _x24 t h4 h17 h5
  exact c1257 h _x22 h18 _x30 h7 h14 h6 h19 h11
theorem c21532 (_x40 : p true 4 5) (_x24 : p true 0 3) (_x4 : ¬ p false 0 4) (_x17 : p false 3 5) (_x5 : ¬ p false 0 5) (_x13 : p false 2 4) (_x22 : ¬ p true 0 1) (_x25 : p true 0 4) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c21343 h t)
  have h2 : p true 4 6 := Classical.byContradiction (fun t => c21442 h t)
  have h3 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h4 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h5 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h6 : ¬ p false 0 2 := fun t => c64 h t h5 h3 _x17 h4 _x13
  have h7 : p true 0 2 := Classical.byContradiction (fun t => c2 h h6 t)
  have h8 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h9 : ¬ p true 2 3 := fun t => c675 h h0 _x24 t h1 _x40 h2
  have h10 : ¬ p true 3 6 := fun t => c653 h _x24 h7 h1 _x40 h2 t
  have h11 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h10)
  have h12 : ¬ p false 5 6 := fun t => c18891 h h3 h11 t _x13 h4
  have h13 : p true 5 6 := Classical.byContradiction (fun t => c21 h h12 t)
  have h14 : p true 1 4 := Classical.byContradiction (fun t => c21531 h t _x40 _x24 _x4 _x17 _x5 _x13 _x22 _x25)
  have h15 : ¬ p true 1 6 := fun t => c455 h h0 h7 h1 _x40 h14 t
  have h16 : p true 3 5 := Classical.byContradiction (fun t => c21118 h h14 h8 _x25 h9 t h13 h1 _x22 h7 h10 h2)
  have h17 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h15)
  have h18 : ¬ p true 2 6 := fun t => c693 h _x25 _x24 h16 h1 t h2
  have h19 : ¬ p false 2 6 := fun t => c856 h h17 h3 _x17 h4 _x13 t
  exact c15 h h19 h18
theorem c21533 (_x18 : p false 3 6) (_x25 : p true 0 4) (_x12 : p false 2 3) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : ¬ p true 2 4 := fun t => c21519 h t _x25 _x12
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h2)
  have h4 : ¬ p true 0 1 := fun t => c21482 h t _x25 _x12
  have h5 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h4)
  have h6 : ¬ p false 0 5 := fun t => c21521 h t _x25 _x12
  have h7 : p false 3 5 := Classical.byContradiction (fun t => c21527 h t _x25 _x12)
  have h8 : ¬ p false 0 4 := fun t => c62 h t h5 h1 h7 _x12 h3
  have h9 : p true 0 3 := Classical.byContradiction (fun t => c21529 h t _x25 _x12)
  have h10 : ¬ p true 4 5 := fun t => c21532 h t h9 h8 h7 h6 h3 h4 _x25
  have h11 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h10)
  have h12 : ¬ p false 0 3 := fun t => c66 h t h5 h1 h11 h3 _x12
  have h13 : ¬ p false 0 2 := fun t => c64 h t h5 h1 h7 h0 h3
  have h14 : ¬ p false 5 6 := fun t => c18891 h h1 _x18 t h3 h0
  have h15 : ¬ p false 2 6 := fun t => c18953 h h1 _x18 h0 t h11
  have h16 : ¬ p false 1 6 := fun t => c858 h t h1 h11 h3 _x12 _x18
  exact c19101 h h1 h16 h6 h12 h13 h15 h14 _x12 h8 h11
end A5.SevenCert
