import A5Seven084
namespace A5.SevenCert
variable {p : Coloring} (h : Bad p)
include h
theorem c18308 (_x15 : ¬ p false 2 6) (_x18 : ¬ p false 3 6) (_x19 : ¬ p false 4 5) (_x3 : p false 0 3) (_x6 : ¬ p false 0 6) (_x11 : ¬ p false 1 6) (_x1 : p false 0 1) (_x8 : p false 1 3) (_x14 : p false 2 5) (_x17 : p false 3 5) (_x16 : ¬ p false 3 4) : False := by
  have h0 : ¬ p false 0 4 := fun t => c18307 h t _x15 _x18 _x3 _x6 _x11 _x1 _x8 _x14 _x17 _x16 _x19
  have h1 : p false 1 4 := Classical.byContradiction (fun t => c1826 h h0 t _x16 _x19 _x6 _x11 _x15 _x18)
  have h2 : p false 2 4 := Classical.byContradiction (fun t => c1821 h h0 t _x16 _x19 _x6 _x11 _x15 _x18)
  exact c48 h _x3 _x1 h1 h2 _x14 _x17
theorem c18309 (_x11 : ¬ p false 1 6) (_x21 : p false 5 6) (_x1 : p false 0 1) (_x14 : p false 2 5) (_x17 : p false 3 5) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c18291 h t _x14 _x17 _x19 _x31)
  have h2 : ¬ p false 3 4 := fun t => c18282 h t _x19 _x31
  have h3 : p true 3 4 := Classical.byContradiction (fun t => c16 h h2 t)
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h5 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h6 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h7 : ¬ p true 2 3 := fun t => c861 h h6 _x31 h5 h3 t h4
  have h8 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h7)
  have h9 : ¬ p false 0 6 := fun t => c274 h t _x1 h1 h8 _x14 _x21
  have h10 : p true 0 6 := Classical.byContradiction (fun t => c6 h h9 t)
  have h11 : ¬ p true 0 3 := fun t => c567 h h10 t h3 h5 _x31 h6
  have h12 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h11)
  have h13 : ¬ p false 3 6 := fun t => c268 h h12 _x1 h0 _x14 _x21 t
  have h14 : ¬ p false 2 6 := fun t => c272 h h12 _x1 h0 t _x21 _x17
  exact c18308 h h14 h13 _x19 h12 h9 _x11 _x1 h1 _x14 _x17 h2
theorem c18310 (_x3 : p false 0 3) (_x27 : p true 0 6) (_x39 : p true 3 6) (_x1 : p false 0 1) (_x41 : p true 4 6) (_x14 : p false 2 5) (_x17 : p false 3 5) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 5 6 := Classical.byContradiction (fun t => c18306 h t _x1 _x41 _x14 _x17 _x19 _x31)
  have h2 : ¬ p true 1 3 := fun t => c18287 h _x39 _x27 h1 t _x14 _x19 _x31
  have h3 : ¬ p false 3 4 := fun t => c18282 h t _x19 _x31
  have h4 : p true 3 4 := Classical.byContradiction (fun t => c16 h h3 t)
  have h5 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h6 : ¬ p true 0 1 := fun t => c531 h _x27 t _x31 h5 h4 _x39
  have h7 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h8 : ¬ p true 1 2 := fun t => c779 h _x31 t h7 _x39 h4 h5
  have h9 : p false 1 6 := Classical.byContradiction (fun t => c18309 h t h1 _x1 _x14 _x17 _x19 _x31)
  have h10 : ¬ p false 0 2 := fun t => c320 h _x3 t h0 h9 h1 _x17
  have h11 : ¬ p false 2 3 := fun t => c306 h _x3 _x1 h9 h1 _x14 t
  have h12 : p true 0 2 := Classical.byContradiction (fun t => c2 h h10 t)
  have h13 : p true 2 3 := Classical.byContradiction (fun t => c12 h h11 t)
  have h14 : ¬ p true 2 5 := fun t => c651 h _x27 h12 t h5 h4 _x39
  have h15 : ¬ p true 0 5 := fun t => c659 h t h12 h7 _x39 h4 h5
  have h16 : ¬ p true 1 6 := fun t => c861 h t _x31 h5 h4 h13 h7
  have h17 : ¬ p true 3 5 := fun t => c627 h _x27 h12 h13 t h5 _x41
  have h18 : ¬ p true 5 6 := fun t => c623 h _x27 h12 h13 h4 h5 t
  exact c1355 h h6 h8 h2 h16 h15 h14 h17 h18
theorem c18311 (_x23 : p true 0 2) (_x26 : ¬ p true 0 5) (_x35 : ¬ p true 2 5) (_x32 : ¬ p true 1 6) (_x24 : p true 0 3) (_x29 : ¬ p true 1 3) (_x22 : ¬ p true 0 1) (_x28 : ¬ p true 1 2) (_x41 : p true 4 6) (_x37 : p true 3 4) (_x36 : p true 2 6) (_x40 : p true 4 5) : False := by
  have h0 : ¬ p true 5 6 := fun t => c669 h _x24 _x23 _x36 t _x40 _x37
  have h1 : ¬ p true 3 5 := fun t => c665 h _x24 _x23 _x36 _x41 _x40 t
  exact c1355 h _x22 _x28 _x29 _x32 _x26 _x35 h1 h0
theorem c18312 (_x38 : p true 3 5) (_x33 : p true 2 3) (_x24 : p true 0 3) (_x27 : p true 0 6) (_x1 : p false 0 1) (_x8 : p false 1 3) (_x14 : p false 2 5) (_x17 : p false 3 5) (_x36 : p true 2 6) (_x40 : p true 4 5) : False := by
  have h0 : ¬ p true 0 4 := fun t => c725 h _x27 t _x40 _x38 _x33 _x36
  have h1 : ¬ p true 2 4 := fun t => c695 h _x27 _x24 _x38 _x40 t _x36
  have h2 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h0)
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h1)
  exact c42 h h2 _x1 _x8 _x17 _x14 h3
theorem c18313 (_x33 : p true 2 3) (_x32 : ¬ p true 1 6) (_x24 : p true 0 3) (_x29 : ¬ p true 1 3) (_x22 : ¬ p true 0 1) (_x27 : p true 0 6) (_x28 : ¬ p true 1 2) (_x1 : p false 0 1) (_x8 : p false 1 3) (_x14 : p false 2 5) (_x17 : p false 3 5) (_x37 : p true 3 4) (_x36 : p true 2 6) (_x40 : p true 4 5) : False := by
  have h0 : ¬ p true 2 5 := fun t => c687 h _x27 _x24 _x37 _x40 t _x36
  have h1 : ¬ p true 0 5 := fun t => c741 h _x27 t _x40 _x37 _x33 _x36
  have h2 : ¬ p true 3 5 := fun t => c18312 h t _x33 _x24 _x27 _x1 _x8 _x14 _x17 _x36 _x40
  have h3 : p true 5 6 := Classical.byContradiction (fun t => c1355 h _x22 _x28 _x29 _x32 h1 h0 h2 t)
  have h4 : ¬ p true 2 4 := fun t => c671 h _x27 _x24 _x33 t _x40 h3
  have h5 : ¬ p true 0 4 := fun t => c681 h t _x24 _x33 _x36 h3 _x40
  have h6 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h4)
  have h7 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h5)
  exact c42 h h7 _x1 _x8 _x17 _x14 h6
theorem c18314 (_x27 : p true 0 6) (_x39 : p true 3 6) (_x1 : p false 0 1) (_x41 : p true 4 6) (_x14 : p false 2 5) (_x17 : p false 3 5) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h2 : ¬ p false 3 4 := fun t => c18282 h t _x19 _x31
  have h3 : p true 3 4 := Classical.byContradiction (fun t => c16 h h2 t)
  have h4 : ¬ p true 1 2 := fun t => c779 h _x31 t h1 _x39 h3 h0
  have h5 : p false 5 6 := Classical.byContradiction (fun t => c18306 h t _x1 _x41 _x14 _x17 _x19 _x31)
  have h6 : p false 1 6 := Classical.byContradiction (fun t => c18309 h t h5 _x1 _x14 _x17 _x19 _x31)
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c18291 h t _x14 _x17 _x19 _x31)
  have h8 : ¬ p true 0 1 := fun t => c531 h _x27 t _x31 h0 h3 _x39
  have h9 : ¬ p true 1 3 := fun t => c18287 h _x39 _x27 h5 t _x14 _x19 _x31
  have h10 : ¬ p false 0 3 := fun t => c18310 h t _x27 _x39 _x1 _x41 _x14 _x17 _x19 _x31
  have h11 : p true 0 3 := Classical.byContradiction (fun t => c3 h h10 t)
  have h12 : ¬ p true 1 6 := fun t => c567 h _x27 h11 h3 h0 _x31 t
  have h13 : ¬ p true 2 5 := fun t => c687 h _x27 h11 h3 h0 t h1
  have h14 : ¬ p true 2 3 := fun t => c18313 h t h12 h11 h9 h8 _x27 h4 _x1 h7 _x14 _x17 h3 h1 h0
  have h15 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h14)
  have h16 : ¬ p false 0 2 := fun t => c308 h t _x1 h6 h5 _x17 h15
  have h17 : p true 0 2 := Classical.byContradiction (fun t => c2 h h16 t)
  have h18 : ¬ p true 0 5 := fun t => c659 h t h17 h1 _x39 h3 h0
  exact c18311 h h17 h18 h13 h12 h11 h9 h8 h4 _x41 h3 h1 h0
theorem c18315 (_x39 : p true 3 6) (_x1 : p false 0 1) (_x41 : p true 4 6) (_x14 : p false 2 5) (_x17 : p false 3 5) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 5 6 := Classical.byContradiction (fun t => c18306 h t _x1 _x41 _x14 _x17 _x19 _x31)
  have h2 : p false 1 6 := Classical.byContradiction (fun t => c18309 h t h1 _x1 _x14 _x17 _x19 _x31)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c18291 h t _x14 _x17 _x19 _x31)
  have h4 : ¬ p false 3 4 := fun t => c18282 h t _x19 _x31
  have h5 : p true 3 4 := Classical.byContradiction (fun t => c16 h h4 t)
  have h6 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h7 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h8 : ¬ p true 1 2 := fun t => c779 h _x31 t h6 _x39 h5 h7
  have h9 : ¬ p true 0 6 := fun t => c18314 h t _x39 _x1 _x41 _x14 _x17 _x19 _x31
  have h10 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h9)
  have h11 : ¬ p false 2 3 := fun t => c262 h h10 _x1 h0 t _x17 h1
  have h12 : ¬ p false 0 2 := fun t => c310 h h10 t h0 h3 _x17 h1
  have h13 : ¬ p false 0 3 := fun t => c364 h h10 t _x17 _x14 h0 h2
  have h14 : p true 2 3 := Classical.byContradiction (fun t => c12 h h11 t)
  have h15 : p true 0 2 := Classical.byContradiction (fun t => c2 h h12 t)
  have h16 : p true 0 3 := Classical.byContradiction (fun t => c3 h h13 t)
  have h17 : ¬ p true 1 3 := fun t => c11931 h h13 h9 t
  have h18 : ¬ p true 1 6 := fun t => c861 h t _x31 h7 h5 h14 h6
  have h19 : ¬ p true 0 5 := fun t => c631 h t h15 h14 _x39 _x41 h7
  have h20 : ¬ p true 0 1 := fun t => c413 h h15 t _x31 h7 _x41 h6
  have h21 : ¬ p true 2 5 := fun t => c653 h h16 h15 t h7 _x41 _x39
  exact c18311 h h15 h19 h21 h18 h16 h17 h20 h8 _x41 h5 h6 h7
theorem c18316 (_x1 : p false 0 1) (_x41 : p true 4 6) (_x14 : p false 2 5) (_x17 : p false 3 5) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c18291 h t _x14 _x17 _x19 _x31)
  have h2 : ¬ p false 3 4 := fun t => c18282 h t _x19 _x31
  have h3 : p true 3 4 := Classical.byContradiction (fun t => c16 h h2 t)
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h5 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h6 : p false 5 6 := Classical.byContradiction (fun t => c18306 h t _x1 _x41 _x14 _x17 _x19 _x31)
  have h7 : p false 1 6 := Classical.byContradiction (fun t => c18309 h t h6 _x1 _x14 _x17 _x19 _x31)
  have h8 : ¬ p true 3 6 := fun t => c18315 h t _x1 _x41 _x14 _x17 _x19 _x31
  have h9 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h8)
  have h10 : ¬ p false 0 6 := fun t => c266 h t _x1 h0 _x14 _x17 h9
  have h11 : ¬ p false 0 2 := fun t => c284 h t _x1 h1 h9 h6 _x14
  have h12 : ¬ p false 0 3 := fun t => c268 h t _x1 h0 _x14 h6 h9
  have h13 : p true 0 6 := Classical.byContradiction (fun t => c6 h h10 t)
  have h14 : p true 0 2 := Classical.byContradiction (fun t => c2 h h11 t)
  have h15 : p true 0 3 := Classical.byContradiction (fun t => c3 h h12 t)
  have h16 : ¬ p true 0 1 := fun t => c413 h h14 t _x31 h5 _x41 h4
  have h17 : ¬ p true 1 2 := fun t => c435 h h13 h14 t _x31 h5 _x41
  have h18 : ¬ p true 5 6 := fun t => c669 h h15 h14 h4 t h5 h3
  have h19 : ¬ p true 3 5 := fun t => c665 h h15 h14 h4 _x41 h5 t
  have h20 : ¬ p true 1 3 := fun t => c555 h h13 h15 t _x31 h5 _x41
  have h21 : ¬ p true 1 6 := fun t => c567 h h13 h15 h3 h5 _x31 t
  have h22 : ¬ p true 2 5 := fun t => c687 h h13 h15 h3 h5 t h4
  have h23 : p true 0 5 := Classical.byContradiction (fun t => c1355 h h16 h17 h20 h21 t h22 h19 h18)
  have h24 : ¬ p true 2 3 := fun t => c18313 h t h21 h15 h20 h16 h13 h17 _x1 h1 _x14 _x17 h3 h4 h5
  have h25 : ¬ p true 1 4 := fun t => c463 h h23 h14 h4 _x41 t _x31
  have h26 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h24)
  have h27 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h25)
  have h28 : ¬ p false 2 4 := fun t => c830 h h7 h27 t _x14 _x17 h9
  have h29 : p false 4 6 := Classical.byContradiction (fun t => c14753 h h9 h2 h11 h10 h12 h28 h26 _x14 h7 t _x1 h27)
  exact c748 h h27 h0 h26 _x17 h6 h29
theorem c18317 (_x3 : ¬ p false 0 3) (_x41 : p true 4 6) (_x14 : p false 2 5) (_x17 : p false 3 5) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h3 : ¬ p false 0 1 := fun t => c18316 h t _x41 _x14 _x17 _x19 _x31
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1 h h3 t)
  have h5 : ¬ p true 0 2 := fun t => c413 h t h4 _x31 h2 _x41 h1
  have h6 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h5)
  have h7 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t h3)
  have h8 : ¬ p true 2 5 := fun t => c409 h h7 h4 _x31 t h1 _x41
  have h9 : p false 1 3 := Classical.byContradiction (fun t => c18291 h t _x14 _x17 _x19 _x31)
  have h10 : ¬ p false 3 4 := fun t => c18282 h t _x19 _x31
  have h11 : p true 3 4 := Classical.byContradiction (fun t => c16 h h10 t)
  have h12 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h13 : ¬ p true 5 6 := fun t => c537 h h12 h4 _x31 t _x41 h11
  have h14 : ¬ p true 1 2 := fun t => c153 h h12 h4 t h1 _x41 h11
  have h15 : ¬ p true 3 6 := fun t => c533 h h12 h4 _x31 h2 _x41 t
  have h16 : ¬ p true 1 6 := fun t => c18062 h h11 _x17 h4 h12 t h6 h9 h2 _x31
  have h17 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h13)
  have h18 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h15)
  have h19 : p true 0 6 := Classical.byContradiction (fun t => c6925 h h14 h13 t h15 _x31 h4 h5 h12 h2 h8 h16)
  have h20 : ¬ p false 0 6 := fun t => c310 h t h6 h0 h9 _x17 h17
  have h21 : ¬ p false 0 5 := fun t => c312 h t h6 h0 h9 h18 h17
  have h22 : ¬ p false 4 6 := fun t => c17167 h _x17 h2 _x31 _x14 h6 t h1 h19 h9 h3
  have h23 : p false 2 6 := Classical.byContradiction (fun t => c17367 h _x19 t h20 h9 h3)
  have h24 : p false 1 4 := Classical.byContradiction (fun t => c1018 h h3 _x3 h21 h20 t h10 _x19 h22)
  have h25 : p false 2 4 := Classical.byContradiction (fun t => c1017 h h3 _x3 h21 h20 t h10 _x19 h22)
  exact c816 h h24 h9 _x17 h17 h23 h25
theorem c18318 (_x11 : p false 1 6) (_x13 : p false 2 4) (_x41 : p true 4 6) (_x14 : p false 2 5) (_x17 : p false 3 5) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 0 3 := Classical.byContradiction (fun t => c18317 h t _x41 _x14 _x17 _x19 _x31)
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h3 : ¬ p false 0 1 := fun t => c18316 h t _x41 _x14 _x17 _x19 _x31
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1 h h3 t)
  have h5 : ¬ p true 0 2 := fun t => c413 h t h4 _x31 h2 _x41 h1
  have h6 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h5)
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c18291 h t _x14 _x17 _x19 _x31)
  have h8 : ¬ p false 0 6 := fun t => c334 h t h6 _x14 _x17 h7 _x11
  exact c18210 h h7 _x41 h8 h0 _x11 h3 _x13 _x14 _x19 _x31
theorem c18319 (_x27 : p true 0 6) (_x41 : p true 4 6) (_x14 : p false 2 5) (_x17 : p false 3 5) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h2 : ¬ p false 0 1 := fun t => c18316 h t _x41 _x14 _x17 _x19 _x31
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h h2 t)
  have h4 : ¬ p true 0 2 := fun t => c413 h t h3 _x31 h1 _x41 h0
  have h5 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h4)
  have h6 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t h2)
  have h7 : ¬ p true 2 5 := fun t => c409 h h6 h3 _x31 t h0 _x41
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c18291 h t _x14 _x17 _x19 _x31)
  have h9 : ¬ p false 3 4 := fun t => c18282 h t _x19 _x31
  have h10 : p true 3 4 := Classical.byContradiction (fun t => c16 h h9 t)
  have h11 : ¬ p true 2 4 := fun t => c411 h _x27 h3 _x31 h1 t h0
  have h12 : ¬ p true 1 2 := fun t => c483 h _x27 h6 h1 _x31 t h0
  have h13 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h11)
  have h14 : ¬ p false 1 6 := fun t => c18318 h t h13 _x41 _x14 _x17 _x19 _x31
  have h15 : p true 1 6 := Classical.byContradiction (fun t => c11 h h14 t)
  have h16 : ¬ p true 0 3 := fun t => c567 h _x27 t h10 h1 _x31 h15
  have h17 : ¬ p false 5 6 := fun t => c17317 h _x31 h15 h13 t h7 h5 h1 _x14 _x41 h0 _x27 h8 h2
  have h18 : p true 1 3 := Classical.byContradiction (fun t => c17307 h _x31 h16 t h10 h11 h4 h12 h7 h1 _x41 _x27 h3)
  have h19 : p true 5 6 := Classical.byContradiction (fun t => c21 h h17 t)
  exact c595 h _x27 h6 h10 h18 _x31 h19
theorem c18320 (_x41 : p true 4 6) (_x14 : p false 2 5) (_x17 : p false 3 5) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c18291 h t _x14 _x17 _x19 _x31)
  have h2 : ¬ p false 3 4 := fun t => c18282 h t _x19 _x31
  have h3 : p true 3 4 := Classical.byContradiction (fun t => c16 h h2 t)
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h5 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h6 : ¬ p false 0 1 := fun t => c18316 h t _x41 _x14 _x17 _x19 _x31
  have h7 : p true 0 1 := Classical.byContradiction (fun t => c1 h h6 t)
  have h8 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t h6)
  have h9 : ¬ p true 0 2 := fun t => c413 h t h7 _x31 h5 _x41 h4
  have h10 : ¬ p true 2 5 := fun t => c409 h h8 h7 _x31 t h4 _x41
  have h11 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h9)
  have h12 : p false 0 3 := Classical.byContradiction (fun t => c18317 h t _x41 _x14 _x17 _x19 _x31)
  have h13 : ¬ p true 0 6 := fun t => c18319 h t _x41 _x14 _x17 _x19 _x31
  have h14 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h13)
  have h15 : ¬ p false 5 6 := fun t => c310 h h14 h11 h0 h1 _x17 t
  have h16 : ¬ p false 1 6 := fun t => c364 h h14 h12 _x17 _x14 h0 t
  have h17 : p true 5 6 := Classical.byContradiction (fun t => c21 h h15 t)
  have h18 : p true 1 6 := Classical.byContradiction (fun t => c11 h h16 t)
  have h19 : ¬ p true 3 5 := fun t => c547 h h8 h7 h18 h17 t h3
  have h20 : ¬ p true 1 2 := fun t => c393 h h8 h7 t h4 h17 h5
  have h21 : ¬ p true 0 3 := fun t => c537 h t h7 _x31 h17 _x41 h3
  have h22 : ¬ p true 2 4 := fun t => c415 h h8 h7 _x31 h17 h4 t
  have h23 : ¬ p true 3 6 := fun t => c535 h h8 h7 _x31 h17 t h3
  have h24 : ¬ p true 1 3 := fun t => c13332 h h4 h18 h22 h17 h3 _x31 t h5
  exact c1459 h h9 h20 h22 h10 h21 h24 h19 h23
theorem c18321 (_x1 : ¬ p false 0 1) (_x32 : p true 1 6) (_x14 : p false 2 5) (_x17 : p false 3 5) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p true 4 6 := fun t => c18320 h t _x14 _x17 _x19 _x31
  have h2 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h1)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c18291 h t _x14 _x17 _x19 _x31)
  have h4 : ¬ p false 3 4 := fun t => c18282 h t _x19 _x31
  have h5 : p true 3 4 := Classical.byContradiction (fun t => c16 h h4 t)
  have h6 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h7 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h8 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h9 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h10 : ¬ p true 0 2 := fun t => c461 h h9 t h6 _x32 _x31 h7
  have h11 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h10)
  have h12 : ¬ p true 0 6 := fun t => c17167 h _x17 h7 _x31 _x14 h11 h2 h6 t h3 _x1
  have h13 : ¬ p true 0 3 := fun t => c18062 h h5 _x17 h8 t _x32 h11 h3 h7 _x31
  have h14 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h12)
  have h15 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h13)
  have h16 : ¬ p false 5 6 := fun t => c310 h h14 h11 h0 h3 _x17 t
  have h17 : ¬ p false 2 4 := fun t => c226 h h14 h15 h3 h0 t h2
  have h18 : p true 5 6 := Classical.byContradiction (fun t => c21 h h16 t)
  have h19 : p true 2 4 := Classical.byContradiction (fun t => c13 h h17 t)
  exact c415 h h9 h8 _x31 h18 h6 h19
theorem c18322 (_x6 : p false 0 6) (_x2 : p false 0 2) (_x1 : p false 0 1) (_x12 : p false 2 3) (_x20 : p false 4 6) (_x8 : p false 1 3) (_x14 : p false 2 5) (_x17 : p false 3 5) (_x16 : ¬ p false 3 4) (_x19 : ¬ p false 4 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 3 6 := fun t => c266 h _x6 _x1 h0 _x14 _x17 t
  have h2 : ¬ p false 5 6 := fun t => c310 h _x6 _x2 h0 _x8 _x17 t
  have h3 : ¬ p false 2 6 := fun t => c278 h _x6 _x1 _x8 _x17 _x14 t
  have h4 : ¬ p false 1 6 := fun t => c334 h _x6 _x2 _x14 _x17 _x8 t
  have h5 : ¬ p false 2 4 := fun t => c154 h _x6 _x1 _x8 _x12 t _x20
  have h6 : ¬ p false 1 4 := fun t => c202 h _x6 _x2 _x12 _x8 t _x20
  exact c1812 h h6 h5 _x16 _x19 h4 h3 h1 h2
theorem c18324 (_x21 : p false 5 6) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) (_x14 : p false 2 5) (_x17 : p false 3 5) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 1 6 := Classical.byContradiction (fun t => c18309 h t _x21 _x1 _x14 _x17 _x19 _x31)
  exact c320 h _x3 _x2 h0 h1 _x21 _x17
theorem c18325 (_x11 : p false 1 6) (_x21 : ¬ p false 5 6) (_x3 : p false 0 3) (_x6 : ¬ p false 0 6) (_x2 : p false 0 2) (_x1 : p false 0 1) (_x12 : p false 2 3) (_x20 : p false 4 6) (_x14 : p false 2 5) (_x17 : p false 3 5) (_x16 : ¬ p false 3 4) (_x19 : ¬ p false 4 5) : False := by
  have h0 : ¬ p false 0 4 := fun t => c4881 h t _x3 _x1 _x2
  have h1 : ¬ p false 3 6 := fun t => c304 h _x2 _x1 _x11 t _x17 _x14
  have h2 : ¬ p false 2 4 := fun t => c186 h _x3 _x1 _x11 _x20 t _x12
  have h3 : ¬ p false 2 6 := fun t => c300 h _x3 _x1 _x11 t _x14 _x17
  exact c1818 h h0 h2 _x16 _x19 _x6 h3 h1 _x21
theorem c18326 (_x2 : p false 0 2) (_x32 : p true 1 6) (_x14 : p false 2 5) (_x17 : p false 3 5) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c18321 h t _x32 _x14 _x17 _x19 _x31)
  have h1 : ¬ p false 3 4 := fun t => c18282 h t _x19 _x31
  have h2 : p true 3 4 := Classical.byContradiction (fun t => c16 h h1 t)
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h5 : ¬ p true 2 3 := fun t => c861 h _x32 _x31 h3 h2 t h4
  have h6 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h5)
  have h7 : ¬ p true 4 6 := fun t => c18320 h t _x14 _x17 _x19 _x31
  have h8 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h7)
  have h9 : p false 1 3 := Classical.byContradiction (fun t => c18291 h t _x14 _x17 _x19 _x31)
  have h10 : ¬ p false 0 6 := fun t => c18322 h t _x2 h0 h6 h8 h9 _x14 _x17 h1 _x19
  have h11 : p true 0 6 := Classical.byContradiction (fun t => c6 h h10 t)
  have h12 : ¬ p true 0 3 := fun t => c567 h h11 t h2 h3 _x31 _x32
  have h13 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h12)
  have h14 : ¬ p false 0 4 := fun t => c4881 h t h13 h0 _x2
  have h15 : ¬ p false 5 6 := fun t => c18324 h t h13 _x2 h0 _x14 _x17 _x19 _x31
  have h16 : ¬ p false 1 6 := fun t => c18325 h t h15 h13 h10 _x2 h0 h6 h8 _x14 _x17 h1 _x19
  have h17 : p false 2 4 := Classical.byContradiction (fun t => c18302 h h16 h10 h13 t h15 h0 h9 _x14 _x19 _x31)
  have h18 : ¬ p false 1 4 := fun t => c48 h h13 h0 t h17 _x14 _x17
  have h19 : ¬ p false 3 6 := fun t => c164 h _x2 h0 h9 t h8 h17
  exact c1824 h h14 h18 h1 _x19 h10 h16 h19 h15
theorem c18327 (_x32 : p true 1 6) (_x14 : p false 2 5) (_x17 : p false 3 5) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p true 4 6 := fun t => c18320 h t _x14 _x17 _x19 _x31
  have h2 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h1)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c18291 h t _x14 _x17 _x19 _x31)
  have h4 : ¬ p false 3 4 := fun t => c18282 h t _x19 _x31
  have h5 : p true 3 4 := Classical.byContradiction (fun t => c16 h h4 t)
  have h6 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h7 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h8 : ¬ p true 2 3 := fun t => c861 h _x32 _x31 h7 h5 t h6
  have h9 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h8)
  have h10 : p false 0 1 := Classical.byContradiction (fun t => c18321 h t _x32 _x14 _x17 _x19 _x31)
  have h11 : ¬ p false 0 2 := fun t => c18326 h t _x32 _x14 _x17 _x19 _x31
  have h12 : p true 0 2 := Classical.byContradiction (fun t => c2 h h11 t)
  have h13 : ¬ p true 0 4 := fun t => c461 h t h12 h6 _x32 _x31 h7
  have h14 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h13)
  have h15 : ¬ p false 2 4 := fun t => c42 h h14 h10 h3 _x17 _x14 t
  have h16 : ¬ p false 3 6 := fun t => c144 h h14 h10 h0 h9 t h2
  have h17 : ¬ p false 2 6 := fun t => c17592 h h14 h9 h2 h3 t
  have h18 : p true 2 4 := Classical.byContradiction (fun t => c13 h h15 t)
  have h19 : p true 3 6 := Classical.byContradiction (fun t => c18 h h16 t)
  have h20 : ¬ p true 0 6 := fun t => c447 h t h12 h18 h7 _x31 _x32
  have h21 : ¬ p true 0 5 := fun t => c659 h t h12 h6 h19 h5 h7
  have h22 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h20)
  have h23 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h21)
  exact c11918 h h9 h17 h10 h4 h14 h16 h0 _x17 h15 h22 h23
theorem c18328 (_x6 : p false 0 6) (_x23 : p true 0 2) (_x1 : p false 0 1) (_x14 : p false 2 5) (_x17 : p false 3 5) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p true 4 6 := fun t => c18320 h t _x14 _x17 _x19 _x31
  have h2 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h1)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c18291 h t _x14 _x17 _x19 _x31)
  have h4 : ¬ p true 1 6 := fun t => c18327 h t _x14 _x17 _x19 _x31
  have h5 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h4)
  have h6 : ¬ p false 2 4 := fun t => c810 h h5 h3 _x17 _x14 t h2
  have h7 : p true 2 4 := Classical.byContradiction (fun t => c13 h h6 t)
  have h8 : ¬ p false 3 4 := fun t => c18282 h t _x19 _x31
  have h9 : p true 3 4 := Classical.byContradiction (fun t => c16 h h8 t)
  have h10 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h11 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h12 : ¬ p false 3 6 := fun t => c266 h _x6 _x1 h0 _x14 _x17 t
  have h13 : ¬ p false 0 3 := fun t => c364 h _x6 t _x17 _x14 h0 h5
  have h14 : p true 3 6 := Classical.byContradiction (fun t => c18 h h12 t)
  have h15 : p true 0 3 := Classical.byContradiction (fun t => c3 h h13 t)
  have h16 : ¬ p true 1 2 := fun t => c779 h _x31 t h10 h14 h9 h11
  have h17 : ¬ p true 1 3 := fun t => c819 h _x31 t h14 h10 h7 h11
  have h18 : ¬ p true 0 5 := fun t => c699 h t h15 h14 h10 h7 h11
  have h19 : ¬ p true 5 6 := fun t => c669 h h15 _x23 h10 t h11 h9
  have h20 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h18)
  have h21 : ¬ p false 2 3 := fun t => c376 h _x6 h20 _x14 t h3 h5
  have h22 : ¬ p false 1 4 := fun t => c614 h _x6 h20 _x17 h3 t h2
  have h23 : p true 2 3 := Classical.byContradiction (fun t => c12 h h21 t)
  have h24 : p true 1 4 := Classical.byContradiction (fun t => c9 h h22 t)
  have h25 : ¬ p true 0 1 := fun t => c67 h h15 t _x31 h11 h7 h23
  have h26 : ¬ p true 2 5 := fun t => c841 h _x31 h24 h9 h14 h10 t
  have h27 : ¬ p true 3 5 := fun t => c833 h _x31 h24 h7 h10 h14 t
  exact c1355 h h25 h16 h17 h4 h18 h26 h27 h19
theorem c18329 (_x33 : p true 2 3) (_x23 : p true 0 2) (_x1 : p false 0 1) (_x14 : p false 2 5) (_x17 : p false 3 5) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h2 : ¬ p true 4 6 := fun t => c18320 h t _x14 _x17 _x19 _x31
  have h3 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h2)
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c18291 h t _x14 _x17 _x19 _x31)
  have h5 : ¬ p true 1 6 := fun t => c18327 h t _x14 _x17 _x19 _x31
  have h6 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h5)
  have h7 : ¬ p false 2 4 := fun t => c810 h h6 h4 _x17 _x14 t h3
  have h8 : p true 2 4 := Classical.byContradiction (fun t => c13 h h7 t)
  have h9 : ¬ p false 0 6 := fun t => c18328 h t _x23 _x1 _x14 _x17 _x19 _x31
  have h10 : p true 0 6 := Classical.byContradiction (fun t => c6 h h9 t)
  have h11 : ¬ p true 0 1 := fun t => c411 h h10 t _x31 h1 h8 h0
  have h12 : ¬ p false 3 4 := fun t => c18282 h t _x19 _x31
  have h13 : p true 3 4 := Classical.byContradiction (fun t => c16 h h12 t)
  have h14 : ¬ p true 0 5 := fun t => c741 h h10 t h1 h13 _x33 h0
  have h15 : ¬ p true 5 6 := fun t => c623 h h10 _x23 _x33 h13 h1 t
  have h16 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h14)
  have h17 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h15)
  have h18 : ¬ p false 0 4 := fun t => c606 h h16 t h3 h6 h4 _x17
  have h19 : p true 0 4 := Classical.byContradiction (fun t => c4 h h18 t)
  have h20 : ¬ p true 1 3 := fun t => c85 h h19 _x23 _x33 t _x31 h1
  have h21 : ¬ p true 1 2 := fun t => c483 h h10 h19 h1 _x31 t h0
  have h22 : ¬ p true 3 5 := fun t => c725 h h10 h19 h1 t _x33 h0
  have h23 : ¬ p true 0 3 := fun t => c18313 h _x33 h5 t h20 h11 h10 h21 _x1 h4 _x14 _x17 h13 h0 h1
  have h24 : p true 2 5 := Classical.byContradiction (fun t => c1355 h h11 h21 h20 h5 h14 t h22 h15)
  have h25 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h23)
  have h26 : ¬ p true 1 4 := fun t => c471 h h10 h19 t _x31 h24 h0
  have h27 : ¬ p false 1 4 := fun t => c524 h h25 _x1 t h3 h17 _x17
  exact c9 h h27 h26
theorem c18330 (_x5 : p false 0 5) (_x23 : p true 0 2) (_x1 : p false 0 1) (_x14 : p false 2 5) (_x17 : p false 3 5) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p true 2 3 := fun t => c18329 h t _x23 _x1 _x14 _x17 _x19 _x31
  have h2 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h1)
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h4 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h5 : ¬ p true 4 6 := fun t => c18320 h t _x14 _x17 _x19 _x31
  have h6 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h5)
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c18291 h t _x14 _x17 _x19 _x31)
  have h8 : ¬ p true 1 6 := fun t => c18327 h t _x14 _x17 _x19 _x31
  have h9 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h8)
  have h10 : ¬ p false 2 4 := fun t => c810 h h9 h7 _x17 _x14 t h6
  have h11 : p true 2 4 := Classical.byContradiction (fun t => c13 h h10 t)
  have h12 : ¬ p false 0 6 := fun t => c18328 h t _x23 _x1 _x14 _x17 _x19 _x31
  have h13 : p true 0 6 := Classical.byContradiction (fun t => c6 h h12 t)
  have h14 : ¬ p true 0 1 := fun t => c411 h h13 t _x31 h4 h11 h3
  have h15 : ¬ p false 3 4 := fun t => c18282 h t _x19 _x31
  have h16 : p true 3 4 := Classical.byContradiction (fun t => c16 h h15 t)
  have h17 : ¬ p false 0 4 := fun t => c606 h _x5 t h6 h9 h7 _x17
  have h18 : ¬ p false 3 6 := fun t => c302 h _x5 _x1 h9 t h2 _x14
  have h19 : ¬ p false 2 6 := fun t => c298 h _x5 _x1 h9 t h2 _x17
  have h20 : p true 0 4 := Classical.byContradiction (fun t => c4 h h17 t)
  have h21 : p true 3 6 := Classical.byContradiction (fun t => c18 h h18 t)
  have h22 : p false 5 6 := Classical.byContradiction (fun t => c1818 h h17 h10 h15 _x19 h12 h19 h18 t)
  have h23 : ¬ p true 1 2 := fun t => c483 h h13 h20 h4 _x31 t h3
  have h24 : ¬ p true 1 3 := fun t => c603 h h13 h20 h4 _x31 t h21
  have h25 : ¬ p true 0 5 := fun t => c659 h t _x23 h3 h21 h16 h4
  have h26 : ¬ p true 2 5 := fun t => c651 h h13 _x23 t h4 h16 h21
  have h27 : ¬ p true 3 5 := fun t => c639 h h13 _x23 h11 h4 t h21
  have h28 : ¬ p false 0 3 := fun t => c356 h _x5 t h2 h0 h9 h22
  have h29 : p true 5 6 := Classical.byContradiction (fun t => c1355 h h14 h23 h24 h8 h25 h26 h27 t)
  have h30 : p true 0 3 := Classical.byContradiction (fun t => c3 h h28 t)
  exact c669 h h30 _x23 h3 h29 h4 h16
theorem c18331 (_x23 : p true 0 2) (_x1 : p false 0 1) (_x14 : p false 2 5) (_x17 : p false 3 5) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p true 4 6 := fun t => c18320 h t _x14 _x17 _x19 _x31
  have h2 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h1)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c18291 h t _x14 _x17 _x19 _x31)
  have h4 : ¬ p true 1 6 := fun t => c18327 h t _x14 _x17 _x19 _x31
  have h5 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h4)
  have h6 : ¬ p false 2 4 := fun t => c810 h h5 h3 _x17 _x14 t h2
  have h7 : p true 2 4 := Classical.byContradiction (fun t => c13 h h6 t)
  have h8 : ¬ p false 3 4 := fun t => c18282 h t _x19 _x31
  have h9 : p true 3 4 := Classical.byContradiction (fun t => c16 h h8 t)
  have h10 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h11 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h12 : ¬ p false 0 6 := fun t => c18328 h t _x23 _x1 _x14 _x17 _x19 _x31
  have h13 : p true 0 6 := Classical.byContradiction (fun t => c6 h h12 t)
  have h14 : ¬ p false 0 5 := fun t => c18330 h t _x23 _x1 _x14 _x17 _x19 _x31
  have h15 : p true 0 5 := Classical.byContradiction (fun t => c5 h h14 t)
  have h16 : ¬ p true 3 6 := fun t => c659 h h15 _x23 h10 t h9 h11
  have h17 : ¬ p true 1 4 := fun t => c493 h h13 h15 _x31 t h7 h10
  have h18 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h16)
  have h19 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h17)
  exact c768 h h19 h0 _x14 _x17 h18 h2
theorem c18332 (_x26 : p true 0 5) (_x6 : ¬ p false 0 6) (_x2 : p false 0 2) (_x1 : p false 0 1) (_x34 : p true 2 4) (_x11 : p false 1 6) (_x20 : p false 4 6) (_x14 : p false 2 5) (_x17 : p false 3 5) (_x16 : ¬ p false 3 4) (_x36 : p true 2 6) (_x19 : ¬ p false 4 5) : False := by
  have h0 : ¬ p false 3 6 := fun t => c304 h _x2 _x1 _x11 t _x17 _x14
  have h1 : p true 3 6 := Classical.byContradiction (fun t => c18 h h0 t)
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h4 : ¬ p true 2 3 := fun t => c739 h h2 _x26 h3 _x34 t h1
  have h5 : ¬ p true 0 3 := fun t => c699 h _x26 t h1 _x36 _x34 h3
  have h6 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h4)
  have h7 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h5)
  have h8 : ¬ p false 5 6 := fun t => c308 h _x2 _x1 _x11 t _x17 h6
  exact c18325 h _x11 h8 h7 _x6 _x2 _x1 h6 _x20 _x14 _x17 _x16 _x19
theorem c18333 (_x1 : p false 0 1) (_x14 : p false 2 5) (_x17 : p false 3 5) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p true 4 6 := fun t => c18320 h t _x14 _x17 _x19 _x31
  have h2 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h1)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c18291 h t _x14 _x17 _x19 _x31)
  have h4 : ¬ p true 1 6 := fun t => c18327 h t _x14 _x17 _x19 _x31
  have h5 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h4)
  have h6 : ¬ p false 2 4 := fun t => c810 h h5 h3 _x17 _x14 t h2
  have h7 : p true 2 4 := Classical.byContradiction (fun t => c13 h h6 t)
  have h8 : ¬ p false 3 4 := fun t => c18282 h t _x19 _x31
  have h9 : p true 3 4 := Classical.byContradiction (fun t => c16 h h8 t)
  have h10 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h11 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h12 : ¬ p true 0 2 := fun t => c18331 h t _x1 _x14 _x17 _x19 _x31
  have h13 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h12)
  have h14 : ¬ p false 0 6 := fun t => c334 h t h13 _x14 _x17 h3 h5
  have h15 : ¬ p false 3 6 := fun t => c304 h h13 _x1 h5 t _x17 _x14
  have h16 : p true 0 6 := Classical.byContradiction (fun t => c6 h h14 t)
  have h17 : p true 3 6 := Classical.byContradiction (fun t => c18 h h15 t)
  have h18 : ¬ p true 0 1 := fun t => c411 h h16 t _x31 h11 h7 h10
  have h19 : ¬ p true 1 2 := fun t => c779 h _x31 t h10 h17 h9 h11
  have h20 : ¬ p true 1 3 := fun t => c819 h _x31 t h17 h10 h7 h11
  have h21 : ¬ p true 0 5 := fun t => c18332 h t h14 h13 _x1 h7 h5 h2 _x14 _x17 h8 h10 _x19
  have h22 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h21)
  have h23 : p false 5 6 := Classical.byContradiction (fun t => c18305 h h5 h22 h13 h6 t h3 _x14 _x17 h8 _x19)
  have h24 : ¬ p false 0 3 := fun t => c320 h t h13 h0 h5 h23 _x17
  have h25 : ¬ p false 2 3 := fun t => c308 h h13 _x1 h5 h23 _x17 t
  have h26 : p true 0 3 := Classical.byContradiction (fun t => c3 h h24 t)
  have h27 : p true 2 3 := Classical.byContradiction (fun t => c12 h h25 t)
  exact c18313 h h27 h4 h26 h20 h18 h16 h19 _x1 h3 _x14 _x17 h9 h10 h11
theorem c18334 (_x14 : p false 2 5) (_x17 : p false 3 5) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 3 4 := fun t => c18282 h t _x19 _x31
  have h2 : p true 3 4 := Classical.byContradiction (fun t => c16 h h1 t)
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h4 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c18291 h t _x14 _x17 _x19 _x31)
  have h6 : ¬ p true 4 6 := fun t => c18320 h t _x14 _x17 _x19 _x31
  have h7 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h6)
  have h8 : ¬ p true 1 6 := fun t => c18327 h t _x14 _x17 _x19 _x31
  have h9 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h8)
  have h10 : ¬ p false 2 4 := fun t => c810 h h9 h5 _x17 _x14 t h7
  have h11 : p true 2 4 := Classical.byContradiction (fun t => c13 h h10 t)
  have h12 : ¬ p false 0 1 := fun t => c18333 h t _x14 _x17 _x19 _x31
  have h13 : p true 0 1 := Classical.byContradiction (fun t => c1 h h12 t)
  have h14 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t h12)
  have h15 : ¬ p true 0 6 := fun t => c411 h t h13 _x31 h4 h11 h3
  have h16 : ¬ p true 5 6 := fun t => c415 h h14 h13 _x31 t h3 h11
  have h17 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h15)
  have h18 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h16)
  have h19 : ¬ p false 0 2 := fun t => c334 h h17 t _x14 _x17 h5 h9
  have h20 : ¬ p false 0 3 := fun t => c364 h h17 t _x17 _x14 h0 h9
  have h21 : p true 0 2 := Classical.byContradiction (fun t => c2 h h19 t)
  have h22 : ¬ p true 2 3 := fun t => c69 h h21 h13 _x31 h4 h2 t
  have h23 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h22)
  have h24 : ¬ p false 0 5 := fun t => c380 h h17 t _x17 h23 h0 h9
  have h25 : ¬ p false 1 4 := fun t => c748 h t h0 h23 _x17 h18 h7
  exact c1036 h h12 h19 h20 h24 h25 h10 h1 _x19
theorem c18335 (_x34 : p true 2 4) (_x27 : ¬ p true 0 6) (_x23 : p true 0 2) (_x1 : ¬ p false 0 1) (_x35 : p true 2 5) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : ¬ p false 3 4 := fun t => c18282 h t _x19 _x31
  have h3 : p true 3 4 := Classical.byContradiction (fun t => c16 h h2 t)
  have h4 : ¬ p true 1 3 := fun t => c41 h _x23 h1 t h3 h0 _x35
  have h5 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h6 : ¬ p true 2 3 := fun t => c59 h h5 h1 _x31 _x35 t h3
  have h7 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h8 : ¬ p true 1 6 := fun t => c421 h h5 h1 t h7 _x35 h0
  have h9 : ¬ p true 4 6 := fun t => c409 h h5 h1 _x31 _x35 h7 t
  have h10 : ¬ p true 0 3 := fun t => c61 h t h1 _x31 _x35 _x34 h3
  have h11 : ¬ p true 5 6 := fun t => c415 h h5 h1 _x31 t h7 _x34
  have h12 : ¬ p true 3 5 := fun t => c65 h _x23 h1 _x31 t h3 _x34
  exact c1754 h h10 h4 h6 h12 _x27 h8 h9 h11
theorem c18336 (_x27 : ¬ p true 0 6) (_x2 : ¬ p false 0 2) (_x1 : ¬ p false 0 1) (_x17 : p false 3 5) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 2 5 := fun t => c18334 h t _x17 _x19 _x31
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h h1 t)
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h5 : ¬ p false 3 4 := fun t => c18282 h t _x19 _x31
  have h6 : p true 3 4 := Classical.byContradiction (fun t => c16 h h5 t)
  have h7 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h8 : ¬ p true 1 3 := fun t => c41 h h7 h4 t h6 h3 h2
  have h9 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h8)
  have h10 : ¬ p false 0 4 := fun t => c17144 h t h9 _x1
  have h11 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h12 : ¬ p true 2 3 := fun t => c59 h h11 h4 _x31 h2 t h6
  have h13 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h12)
  have h14 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h15 : ¬ p true 1 6 := fun t => c421 h h11 h4 t h14 h2 h3
  have h16 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h15)
  have h17 : ¬ p true 4 6 := fun t => c409 h h11 h4 _x31 h2 h14 t
  have h18 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h17)
  have h19 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h20 : ¬ p true 2 4 := fun t => c18335 h t _x27 h7 _x1 h2 _x19 _x31
  have h21 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h20)
  have h22 : ¬ p false 5 6 := fun t => c764 h h9 h0 h21 h18 t _x17
  have h23 : ¬ p false 0 3 := fun t => c226 h h19 t h9 h0 h21 h18
  have h24 : ¬ p false 1 5 := fun t => c854 h h16 t _x17 h13 h21 h18
  exact c1084 h _x1 _x2 h23 h10 h24 h1 _x19 h22
theorem c18337 (_x2 : ¬ p false 0 2) (_x1 : ¬ p false 0 1) (_x17 : p false 3 5) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h2 : ¬ p false 2 5 := fun t => c18334 h t _x17 _x19 _x31
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h h2 t)
  have h4 : ¬ p false 3 4 := fun t => c18282 h t _x19 _x31
  have h5 : p true 3 4 := Classical.byContradiction (fun t => c16 h h4 t)
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h7 : ¬ p true 2 3 := fun t => c59 h h1 h6 _x31 h3 t h5
  have h8 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h7)
  have h9 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h10 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h11 : ¬ p true 1 6 := fun t => c421 h h1 h6 t h9 h3 h10
  have h12 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h11)
  have h13 : ¬ p true 4 6 := fun t => c409 h h1 h6 _x31 h3 h9 t
  have h14 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h13)
  have h15 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h16 : ¬ p true 1 3 := fun t => c41 h h15 h6 t h5 h10 h3
  have h17 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h16)
  have h18 : ¬ p false 0 4 := fun t => c17144 h t h17 _x1
  have h19 : p true 0 6 := Classical.byContradiction (fun t => c18336 h t _x2 _x1 _x17 _x19 _x31)
  have h20 : ¬ p true 2 4 := fun t => c411 h h19 h6 _x31 h10 t h9
  have h21 : ¬ p true 1 4 := fun t => c471 h h19 h1 t _x31 h3 h9
  have h22 : ¬ p true 0 3 := fun t => c687 h h19 t h5 h10 h3 h9
  have h23 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h20)
  have h24 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h21)
  have h25 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h22)
  have h26 : ¬ p false 5 6 := fun t => c764 h h17 h0 h23 h14 t _x17
  have h27 : ¬ p false 1 5 := fun t => c854 h h12 t _x17 h8 h23 h14
  have h28 : ¬ p false 0 6 := fun t => c238 h t h25 h8 h23 h24 h12
  exact c1074 h _x1 _x2 h18 h28 h27 h2 _x19 h26
theorem c18338 (_x27 : p true 0 6) (_x8 : p false 1 3) (_x2 : p false 0 2) (_x11 : p false 1 6) (_x20 : p false 4 6) (_x22 : p true 0 1) (_x35 : p true 2 5) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p false 3 4 := fun t => c18282 h t _x19 _x31
  have h1 : p true 3 4 := Classical.byContradiction (fun t => c16 h h0 t)
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h4 : ¬ p true 2 4 := fun t => c411 h _x27 _x22 _x31 h3 t h2
  have h5 : ¬ p true 0 3 := fun t => c687 h _x27 t h1 h3 _x35 h2
  have h6 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h4)
  have h7 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h5)
  exact c216 h h7 _x2 h6 _x20 _x11 _x8
theorem c18339 (_x23 : p true 0 2) (_x1 : ¬ p false 0 1) (_x17 : p false 3 5) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 0 2 := Classical.byContradiction (fun t => c18337 h t _x1 _x17 _x19 _x31)
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h3 : ¬ p false 2 5 := fun t => c18334 h t _x17 _x19 _x31
  have h4 : p true 2 5 := Classical.byContradiction (fun t => c14 h h3 t)
  have h5 : ¬ p false 3 4 := fun t => c18282 h t _x19 _x31
  have h6 : p true 3 4 := Classical.byContradiction (fun t => c16 h h5 t)
  have h7 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h8 : ¬ p true 2 3 := fun t => c59 h h2 h7 _x31 h4 t h6
  have h9 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h8)
  have h10 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h11 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h12 : ¬ p true 1 6 := fun t => c421 h h2 h7 t h10 h4 h11
  have h13 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h12)
  have h14 : ¬ p true 4 6 := fun t => c409 h h2 h7 _x31 h4 h10 t
  have h15 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h14)
  have h16 : ¬ p true 1 3 := fun t => c41 h _x23 h7 t h6 h11 h4
  have h17 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h16)
  have h18 : ¬ p true 0 6 := fun t => c18338 h t h17 h1 h13 h15 h7 h4 _x19 _x31
  have h19 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h18)
  have h20 : ¬ p false 1 4 := fun t => c202 h h19 h1 h9 h17 t h15
  have h21 : ¬ p false 5 6 := fun t => c310 h h19 h1 h0 h17 _x17 t
  have h22 : p true 1 4 := Classical.byContradiction (fun t => c9 h h20 t)
  have h23 : p true 5 6 := Classical.byContradiction (fun t => c21 h h21 t)
  exact c465 h h2 _x23 h10 h23 _x31 h22
theorem c18340 (_x27 : ¬ p true 0 6) (_x1 : ¬ p false 0 1) (_x17 : p false 3 5) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p true 0 2 := fun t => c18339 h t _x1 _x17 _x19 _x31
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c18337 h t _x1 _x17 _x19 _x31)
  have h3 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h4 : ¬ p false 2 5 := fun t => c18334 h t _x17 _x19 _x31
  have h5 : p true 2 5 := Classical.byContradiction (fun t => c14 h h4 t)
  have h6 : ¬ p false 3 4 := fun t => c18282 h t _x19 _x31
  have h7 : p true 3 4 := Classical.byContradiction (fun t => c16 h h6 t)
  have h8 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h9 : ¬ p true 2 3 := fun t => c59 h h3 h8 _x31 h5 t h7
  have h10 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h9)
  have h11 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h12 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h13 : ¬ p true 1 6 := fun t => c421 h h3 h8 t h11 h5 h12
  have h14 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h13)
  have h15 : ¬ p true 4 6 := fun t => c409 h h3 h8 _x31 h5 h11 t
  have h16 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h15)
  have h17 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h18 : ¬ p false 0 5 := fun t => c380 h h17 t _x17 h10 h0 h14
  have h19 : p true 0 5 := Classical.byContradiction (fun t => c5 h h18 t)
  have h20 : ¬ p true 1 3 := fun t => c10284 h h19 t
  have h21 : ¬ p true 3 6 := fun t => c721 h h19 h3 h7 t h11 h5
  have h22 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h20)
  have h23 : ¬ p false 1 4 := fun t => c202 h h17 h2 h10 h22 t h16
  have h24 : ¬ p false 5 6 := fun t => c310 h h17 h2 h0 h22 _x17 t
  have h25 : p true 1 4 := Classical.byContradiction (fun t => c9 h h23 t)
  have h26 : p true 5 6 := Classical.byContradiction (fun t => c21 h h24 t)
  have h27 : ¬ p true 1 2 := fun t => c469 h h19 h3 h25 t h11 h26
  have h28 : ¬ p true 2 4 := fun t => c415 h h3 h8 _x31 h26 h11 t
  exact c1611 h h1 h27 h9 h28 _x27 h13 h21 h15
theorem c18341 (_x1 : ¬ p false 0 1) (_x17 : p false 3 5) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p false 2 5 := fun t => c18334 h t _x17 _x19 _x31
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c14 h h0 t)
  have h2 : ¬ p false 3 4 := fun t => c18282 h t _x19 _x31
  have h3 : p true 3 4 := Classical.byContradiction (fun t => c16 h h2 t)
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h5 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h7 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h8 : ¬ p true 4 6 := fun t => c409 h h7 h6 _x31 h1 h4 t
  have h9 : ¬ p true 1 6 := fun t => c421 h h7 h6 t h4 h1 h5
  have h10 : ¬ p true 2 3 := fun t => c59 h h7 h6 _x31 h1 t h3
  have h11 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h8)
  have h12 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h9)
  have h13 : p false 0 2 := Classical.byContradiction (fun t => c18337 h t _x1 _x17 _x19 _x31)
  have h14 : ¬ p true 0 2 := fun t => c18339 h t _x1 _x17 _x19 _x31
  have h15 : p true 0 6 := Classical.byContradiction (fun t => c18340 h t _x1 _x17 _x19 _x31)
  have h16 : ¬ p true 2 4 := fun t => c411 h h15 h6 _x31 h5 t h4
  have h17 : ¬ p true 3 6 := fun t => c531 h h15 h6 _x31 h5 h3 t
  have h18 : ¬ p true 1 2 := fun t => c483 h h15 h7 h5 _x31 t h4
  have h19 : ¬ p false 1 3 := fun t => c18338 h h15 t h13 h12 h11 h6 h1 _x19 _x31
  have h20 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h16)
  have h21 : p true 5 6 := Classical.byContradiction (fun t => c1607 h h14 h18 h10 h16 h9 h17 h8 t)
  have h22 : p true 1 3 := Classical.byContradiction (fun t => c8 h h19 t)
  exact c18292 h h22 h7 h20 h21 h3 _x31
theorem c18342 (_x20 : p false 4 6) (_x27 : p true 0 6) (_x2 : p false 0 2) (_x17 : p false 3 5) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 2 5 := fun t => c18334 h t _x17 _x19 _x31
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h h1 t)
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h4 : ¬ p false 3 4 := fun t => c18282 h t _x19 _x31
  have h5 : p true 3 4 := Classical.byContradiction (fun t => c16 h h4 t)
  have h6 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h7 : ¬ p true 0 3 := fun t => c687 h _x27 t h5 h6 h2 h3
  have h8 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h7)
  have h9 : p true 0 4 := Classical.byContradiction (fun t => c17407 h t h8 _x2)
  have h10 : ¬ p true 1 4 := fun t => c471 h _x27 h9 t _x31 h2 h3
  have h11 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h10)
  have h12 : p false 0 1 := Classical.byContradiction (fun t => c18341 h t _x17 _x19 _x31)
  have h13 : ¬ p false 0 4 := fun t => c4881 h t h8 h12 _x2
  have h14 : ¬ p false 3 6 := fun t => c196 h h8 _x2 h0 h11 _x20 t
  have h15 : ¬ p false 5 6 := fun t => c524 h h8 h12 h11 _x20 t _x17
  have h16 : p true 3 6 := Classical.byContradiction (fun t => c18 h h14 t)
  have h17 : ¬ p true 1 3 := fun t => c603 h _x27 h9 h6 _x31 t h16
  have h18 : ¬ p true 2 3 := fun t => c723 h _x27 h9 h6 h2 t h16
  have h19 : ¬ p true 0 5 := fun t => c721 h t h9 h5 h16 h3 h2
  have h20 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h17)
  have h21 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h18)
  have h22 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h19)
  have h23 : ¬ p false 0 6 := fun t => c202 h t _x2 h21 h20 h11 _x20
  have h24 : ¬ p false 2 6 := fun t => c224 h h8 _x2 t _x20 h11 h20
  have h25 : ¬ p false 2 4 := fun t => c90 h h22 _x2 t h11 h20 _x17
  exact c1818 h h13 h25 h4 _x19 h23 h24 h14 h15
theorem c18343 (_x5 : p false 0 5) (_x12 : p false 2 3) (_x27 : p true 0 6) (_x2 : p false 0 2) (_x17 : p false 3 5) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 3 4 := fun t => c18282 h t _x19 _x31
  have h2 : p true 3 4 := Classical.byContradiction (fun t => c16 h h1 t)
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h4 : ¬ p false 2 5 := fun t => c18334 h t _x17 _x19 _x31
  have h5 : p true 2 5 := Classical.byContradiction (fun t => c14 h h4 t)
  have h6 : ¬ p false 4 6 := fun t => c18342 h t _x27 _x2 _x17 _x19 _x31
  have h7 : p true 4 6 := Classical.byContradiction (fun t => c20 h h6 t)
  have h8 : ¬ p true 1 3 := fun t => c809 h _x31 t h2 h7 h3 h5
  have h9 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h8)
  have h10 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h11 : ¬ p true 0 3 := fun t => c687 h _x27 t h2 h10 h5 h3
  have h12 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h11)
  have h13 : p true 0 4 := Classical.byContradiction (fun t => c17407 h t h12 _x2)
  have h14 : ¬ p true 1 4 := fun t => c471 h _x27 h13 t _x31 h5 h3
  have h15 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h14)
  have h16 : p false 0 1 := Classical.byContradiction (fun t => c18341 h t _x17 _x19 _x31)
  have h17 : ¬ p false 0 4 := fun t => c4881 h t h12 h16 _x2
  have h18 : ¬ p false 2 4 := fun t => c90 h _x5 _x2 t h15 h9 _x17
  have h19 : p true 2 4 := Classical.byContradiction (fun t => c13 h h18 t)
  have h20 : ¬ p true 1 6 := fun t => c479 h _x27 h13 h19 h5 _x31 t
  have h21 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h20)
  have h22 : ¬ p false 5 6 := fun t => c308 h _x2 h16 h21 t _x17 _x12
  have h23 : ¬ p false 0 6 := fun t => c380 h t _x5 _x17 _x12 h0 h21
  have h24 : ¬ p false 3 6 := fun t => c318 h _x5 _x2 h0 h21 t _x17
  have h25 : ¬ p false 2 6 := fun t => c338 h _x5 _x2 t h21 h9 _x17
  exact c1818 h h17 h18 h1 _x19 h23 h25 h24 h22
theorem c18344 (_x5 : ¬ p false 0 5) (_x27 : p true 0 6) (_x2 : p false 0 2) (_x17 : p false 3 5) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p false 3 4 := fun t => c18282 h t _x19 _x31
  have h1 : p true 3 4 := Classical.byContradiction (fun t => c16 h h0 t)
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h3 : ¬ p false 2 5 := fun t => c18334 h t _x17 _x19 _x31
  have h4 : p true 2 5 := Classical.byContradiction (fun t => c14 h h3 t)
  have h5 : ¬ p false 4 6 := fun t => c18342 h t _x27 _x2 _x17 _x19 _x31
  have h6 : p true 4 6 := Classical.byContradiction (fun t => c20 h h5 t)
  have h7 : ¬ p true 1 3 := fun t => c809 h _x31 t h1 h6 h2 h4
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h7)
  have h9 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h10 : ¬ p true 0 3 := fun t => c687 h _x27 t h1 h9 h4 h2
  have h11 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h10)
  have h12 : p true 0 4 := Classical.byContradiction (fun t => c17407 h t h11 _x2)
  have h13 : ¬ p true 0 1 := fun t => c409 h h12 t _x31 h4 h2 h6
  have h14 : ¬ p true 1 4 := fun t => c471 h _x27 h12 t _x31 h4 h2
  have h15 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h14)
  have h16 : ¬ p true 3 5 := fun t => c719 h _x27 h12 h1 t h4 h2
  have h17 : ¬ p true 1 2 := fun t => c483 h _x27 h12 h9 _x31 t h2
  have h18 : p false 0 1 := Classical.byContradiction (fun t => c18341 h t _x17 _x19 _x31)
  have h19 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h20 : ¬ p true 3 6 := fun t => c721 h h19 h12 h1 t h2 h4
  have h21 : p true 1 6 := Classical.byContradiction (fun t => c18086 h h20 h6 h10 h19 h16 h14 h17 h13 _x27 t h12 h2 h9)
  have h22 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h20)
  have h23 : ¬ p true 2 4 := fun t => c479 h _x27 h12 t h4 _x31 h21
  have h24 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h23)
  have h25 : ¬ p false 0 6 := fun t => c210 h t _x2 h24 h15 h8 h22
  have h26 : ¬ p false 1 6 := fun t => c212 h h11 _x2 h24 h15 t h22
  have h27 : ¬ p false 2 6 := fun t => c168 h h11 h18 h15 h24 t h22
  have h28 : ¬ p false 1 5 := fun t => c92 h h11 _x2 h24 h15 t _x17
  exact c1880 h _x5 h28 h3 _x19 h25 h26 h27 h5
theorem c18345 (_x27 : p true 0 6) (_x2 : p false 0 2) (_x17 : p false 3 5) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 2 5 := fun t => c18334 h t _x17 _x19 _x31
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h h1 t)
  have h3 : ¬ p false 3 4 := fun t => c18282 h t _x19 _x31
  have h4 : p true 3 4 := Classical.byContradiction (fun t => c16 h h3 t)
  have h5 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h6 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h7 : ¬ p true 0 3 := fun t => c687 h _x27 t h4 h6 h2 h5
  have h8 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h7)
  have h9 : p true 0 4 := Classical.byContradiction (fun t => c17407 h t h8 _x2)
  have h10 : ¬ p true 1 4 := fun t => c471 h _x27 h9 t _x31 h2 h5
  have h11 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h10)
  have h12 : ¬ p false 4 6 := fun t => c18342 h t _x27 _x2 _x17 _x19 _x31
  have h13 : p true 4 6 := Classical.byContradiction (fun t => c20 h h12 t)
  have h14 : ¬ p true 1 3 := fun t => c809 h _x31 t h4 h13 h5 h2
  have h15 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h14)
  have h16 : p false 0 5 := Classical.byContradiction (fun t => c18344 h t _x27 _x2 _x17 _x19 _x31)
  have h17 : ¬ p false 2 4 := fun t => c90 h h16 _x2 t h11 h15 _x17
  have h18 : ¬ p false 2 3 := fun t => c18343 h h16 t _x27 _x2 _x17 _x19 _x31
  have h19 : p true 2 4 := Classical.byContradiction (fun t => c13 h h17 t)
  have h20 : p true 2 3 := Classical.byContradiction (fun t => c12 h h18 t)
  have h21 : ¬ p true 1 6 := fun t => c479 h _x27 h9 h19 h2 _x31 t
  have h22 : ¬ p true 5 6 := fun t => c715 h _x27 h9 h4 h20 h2 t
  have h23 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h21)
  have h24 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h22)
  exact c320 h h8 _x2 h0 h23 h24 _x17
theorem c18346 (_x33 : p true 2 3) (_x25 : p true 0 4) (_x8 : p false 1 3) (_x2 : p false 0 2) (_x17 : p false 3 5) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p true 0 6 := fun t => c18345 h t _x2 _x17 _x19 _x31
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h1)
  have h3 : ¬ p false 5 6 := fun t => c310 h h2 _x2 h0 _x8 _x17 t
  have h4 : p true 5 6 := Classical.byContradiction (fun t => c21 h h3 t)
  have h5 : p false 0 1 := Classical.byContradiction (fun t => c18341 h t _x17 _x19 _x31)
  have h6 : ¬ p false 2 5 := fun t => c18334 h t _x17 _x19 _x31
  have h7 : ¬ p false 3 4 := fun t => c18282 h t _x19 _x31
  have h8 : p true 3 4 := Classical.byContradiction (fun t => c16 h h7 t)
  have h9 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h10 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h11 : ¬ p true 1 6 := fun t => c861 h t _x31 h10 h8 _x33 h9
  have h12 : ¬ p true 0 5 := fun t => c717 h t _x25 h8 _x33 h9 h4
  have h13 : ¬ p true 0 3 := fun t => c681 h _x25 t _x33 h9 h4 h10
  have h14 : ¬ p true 1 4 := fun t => c837 h _x31 t h8 _x33 h9 h4
  have h15 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h11)
  have h16 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h12)
  have h17 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h13)
  have h18 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h14)
  have h19 : ¬ p false 3 6 := fun t => c318 h h16 _x2 h0 h15 t _x17
  have h20 : ¬ p false 2 6 := fun t => c338 h h16 _x2 t h15 _x8 _x17
  have h21 : ¬ p false 4 6 := fun t => c614 h h2 h16 _x17 _x8 h18 t
  exact c5002 h h19 h21 h6 h20 h17 _x2 h5
theorem c18347 (_x5 : p false 0 5) (_x20 : ¬ p false 4 6) (_x34 : p true 2 4) (_x25 : p true 0 4) (_x8 : p false 1 3) (_x2 : p false 0 2) (_x17 : p false 3 5) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p true 0 6 := fun t => c18345 h t _x2 _x17 _x19 _x31
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h1)
  have h3 : ¬ p false 5 6 := fun t => c310 h h2 _x2 h0 _x8 _x17 t
  have h4 : p true 5 6 := Classical.byContradiction (fun t => c21 h h3 t)
  have h5 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h6 : ¬ p false 3 4 := fun t => c18282 h t _x19 _x31
  have h7 : p true 3 4 := Classical.byContradiction (fun t => c16 h h6 t)
  have h8 : ¬ p true 1 3 := fun t => c805 h _x31 t h7 _x34 h5 h4
  have h9 : ¬ p true 0 1 := fun t => c415 h _x25 t _x31 h4 h5 _x34
  have h10 : ¬ p true 2 3 := fun t => c18346 h t _x25 _x8 _x2 _x17 _x19 _x31
  have h11 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h10)
  have h12 : p false 0 1 := Classical.byContradiction (fun t => c18341 h t _x17 _x19 _x31)
  have h13 : ¬ p false 2 5 := fun t => c18334 h t _x17 _x19 _x31
  have h14 : p true 2 5 := Classical.byContradiction (fun t => c14 h h13 t)
  have h15 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h16 : ¬ p false 1 6 := fun t => c380 h h2 _x5 _x17 h11 h0 t
  have h17 : ¬ p false 2 6 := fun t => c378 h h2 _x5 _x17 _x8 h0 t
  have h18 : p true 1 6 := Classical.byContradiction (fun t => c11 h h16 t)
  have h19 : ¬ p true 3 5 := fun t => c12544 h t h13 h17 _x25 _x2 h12 _x20
  have h20 : ¬ p true 3 6 := fun t => c853 h h18 _x31 h14 _x34 h7 t
  have h21 : ¬ p true 0 2 := fun t => c461 h _x25 t h5 h18 _x31 h15
  have h22 : ¬ p true 0 5 := fun t => c481 h t _x25 _x34 h5 h18 _x31
  exact c999 h h9 h21 h22 h1 h8 h10 h19 h20
theorem c18348 (_x9 : p false 1 4) (_x13 : ¬ p false 2 4) (_x25 : p true 0 4) (_x8 : p false 1 3) (_x2 : p false 0 2) (_x17 : p false 3 5) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h2 : ¬ p true 2 3 := fun t => c18346 h t _x25 _x8 _x2 _x17 _x19 _x31
  have h3 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h2)
  have h4 : ¬ p true 0 6 := fun t => c18345 h t _x2 _x17 _x19 _x31
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h4)
  have h6 : ¬ p false 2 5 := fun t => c18334 h t _x17 _x19 _x31
  have h7 : p true 2 5 := Classical.byContradiction (fun t => c14 h h6 t)
  have h8 : ¬ p false 3 4 := fun t => c18282 h t _x19 _x31
  have h9 : p true 3 4 := Classical.byContradiction (fun t => c16 h h8 t)
  have h10 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h11 : ¬ p false 4 6 := fun t => c202 h h5 _x2 h3 _x8 _x9 t
  have h12 : ¬ p false 0 5 := fun t => c18347 h t h11 h1 _x25 _x8 _x2 _x17 _x19 _x31
  have h13 : p true 0 5 := Classical.byContradiction (fun t => c5 h h12 t)
  have h14 : ¬ p true 3 6 := fun t => c721 h h13 _x25 h9 t h10 h7
  have h15 : ¬ p true 1 6 := fun t => c481 h h13 _x25 h1 h10 t _x31
  have h16 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h14)
  have h17 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h15)
  have h18 : ¬ p false 1 5 := fun t => c314 h h5 _x2 h0 t _x17 h16
  have h19 : ¬ p false 0 4 := fun t => c208 h t _x2 h3 h16 h17 _x9
  exact c2151 h h6 h18 h12 _x13 h8 h0 h11 h19 h5 _x2 _x8
theorem c18349 (_x5 : ¬ p false 0 5) (_x10 : ¬ p false 1 5) (_x18 : p false 3 6) (_x9 : ¬ p false 1 4) (_x13 : ¬ p false 2 4) (_x12 : p false 2 3) (_x21 : ¬ p false 5 6) (_x1 : p false 0 1) (_x14 : ¬ p false 2 5) (_x16 : ¬ p false 3 4) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c1765 h _x9 _x13 _x16 t _x5 _x10 _x14 _x21)
  have h2 : p false 0 4 := Classical.byContradiction (fun t => c1785 h t _x9 _x13 _x16 _x5 _x10 _x14 _x21)
  exact c144 h h2 _x1 h0 _x12 _x18 h1
theorem c18350 (_x13 : ¬ p false 2 4) (_x25 : p true 0 4) (_x8 : p false 1 3) (_x2 : p false 0 2) (_x17 : p false 3 5) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p true 2 3 := fun t => c18346 h t _x25 _x8 _x2 _x17 _x19 _x31
  have h2 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h1)
  have h3 : ¬ p true 0 6 := fun t => c18345 h t _x2 _x17 _x19 _x31
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h3)
  have h5 : ¬ p false 5 6 := fun t => c310 h h4 _x2 h0 _x8 _x17 t
  have h6 : p true 5 6 := Classical.byContradiction (fun t => c21 h h5 t)
  have h7 : p false 0 1 := Classical.byContradiction (fun t => c18341 h t _x17 _x19 _x31)
  have h8 : ¬ p false 2 5 := fun t => c18334 h t _x17 _x19 _x31
  have h9 : p true 2 5 := Classical.byContradiction (fun t => c14 h h8 t)
  have h10 : ¬ p false 3 4 := fun t => c18282 h t _x19 _x31
  have h11 : p true 3 4 := Classical.byContradiction (fun t => c16 h h10 t)
  have h12 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h13 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h14 : ¬ p true 0 1 := fun t => c415 h _x25 t _x31 h6 h12 h13
  have h15 : ¬ p true 1 3 := fun t => c805 h _x31 t h11 h13 h12 h6
  have h16 : ¬ p false 1 4 := fun t => c18348 h t _x13 _x25 _x8 _x2 _x17 _x19 _x31
  have h17 : p true 1 4 := Classical.byContradiction (fun t => c9 h h16 t)
  have h18 : ¬ p true 0 2 := fun t => c465 h _x25 t h12 h6 _x31 h17
  have h19 : ¬ p true 3 6 := fun t => c841 h _x31 h17 h11 t h12 h9
  have h20 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h19)
  have h21 : ¬ p false 1 5 := fun t => c314 h h4 _x2 h0 t _x17 h20
  have h22 : p false 0 5 := Classical.byContradiction (fun t => c18349 h t h21 h20 h16 _x13 h2 h5 h7 h8 h10)
  have h23 : ¬ p false 1 6 := fun t => c380 h h4 h22 _x17 h2 h0 t
  have h24 : p true 1 6 := Classical.byContradiction (fun t => c11 h h23 t)
  have h25 : ¬ p true 3 5 := fun t => c839 h h24 h17 h11 t h9 h12
  exact c3587 h h3 h18 h14 h1 h24 h19 h17 h15 h25 h12 h9
theorem c18351 (_x9 : ¬ p false 1 4) (_x25 : p true 0 4) (_x8 : p false 1 3) (_x2 : p false 0 2) (_x17 : p false 3 5) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h2 : ¬ p false 2 5 := fun t => c18334 h t _x17 _x19 _x31
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h h2 t)
  have h4 : p false 0 1 := Classical.byContradiction (fun t => c18341 h t _x17 _x19 _x31)
  have h5 : ¬ p true 2 3 := fun t => c18346 h t _x25 _x8 _x2 _x17 _x19 _x31
  have h6 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h5)
  have h7 : ¬ p true 0 6 := fun t => c18345 h t _x2 _x17 _x19 _x31
  have h8 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h7)
  have h9 : p false 2 4 := Classical.byContradiction (fun t => c18350 h t _x25 _x8 _x2 _x17 _x19 _x31)
  have h10 : ¬ p false 4 6 := fun t => c154 h h8 h4 _x8 h6 h9 t
  have h11 : p true 4 6 := Classical.byContradiction (fun t => c20 h h10 t)
  have h12 : ¬ p true 0 1 := fun t => c409 h _x25 t _x31 h3 h1 h11
  have h13 : ¬ p true 1 3 := fun t => c11192 h h9 h7 t
  have h14 : ¬ p false 5 6 := fun t => c310 h h8 _x2 h0 _x8 _x17 t
  have h15 : p true 5 6 := Classical.byContradiction (fun t => c21 h h14 t)
  have h16 : ¬ p false 3 4 := fun t => c18282 h t _x19 _x31
  have h17 : p true 3 4 := Classical.byContradiction (fun t => c16 h h16 t)
  have h18 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h19 : ¬ p true 0 2 := fun t => c465 h _x25 t h1 h15 _x31 h18
  have h20 : ¬ p true 3 6 := fun t => c841 h _x31 h18 h17 t h1 h3
  have h21 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h20)
  have h22 : ¬ p false 1 5 := fun t => c314 h h8 _x2 h0 t _x17 h21
  have h23 : ¬ p false 0 4 := fun t => c254 h h8 t h9 h0 _x8 h21
  have h24 : p false 0 5 := Classical.byContradiction (fun t => c1775 h h23 _x9 h16 h10 t h22 h2 h14)
  have h25 : ¬ p false 1 6 := fun t => c380 h h8 h24 _x17 h6 h0 t
  have h26 : ¬ p false 2 6 := fun t => c378 h h8 h24 _x17 _x8 h0 t
  have h27 : p true 1 6 := Classical.byContradiction (fun t => c11 h h25 t)
  have h28 : ¬ p true 3 5 := fun t => c18180 h h26 h6 _x8 t h4 _x2 _x25 h9 h2
  exact c3587 h h7 h19 h12 h5 h27 h20 h18 h13 h28 h1 h3
theorem c18352 (_x25 : p true 0 4) (_x8 : p false 1 3) (_x2 : p false 0 2) (_x17 : p false 3 5) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p true 0 6 := fun t => c18345 h t _x2 _x17 _x19 _x31
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h0)
  have h2 : ¬ p false 2 5 := fun t => c18334 h t _x17 _x19 _x31
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h h2 t)
  have h4 : ¬ p false 3 4 := fun t => c18282 h t _x19 _x31
  have h5 : p true 3 4 := Classical.byContradiction (fun t => c16 h h4 t)
  have h6 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h7 : p false 2 4 := Classical.byContradiction (fun t => c18350 h t _x25 _x8 _x2 _x17 _x19 _x31)
  have h8 : p false 1 4 := Classical.byContradiction (fun t => c18351 h t _x25 _x8 _x2 _x17 _x19 _x31)
  have h9 : ¬ p false 0 5 := fun t => c90 h t _x2 h7 h8 _x8 _x17
  have h10 : ¬ p false 3 6 := fun t => c210 h h1 _x2 h7 h8 _x8 t
  have h11 : p true 0 5 := Classical.byContradiction (fun t => c5 h h9 t)
  have h12 : p true 3 6 := Classical.byContradiction (fun t => c18 h h10 t)
  exact c721 h h11 _x25 h5 h12 h6 h3
theorem c18353 (_x5 : ¬ p false 0 5) (_x3 : ¬ p false 0 3) (_x4 : p false 0 4) (_x21 : ¬ p false 5 6) (_x8 : p false 1 3) (_x2 : p false 0 2) (_x1 : p false 0 1) (_x14 : ¬ p false 2 5) (_x16 : ¬ p false 3 4) (_x36 : p true 2 6) (_x19 : ¬ p false 4 5) : False := by
  have h0 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h1 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h3 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h4 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h5 : ¬ p true 2 4 := fun t => c685 h h4 h0 h3 t _x36 h1
  have h6 : ¬ p true 4 6 := fun t => c689 h h4 h0 h3 t _x36 h2
  have h7 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h5)
  have h8 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h6)
  have h9 : ¬ p false 3 6 := fun t => c164 h _x2 _x1 _x8 t h8 h7
  have h10 : ¬ p false 2 3 := fun t => c4666 h h8 t h7 _x14 _x8 _x4 _x2 _x1
  exact c1668 h _x3 h10 _x16 h9 _x5 _x14 _x19 _x21
theorem c18354 (_x9 : p false 1 4) (_x8 : p false 1 3) (_x2 : p false 0 2) (_x17 : p false 3 5) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h2 : ¬ p false 3 4 := fun t => c18282 h t _x19 _x31
  have h3 : ¬ p false 2 5 := fun t => c18334 h t _x17 _x19 _x31
  have h4 : p false 0 1 := Classical.byContradiction (fun t => c18341 h t _x17 _x19 _x31)
  have h5 : ¬ p true 0 6 := fun t => c18345 h t _x2 _x17 _x19 _x31
  have h6 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h5)
  have h7 : ¬ p false 5 6 := fun t => c310 h h6 _x2 h0 _x8 _x17 t
  have h8 : ¬ p true 0 4 := fun t => c18352 h t _x8 _x2 _x17 _x19 _x31
  have h9 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h8)
  have h10 : ¬ p false 0 3 := fun t => c17407 h h8 t _x2
  have h11 : p false 0 5 := Classical.byContradiction (fun t => c18353 h t h10 h9 h7 _x8 _x2 h4 h3 h2 h1 _x19)
  have h12 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h13 : p true 5 6 := Classical.byContradiction (fun t => c21 h h7 t)
  have h14 : p true 3 4 := Classical.byContradiction (fun t => c16 h h2 t)
  have h15 : p true 0 3 := Classical.byContradiction (fun t => c3 h h10 t)
  have h16 : ¬ p true 0 2 := fun t => c669 h h15 t h1 h13 h12 h14
  have h17 : ¬ p true 1 3 := fun t => c11931 h h10 h5 t
  have h18 : p true 2 5 := Classical.byContradiction (fun t => c14 h h3 t)
  have h19 : ¬ p false 4 6 := fun t => c614 h h6 h11 _x17 _x8 _x9 t
  have h20 : ¬ p false 2 3 := fun t => c130 h h11 h9 _x9 h0 t _x17
  have h21 : ¬ p true 1 6 := fun t => c16201 h _x9 h11 _x2 h12 _x17 t _x31 h1 h9
  have h22 : p true 4 6 := Classical.byContradiction (fun t => c20 h h19 t)
  have h23 : p true 2 3 := Classical.byContradiction (fun t => c12 h h20 t)
  have h24 : ¬ p true 1 2 := fun t => c745 h _x31 t h23 h14 h22 h13
  have h25 : ¬ p true 0 5 := fun t => c689 h t h15 h14 h22 h1 h18
  have h26 : ¬ p true 1 4 := fun t => c837 h _x31 t h14 h23 h1 h13
  exact c895 h h16 h8 h25 h5 h24 h17 h26 h21
theorem c18355 (_x8 : p false 1 3) (_x2 : p false 0 2) (_x17 : p false 3 5) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p true 0 6 := fun t => c18345 h t _x2 _x17 _x19 _x31
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h1)
  have h3 : p false 0 1 := Classical.byContradiction (fun t => c18341 h t _x17 _x19 _x31)
  have h4 : ¬ p false 2 5 := fun t => c18334 h t _x17 _x19 _x31
  have h5 : p true 2 5 := Classical.byContradiction (fun t => c14 h h4 t)
  have h6 : ¬ p false 3 4 := fun t => c18282 h t _x19 _x31
  have h7 : p true 3 4 := Classical.byContradiction (fun t => c16 h h6 t)
  have h8 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h9 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h10 : ¬ p false 5 6 := fun t => c310 h h2 _x2 h0 _x8 _x17 t
  have h11 : p true 5 6 := Classical.byContradiction (fun t => c21 h h10 t)
  have h12 : ¬ p true 0 4 := fun t => c18352 h t _x8 _x2 _x17 _x19 _x31
  have h13 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h12)
  have h14 : ¬ p false 0 3 := fun t => c17407 h h12 t _x2
  have h15 : p true 0 3 := Classical.byContradiction (fun t => c3 h h14 t)
  have h16 : ¬ p true 1 3 := fun t => c11931 h h14 h1 t
  have h17 : ¬ p true 0 2 := fun t => c669 h h15 t h8 h11 h9 h7
  have h18 : p false 0 5 := Classical.byContradiction (fun t => c18353 h t h14 h13 h10 _x8 _x2 h3 h4 h6 h8 _x19)
  have h19 : ¬ p false 2 4 := fun t => c134 h h18 h13 t h0 _x8 _x17
  have h20 : p true 2 4 := Classical.byContradiction (fun t => c13 h h19 t)
  have h21 : ¬ p false 1 4 := fun t => c18354 h t _x8 _x2 _x17 _x19 _x31
  have h22 : ¬ p true 0 5 := fun t => c685 h t h15 h7 h20 h8 h11
  have h23 : ¬ p true 0 1 := fun t => c61 h h15 t _x31 h5 h20 h7
  have h24 : p true 1 4 := Classical.byContradiction (fun t => c9 h h21 t)
  have h25 : ¬ p true 2 3 := fun t => c837 h _x31 h24 h7 t h8 h11
  have h26 : ¬ p true 3 6 := fun t => c841 h _x31 h24 h7 t h8 h5
  have h27 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h25)
  have h28 : p true 3 5 := Classical.byContradiction (fun t => c999 h h23 h17 h22 h1 h16 h25 t h26)
  have h29 : ¬ p false 1 6 := fun t => c380 h h2 h18 _x17 h27 h0 t
  have h30 : ¬ p true 1 6 := fun t => c857 h t _x31 h28 h7 h20 h8
  exact c11 h h29 h30
theorem c18356 (_x2 : p false 0 2) (_x17 : p false 3 5) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 2 5 := fun t => c18334 h t _x17 _x19 _x31
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h h1 t)
  have h3 : ¬ p false 3 4 := fun t => c18282 h t _x19 _x31
  have h4 : p true 3 4 := Classical.byContradiction (fun t => c16 h h3 t)
  have h5 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h6 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h7 : ¬ p true 0 6 := fun t => c18345 h t _x2 _x17 _x19 _x31
  have h8 : ¬ p false 1 3 := fun t => c18355 h t _x2 _x17 _x19 _x31
  have h9 : p true 1 3 := Classical.byContradiction (fun t => c8 h h8 t)
  have h10 : ¬ p true 1 6 := fun t => c807 h t h9 h4 h6 h2 h5
  have h11 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t h7 h9)
  have h12 : p false 0 3 := Classical.byContradiction (fun t => c11931 h t h7 h9)
  have h13 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h10)
  have h14 : ¬ p true 5 6 := fun t => c805 h _x31 h9 h4 h11 h5 t
  have h15 : ¬ p false 5 6 := fun t => c320 h h12 _x2 h0 h13 t _x17
  exact c21 h h15 h14
theorem c18357 (_x42 : ¬ p true 5 6) (_x29 : p true 1 3) (_x17 : p false 3 5) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 3 4 := fun t => c18282 h t _x19 _x31
  have h2 : p true 3 4 := Classical.byContradiction (fun t => c16 h h1 t)
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h4 : ¬ p false 2 5 := fun t => c18334 h t _x17 _x19 _x31
  have h5 : p true 2 5 := Classical.byContradiction (fun t => c14 h h4 t)
  have h6 : ¬ p true 4 6 := fun t => c809 h _x31 _x29 h2 t h3 h5
  have h7 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h6)
  have h8 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h9 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h8)
  have h10 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h11 : ¬ p false 0 2 := fun t => c18356 h t _x17 _x19 _x31
  have h12 : p true 0 2 := Classical.byContradiction (fun t => c2 h h11 t)
  have h13 : ¬ p true 0 1 := fun t => c41 h h12 t _x29 h2 h10 h5
  have h14 : ¬ p true 1 6 := fun t => c807 h t _x29 h2 h10 h5 h3
  have h15 : p false 0 1 := Classical.byContradiction (fun t => c18341 h t _x17 _x19 _x31)
  have h16 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h17 : ¬ p false 2 4 := fun t => c384 h h9 h15 h0 t h7 h16
  have h18 : p true 2 4 := Classical.byContradiction (fun t => c13 h h17 t)
  have h19 : ¬ p true 3 6 := fun t => c819 h _x31 _x29 t h3 h18 h10
  have h20 : ¬ p true 0 3 := fun t => c97 h t h12 h18 h10 _x31 _x29
  exact c13110 h h14 h6 _x42 h19 _x31 h20 h13 h5 h2 _x29
theorem c18358 (_x29 : p true 1 3) (_x17 : p false 3 5) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 0 2 := fun t => c18356 h t _x17 _x19 _x31
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c2 h h1 t)
  have h3 : ¬ p false 2 5 := fun t => c18334 h t _x17 _x19 _x31
  have h4 : p true 2 5 := Classical.byContradiction (fun t => c14 h h3 t)
  have h5 : ¬ p false 3 4 := fun t => c18282 h t _x19 _x31
  have h6 : p true 3 4 := Classical.byContradiction (fun t => c16 h h5 t)
  have h7 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h8 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h9 : ¬ p true 4 6 := fun t => c809 h _x31 _x29 h6 t h7 h4
  have h10 : ¬ p true 1 6 := fun t => c807 h t _x29 h6 h8 h4 h7
  have h11 : p false 0 3 := Classical.byContradiction (fun t => c18112 h _x29 t h4 h7 _x31)
  have h12 : ¬ p true 0 4 := fun t => c99 h t h2 h4 _x31 _x29 h6
  have h13 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h9)
  have h14 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h10)
  have h15 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h12)
  have h16 : ¬ p false 2 3 := fun t => c236 h h15 h11 t h0 h14 h13
  have h17 : p true 2 3 := Classical.byContradiction (fun t => c12 h h16 t)
  have h18 : p true 5 6 := Classical.byContradiction (fun t => c18357 h t _x29 _x17 _x19 _x31)
  have h19 : ¬ p true 2 4 := fun t => c805 h _x31 _x29 h6 t h7 h18
  have h20 : ¬ p true 0 6 := fun t => c323 h t h2 h17 _x29 _x31 h18
  exact c10884 h h19 h20 _x29
theorem c18359 (_x20 : p false 4 6) (_x13 : p false 2 4) (_x3 : p false 0 3) (_x8 : p false 1 3) (_x23 : p true 0 2) (_x1 : p false 0 1) (_x35 : p true 2 5) (_x37 : p true 3 4) (_x40 : p true 4 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 3 6 := fun t => c148 h _x3 _x1 h0 _x13 _x20 t
  have h2 : ¬ p false 0 6 := fun t => c226 h t _x3 _x8 h0 _x13 _x20
  have h3 : p true 3 6 := Classical.byContradiction (fun t => c18 h h1 t)
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c6 h h2 t)
  exact c651 h h4 _x23 _x35 _x40 _x37 h3
theorem c18360 (_x27 : p true 0 6) (_x41 : p true 4 6) (_x32 : ¬ p true 1 6) (_x42 : p true 5 6) (_x17 : p false 3 5) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p false 0 2 := fun t => c18356 h t _x17 _x19 _x31
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c2 h h0 t)
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h4 : ¬ p true 0 1 := fun t => c413 h h1 t _x31 h3 _x41 h2
  have h5 : ¬ p false 3 4 := fun t => c18282 h t _x19 _x31
  have h6 : p true 3 4 := Classical.byContradiction (fun t => c16 h h5 t)
  have h7 : ¬ p true 0 3 := fun t => c669 h t h1 h2 _x42 h3 h6
  have h8 : ¬ p false 2 5 := fun t => c18334 h t _x17 _x19 _x31
  have h9 : p true 2 5 := Classical.byContradiction (fun t => c14 h h8 t)
  have h10 : ¬ p true 3 6 := fun t => c651 h _x27 h1 h9 h3 h6 t
  have h11 : ¬ p true 2 3 := fun t => c623 h _x27 h1 t h6 h3 _x42
  have h12 : ¬ p true 1 2 := fun t => c435 h _x27 h1 t _x31 h3 _x41
  have h13 : ¬ p true 1 4 := fun t => c451 h _x27 h1 h9 _x31 t _x41
  have h14 : ¬ p true 3 5 := fun t => c647 h _x27 h1 h9 t h6 _x41
  exact c1254 h h4 h12 h13 _x32 h7 h11 h14 h10
theorem c18361 (_x4 : ¬ p false 0 4) (_x6 : p false 0 6) (_x13 : p false 2 4) (_x11 : p false 1 6) (_x42 : p true 5 6) (_x17 : p false 3 5) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h1 : ¬ p false 3 4 := fun t => c18282 h t _x19 _x31
  have h2 : p true 3 4 := Classical.byContradiction (fun t => c16 h h1 t)
  have h3 : ¬ p false 2 5 := fun t => c18334 h t _x17 _x19 _x31
  have h4 : p true 2 5 := Classical.byContradiction (fun t => c14 h h3 t)
  have h5 : p false 0 1 := Classical.byContradiction (fun t => c18341 h t _x17 _x19 _x31)
  have h6 : ¬ p false 0 2 := fun t => c18356 h t _x17 _x19 _x31
  have h7 : p true 0 2 := Classical.byContradiction (fun t => c2 h h6 t)
  have h8 : ¬ p true 1 3 := fun t => c18358 h t _x17 _x19 _x31
  have h9 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h8)
  have h10 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h11 : ¬ p true 0 3 := fun t => c669 h t h7 h10 _x42 h0 h2
  have h12 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h11)
  have h13 : ¬ p false 4 6 := fun t => c18359 h t _x13 h12 h9 h7 h5 h4 h2 h0
  have h14 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h15 : ¬ p true 1 4 := fun t => c465 h h14 h7 h10 _x42 _x31 t
  have h16 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h15)
  have h17 : ¬ p false 2 6 := fun t => c230 h _x6 h12 h9 h16 _x13 t
  have h18 : ¬ p false 2 3 := fun t => c238 h _x6 h12 t _x13 h16 _x11
  exact c1468 h h6 h18 h3 h17 _x4 h1 _x19 h13
theorem c18362 (_x13 : p false 2 4) (_x32 : ¬ p true 1 6) (_x42 : p true 5 6) (_x17 : p false 3 5) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h3 : ¬ p false 0 2 := fun t => c18356 h t _x17 _x19 _x31
  have h4 : p true 0 2 := Classical.byContradiction (fun t => c2 h h3 t)
  have h5 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h6 : ¬ p false 3 4 := fun t => c18282 h t _x19 _x31
  have h7 : p true 3 4 := Classical.byContradiction (fun t => c16 h h6 t)
  have h8 : ¬ p true 0 3 := fun t => c669 h t h4 h5 _x42 h2 h7
  have h9 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h8)
  have h10 : ¬ p true 1 3 := fun t => c18358 h t _x17 _x19 _x31
  have h11 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h10)
  have h12 : p false 0 1 := Classical.byContradiction (fun t => c18341 h t _x17 _x19 _x31)
  have h13 : ¬ p false 2 5 := fun t => c18334 h t _x17 _x19 _x31
  have h14 : p true 2 5 := Classical.byContradiction (fun t => c14 h h13 t)
  have h15 : ¬ p false 4 6 := fun t => c18359 h t _x13 h9 h11 h4 h12 h14 h7 h2
  have h16 : p true 4 6 := Classical.byContradiction (fun t => c20 h h15 t)
  have h17 : ¬ p true 0 6 := fun t => c18360 h t h16 _x32 _x42 _x17 _x19 _x31
  have h18 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h17)
  have h19 : p false 0 4 := Classical.byContradiction (fun t => c18361 h t h18 _x13 h1 _x42 _x17 _x19 _x31)
  have h20 : ¬ p false 3 6 := fun t => c254 h h18 h19 _x13 h0 h11 t
  have h21 : ¬ p false 0 5 := fun t => c134 h t h19 _x13 h0 h11 _x17
  have h22 : p true 3 6 := Classical.byContradiction (fun t => c18 h h20 t)
  have h23 : p true 0 5 := Classical.byContradiction (fun t => c5 h h21 t)
  exact c659 h h23 h4 h5 h22 h7 h2
theorem c18363 (_x39 : p true 3 6) (_x27 : ¬ p true 0 6) (_x32 : ¬ p true 1 6) (_x42 : p true 5 6) (_x17 : p false 3 5) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h1 : ¬ p false 0 2 := fun t => c18356 h t _x17 _x19 _x31
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c2 h h1 t)
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h4 : ¬ p false 3 4 := fun t => c18282 h t _x19 _x31
  have h5 : p true 3 4 := Classical.byContradiction (fun t => c16 h h4 t)
  have h6 : ¬ p true 0 3 := fun t => c669 h t h2 h3 _x42 h0 h5
  have h7 : ¬ p true 1 3 := fun t => c18358 h t _x17 _x19 _x31
  have h8 : ¬ p false 2 5 := fun t => c18334 h t _x17 _x19 _x31
  have h9 : p true 2 5 := Classical.byContradiction (fun t => c14 h h8 t)
  have h10 : ¬ p true 1 2 := fun t => c779 h _x31 t h3 _x39 h5 h0
  have h11 : ¬ p true 1 4 := fun t => c841 h _x31 t h5 _x39 h3 h9
  have h12 : ¬ p true 0 4 := fun t => c655 h t h2 h9 _x42 _x39 h5
  have h13 : ¬ p true 0 5 := fun t => c659 h t h2 h3 _x39 h5 h0
  exact c890 h h6 h12 h13 _x27 h10 h7 h11 _x32
theorem c18364 (_x5 : p false 0 5) (_x18 : p false 3 6) (_x6 : p false 0 6) (_x20 : ¬ p false 4 6) (_x11 : p false 1 6) (_x8 : p false 1 3) (_x2 : ¬ p false 0 2) (_x14 : ¬ p false 2 5) (_x17 : p false 3 5) (_x16 : ¬ p false 3 4) (_x19 : ¬ p false 4 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 2 6 := fun t => c378 h _x6 _x5 _x17 _x8 h0 t
  have h2 : ¬ p false 2 3 := fun t => c380 h _x6 _x5 _x17 t h0 _x11
  have h3 : p false 1 4 := Classical.byContradiction (fun t => c1467 h _x2 h2 _x14 h1 t _x16 _x19 _x20)
  have h4 : p false 0 4 := Classical.byContradiction (fun t => c1468 h _x2 h2 _x14 h1 t _x16 _x19 _x20)
  exact c592 h _x5 h4 h3 _x11 _x18 _x17
theorem c18365 (_x20 : ¬ p false 4 6) (_x32 : ¬ p true 1 6) (_x42 : p true 5 6) (_x17 : p false 3 5) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h3 : ¬ p false 0 2 := fun t => c18356 h t _x17 _x19 _x31
  have h4 : p true 0 2 := Classical.byContradiction (fun t => c2 h h3 t)
  have h5 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h6 : ¬ p false 3 4 := fun t => c18282 h t _x19 _x31
  have h7 : p true 3 4 := Classical.byContradiction (fun t => c16 h h6 t)
  have h8 : ¬ p true 0 3 := fun t => c669 h t h4 h5 _x42 h2 h7
  have h9 : ¬ p true 1 3 := fun t => c18358 h t _x17 _x19 _x31
  have h10 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h9)
  have h11 : ¬ p false 2 5 := fun t => c18334 h t _x17 _x19 _x31
  have h12 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h13 : ¬ p true 0 1 := fun t => c413 h h4 t _x31 h2 h12 h5
  have h14 : ¬ p true 0 6 := fun t => c18360 h t h12 _x32 _x42 _x17 _x19 _x31
  have h15 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h14)
  have h16 : ¬ p true 3 6 := fun t => c18363 h t h14 _x32 _x42 _x17 _x19 _x31
  have h17 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h16)
  have h18 : ¬ p false 0 5 := fun t => c18364 h t h17 h15 _x20 h1 h10 h3 h11 _x17 h6 _x19
  have h19 : p true 0 5 := Classical.byContradiction (fun t => c5 h h18 t)
  have h20 : ¬ p true 2 3 := fun t => c625 h h19 h4 t h7 h12 _x42
  have h21 : ¬ p true 1 4 := fun t => c463 h h19 h4 h5 h12 t _x31
  have h22 : ¬ p true 3 5 := fun t => c663 h h19 h4 h5 h12 h7 t
  have h23 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h20)
  have h24 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h21)
  have h25 : p true 1 2 := Classical.byContradiction (fun t => c1254 h h13 t h21 _x32 h8 h20 h22 h16)
  have h26 : ¬ p false 0 4 := fun t => c250 h h15 t h24 h0 h23 h17
  have h27 : ¬ p true 0 4 := fun t => c489 h h19 t h12 h5 h25 _x31
  exact c4 h h26 h27
theorem c18366 (_x25 : p true 0 4) (_x26 : p true 0 5) (_x6 : p false 0 6) (_x20 : p false 4 6) (_x42 : p true 5 6) (_x23 : p true 0 2) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h3 : ¬ p false 3 4 := fun t => c18282 h t _x19 _x31
  have h4 : p true 3 4 := Classical.byContradiction (fun t => c16 h h3 t)
  have h5 : ¬ p true 0 3 := fun t => c669 h t _x23 h2 _x42 h1 h4
  have h6 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h5)
  have h7 : ¬ p true 1 4 := fun t => c465 h _x25 _x23 h2 _x42 _x31 t
  have h8 : ¬ p true 2 3 := fun t => c717 h _x26 _x25 h4 t h2 _x42
  have h9 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h7)
  have h10 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h8)
  exact c234 h _x6 h6 h10 h0 h9 _x20
theorem c18367 (_x4 : p false 0 4) (_x20 : p false 4 6) (_x13 : ¬ p false 2 4) (_x11 : p false 1 6) (_x3 : p false 0 3) (_x8 : p false 1 3) (_x2 : ¬ p false 0 2) (_x1 : p false 0 1) (_x17 : p false 3 5) (_x19 : ¬ p false 4 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 5 6 := fun t => c508 h _x4 _x1 _x8 _x17 t _x20
  have h2 : ¬ p false 2 3 := fun t => c236 h _x4 _x3 t h0 _x11 _x20
  have h3 : ¬ p false 2 6 := fun t => c228 h _x4 _x3 _x8 h0 t _x20
  have h4 : ¬ p false 1 5 := fun t => c572 h _x4 _x3 _x17 t _x11 _x20
  have h5 : ¬ p false 0 5 := fun t => c606 h t _x4 _x20 _x11 _x8 _x17
  exact c1519 h _x2 h2 _x13 h3 h5 h4 _x19 h1
theorem c18368 (_x6 : p false 0 6) (_x32 : ¬ p true 1 6) (_x42 : p true 5 6) (_x17 : p false 3 5) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p false 0 2 := fun t => c18356 h t _x17 _x19 _x31
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c2 h h0 t)
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h3 : p false 0 1 := Classical.byContradiction (fun t => c18341 h t _x17 _x19 _x31)
  have h4 : ¬ p true 1 3 := fun t => c18358 h t _x17 _x19 _x31
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h4)
  have h6 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h7 : ¬ p false 3 4 := fun t => c18282 h t _x19 _x31
  have h8 : p true 3 4 := Classical.byContradiction (fun t => c16 h h7 t)
  have h9 : ¬ p true 0 3 := fun t => c669 h t h1 h2 _x42 h6 h8
  have h10 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h9)
  have h11 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h12 : ¬ p false 2 4 := fun t => c18362 h t _x32 _x42 _x17 _x19 _x31
  have h13 : p false 4 6 := Classical.byContradiction (fun t => c18365 h t _x32 _x42 _x17 _x19 _x31)
  have h14 : ¬ p false 0 4 := fun t => c18367 h t h13 h12 h11 h10 h5 h0 h3 _x17 _x19
  have h15 : p true 0 4 := Classical.byContradiction (fun t => c4 h h14 t)
  have h16 : ¬ p true 1 4 := fun t => c465 h h15 h1 h2 _x42 _x31 t
  have h17 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h16)
  have h18 : ¬ p true 0 5 := fun t => c18366 h h15 t _x6 h13 _x42 h1 _x19 _x31
  have h19 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h18)
  exact c614 h _x6 h19 _x17 h5 h17 h13
theorem c18369 (_x32 : ¬ p true 1 6) (_x42 : p true 5 6) (_x17 : p false 3 5) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h1 : ¬ p false 0 2 := fun t => c18356 h t _x17 _x19 _x31
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c2 h h1 t)
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h4 : ¬ p false 3 4 := fun t => c18282 h t _x19 _x31
  have h5 : p true 3 4 := Classical.byContradiction (fun t => c16 h h4 t)
  have h6 : ¬ p true 0 3 := fun t => c669 h t h2 h3 _x42 h0 h5
  have h7 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h6)
  have h8 : ¬ p true 1 3 := fun t => c18358 h t _x17 _x19 _x31
  have h9 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h8)
  have h10 : p false 0 1 := Classical.byContradiction (fun t => c18341 h t _x17 _x19 _x31)
  have h11 : ¬ p false 2 5 := fun t => c18334 h t _x17 _x19 _x31
  have h12 : p true 2 5 := Classical.byContradiction (fun t => c14 h h11 t)
  have h13 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h14 : ¬ p false 2 4 := fun t => c18362 h t _x32 _x42 _x17 _x19 _x31
  have h15 : p true 2 4 := Classical.byContradiction (fun t => c13 h h14 t)
  have h16 : p false 4 6 := Classical.byContradiction (fun t => c18365 h t _x32 _x42 _x17 _x19 _x31)
  have h17 : ¬ p false 0 4 := fun t => c18367 h t h16 h14 h13 h7 h9 h1 h10 _x17 _x19
  have h18 : p true 0 4 := Classical.byContradiction (fun t => c4 h h17 t)
  have h19 : ¬ p true 0 1 := fun t => c415 h h18 t _x31 _x42 h3 h15
  have h20 : ¬ p true 3 5 := fun t => c667 h h18 h2 h3 _x42 t h5
  have h21 : ¬ p true 1 4 := fun t => c465 h h18 h2 h3 _x42 _x31 t
  have h22 : ¬ p false 0 6 := fun t => c18368 h t _x32 _x42 _x17 _x19 _x31
  have h23 : ¬ p true 3 6 := fun t => c655 h h18 h2 h12 _x42 t h5
  have h24 : p true 0 6 := Classical.byContradiction (fun t => c6 h h22 t)
  have h25 : ¬ p true 2 3 := fun t => c623 h h24 h2 t h5 h0 _x42
  have h26 : ¬ p true 1 2 := fun t => c483 h h24 h18 h0 _x31 t h3
  exact c1254 h h19 h26 h21 _x32 h6 h25 h20 h23
theorem c18370 (_x20 : p false 4 6) (_x42 : p true 5 6) (_x17 : p false 3 5) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h3 : ¬ p false 0 2 := fun t => c18356 h t _x17 _x19 _x31
  have h4 : p true 0 2 := Classical.byContradiction (fun t => c2 h h3 t)
  have h5 : p true 1 6 := Classical.byContradiction (fun t => c18369 h t _x42 _x17 _x19 _x31)
  have h6 : ¬ p true 0 4 := fun t => c461 h t h4 h2 h5 _x31 h1
  have h7 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h6)
  have h8 : ¬ p false 3 4 := fun t => c18282 h t _x19 _x31
  have h9 : p true 3 4 := Classical.byContradiction (fun t => c16 h h8 t)
  have h10 : ¬ p true 2 3 := fun t => c861 h h5 _x31 h1 h9 t h2
  have h11 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h10)
  have h12 : ¬ p true 0 3 := fun t => c669 h t h4 h2 _x42 h1 h9
  have h13 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h12)
  have h14 : ¬ p true 1 3 := fun t => c18358 h t _x17 _x19 _x31
  have h15 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h14)
  have h16 : p false 0 1 := Classical.byContradiction (fun t => c18341 h t _x17 _x19 _x31)
  have h17 : ¬ p false 2 5 := fun t => c18334 h t _x17 _x19 _x31
  have h18 : p true 2 5 := Classical.byContradiction (fun t => c14 h h17 t)
  have h19 : ¬ p false 2 4 := fun t => c18359 h _x20 t h13 h15 h4 h16 h18 h9 h1
  have h20 : ¬ p false 3 6 := fun t => c144 h h7 h16 h0 h11 t _x20
  have h21 : p true 2 4 := Classical.byContradiction (fun t => c13 h h19 t)
  have h22 : p true 3 6 := Classical.byContradiction (fun t => c18 h h20 t)
  exact c853 h h5 _x31 h18 h21 h9 h22
theorem c18371 (_x34 : p true 2 4) (_x42 : p true 5 6) (_x17 : p false 3 5) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p false 0 2 := fun t => c18356 h t _x17 _x19 _x31
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c2 h h0 t)
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h4 : ¬ p false 4 6 := fun t => c18370 h t _x42 _x17 _x19 _x31
  have h5 : p true 4 6 := Classical.byContradiction (fun t => c20 h h4 t)
  have h6 : ¬ p true 0 1 := fun t => c413 h h1 t _x31 h3 h5 h2
  have h7 : p true 1 6 := Classical.byContradiction (fun t => c18369 h t _x42 _x17 _x19 _x31)
  have h8 : ¬ p true 0 4 := fun t => c461 h t h1 h2 h7 _x31 h3
  have h9 : ¬ p true 1 3 := fun t => c18358 h t _x17 _x19 _x31
  have h10 : ¬ p false 2 5 := fun t => c18334 h t _x17 _x19 _x31
  have h11 : p true 2 5 := Classical.byContradiction (fun t => c14 h h10 t)
  have h12 : ¬ p false 3 4 := fun t => c18282 h t _x19 _x31
  have h13 : p true 3 4 := Classical.byContradiction (fun t => c16 h h12 t)
  have h14 : ¬ p true 3 6 := fun t => c853 h h7 _x31 h11 _x34 h13 t
  have h15 : ¬ p true 0 6 := fun t => c447 h t h1 _x34 h3 _x31 h7
  have h16 : ¬ p true 3 5 := fun t => c857 h h7 _x31 t h13 _x34 h2
  have h17 : ¬ p true 0 5 := fun t => c449 h t h1 _x34 h5 h7 _x31
  exact c18118 h h17 h6 h16 h14 h9 h15 h7 h8 _x19 _x31
theorem c18372 (_x42 : p true 5 6) (_x17 : p false 3 5) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p true 1 3 := fun t => c18358 h t _x17 _x19 _x31
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h1)
  have h3 : ¬ p false 0 2 := fun t => c18356 h t _x17 _x19 _x31
  have h4 : p true 0 2 := Classical.byContradiction (fun t => c2 h h3 t)
  have h5 : p false 0 1 := Classical.byContradiction (fun t => c18341 h t _x17 _x19 _x31)
  have h6 : ¬ p false 3 4 := fun t => c18282 h t _x19 _x31
  have h7 : p true 3 4 := Classical.byContradiction (fun t => c16 h h6 t)
  have h8 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h9 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h10 : ¬ p true 0 3 := fun t => c669 h t h4 h8 _x42 h9 h7
  have h11 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h10)
  have h12 : p true 1 6 := Classical.byContradiction (fun t => c18369 h t _x42 _x17 _x19 _x31)
  have h13 : ¬ p true 2 3 := fun t => c861 h h12 _x31 h9 h7 t h8
  have h14 : ¬ p true 0 4 := fun t => c461 h t h4 h8 h12 _x31 h9
  have h15 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h13)
  have h16 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h14)
  have h17 : ¬ p true 2 4 := fun t => c18371 h t _x42 _x17 _x19 _x31
  have h18 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h17)
  have h19 : ¬ p false 0 5 := fun t => c134 h t h16 h18 h0 h2 _x17
  have h20 : p true 0 5 := Classical.byContradiction (fun t => c5 h h19 t)
  have h21 : ¬ p true 3 6 := fun t => c659 h h20 h4 h8 t h7 h9
  have h22 : ¬ p true 1 4 := fun t => c459 h h20 h4 h8 h12 t h9
  have h23 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h21)
  have h24 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h22)
  have h25 : ¬ p false 0 6 := fun t => c254 h t h16 h18 h0 h2 h23
  exact c13312 h h24 h0 h11 h25 h16 h15 h5 h18
theorem c18373 (_x32 : p true 1 6) (_x17 : p false 3 5) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p true 5 6 := fun t => c18372 h t _x17 _x19 _x31
  have h2 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h1)
  have h3 : ¬ p false 0 2 := fun t => c18356 h t _x17 _x19 _x31
  have h4 : p true 0 2 := Classical.byContradiction (fun t => c2 h h3 t)
  have h5 : p false 0 1 := Classical.byContradiction (fun t => c18341 h t _x17 _x19 _x31)
  have h6 : ¬ p false 2 5 := fun t => c18334 h t _x17 _x19 _x31
  have h7 : p true 2 5 := Classical.byContradiction (fun t => c14 h h6 t)
  have h8 : ¬ p false 3 4 := fun t => c18282 h t _x19 _x31
  have h9 : p true 3 4 := Classical.byContradiction (fun t => c16 h h8 t)
  have h10 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h11 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h12 : ¬ p true 2 3 := fun t => c861 h _x32 _x31 h11 h9 t h10
  have h13 : ¬ p true 0 4 := fun t => c461 h t h4 h10 _x32 _x31 h11
  have h14 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h12)
  have h15 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h13)
  have h16 : ¬ p false 0 6 := fun t => c262 h t h5 h0 h14 _x17 h2
  have h17 : p true 0 6 := Classical.byContradiction (fun t => c6 h h16 t)
  have h18 : ¬ p true 0 3 := fun t => c687 h h17 t h9 h11 h7 h10
  have h19 : ¬ p true 2 4 := fun t => c447 h h17 h4 t h11 _x31 _x32
  have h20 : ¬ p true 1 4 := fun t => c455 h h17 h4 h7 h11 t _x32
  have h21 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h18)
  have h22 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h19)
  have h23 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h20)
  exact c13312 h h23 h0 h21 h16 h15 h14 h5 h22
theorem c18374 (_x4 : p false 0 4) (_x13 : p false 2 4) (_x17 : p false 3 5) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p true 1 3 := fun t => c18358 h t _x17 _x19 _x31
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h1)
  have h3 : ¬ p true 5 6 := fun t => c18372 h t _x17 _x19 _x31
  have h4 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h3)
  have h5 : ¬ p false 4 6 := fun t => c764 h h2 h0 _x13 t h4 _x17
  have h6 : p true 4 6 := Classical.byContradiction (fun t => c20 h h5 t)
  have h7 : ¬ p true 1 6 := fun t => c18373 h t _x17 _x19 _x31
  have h8 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h7)
  have h9 : ¬ p false 0 2 := fun t => c18356 h t _x17 _x19 _x31
  have h10 : p true 0 2 := Classical.byContradiction (fun t => c2 h h9 t)
  have h11 : ¬ p false 2 5 := fun t => c18334 h t _x17 _x19 _x31
  have h12 : p true 2 5 := Classical.byContradiction (fun t => c14 h h11 t)
  have h13 : ¬ p false 3 4 := fun t => c18282 h t _x19 _x31
  have h14 : p true 3 4 := Classical.byContradiction (fun t => c16 h h13 t)
  have h15 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h16 : ¬ p false 0 5 := fun t => c134 h t _x4 _x13 h0 h2 _x17
  have h17 : p true 0 5 := Classical.byContradiction (fun t => c5 h h16 t)
  have h18 : ¬ p true 0 3 := fun t => c689 h h17 t h14 h6 h15 h12
  have h19 : ¬ p true 1 4 := fun t => c463 h h17 h10 h15 h6 t _x31
  have h20 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h18)
  have h21 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h19)
  exact c576 h _x4 h20 _x17 h4 h8 h21
theorem c18375 (_x12 : p false 2 3) (_x41 : p true 4 6) (_x13 : p false 2 4) (_x11 : p false 1 6) (_x21 : p false 5 6) (_x23 : p true 0 2) (_x1 : p false 0 1) (_x35 : p true 2 5) (_x17 : p false 3 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 0 6 := fun t => c262 h t _x1 h0 _x12 _x17 _x21
  have h2 : ¬ p false 1 4 := fun t => c826 h _x11 t _x13 _x12 _x17 _x21
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c6 h h1 t)
  have h4 : p true 1 4 := Classical.byContradiction (fun t => c9 h h2 t)
  exact c451 h h3 _x23 _x35 _x31 h4 _x41
theorem c18376 (_x13 : p false 2 4) (_x17 : p false 3 5) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p true 1 6 := fun t => c18373 h t _x17 _x19 _x31
  have h2 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h1)
  have h3 : ¬ p true 5 6 := fun t => c18372 h t _x17 _x19 _x31
  have h4 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h3)
  have h5 : ¬ p true 1 3 := fun t => c18358 h t _x17 _x19 _x31
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h5)
  have h7 : ¬ p false 0 2 := fun t => c18356 h t _x17 _x19 _x31
  have h8 : p true 0 2 := Classical.byContradiction (fun t => c2 h h7 t)
  have h9 : p false 0 1 := Classical.byContradiction (fun t => c18341 h t _x17 _x19 _x31)
  have h10 : ¬ p false 2 5 := fun t => c18334 h t _x17 _x19 _x31
  have h11 : p true 2 5 := Classical.byContradiction (fun t => c14 h h10 t)
  have h12 : ¬ p false 3 4 := fun t => c18282 h t _x19 _x31
  have h13 : p true 3 4 := Classical.byContradiction (fun t => c16 h h12 t)
  have h14 : ¬ p false 4 6 := fun t => c764 h h6 h0 _x13 t h4 _x17
  have h15 : p true 4 6 := Classical.byContradiction (fun t => c20 h h14 t)
  have h16 : ¬ p false 0 4 := fun t => c18374 h t _x13 _x17 _x19 _x31
  have h17 : ¬ p false 2 3 := fun t => c18375 h t h15 _x13 h2 h4 h8 h9 h11 _x17 _x31
  have h18 : p false 2 6 := Classical.byContradiction (fun t => c1468 h h7 h17 h10 t h16 h12 _x19 h14)
  have h19 : ¬ p false 1 4 := fun t => c816 h t h6 _x17 h4 h18 _x13
  have h20 : ¬ p false 0 3 := fun t => c272 h t h9 h0 h18 h4 _x17
  have h21 : p true 1 4 := Classical.byContradiction (fun t => c9 h h19 t)
  have h22 : p true 0 3 := Classical.byContradiction (fun t => c3 h h20 t)
  exact c101 h h22 h8 h11 _x31 h21 h13
theorem c18377 (_x30 : p true 1 4) (_x4 : ¬ p false 0 4) (_x17 : p false 3 5) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h2 : ¬ p true 5 6 := fun t => c18372 h t _x17 _x19 _x31
  have h3 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h2)
  have h4 : ¬ p false 0 2 := fun t => c18356 h t _x17 _x19 _x31
  have h5 : p true 0 2 := Classical.byContradiction (fun t => c2 h h4 t)
  have h6 : p false 0 1 := Classical.byContradiction (fun t => c18341 h t _x17 _x19 _x31)
  have h7 : ¬ p false 2 5 := fun t => c18334 h t _x17 _x19 _x31
  have h8 : p true 2 5 := Classical.byContradiction (fun t => c14 h h7 t)
  have h9 : ¬ p false 3 4 := fun t => c18282 h t _x19 _x31
  have h10 : p true 3 4 := Classical.byContradiction (fun t => c16 h h9 t)
  have h11 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h12 : ¬ p true 0 3 := fun t => c101 h t h5 h8 _x31 _x30 h10
  have h13 : ¬ p true 0 6 := fun t => c471 h t h1 _x30 _x31 h8 h11
  have h14 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h12)
  have h15 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h13)
  have h16 : ¬ p false 2 6 := fun t => c272 h h14 h6 h0 t h3 _x17
  have h17 : ¬ p false 2 3 := fun t => c262 h h15 h6 h0 t _x17 h3
  have h18 : p false 4 6 := Classical.byContradiction (fun t => c1468 h h4 h17 h7 h16 _x4 h9 _x19 t)
  have h19 : p false 1 4 := Classical.byContradiction (fun t => c1471 h h4 h17 h7 h16 _x4 t h9 _x19)
  exact c524 h h14 h6 h19 h18 h3 _x17
theorem c18378 (_x20 : p false 4 6) (_x22 : ¬ p true 0 1) (_x4 : ¬ p false 0 4) (_x17 : p false 3 5) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p true 1 4 := fun t => c18377 h t _x4 _x17 _x19 _x31
  have h1 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h0)
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h3 : ¬ p true 5 6 := fun t => c18372 h t _x17 _x19 _x31
  have h4 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h3)
  have h5 : ¬ p true 1 3 := fun t => c18358 h t _x17 _x19 _x31
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h5)
  have h7 : ¬ p false 0 2 := fun t => c18356 h t _x17 _x19 _x31
  have h8 : p true 0 2 := Classical.byContradiction (fun t => c2 h h7 t)
  have h9 : p false 0 1 := Classical.byContradiction (fun t => c18341 h t _x17 _x19 _x31)
  have h10 : ¬ p false 2 5 := fun t => c18334 h t _x17 _x19 _x31
  have h11 : p true 2 5 := Classical.byContradiction (fun t => c14 h h10 t)
  have h12 : ¬ p false 3 4 := fun t => c18282 h t _x19 _x31
  have h13 : p true 3 4 := Classical.byContradiction (fun t => c16 h h12 t)
  have h14 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h15 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h16 : ¬ p false 0 3 := fun t => c524 h t h9 h1 _x20 h4 _x17
  have h17 : p true 0 3 := Classical.byContradiction (fun t => c3 h h16 t)
  have h18 : ¬ p true 0 6 := fun t => c687 h t h17 h13 h15 h11 h14
  have h19 : ¬ p true 3 6 := fun t => c701 h h2 h17 t h14 h11 h15
  have h20 : ¬ p true 1 2 := fun t => c81 h h17 h8 t _x31 h15 h13
  have h21 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h18)
  have h22 : p true 4 6 := Classical.byContradiction (fun t => c1408 h _x22 h20 h5 h0 h18 h19 t h3)
  have h23 : ¬ p false 0 5 := fun t => c614 h h21 t _x17 h6 h1 _x20
  have h24 : ¬ p true 0 5 := fun t => c689 h t h17 h13 h22 h14 h11
  exact c5 h h23 h24
theorem c18379 (_x12 : ¬ p false 2 3) (_x4 : ¬ p false 0 4) (_x17 : p false 3 5) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p true 5 6 := fun t => c18372 h t _x17 _x19 _x31
  have h2 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h1)
  have h3 : ¬ p true 1 3 := fun t => c18358 h t _x17 _x19 _x31
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h3)
  have h5 : ¬ p false 0 2 := fun t => c18356 h t _x17 _x19 _x31
  have h6 : p true 0 2 := Classical.byContradiction (fun t => c2 h h5 t)
  have h7 : p false 0 1 := Classical.byContradiction (fun t => c18341 h t _x17 _x19 _x31)
  have h8 : ¬ p false 2 5 := fun t => c18334 h t _x17 _x19 _x31
  have h9 : p true 2 5 := Classical.byContradiction (fun t => c14 h h8 t)
  have h10 : ¬ p false 3 4 := fun t => c18282 h t _x19 _x31
  have h11 : p true 3 4 := Classical.byContradiction (fun t => c16 h h10 t)
  have h12 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h13 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h14 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h15 : ¬ p true 0 1 := fun t => c69 h h6 t _x31 h13 h11 h14
  have h16 : ¬ p false 4 6 := fun t => c18378 h t h15 _x4 _x17 _x19 _x31
  have h17 : p true 4 6 := Classical.byContradiction (fun t => c20 h h16 t)
  have h18 : p false 2 6 := Classical.byContradiction (fun t => c1468 h h5 _x12 h8 t _x4 h10 _x19 h16)
  have h19 : ¬ p false 0 3 := fun t => c272 h t h7 h0 h18 h2 _x17
  have h20 : p true 0 3 := Classical.byContradiction (fun t => c3 h h19 t)
  have h21 : ¬ p true 0 6 := fun t => c687 h t h20 h11 h13 h9 h12
  have h22 : ¬ p true 0 5 := fun t => c689 h t h20 h11 h17 h12 h9
  have h23 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h21)
  have h24 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h22)
  exact c378 h h23 h24 _x17 h4 h0 h18
theorem c18380 (_x4 : ¬ p false 0 4) (_x17 : p false 3 5) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 2 4 := fun t => c18376 h t _x17 _x19 _x31
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c13 h h1 t)
  have h3 : ¬ p true 1 6 := fun t => c18373 h t _x17 _x19 _x31
  have h4 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h3)
  have h5 : ¬ p true 5 6 := fun t => c18372 h t _x17 _x19 _x31
  have h6 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h5)
  have h7 : ¬ p false 0 2 := fun t => c18356 h t _x17 _x19 _x31
  have h8 : p true 0 2 := Classical.byContradiction (fun t => c2 h h7 t)
  have h9 : p false 0 1 := Classical.byContradiction (fun t => c18341 h t _x17 _x19 _x31)
  have h10 : ¬ p false 2 5 := fun t => c18334 h t _x17 _x19 _x31
  have h11 : p true 2 5 := Classical.byContradiction (fun t => c14 h h10 t)
  have h12 : ¬ p false 3 4 := fun t => c18282 h t _x19 _x31
  have h13 : p true 3 4 := Classical.byContradiction (fun t => c16 h h12 t)
  have h14 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h15 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h16 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h17 : ¬ p true 1 4 := fun t => c18377 h t _x4 _x17 _x19 _x31
  have h18 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h17)
  have h19 : p false 2 3 := Classical.byContradiction (fun t => c18379 h t _x4 _x17 _x19 _x31)
  have h20 : ¬ p false 0 6 := fun t => c262 h t h9 h0 h19 _x17 h6
  have h21 : ¬ p false 4 6 := fun t => c748 h h18 h0 h19 _x17 h6 t
  have h22 : p true 0 6 := Classical.byContradiction (fun t => c6 h h20 t)
  have h23 : p true 4 6 := Classical.byContradiction (fun t => c20 h h21 t)
  have h24 : ¬ p true 0 3 := fun t => c687 h h22 t h13 h15 h11 h14
  have h25 : ¬ p true 3 6 := fun t => c651 h h22 h8 h11 h15 h13 t
  have h26 : ¬ p true 0 1 := fun t => c407 h h22 t _x31 h11 h2 h23
  have h27 : ¬ p true 3 5 := fun t => c647 h h22 h8 h11 t h13 h23
  have h28 : ¬ p true 1 2 := fun t => c483 h h22 h16 h15 _x31 t h14
  have h29 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h24)
  have h30 : ¬ p true 0 5 := fun t => c18086 h h25 h23 h24 t h27 h17 h28 h26 h22 h3 h16 h14 h15
  have h31 : ¬ p false 0 5 := fun t => c356 h t h29 h19 h0 h4 h6
  exact c5 h h31 h30
theorem c18381 (_x3 : p false 0 3) (_x17 : p false 3 5) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p true 1 3 := fun t => c18358 h t _x17 _x19 _x31
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h1)
  have h3 : p false 0 1 := Classical.byContradiction (fun t => c18341 h t _x17 _x19 _x31)
  have h4 : ¬ p true 5 6 := fun t => c18372 h t _x17 _x19 _x31
  have h5 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h4)
  have h6 : p false 0 4 := Classical.byContradiction (fun t => c18380 h t _x17 _x19 _x31)
  have h7 : ¬ p false 4 6 := fun t => c508 h h6 h3 h2 _x17 h5 t
  have h8 : p true 4 6 := Classical.byContradiction (fun t => c20 h h7 t)
  have h9 : ¬ p true 1 6 := fun t => c18373 h t _x17 _x19 _x31
  have h10 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h9)
  have h11 : ¬ p false 0 2 := fun t => c18356 h t _x17 _x19 _x31
  have h12 : p true 0 2 := Classical.byContradiction (fun t => c2 h h11 t)
  have h13 : ¬ p false 2 5 := fun t => c18334 h t _x17 _x19 _x31
  have h14 : p true 2 5 := Classical.byContradiction (fun t => c14 h h13 t)
  have h15 : ¬ p false 3 4 := fun t => c18282 h t _x19 _x31
  have h16 : ¬ p false 2 6 := fun t => c272 h _x3 h3 h0 t h5 _x17
  have h17 : ¬ p false 1 4 := fun t => c576 h h6 _x3 _x17 h5 h10 t
  have h18 : p true 1 4 := Classical.byContradiction (fun t => c9 h h17 t)
  have h19 : p false 2 3 := Classical.byContradiction (fun t => c1467 h h11 t h13 h16 h17 h15 _x19 h7)
  have h20 : ¬ p true 0 6 := fun t => c451 h t h12 h14 _x31 h18 h8
  have h21 : ¬ p false 0 6 := fun t => c262 h t h3 h0 h19 _x17 h5
  exact c6 h h21 h20
theorem c18382 (_x17 : p false 3 5) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p false 3 4 := fun t => c18282 h t _x19 _x31
  have h1 : p true 3 4 := Classical.byContradiction (fun t => c16 h h0 t)
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h4 : ¬ p false 2 5 := fun t => c18334 h t _x17 _x19 _x31
  have h5 : p true 2 5 := Classical.byContradiction (fun t => c14 h h4 t)
  have h6 : ¬ p false 0 2 := fun t => c18356 h t _x17 _x19 _x31
  have h7 : p true 0 2 := Classical.byContradiction (fun t => c2 h h6 t)
  have h8 : ¬ p true 1 3 := fun t => c18358 h t _x17 _x19 _x31
  have h9 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h8)
  have h10 : ¬ p true 5 6 := fun t => c18372 h t _x17 _x19 _x31
  have h11 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h10)
  have h12 : p false 0 4 := Classical.byContradiction (fun t => c18380 h t _x17 _x19 _x31)
  have h13 : ¬ p false 0 3 := fun t => c18381 h t _x17 _x19 _x31
  have h14 : p true 0 3 := Classical.byContradiction (fun t => c3 h h13 t)
  have h15 : ¬ p true 0 6 := fun t => c687 h t h14 h1 h3 h5 h2
  have h16 : ¬ p true 1 4 := fun t => c101 h h14 h7 h5 _x31 t h1
  have h17 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h15)
  have h18 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h16)
  exact c586 h h17 h12 h18 h9 _x17 h11
theorem c18383 (_x5 : p false 0 5) (_x2 : ¬ p false 0 2) (_x14 : ¬ p false 2 5) (_x20 : p false 4 6) (_x9 : p false 1 4) (_x8 : p false 1 3) (_x3 : ¬ p false 0 3) (_x21 : p false 5 6) (_x4 : p false 0 4) (_x17 : ¬ p false 3 5) (_x16 : ¬ p false 3 4) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 0 1 := Classical.byContradiction (fun t => c17144 h _x4 _x8 t)
  have h2 : ¬ p false 2 4 := fun t => c384 h _x5 h1 h0 t _x20 _x21
  have h3 : ¬ p false 2 6 := fun t => c468 h _x5 _x4 _x9 h0 t _x21
  have h4 : ¬ p false 3 6 := fun t => c588 h _x5 _x4 _x9 _x8 t _x21
  exact c1418 h _x2 h2 _x14 h3 _x3 _x16 _x17 h4
theorem c18384 (_x39 : ¬ p true 3 6) (_x41 : ¬ p true 4 6) (_x28 : ¬ p true 1 2) (_x30 : ¬ p true 1 4) (_x27 : ¬ p true 0 6) (_x42 : ¬ p true 5 6) (_x29 : ¬ p true 1 3) (_x24 : p true 0 3) (_x35 : p true 2 5) (_x4 : p false 0 4) (_x37 : p true 3 4) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1408 h t _x28 _x29 _x30 _x27 _x39 _x41 _x42)
  have h5 : ¬ p false 2 4 := fun t => c254 h h1 _x4 t h0 h2 h3
  have h6 : ¬ p true 2 4 := fun t => c61 h _x24 h4 _x31 _x35 t _x37
  exact c13 h h5 h6
theorem c18385 (_x3 : ¬ p false 0 3) (_x21 : p false 5 6) (_x35 : p true 2 5) (_x4 : p false 0 4) (_x23 : p true 0 2) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 3 5 := fun t => c18382 h t _x19 _x31
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h h1 t)
  have h3 : ¬ p false 3 4 := fun t => c18282 h t _x19 _x31
  have h4 : p true 3 4 := Classical.byContradiction (fun t => c16 h h3 t)
  have h5 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h6 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h7 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h8 : ¬ p true 1 3 := fun t => c18112 h t _x3 _x35 h5 _x31
  have h9 : ¬ p true 5 6 := fun t => c669 h h7 _x23 h5 t h6 h4
  have h10 : ¬ p true 0 6 := fun t => c687 h t h7 h4 h6 _x35 h5
  have h11 : ¬ p true 1 4 := fun t => c101 h h7 _x23 _x35 _x31 t h4
  have h12 : ¬ p true 1 2 := fun t => c81 h h7 _x23 t _x31 h6 h4
  have h13 : ¬ p true 4 6 := fun t => c665 h h7 _x23 h5 t h6 h2
  have h14 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h8)
  have h15 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h10)
  have h16 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h11)
  have h17 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h13)
  have h18 : ¬ p false 2 5 := fun t => c466 h h15 _x4 h16 h0 t _x21
  have h19 : p true 3 6 := Classical.byContradiction (fun t => c18384 h t h13 h12 h11 h10 h9 h8 h7 _x35 _x4 h4 _x31)
  have h20 : ¬ p true 0 5 := fun t => c659 h t _x23 h5 h19 h4 h6
  have h21 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h20)
  have h22 : ¬ p false 0 2 := fun t => c432 h h21 t h0 h16 h17 _x21
  exact c18383 h h21 h22 h18 h17 h16 h14 _x3 _x21 _x4 h1 h3
theorem c18386 (_x20 : p false 4 6) (_x8 : p false 1 3) (_x9 : p false 1 4) (_x6 : p false 0 6) (_x3 : p false 0 3) (_x21 : p false 5 6) (_x35 : p true 2 5) (_x4 : p false 0 4) (_x23 : p true 0 2) (_x17 : ¬ p false 3 5) (_x37 : p true 3 4) (_x19 : ¬ p false 4 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 0 2 := fun t => c18026 h _x4 _x3 t _x8
  have h2 : p false 0 1 := Classical.byContradiction (fun t => c17144 h _x4 _x8 t)
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h4 : ¬ p false 2 4 := fun t => c18359 h _x20 t _x3 _x8 _x23 h2 _x35 _x37 h3
  have h5 : ¬ p false 2 6 := fun t => c228 h _x4 _x3 _x8 h0 t _x20
  have h6 : ¬ p false 1 5 := fun t => c556 h _x4 _x3 _x8 t _x21 _x20
  have h7 : ¬ p false 0 5 := fun t => c552 h t _x3 _x8 _x9 _x20 _x21
  have h8 : ¬ p false 2 3 := fun t => c234 h _x6 _x3 t h0 _x9 _x20
  exact c1521 h h1 h8 h4 h5 h7 h6 _x17 _x19
theorem c18387 (_x32 : p true 1 6) (_x5 : p false 0 5) (_x8 : p false 1 3) (_x9 : p false 1 4) (_x6 : p false 0 6) (_x3 : p false 0 3) (_x4 : p false 0 4) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 3 5 := fun t => c18382 h t _x19 _x31
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h h1 t)
  have h3 : ¬ p false 3 4 := fun t => c18282 h t _x19 _x31
  have h4 : p true 3 4 := Classical.byContradiction (fun t => c16 h h3 t)
  have h5 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h6 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h7 : ¬ p true 2 3 := fun t => c861 h _x32 _x31 h6 h4 t h5
  have h8 : ¬ p true 2 4 := fun t => c857 h _x32 _x31 h2 h4 t h5
  have h9 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h7)
  have h10 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h8)
  exact c1956 h _x5 _x6 _x4 _x3 h9 _x9 _x8 h0 h10
theorem c18388 (_x8 : p false 1 3) (_x30 : ¬ p true 1 4) (_x6 : p false 0 6) (_x21 : p false 5 6) (_x35 : p true 2 5) (_x4 : p false 0 4) (_x23 : p true 0 2) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h1 : p false 0 3 := Classical.byContradiction (fun t => c18385 h t _x21 _x35 _x4 _x23 _x19 _x31)
  have h2 : ¬ p false 3 5 := fun t => c18382 h t _x19 _x31
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h h2 t)
  have h4 : ¬ p false 3 4 := fun t => c18282 h t _x19 _x31
  have h5 : p true 3 4 := Classical.byContradiction (fun t => c16 h h4 t)
  have h6 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h7 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h8 : ¬ p false 4 6 := fun t => c18386 h t _x8 h0 _x6 h1 _x21 _x35 _x4 _x23 h2 h5 _x19
  have h9 : p true 4 6 := Classical.byContradiction (fun t => c20 h h8 t)
  have h10 : ¬ p true 0 3 := fun t => c665 h t _x23 h6 h9 h7 h3
  have h11 : ¬ p true 0 6 := fun t => c647 h t _x23 _x35 h3 h5 h9
  have h12 : ¬ p true 0 5 := fun t => c663 h t _x23 h6 h9 h5 h3
  have h13 : ¬ p true 1 2 := fun t => c783 h _x31 t h6 h9 h5 h3
  have h14 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h12)
  have h15 : ¬ p false 3 6 := fun t => c588 h h14 _x4 h0 _x8 t _x21
  have h16 : p true 3 6 := Classical.byContradiction (fun t => c18 h h15 t)
  have h17 : ¬ p true 0 4 := fun t => c649 h t _x23 _x35 h3 h16 h9
  have h18 : ¬ p true 1 6 := fun t => c18387 h t h14 _x8 h0 _x6 h1 _x4 _x19 _x31
  have h19 : ¬ p true 1 3 := fun t => c809 h _x31 t h5 h9 h6 _x35
  exact c890 h h10 h17 h12 h11 h13 h19 _x30 h18
theorem c18389 (_x29 : p true 1 3) (_x35 : p true 2 5) (_x23 : p true 0 2) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p false 3 5 := fun t => c18382 h t _x19 _x31
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h h0 t)
  have h2 : ¬ p false 3 4 := fun t => c18282 h t _x19 _x31
  have h3 : p true 3 4 := Classical.byContradiction (fun t => c16 h h2 t)
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h5 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h6 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h7 : p true 0 6 := Classical.byContradiction (fun t => c11418 h h0 t _x29)
  have h8 : ¬ p true 4 6 := fun t => c809 h _x31 _x29 h3 t h4 _x35
  have h9 : ¬ p true 1 6 := fun t => c807 h t _x29 h3 h5 _x35 h4
  have h10 : ¬ p true 0 1 := fun t => c41 h _x23 t _x29 h3 h5 _x35
  have h11 : ¬ p true 0 4 := fun t => c99 h t _x23 _x35 _x31 _x29 h3
  have h12 : ¬ p false 2 3 := fun t => c5792 h t _x29 h1 _x23
  have h13 : ¬ p true 0 3 := fun t => c687 h h7 t h3 h5 _x35 h4
  have h14 : ¬ p true 3 6 := fun t => c651 h h7 _x23 _x35 h5 h3 t
  have h15 : p true 2 3 := Classical.byContradiction (fun t => c12 h h12 t)
  have h16 : p true 5 6 := Classical.byContradiction (fun t => c1143 h h10 h13 h11 h6 h9 h14 h8 t)
  exact c623 h h7 _x23 h15 h3 h5 h16
theorem c18390 (_x26 : ¬ p true 0 5) (_x22 : ¬ p true 0 1) (_x32 : ¬ p true 1 6) (_x24 : ¬ p true 0 3) (_x39 : ¬ p true 3 6) (_x30 : p true 1 4) (_x21 : p false 5 6) (_x1 : p false 0 1) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h2 : ¬ p false 3 5 := fun t => c18382 h t _x19 _x31
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h h2 t)
  have h4 : ¬ p false 3 4 := fun t => c18282 h t _x19 _x31
  have h5 : p true 3 4 := Classical.byContradiction (fun t => c16 h h4 t)
  have h6 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h7 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h8 : ¬ p false 2 3 := fun t => c264 h h7 _x1 h0 t h1 _x21
  have h9 : p true 2 3 := Classical.byContradiction (fun t => c12 h h8 t)
  have h10 : ¬ p true 5 6 := fun t => c837 h _x31 _x30 h5 h9 h6 t
  have h11 : ¬ p true 4 6 := fun t => c847 h _x31 _x30 t h6 h9 h3
  exact c3292 h _x26 _x24 _x22 h11 _x31 _x39 h9 h10 _x30 h3 _x32
theorem c18391 (_x30 : p true 1 4) (_x21 : p false 5 6) (_x35 : p true 2 5) (_x4 : p false 0 4) (_x23 : p true 0 2) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p true 1 3 := fun t => c18389 h t _x35 _x23 _x19 _x31
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h1)
  have h3 : p false 0 1 := Classical.byContradiction (fun t => c17144 h _x4 h2 t)
  have h4 : ¬ p false 3 5 := fun t => c18382 h t _x19 _x31
  have h5 : p true 3 5 := Classical.byContradiction (fun t => c17 h h4 t)
  have h6 : ¬ p false 3 4 := fun t => c18282 h t _x19 _x31
  have h7 : p true 3 4 := Classical.byContradiction (fun t => c16 h h6 t)
  have h8 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h9 : ¬ p true 3 6 := fun t => c841 h _x31 _x30 h7 t h8 _x35
  have h10 : ¬ p true 0 3 := fun t => c101 h t _x23 _x35 _x31 _x30 h7
  have h11 : ¬ p true 1 6 := fun t => c839 h t _x30 h7 h5 _x35 h8
  have h12 : ¬ p true 0 1 := fun t => c53 h _x23 t _x30 h7 h5 _x35
  have h13 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h9)
  have h14 : p true 0 5 := Classical.byContradiction (fun t => c18390 h t h12 h11 h10 h9 _x30 _x21 h3 _x19 _x31)
  have h15 : ¬ p true 4 6 := fun t => c463 h h14 _x23 h8 t _x30 _x31
  have h16 : ¬ p true 2 3 := fun t => c87 h h14 _x23 t h7 _x30 _x31
  have h17 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h15)
  have h18 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h16)
  exact c144 h _x4 h3 h0 h18 h13 h17
theorem c18392 (_x21 : p false 5 6) (_x35 : p true 2 5) (_x4 : p false 0 4) (_x23 : p true 0 2) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p true 1 3 := fun t => c18389 h t _x35 _x23 _x19 _x31
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h1)
  have h3 : p false 0 1 := Classical.byContradiction (fun t => c17144 h _x4 h2 t)
  have h4 : ¬ p false 3 5 := fun t => c18382 h t _x19 _x31
  have h5 : p true 3 5 := Classical.byContradiction (fun t => c17 h h4 t)
  have h6 : ¬ p false 3 4 := fun t => c18282 h t _x19 _x31
  have h7 : p true 3 4 := Classical.byContradiction (fun t => c16 h h6 t)
  have h8 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h9 : p false 0 3 := Classical.byContradiction (fun t => c18385 h t _x21 _x35 _x4 _x23 _x19 _x31)
  have h10 : ¬ p false 0 2 := fun t => c18026 h _x4 h9 t h2
  have h11 : ¬ p true 1 4 := fun t => c18391 h t _x21 _x35 _x4 _x23 _x19 _x31
  have h12 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h11)
  have h13 : ¬ p false 0 6 := fun t => c18388 h h2 h11 t _x21 _x35 _x4 _x23 _x19 _x31
  have h14 : p true 0 6 := Classical.byContradiction (fun t => c6 h h13 t)
  have h15 : ¬ p true 3 6 := fun t => c651 h h14 _x23 _x35 h8 h7 t
  have h16 : ¬ p true 4 6 := fun t => c647 h h14 _x23 _x35 h5 h7 t
  have h17 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h15)
  have h18 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h16)
  have h19 : ¬ p false 1 5 := fun t => c584 h _x4 h9 h17 _x21 t h12
  have h20 : ¬ p false 0 5 := fun t => c588 h t _x4 h12 h2 h17 _x21
  have h21 : ¬ p false 2 6 := fun t => c248 h _x4 h9 h17 t h0 h12
  have h22 : ¬ p false 2 4 := fun t => c18359 h h18 t h9 h2 _x23 h3 _x35 h7 h8
  have h23 : ¬ p false 2 3 := fun t => c144 h _x4 h3 h0 t h17 h18
  exact c1521 h h10 h23 h22 h21 h20 h19 h4 _x19
theorem c18393 (_x20 : p false 4 6) (_x35 : p true 2 5) (_x4 : p false 0 4) (_x23 : p true 0 2) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h3 : ¬ p false 3 4 := fun t => c18282 h t _x19 _x31
  have h4 : p true 3 4 := Classical.byContradiction (fun t => c16 h h3 t)
  have h5 : ¬ p false 5 6 := fun t => c18392 h t _x35 _x4 _x23 _x19 _x31
  have h6 : p true 5 6 := Classical.byContradiction (fun t => c21 h h5 t)
  have h7 : ¬ p true 0 3 := fun t => c669 h t _x23 h2 h6 h1 h4
  have h8 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h7)
  have h9 : ¬ p false 3 5 := fun t => c18382 h t _x19 _x31
  have h10 : p true 3 5 := Classical.byContradiction (fun t => c17 h h9 t)
  have h11 : ¬ p true 0 4 := fun t => c667 h t _x23 h2 h6 h10 h4
  have h12 : ¬ p false 0 2 := fun t => c17407 h h11 h8 t
  have h13 : ¬ p true 1 3 := fun t => c18389 h t _x35 _x23 _x19 _x31
  have h14 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h13)
  have h15 : p false 0 1 := Classical.byContradiction (fun t => c17144 h _x4 h14 t)
  have h16 : ¬ p false 2 4 := fun t => c18359 h _x20 t h8 h14 _x23 h15 _x35 h4 h1
  have h17 : ¬ p false 2 6 := fun t => c228 h _x4 h8 h14 h0 t _x20
  have h18 : p true 2 4 := Classical.byContradiction (fun t => c13 h h16 t)
  have h19 : ¬ p true 1 6 := fun t => c857 h t _x31 h10 h4 h18 h2
  have h20 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h19)
  have h21 : ¬ p false 2 3 := fun t => c236 h _x4 h8 t h0 h20 _x20
  have h22 : p true 2 3 := Classical.byContradiction (fun t => c12 h h21 t)
  have h23 : p false 0 5 := Classical.byContradiction (fun t => c1518 h h12 h21 h16 h17 t h9 _x19 h5)
  have h24 : p false 1 5 := Classical.byContradiction (fun t => c1517 h h12 h21 h16 h17 t h9 _x19 h5)
  have h25 : ¬ p true 3 6 := fun t => c2973 h h18 h6 h22 _x35 h2 h1 t h10 h4
  have h26 : ¬ p false 3 6 := fun t => c608 h h23 _x4 _x20 t h14 h24
  exact c18 h h26 h25
theorem c18394 (_x35 : p true 2 5) (_x4 : p false 0 4) (_x23 : p true 0 2) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 3 5 := fun t => c18382 h t _x19 _x31
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h h1 t)
  have h3 : ¬ p false 3 4 := fun t => c18282 h t _x19 _x31
  have h4 : p true 3 4 := Classical.byContradiction (fun t => c16 h h3 t)
  have h5 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h6 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h7 : ¬ p true 1 3 := fun t => c18389 h t _x35 _x23 _x19 _x31
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h7)
  have h9 : ¬ p false 5 6 := fun t => c18392 h t _x35 _x4 _x23 _x19 _x31
  have h10 : p true 5 6 := Classical.byContradiction (fun t => c21 h h9 t)
  have h11 : ¬ p false 4 6 := fun t => c18393 h t _x35 _x4 _x23 _x19 _x31
  have h12 : p true 4 6 := Classical.byContradiction (fun t => c20 h h11 t)
  have h13 : ¬ p true 0 6 := fun t => c647 h t _x23 _x35 h2 h4 h12
  have h14 : ¬ p true 0 5 := fun t => c663 h t _x23 h5 h12 h4 h2
  have h15 : ¬ p true 3 6 := fun t => c2332 h h4 h2 h10 h12 h6 t
  have h16 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h13)
  have h17 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h14)
  have h18 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h15)
  have h19 : ¬ p false 2 4 := fun t => c254 h h16 _x4 t h0 h8 h18
  have h20 : ¬ p false 2 5 := fun t => c374 h h16 h17 t h0 h8 h18
  have h21 : p true 2 4 := Classical.byContradiction (fun t => c13 h h19 t)
  have h22 : ¬ p true 2 3 := fun t => c3002 h h10 h12 t h5 h6 h21 h2 h4 _x35
  have h23 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h22)
  have h24 : ¬ p false 1 4 := fun t => c250 h h16 _x4 t h0 h23 h18
  have h25 : ¬ p false 1 5 := fun t => c370 h h16 h17 t h0 h23 h18
  exact c1762 h h24 h19 h3 h11 h25 h20 h1 h9
theorem c18395 (_x18 : p false 3 6) (_x28 : ¬ p true 1 2) (_x22 : ¬ p true 0 1) (_x41 : p true 4 6) (_x1 : p false 0 1) (_x8 : p false 1 3) (_x35 : ¬ p true 2 5) (_x23 : p true 0 2) (_x38 : p true 3 5) (_x37 : p true 3 4) (_x36 : p true 2 6) (_x40 : p true 4 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p true 0 5 := fun t => c663 h t _x23 _x36 _x41 _x37 _x38
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h1)
  have h3 : ¬ p true 0 3 := fun t => c665 h t _x23 _x36 _x41 _x40 _x38
  have h4 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h3)
  have h5 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h6 : ¬ p false 5 6 := fun t => c268 h h4 _x1 h0 h5 t _x18
  have h7 : ¬ p false 0 6 := fun t => c374 h t h2 h5 h0 _x8 _x18
  have h8 : p true 5 6 := Classical.byContradiction (fun t => c21 h h6 t)
  have h9 : p true 0 6 := Classical.byContradiction (fun t => c6 h h7 t)
  have h10 : ¬ p true 0 4 := fun t => c667 h t _x23 _x36 h8 _x38 _x37
  have h11 : ¬ p true 2 3 := fun t => c627 h h9 _x23 t _x38 _x40 _x41
  have h12 : ¬ p true 2 4 := fun t => c635 h h9 _x23 t _x37 _x38 h8
  exact c961 h _x22 h3 h10 h1 _x28 h11 h12 _x35
theorem c18396 (_x41 : p true 4 6) (_x8 : p false 1 3) (_x4 : p false 0 4) (_x23 : p true 0 2) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c17144 h _x4 _x8 t)
  have h1 : ¬ p true 2 5 := fun t => c18394 h t _x4 _x23 _x19 _x31
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h1)
  have h3 : ¬ p false 3 5 := fun t => c18382 h t _x19 _x31
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c17 h h3 t)
  have h5 : ¬ p false 3 4 := fun t => c18282 h t _x19 _x31
  have h6 : p true 3 4 := Classical.byContradiction (fun t => c16 h h5 t)
  have h7 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h8 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h9 : ¬ p true 0 1 := fun t => c413 h _x23 t _x31 h8 _x41 h7
  have h10 : ¬ p true 0 3 := fun t => c665 h t _x23 h7 _x41 h8 h4
  have h11 : ¬ p true 0 5 := fun t => c663 h t _x23 h7 _x41 h6 h4
  have h12 : ¬ p true 1 2 := fun t => c783 h _x31 t h7 _x41 h6 h4
  have h13 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h10)
  have h14 : ¬ p false 3 6 := fun t => c18395 h t h12 h9 _x41 h0 _x8 h1 _x23 h4 h6 h7 h8
  have h15 : p true 3 6 := Classical.byContradiction (fun t => c18 h h14 t)
  have h16 : ¬ p true 0 4 := fun t => c661 h t _x23 h7 h15 h4 h8
  have h17 : ¬ p false 0 6 := fun t => c16654 h h13 h6 h15 _x41 t h4 _x8 h2 _x4
  have h18 : p true 0 6 := Classical.byContradiction (fun t => c6 h h17 t)
  have h19 : ¬ p true 2 3 := fun t => c627 h h18 _x23 t h4 h8 _x41
  have h20 : ¬ p true 2 4 := fun t => c639 h h18 _x23 t h8 h4 h15
  exact c961 h h9 h10 h16 h11 h12 h19 h20 h1
theorem c18397 (_x39 : p true 3 6) (_x8 : p false 1 3) (_x4 : p false 0 4) (_x23 : p true 0 2) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 3 4 := fun t => c18282 h t _x19 _x31
  have h2 : p true 3 4 := Classical.byContradiction (fun t => c16 h h1 t)
  have h3 : ¬ p false 3 5 := fun t => c18382 h t _x19 _x31
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c17 h h3 t)
  have h5 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h6 : ¬ p true 2 5 := fun t => c18394 h t _x4 _x23 _x19 _x31
  have h7 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h6)
  have h8 : p false 0 1 := Classical.byContradiction (fun t => c17144 h _x4 _x8 t)
  have h9 : ¬ p true 4 6 := fun t => c18396 h t _x8 _x4 _x23 _x19 _x31
  have h10 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h9)
  have h11 : ¬ p false 5 6 := fun t => c388 h _x4 h8 h0 h7 t h10
  have h12 : p true 5 6 := Classical.byContradiction (fun t => c21 h h11 t)
  have h13 : ¬ p true 0 4 := fun t => c667 h t _x23 h5 h12 h4 h2
  have h14 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h15 : ¬ p true 0 3 := fun t => c669 h t _x23 h5 h12 h14 h2
  have h16 : ¬ p true 1 2 := fun t => c779 h _x31 t h5 _x39 h2 h14
  have h17 : ¬ p true 0 1 := fun t => c293 h _x23 t _x31 h4 _x39 h5
  have h18 : ¬ p true 0 5 := fun t => c659 h t _x23 h5 _x39 h2 h14
  have h19 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h18)
  have h20 : ¬ p false 1 6 := fun t => c486 h h19 _x4 h10 t h0 h7
  have h21 : p true 1 6 := Classical.byContradiction (fun t => c11 h h20 t)
  have h22 : ¬ p true 2 3 := fun t => c861 h h21 _x31 h14 h2 t h5
  have h23 : ¬ p true 2 4 := fun t => c857 h h21 _x31 h4 h2 t h5
  exact c961 h h17 h15 h13 h18 h16 h22 h23 h6
theorem c18398 (_x8 : p false 1 3) (_x4 : p false 0 4) (_x23 : p true 0 2) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p true 2 5 := fun t => c18394 h t _x4 _x23 _x19 _x31
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h1)
  have h3 : ¬ p false 3 5 := fun t => c18382 h t _x19 _x31
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c17 h h3 t)
  have h5 : ¬ p false 3 4 := fun t => c18282 h t _x19 _x31
  have h6 : p true 3 4 := Classical.byContradiction (fun t => c16 h h5 t)
  have h7 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h8 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h9 : p false 0 1 := Classical.byContradiction (fun t => c17144 h _x4 _x8 t)
  have h10 : ¬ p true 4 6 := fun t => c18396 h t _x8 _x4 _x23 _x19 _x31
  have h11 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h10)
  have h12 : ¬ p false 5 6 := fun t => c388 h _x4 h9 h0 h2 t h11
  have h13 : p true 5 6 := Classical.byContradiction (fun t => c21 h h12 t)
  have h14 : ¬ p true 0 3 := fun t => c669 h t _x23 h7 h13 h8 h6
  have h15 : ¬ p true 0 4 := fun t => c667 h t _x23 h7 h13 h4 h6
  have h16 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h14)
  have h17 : ¬ p false 0 2 := fun t => c17407 h h15 h16 t
  have h18 : ¬ p false 2 6 := fun t => c228 h _x4 h16 _x8 h0 t h11
  have h19 : ¬ p true 3 6 := fun t => c18397 h t _x8 _x4 _x23 _x19 _x31
  have h20 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h19)
  have h21 : ¬ p false 2 4 := fun t => c148 h h16 h9 h0 t h11 h20
  have h22 : ¬ p false 2 3 := fun t => c144 h _x4 h9 h0 t h20 h11
  have h23 : p false 0 5 := Classical.byContradiction (fun t => c1518 h h17 h22 h21 h18 t h3 _x19 h12)
  have h24 : p false 1 5 := Classical.byContradiction (fun t => c1517 h h17 h22 h21 h18 t h3 _x19 h12)
  exact c608 h h23 _x4 h11 h20 _x8 h24
theorem c18399 (_x4 : p false 0 4) (_x23 : p true 0 2) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 3 5 := fun t => c18382 h t _x19 _x31
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h h1 t)
  have h3 : ¬ p false 3 4 := fun t => c18282 h t _x19 _x31
  have h4 : p true 3 4 := Classical.byContradiction (fun t => c16 h h3 t)
  have h5 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h6 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h7 : ¬ p true 2 5 := fun t => c18394 h t _x4 _x23 _x19 _x31
  have h8 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h7)
  have h9 : ¬ p false 1 3 := fun t => c18398 h t _x4 _x23 _x19 _x31
  have h10 : p true 1 3 := Classical.byContradiction (fun t => c8 h h9 t)
  have h11 : ¬ p true 0 5 := fun t => c10284 h t h10
  have h12 : ¬ p false 2 3 := fun t => c5792 h t h10 h2 _x23
  have h13 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h11)
  have h14 : p true 2 3 := Classical.byContradiction (fun t => c12 h h12 t)
  have h15 : ¬ p true 1 6 := fun t => c861 h t _x31 h6 h4 h14 h5
  have h16 : ¬ p true 4 6 := fun t => c799 h _x31 h10 h14 h5 t h6
  have h17 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h15)
  have h18 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h16)
  exact c486 h h13 _x4 h18 h17 h0 h8
theorem c18400 (_x29 : p true 1 3) (_x23 : p true 0 2) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p false 0 4 := fun t => c18399 h t _x23 _x19 _x31
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c4 h h0 t)
  have h2 : ¬ p false 3 5 := fun t => c18382 h t _x19 _x31
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h h2 t)
  have h4 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h5 : ¬ p false 2 3 := fun t => c5792 h t _x29 h3 _x23
  have h6 : ¬ p true 2 3 := fun t => c85 h h1 _x23 t _x29 _x31 h4
  exact c12 h h5 h6
theorem c18401 (_x12 : ¬ p false 2 3) (_x23 : p true 0 2) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p true 1 3 := fun t => c18400 h t _x23 _x19 _x31
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h1)
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h4 : ¬ p false 3 5 := fun t => c18382 h t _x19 _x31
  have h5 : p true 3 5 := Classical.byContradiction (fun t => c17 h h4 t)
  have h6 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h7 : ¬ p false 0 4 := fun t => c18399 h t _x23 _x19 _x31
  have h8 : p true 0 4 := Classical.byContradiction (fun t => c4 h h7 t)
  have h9 : ¬ p true 3 6 := fun t => c661 h h8 _x23 h3 t h5 h6
  have h10 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h9)
  have h11 : ¬ p false 3 4 := fun t => c18282 h t _x19 _x31
  have h12 : p true 3 4 := Classical.byContradiction (fun t => c16 h h11 t)
  have h13 : ¬ p true 5 6 := fun t => c667 h h8 _x23 h3 t h5 h12
  have h14 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h13)
  have h15 : ¬ p true 1 2 := fun t => c79 h h8 _x23 t _x31 h5 h12
  have h16 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h17 : ¬ p true 0 1 := fun t => c69 h _x23 t _x31 h6 h12 h16
  have h18 : ¬ p true 1 4 := fun t => c89 h h8 _x23 h16 h5 _x31 t
  have h19 : ¬ p true 0 6 := fun t => c725 h t h8 h6 h5 h16 h3
  have h20 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h18)
  have h21 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h19)
  have h22 : p true 4 6 := Classical.byContradiction (fun t => c1408 h h17 h15 h1 h18 h19 h9 t h13)
  have h23 : ¬ p true 0 3 := fun t => c665 h t _x23 h3 h22 h6 h5
  have h24 : ¬ p true 0 5 := fun t => c663 h t _x23 h3 h22 h12 h5
  have h25 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h23)
  have h26 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h24)
  have h27 : ¬ p false 2 5 := fun t => c346 h h21 h25 h2 h0 t h14
  have h28 : ¬ p false 4 6 := fun t => c552 h h26 h25 h2 h20 t h14
  have h29 : ¬ p false 2 6 := fun t => c348 h h26 h25 h2 h0 t h14
  have h30 : ¬ p false 0 2 := fun t => c312 h h26 t h0 h2 h10 h14
  exact c1468 h h30 _x12 h27 h29 h7 h11 _x19 h28
theorem c18402 (_x33 : p true 2 3) (_x23 : p true 0 2) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 2 3 := Classical.byContradiction (fun t => c18401 h t _x23 _x19 _x31)
  have h2 : ¬ p true 1 3 := fun t => c18400 h t _x23 _x19 _x31
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h4 : ¬ p false 3 5 := fun t => c18382 h t _x19 _x31
  have h5 : p true 3 5 := Classical.byContradiction (fun t => c17 h h4 t)
  have h6 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h7 : ¬ p false 0 4 := fun t => c18399 h t _x23 _x19 _x31
  have h8 : p true 0 4 := Classical.byContradiction (fun t => c4 h h7 t)
  have h9 : ¬ p true 3 6 := fun t => c661 h h8 _x23 h3 t h5 h6
  have h10 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h9)
  have h11 : ¬ p false 3 4 := fun t => c18282 h t _x19 _x31
  have h12 : p true 3 4 := Classical.byContradiction (fun t => c16 h h11 t)
  have h13 : ¬ p true 5 6 := fun t => c667 h h8 _x23 h3 t h5 h12
  have h14 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h13)
  have h15 : ¬ p true 1 2 := fun t => c79 h h8 _x23 t _x31 h5 h12
  have h16 : ¬ p true 0 1 := fun t => c69 h _x23 t _x31 h6 h12 _x33
  have h17 : ¬ p true 1 4 := fun t => c89 h h8 _x23 _x33 h5 _x31 t
  have h18 : ¬ p true 0 6 := fun t => c725 h t h8 h6 h5 _x33 h3
  have h19 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h16)
  have h20 : p true 4 6 := Classical.byContradiction (fun t => c1408 h h16 h15 h2 h17 h18 h9 t h13)
  have h21 : ¬ p false 0 5 := fun t => c264 h t h19 h0 h1 h10 h14
  have h22 : ¬ p true 0 5 := fun t => c663 h t _x23 h3 h20 h12 h5
  exact c5 h h21 h22
theorem c18403 (_x27 : ¬ p true 0 6) (_x22 : ¬ p true 0 1) (_x5 : ¬ p false 0 5) (_x23 : p true 0 2) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h3 : ¬ p false 3 5 := fun t => c18382 h t _x19 _x31
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c17 h h3 t)
  have h5 : ¬ p false 3 4 := fun t => c18282 h t _x19 _x31
  have h6 : p true 3 4 := Classical.byContradiction (fun t => c16 h h5 t)
  have h7 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h8 : ¬ p true 4 6 := fun t => c663 h h7 _x23 h2 t h6 h4
  have h9 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h8)
  have h10 : p false 2 3 := Classical.byContradiction (fun t => c18401 h t _x23 _x19 _x31)
  have h11 : ¬ p true 1 3 := fun t => c18400 h t _x23 _x19 _x31
  have h12 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h11)
  have h13 : ¬ p false 0 4 := fun t => c18399 h t _x23 _x19 _x31
  have h14 : p true 0 4 := Classical.byContradiction (fun t => c4 h h13 t)
  have h15 : ¬ p true 5 6 := fun t => c667 h h14 _x23 h2 t h4 h6
  have h16 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h15)
  have h17 : ¬ p true 1 2 := fun t => c79 h h14 _x23 t _x31 h4 h6
  have h18 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h19 : ¬ p true 3 6 := fun t => c661 h h14 _x23 h2 t h4 h18
  have h20 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h21 : p true 1 4 := Classical.byContradiction (fun t => c1408 h _x22 h17 h11 t _x27 h19 h8 h15)
  have h22 : ¬ p false 2 5 := fun t => c274 h h20 h1 h12 h10 t h16
  have h23 : ¬ p false 2 4 := fun t => c154 h h20 h1 h12 h10 t h9
  have h24 : p true 2 5 := Classical.byContradiction (fun t => c14 h h22 t)
  have h25 : ¬ p true 0 3 := fun t => c101 h t _x23 h24 _x31 h21 h6
  have h26 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h25)
  have h27 : ¬ p false 1 5 := fun t => c354 h h20 h26 h10 h0 t h16
  have h28 : ¬ p false 1 4 := fun t => c234 h h20 h26 h10 h0 t h9
  exact c1786 h h13 h28 h23 h5 _x5 h27 h22 h3
theorem c18404 (_x27 : p true 0 6) (_x41 : ¬ p true 4 6) (_x26 : p true 0 5) (_x33 : ¬ p true 2 3) (_x28 : ¬ p true 1 2) (_x39 : ¬ p true 3 6) (_x42 : ¬ p true 5 6) (_x32 : ¬ p true 1 6) (_x25 : p true 0 4) (_x38 : p true 3 5) (_x37 : p true 3 4) (_x36 : p true 2 6) : False := by
  have h0 : ¬ p true 2 5 := fun t => c719 h _x27 _x25 _x37 _x38 t _x36
  have h1 : ¬ p true 2 4 := fun t => c737 h _x27 _x26 _x38 _x37 t _x36
  exact c1587 h _x28 _x33 h1 h0 _x32 _x39 _x41 _x42
theorem c18405 (_x5 : ¬ p false 0 5) (_x23 : p true 0 2) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p true 2 3 := fun t => c18402 h t _x23 _x19 _x31
  have h2 : p false 2 3 := Classical.byContradiction (fun t => c18401 h t _x23 _x19 _x31)
  have h3 : ¬ p true 1 3 := fun t => c18400 h t _x23 _x19 _x31
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h3)
  have h5 : ¬ p false 3 4 := fun t => c18282 h t _x19 _x31
  have h6 : p true 3 4 := Classical.byContradiction (fun t => c16 h h5 t)
  have h7 : ¬ p false 3 5 := fun t => c18382 h t _x19 _x31
  have h8 : p true 3 5 := Classical.byContradiction (fun t => c17 h h7 t)
  have h9 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h10 : ¬ p false 0 4 := fun t => c18399 h t _x23 _x19 _x31
  have h11 : p true 0 4 := Classical.byContradiction (fun t => c4 h h10 t)
  have h12 : ¬ p true 5 6 := fun t => c667 h h11 _x23 h9 t h8 h6
  have h13 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h12)
  have h14 : ¬ p true 1 2 := fun t => c79 h h11 _x23 t _x31 h8 h6
  have h15 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h16 : ¬ p true 3 6 := fun t => c661 h h11 _x23 h9 t h8 h15
  have h17 : ¬ p true 1 6 := fun t => c461 h h11 _x23 h9 t _x31 h15
  have h18 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h19 : ¬ p true 4 6 := fun t => c663 h h18 _x23 h9 t h6 h8
  have h20 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h19)
  have h21 : ¬ p true 0 6 := fun t => c18404 h t h19 h18 h1 h14 h16 h12 h17 h11 h8 h6 h9
  have h22 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h21)
  have h23 : p true 0 1 := Classical.byContradiction (fun t => c18403 h h21 t _x5 _x23 _x19 _x31)
  have h24 : ¬ p true 2 4 := fun t => c65 h _x23 h23 _x31 h8 h6 t
  have h25 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h24)
  have h26 : p true 2 5 := Classical.byContradiction (fun t => c1587 h h14 h1 h24 t h17 h16 h19 h12)
  have h27 : ¬ p false 0 3 := fun t => c226 h h22 t h4 h0 h25 h20
  have h28 : ¬ p false 1 5 := fun t => c792 h t h4 h2 h25 h20 h13
  have h29 : ¬ p false 0 1 := fun t => c154 h h22 t h4 h2 h25 h20
  have h30 : ¬ p true 1 4 := fun t => c53 h _x23 h23 t h6 h8 h26
  have h31 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h30)
  have h32 : ¬ p false 2 5 := fun t => c796 h h31 h4 h2 t h13 h20
  have h33 : ¬ p false 0 2 := fun t => c202 h h22 t h2 h4 h31 h20
  exact c1086 h h29 h33 h27 h10 h28 h32 h7 _x19
theorem c18406 (_x23 : p true 0 2) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 3 5 := fun t => c18382 h t _x19 _x31
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h h1 t)
  have h3 : ¬ p false 3 4 := fun t => c18282 h t _x19 _x31
  have h4 : p true 3 4 := Classical.byContradiction (fun t => c16 h h3 t)
  have h5 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h6 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h7 : ¬ p false 0 4 := fun t => c18399 h t _x23 _x19 _x31
  have h8 : p true 0 4 := Classical.byContradiction (fun t => c4 h h7 t)
  have h9 : ¬ p true 1 6 := fun t => c461 h h8 _x23 h5 t _x31 h6
  have h10 : ¬ p true 5 6 := fun t => c667 h h8 _x23 h5 t h2 h4
  have h11 : ¬ p true 3 6 := fun t => c661 h h8 _x23 h5 t h2 h6
  have h12 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h9)
  have h13 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h10)
  have h14 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h11)
  have h15 : ¬ p true 1 3 := fun t => c18400 h t _x23 _x19 _x31
  have h16 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h15)
  have h17 : p false 2 3 := Classical.byContradiction (fun t => c18401 h t _x23 _x19 _x31)
  have h18 : p false 0 5 := Classical.byContradiction (fun t => c18405 h t _x23 _x19 _x31)
  have h19 : ¬ p false 0 3 := fun t => c356 h h18 t h17 h0 h12 h13
  have h20 : ¬ p false 0 1 := fun t => c264 h h18 t h0 h17 h14 h13
  have h21 : p true 0 3 := Classical.byContradiction (fun t => c3 h h19 t)
  have h22 : p true 0 1 := Classical.byContradiction (fun t => c1 h h20 t)
  have h23 : ¬ p true 2 4 := fun t => c65 h _x23 h22 _x31 h2 h4 t
  have h24 : ¬ p true 1 4 := fun t => c17509 h h4 h12 t h22 h21 h2 h23 h8 h18 _x23 h16 _x31
  have h25 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h23)
  have h26 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h24)
  exact c17513 h h17 h26 h13 h20 h19 h1 h25 h7 h18 h16 _x19 _x31
theorem c18407 (_x21 : p false 5 6) (_x39 : ¬ p true 3 6) (_x5 : p false 0 5) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h2 : ¬ p true 0 2 := fun t => c18406 h t _x19 _x31
  have h3 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h2)
  have h4 : ¬ p false 3 5 := fun t => c18382 h t _x19 _x31
  have h5 : p true 3 5 := Classical.byContradiction (fun t => c17 h h4 t)
  have h6 : ¬ p false 3 4 := fun t => c18282 h t _x19 _x31
  have h7 : p true 3 4 := Classical.byContradiction (fun t => c16 h h6 t)
  have h8 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h9 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h10 : ¬ p false 1 3 := fun t => c312 h _x5 h3 h0 t h1 _x21
  have h11 : p true 1 3 := Classical.byContradiction (fun t => c8 h h10 t)
  have h12 : p true 0 6 := Classical.byContradiction (fun t => c11418 h h4 t h11)
  have h13 : ¬ p true 1 6 := fun t => c17785 h t h12 h7 h5 h3 h9 _x31
  have h14 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h13)
  have h15 : ¬ p true 0 3 := fun t => c17415 h _x21 _x39 h4 t h12 h13 h2 h11 h9 _x31
  have h16 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h15)
  have h17 : p true 0 4 := Classical.byContradiction (fun t => c17407 h t h16 h3)
  have h18 : ¬ p false 2 5 := fun t => c366 h _x5 h16 h1 h14 h0 t
  have h19 : ¬ p true 2 5 := fun t => c719 h h12 h17 h7 h5 t h8
  exact c14 h h18 h19
theorem c18408 (_x29 : p true 1 3) (_x25 : p true 0 4) (_x42 : p true 5 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p false 3 5 := fun t => c18382 h t _x19 _x31
  have h1 : ¬ p false 3 4 := fun t => c18282 h t _x19 _x31
  have h2 : p true 3 4 := Classical.byContradiction (fun t => c16 h h1 t)
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c11418 h h0 t _x29)
  exact c595 h h3 _x25 h2 _x29 _x31 _x42
theorem c18409 (_x27 : p true 0 6) (_x11 : p false 1 6) (_x8 : p false 1 3) (_x25 : p true 0 4) (_x21 : ¬ p false 5 6) (_x18 : p false 3 6) (_x5 : p false 0 5) (_x2 : p false 0 2) (_x17 : ¬ p false 3 5) (_x37 : p true 3 4) (_x36 : p true 2 6) (_x19 : ¬ p false 4 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h3 : ¬ p true 2 5 := fun t => c719 h _x27 _x25 _x37 h1 t _x36
  have h4 : ¬ p true 2 3 := fun t => c725 h _x27 _x25 h2 h1 t _x36
  have h5 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h3)
  have h6 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h4)
  have h7 : ¬ p false 0 6 := fun t => c374 h t _x5 h5 h0 _x8 _x18
  have h8 : ¬ p false 0 1 := fun t => c302 h _x5 t _x11 _x18 h6 h5
  have h9 : ¬ p false 0 3 := fun t => c366 h _x5 t _x18 _x11 h0 h5
  have h10 : ¬ p false 1 5 := fun t => c328 h _x5 _x2 h6 _x18 _x11 t
  have h11 : ¬ p false 0 4 := fun t => c17144 h t _x8 h8
  exact c1068 h h8 h9 h11 h7 h10 _x17 _x19 _x21
theorem c18410 (_x24 : p true 0 3) (_x35 : p true 2 5) (_x27 : ¬ p true 0 6) (_x32 : ¬ p true 1 6) (_x8 : p false 1 3) (_x25 : p true 0 4) (_x42 : p true 5 6) (_x39 : ¬ p true 3 6) (_x23 : ¬ p true 0 2) (_x38 : p true 3 5) (_x37 : p true 3 4) (_x36 : p true 2 6) (_x40 : p true 4 5) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h1 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h2 : ¬ p true 2 3 := fun t => c681 h _x25 _x24 t _x36 _x42 _x40
  have h3 : ¬ p true 2 4 := fun t => c697 h _x25 _x24 _x38 _x42 _x36 t
  have h4 : ¬ p true 4 6 := fun t => c693 h _x25 _x24 _x38 _x35 _x36 t
  have h5 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h2)
  have h6 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h4)
  have h7 : p true 1 2 := Classical.byContradiction (fun t => c1611 h _x23 t h2 h3 _x27 _x32 _x39 h4)
  have h8 : ¬ p false 1 4 := fun t => c202 h h0 h1 h5 _x8 t h6
  have h9 : ¬ p true 1 4 := fun t => c787 h t h7 _x36 _x42 _x38 _x37
  exact c9 h h8 h9
theorem c18411 (_x13 : p false 2 4) (_x10 : ¬ p false 1 5) (_x12 : p false 2 3) (_x4 : ¬ p false 0 4) (_x3 : p false 0 3) (_x14 : ¬ p false 2 5) (_x6 : p false 0 6) (_x11 : p false 1 6) (_x8 : p false 1 3) (_x21 : ¬ p false 5 6) (_x17 : ¬ p false 3 5) (_x16 : ¬ p false 3 4) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 4 6 := fun t => c226 h _x6 _x3 _x8 h0 _x13 t
  have h2 : ¬ p false 1 4 := fun t => c238 h _x6 _x3 _x12 _x13 t _x11
  exact c1772 h _x4 h2 _x16 h1 _x10 _x14 _x17 _x21
theorem c18412 (_x12 : p false 2 3) (_x3 : p false 0 3) (_x6 : p false 0 6) (_x11 : p false 1 6) (_x8 : p false 1 3) (_x21 : ¬ p false 5 6) (_x18 : p false 3 6) (_x5 : p false 0 5) (_x2 : p false 0 2) (_x17 : ¬ p false 3 5) (_x16 : ¬ p false 3 4) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 0 4 := fun t => c18026 h t _x3 _x2 _x8
  have h2 : ¬ p false 2 5 := fun t => c374 h _x6 _x5 t h0 _x8 _x18
  have h3 : ¬ p false 1 5 := fun t => c328 h _x5 _x2 _x12 _x18 _x11 t
  have h4 : ¬ p false 2 4 := fun t => c18411 h t h3 _x12 h1 _x3 h2 _x6 _x11 _x8 _x21 _x17 _x16
  have h5 : p false 4 6 := Classical.byContradiction (fun t => c8124 h h2 t h4 _x3 h1 _x12 _x17 _x16 _x2 _x6 h0 _x11 _x18)
  have h6 : p false 1 4 := Classical.byContradiction (fun t => c1782 h h1 t h4 _x16 h3 h2 _x17 _x21)
  exact c234 h _x6 _x3 _x12 h0 h6 h5
theorem c18413 (_x32 : ¬ p true 1 6) (_x25 : p true 0 4) (_x39 : ¬ p true 3 6) (_x5 : p false 0 5) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 5 6 := fun t => c18407 h t _x39 _x5 _x19 _x31
  have h2 : p true 5 6 := Classical.byContradiction (fun t => c21 h h1 t)
  have h3 : ¬ p true 1 3 := fun t => c18408 h t _x25 h2 _x19 _x31
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h3)
  have h5 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h6 : ¬ p true 0 2 := fun t => c18406 h t _x19 _x31
  have h7 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h6)
  have h8 : ¬ p false 3 5 := fun t => c18382 h t _x19 _x31
  have h9 : p true 3 5 := Classical.byContradiction (fun t => c17 h h8 t)
  have h10 : ¬ p false 3 4 := fun t => c18282 h t _x19 _x31
  have h11 : p true 3 4 := Classical.byContradiction (fun t => c16 h h10 t)
  have h12 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h13 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h14 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h15 : ¬ p true 0 6 := fun t => c18409 h t h14 h4 _x25 h1 h5 _x5 h7 h8 h11 h12 _x19
  have h16 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h15)
  have h17 : ¬ p false 2 5 := fun t => c374 h h16 _x5 t h0 h4 h5
  have h18 : p true 2 5 := Classical.byContradiction (fun t => c14 h h17 t)
  have h19 : ¬ p true 0 3 := fun t => c18410 h t h18 h15 _x32 h4 _x25 h2 _x39 h6 h9 h11 h12 h13
  have h20 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h19)
  have h21 : ¬ p false 2 6 := fun t => c18031 h h5 h20 h16 h14 h17 h7 h4 t
  have h22 : ¬ p false 2 3 := fun t => c18412 h t h20 h16 h14 h4 h1 h5 _x5 h7 h8 h10
  have h23 : p true 2 3 := Classical.byContradiction (fun t => c12 h h22 t)
  have h24 : ¬ p true 0 1 := fun t => c59 h _x25 t _x31 h18 h23 h11
  have h25 : ¬ p true 1 4 := fun t => c837 h _x31 t h11 h23 h12 h2
  have h26 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h24)
  have h27 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h25)
  have h28 : p false 4 6 := Classical.byContradiction (fun t => c12544 h h9 h17 h21 _x25 h7 h26 t)
  exact c196 h h20 h7 h0 h27 h28 h5
theorem c18414 (_x25 : p true 0 4) (_x39 : ¬ p true 3 6) (_x5 : p false 0 5) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 5 6 := fun t => c18407 h t _x39 _x5 _x19 _x31
  have h2 : p true 5 6 := Classical.byContradiction (fun t => c21 h h1 t)
  have h3 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h4 : ¬ p false 3 5 := fun t => c18382 h t _x19 _x31
  have h5 : p true 3 5 := Classical.byContradiction (fun t => c17 h h4 t)
  have h6 : ¬ p false 3 4 := fun t => c18282 h t _x19 _x31
  have h7 : p true 3 4 := Classical.byContradiction (fun t => c16 h h6 t)
  have h8 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h9 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h10 : ¬ p true 1 3 := fun t => c18408 h t _x25 h2 _x19 _x31
  have h11 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h10)
  have h12 : p true 1 6 := Classical.byContradiction (fun t => c18413 h t _x25 _x39 _x5 _x19 _x31)
  have h13 : ¬ p true 2 3 := fun t => c861 h h12 _x31 h9 h7 t h8
  have h14 : ¬ p true 0 6 := fun t => c599 h t _x25 h7 h5 _x31 h12
  have h15 : ¬ p true 0 1 := fun t => c547 h _x25 t h12 h2 h5 h7
  have h16 : ¬ p true 2 4 := fun t => c857 h h12 _x31 h5 h7 t h8
  have h17 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h13)
  have h18 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h14)
  have h19 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h15)
  have h20 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h16)
  have h21 : ¬ p false 1 5 := fun t => c370 h h18 _x5 t h0 h17 h3
  have h22 : ¬ p false 2 5 := fun t => c374 h h18 _x5 t h0 h11 h3
  have h23 : ¬ p false 4 6 := fun t => c154 h h18 h19 h11 h17 h20 t
  have h24 : ¬ p false 1 4 := fun t => c166 h h18 h19 t h20 h17 h3
  have h25 : ¬ p false 0 4 := fun t => c254 h h18 t h20 h0 h11 h3
  exact c1772 h h25 h24 h6 h23 h21 h22 h4 h1
theorem c18415 (_x6 : p false 0 6) (_x8 : p false 1 3) (_x39 : ¬ p true 3 6) (_x5 : p false 0 5) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h2 : ¬ p true 0 4 := fun t => c18414 h t _x39 _x5 _x19 _x31
  have h3 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h2)
  have h4 : ¬ p true 0 2 := fun t => c18406 h t _x19 _x31
  have h5 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h4)
  have h6 : ¬ p false 4 6 := fun t => c192 h h3 h5 h0 _x8 h1 t
  have h7 : p true 4 6 := Classical.byContradiction (fun t => c20 h h6 t)
  have h8 : ¬ p false 5 6 := fun t => c18407 h t _x39 _x5 _x19 _x31
  have h9 : p true 5 6 := Classical.byContradiction (fun t => c21 h h8 t)
  have h10 : ¬ p false 3 5 := fun t => c18382 h t _x19 _x31
  have h11 : p true 3 5 := Classical.byContradiction (fun t => c17 h h10 t)
  have h12 : ¬ p false 3 4 := fun t => c18282 h t _x19 _x31
  have h13 : p true 3 4 := Classical.byContradiction (fun t => c16 h h12 t)
  have h14 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h15 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h16 : ¬ p false 2 5 := fun t => c374 h _x6 _x5 t h0 _x8 h1
  have h17 : ¬ p false 2 4 := fun t => c254 h _x6 h3 t h0 _x8 h1
  have h18 : p true 2 5 := Classical.byContradiction (fun t => c14 h h16 t)
  have h19 : p true 2 4 := Classical.byContradiction (fun t => c13 h h17 t)
  have h20 : ¬ p true 1 6 := fun t => c857 h t _x31 h11 h13 h19 h14
  have h21 : ¬ p true 2 3 := fun t => c3002 h h9 h7 t h14 h15 h19 h11 h13 h18
  have h22 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h20)
  have h23 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h21)
  have h24 : ¬ p false 1 5 := fun t => c328 h _x5 h5 h23 h1 h22 t
  have h25 : ¬ p false 1 4 := fun t => c208 h h3 h5 h23 h1 h22 t
  exact c1762 h h25 h17 h12 h6 h24 h16 h10 h8
theorem c18416 (_x27 : p true 0 6) (_x39 : ¬ p true 3 6) (_x5 : p false 0 5) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p true 0 2 := fun t => c18406 h t _x19 _x31
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h1)
  have h3 : ¬ p true 0 4 := fun t => c18414 h t _x39 _x5 _x19 _x31
  have h4 : ¬ p false 0 3 := fun t => c17407 h h3 t h2
  have h5 : p true 0 3 := Classical.byContradiction (fun t => c3 h h4 t)
  have h6 : p false 0 1 := Classical.byContradiction (fun t => c16879 h h3 t)
  have h7 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h3)
  have h8 : ¬ p false 5 6 := fun t => c18407 h t _x39 _x5 _x19 _x31
  have h9 : p true 5 6 := Classical.byContradiction (fun t => c21 h h8 t)
  have h10 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h11 : ¬ p false 3 5 := fun t => c18382 h t _x19 _x31
  have h12 : p true 3 5 := Classical.byContradiction (fun t => c17 h h11 t)
  have h13 : ¬ p false 3 4 := fun t => c18282 h t _x19 _x31
  have h14 : p true 3 4 := Classical.byContradiction (fun t => c16 h h13 t)
  have h15 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h16 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h17 : ¬ p true 1 6 := fun t => c17785 h t _x27 h14 h12 h2 h16 _x31
  have h18 : ¬ p true 2 5 := fun t => c687 h _x27 h5 h14 h16 t h15
  have h19 : ¬ p true 2 4 := fun t => c695 h _x27 h5 h12 h16 t h15
  have h20 : ¬ p true 1 4 := fun t => c563 h _x27 h5 h14 t _x31 h9
  have h21 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h17)
  have h22 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h18)
  have h23 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h19)
  have h24 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h20)
  have h25 : ¬ p false 2 3 := fun t => c302 h _x5 h6 h21 h10 t h22
  exact c2090 h h21 h4 h23 h25 h13 h11 _x5 h24 h0 h7 h22
theorem c18417 (_x39 : ¬ p true 3 6) (_x5 : p false 0 5) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p true 0 2 := fun t => c18406 h t _x19 _x31
  have h1 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h0)
  have h2 : ¬ p true 0 4 := fun t => c18414 h t _x39 _x5 _x19 _x31
  have h3 : ¬ p false 0 3 := fun t => c17407 h h2 t h1
  have h4 : ¬ p true 0 6 := fun t => c18416 h t _x39 _x5 _x19 _x31
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h4)
  have h6 : ¬ p true 1 3 := fun t => c11931 h h3 h4 t
  have h7 : ¬ p false 1 3 := fun t => c18415 h h5 t _x39 _x5 _x19 _x31
  exact c8 h h7 h6
theorem c18418 (_x18 : p false 3 6) (_x4 : p false 0 4) (_x8 : p false 1 3) (_x39 : p true 3 6) (_x5 : p false 0 5) (_x2 : p false 0 2) (_x38 : p true 3 5) (_x37 : p true 3 4) (_x40 : p true 4 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 5 6 := fun t => c312 h _x5 _x2 h0 _x8 _x18 t
  have h2 : ¬ p false 4 6 := fun t => c192 h _x4 _x2 h0 _x8 _x18 t
  have h3 : p true 5 6 := Classical.byContradiction (fun t => c21 h h1 t)
  have h4 : p true 4 6 := Classical.byContradiction (fun t => c20 h h2 t)
  exact c2332 h _x37 _x38 h3 h4 _x40 _x39
theorem c18419 (_x42 : p true 5 6) (_x11 : p false 1 6) (_x25 : ¬ p true 0 4) (_x3 : ¬ p false 0 3) (_x27 : ¬ p true 0 6) (_x5 : p false 0 5) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h2 : ¬ p false 3 4 := fun t => c18282 h t _x19 _x31
  have h3 : p true 3 4 := Classical.byContradiction (fun t => c16 h h2 t)
  have h4 : ¬ p false 3 5 := fun t => c18382 h t _x19 _x31
  have h5 : p true 3 5 := Classical.byContradiction (fun t => c17 h h4 t)
  have h6 : ¬ p true 0 2 := fun t => c18406 h t _x19 _x31
  have h7 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h6)
  have h8 : p true 3 6 := Classical.byContradiction (fun t => c18417 h t _x5 _x19 _x31)
  have h9 : ¬ p true 1 3 := fun t => c11418 h h4 _x27 t
  have h10 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h9)
  have h11 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h12 : ¬ p false 3 6 := fun t => c18418 h t h11 h10 h8 _x5 h7 h5 h3 h1
  have h13 : p false 0 1 := Classical.byContradiction (fun t => c16879 h _x25 t)
  have h14 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h15 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h16 : ¬ p true 4 6 := fun t => c2332 h h3 h5 _x42 t h1 h8
  have h17 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h16)
  have h18 : ¬ p false 2 5 := fun t => c486 h _x5 h11 h17 _x11 h0 t
  have h19 : ¬ p false 2 3 := fun t => c204 h h11 h7 t h10 _x11 h17
  have h20 : p true 2 5 := Classical.byContradiction (fun t => c14 h h18 t)
  have h21 : p true 2 3 := Classical.byContradiction (fun t => c12 h h19 t)
  have h22 : ¬ p true 1 4 := fun t => c841 h _x31 t h3 h8 h15 h20
  have h23 : ¬ p true 2 4 := fun t => c2973 h t _x42 h21 h20 h15 h1 h8 h5 h3
  have h24 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h22)
  have h25 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h23)
  have h26 : ¬ p false 2 6 := fun t => c13326 h _x19 _x11 h24 h14 h0 t h11 h13 h25 h7
  have h27 : ¬ p false 5 6 := fun t => c10472 h t h7 h26 h4 h12 h13 h24 h0 h18 h25 h14 _x5
  have h28 : ¬ p false 1 5 := fun t => c490 h h14 _x5 t h0 h25 h17
  exact c10436 h _x3 h7 _x19 h28 h27 h2 h24 h19 h18 h25 h14
theorem c18420 (_x32 : ¬ p true 1 6) (_x25 : ¬ p true 0 4) (_x3 : ¬ p false 0 3) (_x27 : ¬ p true 0 6) (_x5 : p false 0 5) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h2 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h3 : ¬ p false 3 5 := fun t => c18382 h t _x19 _x31
  have h4 : ¬ p true 1 3 := fun t => c11418 h h3 _x27 t
  have h5 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h6 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h7 : ¬ p false 3 4 := fun t => c18282 h t _x19 _x31
  have h8 : p true 3 4 := Classical.byContradiction (fun t => c16 h h7 t)
  have h9 : p true 3 6 := Classical.byContradiction (fun t => c18417 h t _x5 _x19 _x31)
  have h10 : ¬ p true 1 2 := fun t => c779 h _x31 t h6 h9 h8 h5
  have h11 : ¬ p true 0 2 := fun t => c18406 h t _x19 _x31
  have h12 : p true 3 5 := Classical.byContradiction (fun t => c17 h h3 t)
  have h13 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h14 : ¬ p true 5 6 := fun t => c18419 h t h13 _x25 _x3 _x27 _x5 _x19 _x31
  have h15 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h14)
  have h16 : ¬ p false 2 4 := fun t => c476 h _x5 h1 t h0 h13 h15
  have h17 : p true 2 4 := Classical.byContradiction (fun t => c13 h h16 t)
  have h18 : ¬ p true 1 4 := fun t => c833 h _x31 t h17 h6 h9 h12
  have h19 : ¬ p true 0 5 := fun t => c699 h t h2 h9 h6 h17 h5
  exact c895 h h11 _x25 h19 _x27 h10 h4 h18 _x32
theorem c18421 (_x25 : ¬ p true 0 4) (_x3 : ¬ p false 0 3) (_x27 : ¬ p true 0 6) (_x5 : p false 0 5) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p false 3 5 := fun t => c18382 h t _x19 _x31
  have h1 : ¬ p true 1 3 := fun t => c11418 h h0 _x27 t
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h1)
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h4 : p true 3 6 := Classical.byContradiction (fun t => c18417 h t _x5 _x19 _x31)
  have h5 : ¬ p true 0 2 := fun t => c18406 h t _x19 _x31
  have h6 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h5)
  have h7 : p true 3 5 := Classical.byContradiction (fun t => c17 h h0 t)
  have h8 : ¬ p false 3 4 := fun t => c18282 h t _x19 _x31
  have h9 : p true 3 4 := Classical.byContradiction (fun t => c16 h h8 t)
  have h10 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h11 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h12 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h13 : p false 0 1 := Classical.byContradiction (fun t => c16879 h _x25 t)
  have h14 : ¬ p false 3 6 := fun t => c18418 h t h12 h2 h4 _x5 h6 h7 h9 h11
  have h15 : p true 1 6 := Classical.byContradiction (fun t => c18420 h t _x25 _x3 _x27 _x5 _x19 _x31)
  have h16 : ¬ p true 2 3 := fun t => c861 h h15 _x31 h11 h9 t h10
  have h17 : ¬ p true 2 4 := fun t => c857 h h15 _x31 h7 h9 t h10
  have h18 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h16)
  have h19 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h17)
  have h20 : ¬ p false 4 6 := fun t => c154 h h3 h13 h2 h18 h19 t
  have h21 : ¬ p false 1 5 := fun t => c136 h _x5 h12 h19 h18 h2 t
  have h22 : ¬ p false 1 6 := fun t => c256 h h3 h12 h19 h18 h2 t
  have h23 : p true 4 6 := Classical.byContradiction (fun t => c20 h h20 t)
  have h24 : ¬ p true 5 6 := fun t => c2332 h h9 h7 t h23 h11 h4
  have h25 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h24)
  have h26 : ¬ p false 2 5 := fun t => c274 h h3 h13 h2 h18 t h25
  have h27 : ¬ p false 2 6 := fun t => c276 h _x5 h13 h2 h18 t h25
  exact c1862 h h21 h26 h0 _x19 h22 h27 h14 h20
theorem c18422 (_x4 : p false 0 4) (_x21 : p false 5 6) (_x11 : p false 1 6) (_x14 : p false 2 5) (_x3 : ¬ p false 0 3) (_x27 : ¬ p true 0 6) (_x5 : p false 0 5) (_x17 : ¬ p false 3 5) (_x19 : ¬ p false 4 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h2 : ¬ p true 1 3 := fun t => c11418 h _x17 _x27 t
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h2)
  have h4 : ¬ p false 2 3 := fun t => c376 h h1 _x5 _x14 t h3 _x11
  have h5 : ¬ p false 3 6 := fun t => c374 h h1 _x5 _x14 h0 h3 t
  have h6 : p false 0 1 := Classical.byContradiction (fun t => c17144 h _x4 h3 t)
  have h7 : ¬ p false 4 6 := fun t => c486 h _x5 _x4 t _x11 h0 _x14
  exact c17793 h _x11 h4 _x19 _x3 _x21 h5 _x17 h1 h7 h6 _x14
theorem c18423 (_x3 : ¬ p false 0 3) (_x27 : ¬ p true 0 6) (_x5 : p false 0 5) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 3 5 := fun t => c18382 h t _x19 _x31
  have h2 : ¬ p true 1 3 := fun t => c11418 h h1 _x27 t
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h2)
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h5 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h6 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h7 : ¬ p false 3 4 := fun t => c18282 h t _x19 _x31
  have h8 : p true 3 4 := Classical.byContradiction (fun t => c16 h h7 t)
  have h9 : p true 3 6 := Classical.byContradiction (fun t => c18417 h t _x5 _x19 _x31)
  have h10 : ¬ p true 1 2 := fun t => c779 h _x31 t h6 h9 h8 h5
  have h11 : ¬ p true 0 2 := fun t => c18406 h t _x19 _x31
  have h12 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h11)
  have h13 : p true 3 5 := Classical.byContradiction (fun t => c17 h h1 t)
  have h14 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h15 : p true 0 4 := Classical.byContradiction (fun t => c18421 h t _x3 _x27 _x5 _x19 _x31)
  have h16 : ¬ p true 2 5 := fun t => c701 h h15 h14 h9 h6 t h5
  have h17 : ¬ p true 1 6 := fun t => c581 h h15 h14 h9 t _x31 h5
  have h18 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h16)
  have h19 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h17)
  have h20 : ¬ p false 3 6 := fun t => c374 h h4 _x5 h18 h0 h3 t
  have h21 : ¬ p false 2 3 := fun t => c376 h h4 _x5 h18 t h3 h19
  have h22 : p true 2 3 := Classical.byContradiction (fun t => c12 h h21 t)
  have h23 : ¬ p true 5 6 := fun t => c681 h h15 h14 h22 h6 t h5
  have h24 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h23)
  have h25 : ¬ p false 0 4 := fun t => c18422 h t h24 h19 h18 _x3 _x27 _x5 h1 _x19
  have h26 : ¬ p false 1 4 := fun t => c17999 h h24 t h1 _x5 h20 h25 _x3 h19 h12 h3 _x19
  have h27 : p true 1 4 := Classical.byContradiction (fun t => c9 h h26 t)
  have h28 : ¬ p true 2 4 := fun t => c833 h _x31 h27 t h6 h9 h13
  have h29 : ¬ p true 4 6 := fun t => c847 h _x31 h27 t h6 h22 h13
  exact c1599 h h11 h10 h28 h16 _x27 h17 h29 h23
theorem c18424 (_x21 : p false 5 6) (_x27 : ¬ p true 0 6) (_x5 : p false 0 5) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p true 0 2 := fun t => c18406 h t _x19 _x31
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h1)
  have h3 : p false 0 3 := Classical.byContradiction (fun t => c18423 h t _x27 _x5 _x19 _x31)
  have h4 : p true 0 4 := Classical.byContradiction (fun t => c17407 h t h3 h2)
  have h5 : ¬ p false 3 5 := fun t => c18382 h t _x19 _x31
  have h6 : ¬ p true 1 3 := fun t => c11418 h h5 _x27 t
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h6)
  have h8 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h9 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h10 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h11 : ¬ p false 3 4 := fun t => c18282 h t _x19 _x31
  have h12 : p true 3 4 := Classical.byContradiction (fun t => c16 h h11 t)
  have h13 : p true 3 6 := Classical.byContradiction (fun t => c18417 h t _x5 _x19 _x31)
  have h14 : ¬ p true 1 2 := fun t => c779 h _x31 t h10 h13 h12 h9
  have h15 : p true 3 5 := Classical.byContradiction (fun t => c17 h h5 t)
  have h16 : ¬ p false 3 6 := fun t => c312 h _x5 h2 h0 h7 t _x21
  have h17 : ¬ p false 2 5 := fun t => c346 h h8 h3 h7 h0 t _x21
  have h18 : ¬ p false 2 6 := fun t => c348 h _x5 h3 h7 h0 t _x21
  have h19 : p true 2 5 := Classical.byContradiction (fun t => c14 h h17 t)
  have h20 : ¬ p true 1 4 := fun t => c841 h _x31 t h12 h13 h10 h19
  have h21 : p true 1 6 := Classical.byContradiction (fun t => c16971 h h9 h13 t h6 h14 h15 h12 h19 h10 h4)
  have h22 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h20)
  have h23 : ¬ p true 0 1 := fun t => c421 h h4 t h21 h10 h19 h9
  have h24 : ¬ p false 4 6 := fun t => c552 h _x5 h3 h7 h22 t _x21
  have h25 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h23)
  exact c5002 h h16 h24 h17 h18 h3 h2 h25
theorem c18425 (_x27 : ¬ p true 0 6) (_x5 : p false 0 5) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h3 : ¬ p false 3 4 := fun t => c18282 h t _x19 _x31
  have h4 : p true 3 4 := Classical.byContradiction (fun t => c16 h h3 t)
  have h5 : p true 3 6 := Classical.byContradiction (fun t => c18417 h t _x5 _x19 _x31)
  have h6 : ¬ p true 1 2 := fun t => c779 h _x31 t h2 h5 h4 h1
  have h7 : ¬ p true 0 2 := fun t => c18406 h t _x19 _x31
  have h8 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h7)
  have h9 : ¬ p false 3 5 := fun t => c18382 h t _x19 _x31
  have h10 : p true 3 5 := Classical.byContradiction (fun t => c17 h h9 t)
  have h11 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h12 : ¬ p true 1 3 := fun t => c11418 h h9 _x27 t
  have h13 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h12)
  have h14 : p false 0 3 := Classical.byContradiction (fun t => c18423 h t _x27 _x5 _x19 _x31)
  have h15 : p true 0 4 := Classical.byContradiction (fun t => c17407 h t h14 h8)
  have h16 : ¬ p false 5 6 := fun t => c18424 h t _x27 _x5 _x19 _x31
  have h17 : p true 5 6 := Classical.byContradiction (fun t => c21 h h16 t)
  have h18 : ¬ p true 4 6 := fun t => c2332 h h4 h10 h17 t h1 h5
  have h19 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h18)
  have h20 : ¬ p false 2 4 := fun t => c226 h h11 h14 h13 h0 t h19
  have h21 : p true 2 4 := Classical.byContradiction (fun t => c13 h h20 t)
  have h22 : ¬ p true 1 6 := fun t => c857 h t _x31 h10 h4 h21 h2
  have h23 : ¬ p true 1 4 := fun t => c833 h _x31 t h21 h2 h5 h10
  have h24 : ¬ p true 0 3 := fun t => c697 h h15 t h10 h17 h2 h21
  have h25 : ¬ p true 0 5 := fun t => c713 h t h15 h21 h2 h5 h10
  exact c900 h h7 h24 h25 _x27 h6 h12 h23 h22
theorem c18426 (_x3 : p false 0 3) (_x21 : ¬ p false 5 6) (_x42 : p true 5 6) (_x5 : p false 0 5) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 3 4 := fun t => c18282 h t _x19 _x31
  have h2 : p true 3 4 := Classical.byContradiction (fun t => c16 h h1 t)
  have h3 : ¬ p false 3 5 := fun t => c18382 h t _x19 _x31
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c17 h h3 t)
  have h5 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h6 : p true 3 6 := Classical.byContradiction (fun t => c18417 h t _x5 _x19 _x31)
  have h7 : ¬ p true 4 6 := fun t => c2332 h h2 h4 _x42 t h5 h6
  have h8 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h7)
  have h9 : p true 0 6 := Classical.byContradiction (fun t => c18425 h t _x5 _x19 _x31)
  have h10 : ¬ p true 0 1 := fun t => c531 h h9 t _x31 h5 h2 h6
  have h11 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h10)
  have h12 : ¬ p true 0 2 := fun t => c18406 h t _x19 _x31
  have h13 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h12)
  have h14 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h15 : p true 0 4 := Classical.byContradiction (fun t => c17407 h t _x3 h13)
  have h16 : ¬ p false 0 4 := fun t => c4881 h t _x3 h11 h13
  have h17 : ¬ p true 1 4 := fun t => c591 h h9 h15 t _x31 h4 h6
  have h18 : ¬ p true 1 3 := fun t => c18408 h t h15 _x42 _x19 _x31
  have h19 : ¬ p true 2 5 := fun t => c719 h h9 h15 h2 h4 t h14
  have h20 : ¬ p true 2 3 := fun t => c725 h h9 h15 h5 h4 t h14
  have h21 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h17)
  have h22 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h18)
  have h23 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h19)
  have h24 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h20)
  have h25 : ¬ p false 3 6 := fun t => c176 h h13 h11 h21 h8 t h24
  have h26 : ¬ p false 2 6 := fun t => c224 h _x3 h13 t h8 h21 h22
  have h27 : ¬ p false 2 4 := fun t => c110 h _x5 _x3 h22 h21 t h23
  have h28 : ¬ p false 0 6 := fun t => c13311 h h21 t h0 h23 h8 h24 h13
  exact c1818 h h16 h27 h1 _x19 h28 h26 h25 _x21
theorem c18427 (_x24 : p true 0 3) (_x42 : p true 5 6) (_x5 : p false 0 5) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p false 3 4 := fun t => c18282 h t _x19 _x31
  have h1 : p true 3 4 := Classical.byContradiction (fun t => c16 h h0 t)
  have h2 : ¬ p false 3 5 := fun t => c18382 h t _x19 _x31
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h h2 t)
  have h4 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h5 : p true 3 6 := Classical.byContradiction (fun t => c18417 h t _x5 _x19 _x31)
  have h6 : ¬ p true 4 6 := fun t => c2332 h h1 h3 _x42 t h4 h5
  have h7 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h6)
  have h8 : p true 0 6 := Classical.byContradiction (fun t => c18425 h t _x5 _x19 _x31)
  have h9 : ¬ p true 0 1 := fun t => c531 h h8 t _x31 h4 h1 h5
  have h10 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h9)
  have h11 : ¬ p true 0 2 := fun t => c18406 h t _x19 _x31
  have h12 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h11)
  have h13 : ¬ p true 1 6 := fun t => c17785 h t h8 h1 h3 h12 h4 _x31
  have h14 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h13)
  have h15 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h16 : ¬ p true 2 5 := fun t => c687 h h8 _x24 h1 h4 t h15
  have h17 : ¬ p true 1 4 := fun t => c563 h h8 _x24 h1 t _x31 _x42
  have h18 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h16)
  have h19 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h17)
  exact c6640 h h18 h14 h19 h7 _x24 h4 _x5 h10 h3 h8
theorem c18428 (_x42 : p true 5 6) (_x5 : p false 0 5) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c18425 h t _x5 _x19 _x31)
  have h2 : p true 3 6 := Classical.byContradiction (fun t => c18417 h t _x5 _x19 _x31)
  have h3 : ¬ p true 0 2 := fun t => c18406 h t _x19 _x31
  have h4 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h3)
  have h5 : ¬ p false 3 5 := fun t => c18382 h t _x19 _x31
  have h6 : p true 3 5 := Classical.byContradiction (fun t => c17 h h5 t)
  have h7 : ¬ p false 3 4 := fun t => c18282 h t _x19 _x31
  have h8 : p true 3 4 := Classical.byContradiction (fun t => c16 h h7 t)
  have h9 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h10 : ¬ p true 4 6 := fun t => c2332 h h8 h6 _x42 t h9 h2
  have h11 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h10)
  have h12 : ¬ p true 0 3 := fun t => c18427 h t _x42 _x5 _x19 _x31
  have h13 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h12)
  have h14 : p true 0 4 := Classical.byContradiction (fun t => c17407 h t h13 h4)
  have h15 : p false 5 6 := Classical.byContradiction (fun t => c18426 h h13 t _x42 _x5 _x19 _x31)
  have h16 : ¬ p true 1 4 := fun t => c591 h h1 h14 t _x31 h6 h2
  have h17 : ¬ p false 1 4 := fun t => c432 h _x5 h4 h0 t h11 h15
  exact c9 h h17 h16
theorem c18429 (_x3 : p false 0 3) (_x21 : p false 5 6) (_x11 : p false 1 6) (_x27 : p true 0 6) (_x5 : p false 0 5) (_x2 : p false 0 2) (_x38 : p true 3 5) (_x36 : p true 2 6) (_x40 : p true 4 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c17407 h t _x3 _x2)
  have h2 : ¬ p false 2 3 := fun t => c356 h _x5 _x3 t h0 _x11 _x21
  have h3 : ¬ p true 2 3 := fun t => c725 h _x27 h1 _x40 _x38 t _x36
  exact c12 h h2 h3
theorem c18430 (_x5 : p false 0 5) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p true 0 2 := fun t => c18406 h t _x19 _x31
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h1)
  have h3 : ¬ p false 3 5 := fun t => c18382 h t _x19 _x31
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c17 h h3 t)
  have h5 : ¬ p false 3 4 := fun t => c18282 h t _x19 _x31
  have h6 : p true 3 4 := Classical.byContradiction (fun t => c16 h h5 t)
  have h7 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h8 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h9 : p true 3 6 := Classical.byContradiction (fun t => c18417 h t _x5 _x19 _x31)
  have h10 : p true 0 6 := Classical.byContradiction (fun t => c18425 h t _x5 _x19 _x31)
  have h11 : ¬ p true 1 6 := fun t => c17785 h t h10 h6 h4 h2 h8 _x31
  have h12 : ¬ p true 0 1 := fun t => c531 h h10 t _x31 h8 h6 h9
  have h13 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h11)
  have h14 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h12)
  have h15 : ¬ p true 5 6 := fun t => c18428 h t _x5 _x19 _x31
  have h16 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h15)
  have h17 : ¬ p false 0 3 := fun t => c18429 h t h16 h13 h10 _x5 h2 h4 h7 h8
  have h18 : p true 0 3 := Classical.byContradiction (fun t => c3 h h17 t)
  have h19 : ¬ p true 2 4 := fun t => c695 h h10 h18 h4 h8 t h7
  have h20 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h19)
  have h21 : ¬ p false 4 6 := fun t => c384 h _x5 h14 h0 h20 t h16
  have h22 : ¬ p false 1 4 := fun t => c444 h _x5 h2 h20 t h13 h16
  have h23 : p true 4 6 := Classical.byContradiction (fun t => c20 h h21 t)
  have h24 : p true 1 4 := Classical.byContradiction (fun t => c9 h h22 t)
  exact c17784 h h24 h9 h10 h23 h4 h2 _x31
theorem c18431 (_x30 : p true 1 4) (_x24 : p true 0 3) (_x27 : p true 0 6) (_x42 : ¬ p true 5 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h1 : ¬ p false 3 5 := fun t => c18382 h t _x19 _x31
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h h1 t)
  have h3 : ¬ p true 1 2 := fun t => c363 h _x27 _x24 h2 _x31 t h0
  have h4 : ¬ p false 3 4 := fun t => c18282 h t _x19 _x31
  have h5 : p true 3 4 := Classical.byContradiction (fun t => c16 h h4 t)
  have h6 : ¬ p false 0 5 := fun t => c18430 h t _x19 _x31
  have h7 : p true 0 5 := Classical.byContradiction (fun t => c5 h h6 t)
  have h8 : ¬ p true 2 4 := fun t => c737 h _x27 h7 h2 h5 t h0
  have h9 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h10 : ¬ p true 2 3 := fun t => c741 h _x27 h7 h9 h5 t h0
  have h11 : ¬ p true 0 2 := fun t => c18406 h t _x19 _x31
  have h12 : ¬ p true 3 6 := fun t => c613 h _x27 h7 _x31 _x30 h5 t
  have h13 : ¬ p true 4 6 := fun t => c571 h _x27 _x24 h2 _x31 _x30 t
  exact c9748 h _x42 _x30 h8 h10 h3 h11 _x24 h2 h12 h9 h13
theorem c18432 (_x24 : p true 0 3) (_x27 : p true 0 6) (_x42 : ¬ p true 5 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p false 3 4 := fun t => c18282 h t _x19 _x31
  have h1 : p true 3 4 := Classical.byContradiction (fun t => c16 h h0 t)
  have h2 : ¬ p false 0 5 := fun t => c18430 h t _x19 _x31
  have h3 : p true 0 5 := Classical.byContradiction (fun t => c5 h h2 t)
  have h4 : ¬ p false 3 5 := fun t => c18382 h t _x19 _x31
  have h5 : p true 3 5 := Classical.byContradiction (fun t => c17 h h4 t)
  have h6 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h7 : ¬ p true 2 4 := fun t => c737 h _x27 h3 h5 h1 t h6
  have h8 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h9 : ¬ p true 2 3 := fun t => c741 h _x27 h3 h8 h1 t h6
  have h10 : ¬ p true 0 2 := fun t => c18406 h t _x19 _x31
  have h11 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h10)
  have h12 : ¬ p true 1 6 := fun t => c17785 h t _x27 h1 h5 h11 h8 _x31
  have h13 : ¬ p true 1 3 := fun t => c10284 h h3 t
  have h14 : ¬ p true 2 5 := fun t => c687 h _x27 _x24 h1 h8 t h6
  have h15 : ¬ p true 1 4 := fun t => c18431 h t _x24 _x27 _x42 _x19 _x31
  have h16 : p true 0 1 := Classical.byContradiction (fun t => c1206 h t h13 h15 h12 h10 h9 h7 h14)
  have h17 : ¬ p true 3 6 := fun t => c531 h _x27 h16 _x31 h8 h1 t
  have h18 : ¬ p true 4 6 := fun t => c527 h _x27 h16 _x31 h5 h1 t
  exact c6474 h h14 h3 h1 h12 _x42 h17 h18 h9 h16 h10 h5
theorem c18433 (_x27 : p true 0 6) (_x42 : ¬ p true 5 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h1 : ¬ p false 0 5 := fun t => c18430 h t _x19 _x31
  have h2 : p true 0 5 := Classical.byContradiction (fun t => c5 h h1 t)
  have h3 : ¬ p true 1 3 := fun t => c10284 h h2 t
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h3)
  have h5 : ¬ p true 0 2 := fun t => c18406 h t _x19 _x31
  have h6 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h5)
  have h7 : ¬ p false 3 5 := fun t => c18382 h t _x19 _x31
  have h8 : p true 3 5 := Classical.byContradiction (fun t => c17 h h7 t)
  have h9 : ¬ p false 3 4 := fun t => c18282 h t _x19 _x31
  have h10 : p true 3 4 := Classical.byContradiction (fun t => c16 h h9 t)
  have h11 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h12 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h13 : ¬ p true 1 6 := fun t => c17785 h t _x27 h10 h8 h6 h12 _x31
  have h14 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h13)
  have h15 : ¬ p true 0 3 := fun t => c18432 h t _x27 _x42 _x19 _x31
  have h16 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h15)
  have h17 : p true 0 4 := Classical.byContradiction (fun t => c17407 h t h16 h6)
  have h18 : ¬ p false 2 5 := fun t => c336 h h16 h6 t h0 h14 h4
  have h19 : ¬ p true 2 5 := fun t => c719 h _x27 h17 h10 h8 t h11
  exact c14 h h18 h19
theorem c18434 (_x9 : p false 1 4) (_x10 : ¬ p false 1 5) (_x18 : p false 3 6) (_x14 : ¬ p false 2 5) (_x3 : p false 0 3) (_x6 : p false 0 6) (_x5 : ¬ p false 0 5) (_x2 : p false 0 2) (_x17 : ¬ p false 3 5) (_x16 : ¬ p false 3 4) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h2 : ¬ p true 1 3 := fun t => c10284 h h1 t
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h2)
  have h4 : ¬ p false 0 4 := fun t => c18026 h t _x3 _x2 h3
  have h5 : ¬ p false 4 6 := fun t => c196 h _x3 _x2 h0 _x9 t _x18
  have h6 : ¬ p false 2 4 := fun t => c210 h _x6 _x2 t _x9 h3 _x18
  exact c1771 h h4 h6 _x16 h5 _x5 _x10 _x14 _x17
theorem c18435 (_x3 : p false 0 3) (_x6 : p false 0 6) (_x21 : p false 5 6) (_x5 : ¬ p false 0 5) (_x2 : p false 0 2) (_x17 : ¬ p false 3 5) (_x16 : ¬ p false 3 4) (_x36 : p true 2 6) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h2 : ¬ p true 1 3 := fun t => c10284 h h1 t
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h2)
  have h4 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h5 : p true 0 4 := Classical.byContradiction (fun t => c17407 h t _x3 _x2)
  have h6 : ¬ p false 0 4 := fun t => c18026 h t _x3 _x2 h3
  have h7 : ¬ p false 2 5 := fun t => c346 h _x6 _x3 h3 h0 t _x21
  have h8 : p true 2 5 := Classical.byContradiction (fun t => c14 h h7 t)
  have h9 : ¬ p true 3 6 := fun t => c721 h h1 h5 h4 t _x36 h8
  have h10 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h9)
  have h11 : ¬ p false 1 5 := fun t => c316 h _x3 _x2 h0 t _x21 h10
  have h12 : ¬ p false 1 4 := fun t => c18434 h t h11 h10 h7 _x3 _x6 _x5 _x2 _x17 _x16
  have h13 : p false 4 6 := Classical.byContradiction (fun t => c1776 h h6 h12 _x16 t _x5 h11 h7 _x17)
  have h14 : p false 2 4 := Classical.byContradiction (fun t => c1786 h h6 h12 t _x16 _x5 h11 h7 _x17)
  exact c226 h _x6 _x3 h3 h0 h14 h13
theorem c18436 (_x9 : ¬ p false 1 4) (_x39 : ¬ p true 3 6) (_x14 : ¬ p false 2 5) (_x42 : ¬ p true 5 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 3 4 := fun t => c18282 h t _x19 _x31
  have h2 : p true 3 4 := Classical.byContradiction (fun t => c16 h h1 t)
  have h3 : ¬ p false 0 5 := fun t => c18430 h t _x19 _x31
  have h4 : p true 0 5 := Classical.byContradiction (fun t => c5 h h3 t)
  have h5 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h6 : ¬ p false 3 5 := fun t => c18382 h t _x19 _x31
  have h7 : ¬ p true 0 2 := fun t => c18406 h t _x19 _x31
  have h8 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h7)
  have h9 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h10 : ¬ p true 0 6 := fun t => c18433 h t _x42 _x19 _x31
  have h11 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h10)
  have h12 : ¬ p false 0 3 := fun t => c18435 h t h11 h9 h3 h8 h6 h1 h5
  have h13 : p true 0 3 := Classical.byContradiction (fun t => c3 h h12 t)
  have h14 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h15 : ¬ p true 4 6 := fun t => c689 h h4 h13 h2 t h5 h14
  have h16 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h15)
  have h17 : ¬ p true 1 3 := fun t => c10284 h h4 t
  have h18 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h17)
  have h19 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h20 : ¬ p false 0 4 := fun t => c192 h t h8 h0 h18 h19 h16
  have h21 : p true 0 4 := Classical.byContradiction (fun t => c4 h h20 t)
  have h22 : p true 3 5 := Classical.byContradiction (fun t => c17 h h6 t)
  have h23 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h24 : ¬ p true 2 3 := fun t => c121 h h21 h13 t h14 _x31 h23
  have h25 : ¬ p true 1 6 := fun t => c839 h t h23 h2 h22 h14 h5
  have h26 : ¬ p true 1 2 := fun t => c129 h h21 h13 h22 h14 t h23
  have h27 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h24)
  have h28 : ¬ p true 0 1 := fun t => c6494 h h26 h24 _x42 h25 _x39 h15 h23 h13 t h7 h22
  have h29 : ¬ p false 1 5 := fun t => c322 h h11 h8 h27 h18 t h9
  have h30 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h28)
  have h31 : p false 2 4 := Classical.byContradiction (fun t => c1786 h h20 _x9 t h1 h3 h29 _x14 h6)
  exact c154 h h11 h30 h18 h27 h31 h16
theorem c18437 (_x39 : ¬ p true 3 6) (_x14 : ¬ p false 2 5) (_x42 : ¬ p true 5 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 3 4 := fun t => c18282 h t _x19 _x31
  have h2 : p true 3 4 := Classical.byContradiction (fun t => c16 h h1 t)
  have h3 : ¬ p false 0 5 := fun t => c18430 h t _x19 _x31
  have h4 : p true 0 5 := Classical.byContradiction (fun t => c5 h h3 t)
  have h5 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h6 : ¬ p false 3 5 := fun t => c18382 h t _x19 _x31
  have h7 : ¬ p true 0 2 := fun t => c18406 h t _x19 _x31
  have h8 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h7)
  have h9 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h10 : ¬ p true 0 6 := fun t => c18433 h t _x42 _x19 _x31
  have h11 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h10)
  have h12 : ¬ p false 0 3 := fun t => c18435 h t h11 h9 h3 h8 h6 h1 h5
  have h13 : p true 0 3 := Classical.byContradiction (fun t => c3 h h12 t)
  have h14 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h15 : ¬ p true 4 6 := fun t => c689 h h4 h13 h2 t h5 h14
  have h16 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h15)
  have h17 : ¬ p true 1 3 := fun t => c10284 h h4 t
  have h18 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h17)
  have h19 : p true 3 5 := Classical.byContradiction (fun t => c17 h h6 t)
  have h20 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h21 : ¬ p false 0 4 := fun t => c192 h t h8 h0 h18 h20 h16
  have h22 : p true 0 4 := Classical.byContradiction (fun t => c4 h h21 t)
  have h23 : p false 1 4 := Classical.byContradiction (fun t => c18436 h t _x39 _x14 _x42 _x19 _x31)
  have h24 : ¬ p false 2 4 := fun t => c210 h h11 h8 t h23 h18 h20
  have h25 : ¬ p false 2 3 := fun t => c202 h h11 h8 t h18 h23 h16
  have h26 : p true 2 4 := Classical.byContradiction (fun t => c13 h h24 t)
  have h27 : p true 2 3 := Classical.byContradiction (fun t => c12 h h25 t)
  have h28 : ¬ p true 0 1 := fun t => c61 h h13 t _x31 h14 h26 h2
  have h29 : ¬ p true 1 2 := fun t => c127 h h22 h13 h19 _x31 t h26
  have h30 : ¬ p true 1 4 := fun t => c121 h h22 h13 h27 h14 _x31 t
  exact c1408 h h28 h29 h17 h30 h10 _x39 h15 _x42
theorem c18438 (_x14 : ¬ p false 2 5) (_x42 : ¬ p true 5 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h2 : ¬ p false 3 4 := fun t => c18282 h t _x19 _x31
  have h3 : ¬ p false 3 5 := fun t => c18382 h t _x19 _x31
  have h4 : ¬ p true 0 2 := fun t => c18406 h t _x19 _x31
  have h5 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h4)
  have h6 : ¬ p false 0 5 := fun t => c18430 h t _x19 _x31
  have h7 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h8 : ¬ p true 0 6 := fun t => c18433 h t _x42 _x19 _x31
  have h9 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h8)
  have h10 : ¬ p false 0 3 := fun t => c18435 h t h9 h7 h6 h5 h3 h2 h1
  have h11 : p true 0 3 := Classical.byContradiction (fun t => c3 h h10 t)
  have h12 : p true 0 5 := Classical.byContradiction (fun t => c5 h h6 t)
  have h13 : ¬ p true 1 3 := fun t => c10284 h h12 t
  have h14 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h13)
  have h15 : p true 3 4 := Classical.byContradiction (fun t => c16 h h2 t)
  have h16 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h17 : ¬ p true 4 6 := fun t => c689 h h12 h11 h15 t h1 h16
  have h18 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h17)
  have h19 : p true 3 6 := Classical.byContradiction (fun t => c18437 h t _x14 _x42 _x19 _x31)
  have h20 : ¬ p true 0 4 := fun t => c721 h h12 t h15 h19 h1 h16
  have h21 : ¬ p true 1 4 := fun t => c841 h _x31 t h15 h19 h1 h16
  have h22 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h20)
  have h23 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h21)
  have h24 : ¬ p false 3 6 := fun t => c192 h h22 h5 h0 h14 t h18
  have h25 : ¬ p false 1 5 := fun t => c436 h h22 h5 h0 t h7 h18
  have h26 : ¬ p false 2 3 := fun t => c202 h h9 h5 t h14 h23 h18
  exact c1671 h h10 h26 h2 h24 h6 h25 _x14 _x19
theorem c18440 (_x30 : p true 1 4) (_x39 : p true 3 6) (_x42 : ¬ p true 5 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h1 : ¬ p false 3 4 := fun t => c18282 h t _x19 _x31
  have h2 : ¬ p false 3 5 := fun t => c18382 h t _x19 _x31
  have h3 : ¬ p true 0 2 := fun t => c18406 h t _x19 _x31
  have h4 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h3)
  have h5 : ¬ p false 0 5 := fun t => c18430 h t _x19 _x31
  have h6 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h7 : ¬ p true 0 6 := fun t => c18433 h t _x42 _x19 _x31
  have h8 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h7)
  have h9 : ¬ p false 0 3 := fun t => c18435 h t h8 h6 h5 h4 h2 h1 h0
  have h10 : p true 0 3 := Classical.byContradiction (fun t => c3 h h9 t)
  have h11 : p true 0 5 := Classical.byContradiction (fun t => c5 h h5 t)
  have h12 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h13 : ¬ p true 2 4 := fun t => c699 h h11 h10 _x39 h0 t h12
  have h14 : p true 3 4 := Classical.byContradiction (fun t => c16 h h1 t)
  have h15 : ¬ p true 1 2 := fun t => c779 h _x31 t h0 _x39 h14 h12
  have h16 : ¬ p true 2 5 := fun t => c841 h _x31 _x30 h14 _x39 h0 t
  have h17 : ¬ p true 1 6 := fun t => c579 h h11 h10 _x39 t _x30 h12
  have h18 : ¬ p true 4 6 := fun t => c583 h h11 h10 _x39 t _x30 _x31
  exact c1599 h h3 h15 h13 h16 h7 h17 h18 _x42
theorem c18441 (_x39 : p true 3 6) (_x42 : ¬ p true 5 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 2 5 := Classical.byContradiction (fun t => c18438 h t _x42 _x19 _x31)
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h2 : ¬ p false 3 4 := fun t => c18282 h t _x19 _x31
  have h3 : ¬ p false 3 5 := fun t => c18382 h t _x19 _x31
  have h4 : ¬ p true 0 2 := fun t => c18406 h t _x19 _x31
  have h5 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h4)
  have h6 : ¬ p false 0 5 := fun t => c18430 h t _x19 _x31
  have h7 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h8 : ¬ p true 0 6 := fun t => c18433 h t _x42 _x19 _x31
  have h9 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h8)
  have h10 : ¬ p false 0 3 := fun t => c18435 h t h9 h7 h6 h5 h3 h2 h1
  have h11 : p true 0 3 := Classical.byContradiction (fun t => c3 h h10 t)
  have h12 : p true 0 5 := Classical.byContradiction (fun t => c5 h h6 t)
  have h13 : p true 3 4 := Classical.byContradiction (fun t => c16 h h2 t)
  have h14 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h15 : ¬ p true 1 2 := fun t => c779 h _x31 t h1 _x39 h13 h14
  have h16 : ¬ p true 2 4 := fun t => c699 h h12 h11 _x39 h1 t h14
  have h17 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h16)
  have h18 : ¬ p true 1 4 := fun t => c18440 h t _x39 _x42 _x19 _x31
  have h19 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h18)
  have h20 : ¬ p false 0 1 := fun t => c394 h h9 t h19 h17 h0 h7
  have h21 : p true 0 1 := Classical.byContradiction (fun t => c1 h h20 t)
  have h22 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t h20)
  exact c17874 h _x39 h15 h16 h13 h11 h22 h21 h4 h14 _x31
theorem c18442 (_x34 : p true 2 4) (_x42 : ¬ p true 5 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p false 0 5 := fun t => c18430 h t _x19 _x31
  have h1 : p true 0 5 := Classical.byContradiction (fun t => c5 h h0 t)
  have h2 : ¬ p true 1 3 := fun t => c10284 h h1 t
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h2)
  have h4 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h5 : ¬ p true 0 2 := fun t => c18406 h t _x19 _x31
  have h6 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h5)
  have h7 : p false 2 5 := Classical.byContradiction (fun t => c18438 h t _x42 _x19 _x31)
  have h8 : ¬ p true 3 6 := fun t => c18441 h t _x42 _x19 _x31
  have h9 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h8)
  have h10 : ¬ p false 0 1 := fun t => c284 h h6 t h3 h9 h4 h7
  have h11 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t h10)
  have h12 : p true 0 1 := Classical.byContradiction (fun t => c1 h h10 t)
  have h13 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h14 : ¬ p false 3 4 := fun t => c18282 h t _x19 _x31
  have h15 : ¬ p false 3 5 := fun t => c18382 h t _x19 _x31
  have h16 : ¬ p true 0 6 := fun t => c18433 h t _x42 _x19 _x31
  have h17 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h16)
  have h18 : ¬ p false 0 3 := fun t => c18435 h t h17 h4 h0 h6 h15 h14 h13
  have h19 : p true 0 3 := Classical.byContradiction (fun t => c3 h h18 t)
  have h20 : p true 3 5 := Classical.byContradiction (fun t => c17 h h15 t)
  have h21 : p true 3 4 := Classical.byContradiction (fun t => c16 h h14 t)
  have h22 : ¬ p true 1 6 := fun t => c857 h t _x31 h20 h21 _x34 h13
  have h23 : ¬ p true 2 5 := fun t => c61 h h19 h12 _x31 t _x34 h21
  have h24 : ¬ p true 1 2 := fun t => c127 h h11 h19 h20 _x31 t _x34
  have h25 : ¬ p true 2 3 := fun t => c63 h h11 h12 _x31 h20 t _x34
  exact c1605 h h5 h24 h25 h23 h16 h22 h8 _x42
theorem c18443 (_x34 : ¬ p true 2 4) (_x39 : ¬ p true 3 6) (_x8 : p false 1 3) (_x31 : p true 1 5) (_x37 : p true 3 4) (_x6 : p false 0 6) (_x24 : p true 0 3) (_x25 : p true 0 4) (_x14 : p false 2 5) (_x22 : p true 0 1) (_x23 : ¬ p true 0 2) (_x40 : p true 4 5) : False := by
  have h0 : ¬ p true 1 2 := fun t => c17882 h _x39 _x6 t _x34 _x37 _x24 _x25 _x22 _x14 _x23 _x8 _x40 _x31
  exact c17878 h _x6 h0 _x31 _x34 _x37 _x24 _x25 _x22 _x14 _x23 _x8 _x40
theorem c18444 (_x42 : ¬ p true 5 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p false 0 5 := fun t => c18430 h t _x19 _x31
  have h1 : p true 0 5 := Classical.byContradiction (fun t => c5 h h0 t)
  have h2 : ¬ p true 1 3 := fun t => c10284 h h1 t
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h2)
  have h4 : ¬ p true 0 2 := fun t => c18406 h t _x19 _x31
  have h5 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h4)
  have h6 : ¬ p false 3 5 := fun t => c18382 h t _x19 _x31
  have h7 : ¬ p false 3 4 := fun t => c18282 h t _x19 _x31
  have h8 : p true 3 4 := Classical.byContradiction (fun t => c16 h h7 t)
  have h9 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h10 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h11 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h12 : ¬ p true 0 6 := fun t => c18433 h t _x42 _x19 _x31
  have h13 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h12)
  have h14 : ¬ p false 0 3 := fun t => c18435 h t h13 h11 h0 h5 h6 h7 h9
  have h15 : p true 0 3 := Classical.byContradiction (fun t => c3 h h14 t)
  have h16 : p false 2 5 := Classical.byContradiction (fun t => c18438 h t _x42 _x19 _x31)
  have h17 : ¬ p true 3 6 := fun t => c18441 h t _x42 _x19 _x31
  have h18 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h17)
  have h19 : ¬ p false 0 1 := fun t => c284 h h5 t h3 h18 h11 h16
  have h20 : p true 0 1 := Classical.byContradiction (fun t => c1 h h19 t)
  have h21 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t h19)
  have h22 : ¬ p true 2 4 := fun t => c18442 h t _x42 _x19 _x31
  exact c18443 h h22 h17 h3 _x31 h8 h13 h15 h21 h16 h20 h4 h10
theorem c18445 (_x22 : p true 0 1) (_x25 : p true 0 4) (_x24 : p true 0 3) (_x39 : ¬ p true 3 6) (_x34 : ¬ p true 2 4) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p true 5 6 := Classical.byContradiction (fun t => c18444 h t _x19 _x31)
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h3 : ¬ p true 2 3 := fun t => c681 h _x25 _x24 t h1 h0 h2
  have h4 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h3)
  have h5 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h6 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h7 : ¬ p false 0 5 := fun t => c18430 h t _x19 _x31
  have h8 : p true 0 5 := Classical.byContradiction (fun t => c5 h h7 t)
  have h9 : ¬ p true 1 3 := fun t => c10284 h h8 t
  have h10 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h9)
  have h11 : ¬ p true 0 2 := fun t => c18406 h t _x19 _x31
  have h12 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h11)
  have h13 : ¬ p false 3 5 := fun t => c18382 h t _x19 _x31
  have h14 : ¬ p false 3 4 := fun t => c18282 h t _x19 _x31
  have h15 : p true 3 4 := Classical.byContradiction (fun t => c16 h h14 t)
  have h16 : ¬ p true 1 2 := fun t => c393 h _x25 _x22 t h1 h0 h2
  have h17 : ¬ p true 1 6 := fun t => c549 h _x24 _x22 t h0 h2 h15
  have h18 : ¬ p true 4 6 := fun t => c537 h _x24 _x22 _x31 h0 t h15
  have h19 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h17)
  have h20 : p true 0 6 := Classical.byContradiction (fun t => c1611 h h11 h16 h3 _x34 t h17 _x39 h18)
  have h21 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h18)
  have h22 : ¬ p false 0 3 := fun t => c216 h t h12 h6 h21 h19 h10
  have h23 : ¬ p false 0 4 := fun t => c204 h t h12 h4 h10 h19 h21
  have h24 : ¬ p true 2 5 := fun t => c687 h h20 _x24 h15 h2 t h1
  have h25 : ¬ p true 1 4 := fun t => c563 h h20 _x24 h15 t _x31 h0
  have h26 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h24)
  have h27 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h25)
  have h28 : ¬ p false 0 6 := fun t => c18443 h _x34 _x39 h10 _x31 h15 t _x24 _x25 h26 _x22 h11 h2
  have h29 : ¬ p false 5 6 := fun t => c824 h h27 h10 h5 t h26 h6
  exact c17717 h h4 h5 h21 h23 h27 h29 h28 h22 h26 h13 _x19
theorem c18446 (_x25 : p true 0 4) (_x24 : p true 0 3) (_x39 : ¬ p true 3 6) (_x34 : ¬ p true 2 4) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h2 : p true 5 6 := Classical.byContradiction (fun t => c18444 h t _x19 _x31)
  have h3 : ¬ p false 0 5 := fun t => c18430 h t _x19 _x31
  have h4 : p true 0 5 := Classical.byContradiction (fun t => c5 h h3 t)
  have h5 : ¬ p true 1 3 := fun t => c10284 h h4 t
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h5)
  have h7 : ¬ p true 0 2 := fun t => c18406 h t _x19 _x31
  have h8 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h7)
  have h9 : ¬ p false 3 5 := fun t => c18382 h t _x19 _x31
  have h10 : p true 3 5 := Classical.byContradiction (fun t => c17 h h9 t)
  have h11 : ¬ p false 3 4 := fun t => c18282 h t _x19 _x31
  have h12 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h13 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h14 : ¬ p true 2 3 := fun t => c681 h _x25 _x24 t h12 h2 h13
  have h15 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h14)
  have h16 : ¬ p true 0 1 := fun t => c18445 h t _x25 _x24 _x39 _x34 _x19 _x31
  have h17 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h16)
  have h18 : ¬ p false 4 6 := fun t => c164 h h8 h17 h6 h0 t h1
  have h19 : p true 4 6 := Classical.byContradiction (fun t => c20 h h18 t)
  have h20 : ¬ p true 1 6 := fun t => c573 h _x25 _x24 h10 _x31 t h19
  have h21 : ¬ p true 2 5 := fun t => c693 h _x25 _x24 h10 t h12 h19
  have h22 : ¬ p true 0 6 := fun t => c18295 h _x24 _x34 t h5 _x25 h2 h19 _x19 _x31
  have h23 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h20)
  have h24 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h21)
  have h25 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h22)
  have h26 : ¬ p false 0 4 := fun t => c256 h h25 t h1 h15 h6 h23
  have h27 : ¬ p false 5 6 := fun t => c284 h h8 h17 h6 h0 t h24
  have h28 : ¬ p false 1 5 := fun t => c330 h h25 h8 h24 t h6 h0
  have h29 : ¬ p false 1 4 := fun t => c210 h h25 h8 h1 t h6 h0
  exact c1774 h h26 h29 h11 h18 h3 h28 h9 h27
theorem c18447 (_x24 : p true 0 3) (_x39 : ¬ p true 3 6) (_x34 : ¬ p true 2 4) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h2 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h3 : ¬ p false 0 5 := fun t => c18430 h t _x19 _x31
  have h4 : p true 0 5 := Classical.byContradiction (fun t => c5 h h3 t)
  have h5 : ¬ p true 1 3 := fun t => c10284 h h4 t
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h5)
  have h7 : ¬ p true 0 2 := fun t => c18406 h t _x19 _x31
  have h8 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h7)
  have h9 : ¬ p false 3 5 := fun t => c18382 h t _x19 _x31
  have h10 : p true 3 5 := Classical.byContradiction (fun t => c17 h h9 t)
  have h11 : ¬ p false 3 4 := fun t => c18282 h t _x19 _x31
  have h12 : p true 3 4 := Classical.byContradiction (fun t => c16 h h11 t)
  have h13 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h14 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h15 : ¬ p true 0 4 := fun t => c18446 h t _x24 _x39 _x34 _x19 _x31
  have h16 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h15)
  have h17 : ¬ p false 4 6 := fun t => c192 h h16 h8 h0 h6 h1 t
  have h18 : ¬ p false 0 6 := fun t => c254 h t h16 h2 h0 h6 h1
  have h19 : p true 4 6 := Classical.byContradiction (fun t => c20 h h17 t)
  have h20 : p true 0 6 := Classical.byContradiction (fun t => c6 h h18 t)
  have h21 : ¬ p true 0 1 := fun t => c527 h h20 t _x31 h10 h12 h19
  have h22 : ¬ p true 1 6 := fun t => c569 h h4 _x24 h12 h19 t _x31
  have h23 : ¬ p true 2 5 := fun t => c689 h h4 _x24 h12 h19 h13 t
  have h24 : ¬ p true 1 4 := fun t => c571 h h20 _x24 h10 _x31 t h19
  have h25 : ¬ p true 2 3 := fun t => c679 h h4 _x24 t h13 h19 h14
  exact c1206 h h21 h5 h24 h22 h7 h25 _x34 h23
theorem c18448 (_x27 : p true 0 6) (_x1 : p false 0 1) (_x3 : p false 0 3) (_x18 : p false 3 6) (_x13 : p false 2 4) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p false 0 5 := fun t => c18430 h t _x19 _x31
  have h1 : p true 0 5 := Classical.byContradiction (fun t => c5 h h0 t)
  have h2 : ¬ p true 1 3 := fun t => c10284 h h1 t
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h2)
  have h4 : ¬ p true 0 2 := fun t => c18406 h t _x19 _x31
  have h5 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h4)
  have h6 : ¬ p false 4 6 := fun t => c164 h h5 _x1 h3 _x18 t _x13
  have h7 : ¬ p false 0 4 := fun t => c18026 h t _x3 h5 h3
  have h8 : p true 0 4 := Classical.byContradiction (fun t => c17407 h t _x3 h5)
  have h9 : ¬ p false 3 5 := fun t => c18382 h t _x19 _x31
  have h10 : p true 3 5 := Classical.byContradiction (fun t => c17 h h9 t)
  have h11 : ¬ p false 3 4 := fun t => c18282 h t _x19 _x31
  have h12 : p true 3 4 := Classical.byContradiction (fun t => c16 h h11 t)
  have h13 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h14 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h15 : ¬ p true 1 6 := fun t => c17785 h t _x27 h12 h10 h5 h14 _x31
  have h16 : ¬ p true 2 5 := fun t => c719 h _x27 h8 h12 h10 t h13
  have h17 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h15)
  have h18 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h16)
  have h19 : ¬ p false 1 4 := fun t => c212 h _x3 h5 _x13 t h17 _x18
  have h20 : ¬ p false 5 6 := fun t => c284 h h5 _x1 h3 _x18 t h18
  exact c8092 h h0 h20 h6 h11 h7 _x3 h17 h9 h5 h19 _x18
theorem c18449 (_x1 : p false 0 1) (_x3 : p false 0 3) (_x18 : p false 3 6) (_x13 : p false 2 4) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 3 4 := fun t => c18282 h t _x19 _x31
  have h2 : p true 3 4 := Classical.byContradiction (fun t => c16 h h1 t)
  have h3 : ¬ p false 0 5 := fun t => c18430 h t _x19 _x31
  have h4 : p true 0 5 := Classical.byContradiction (fun t => c5 h h3 t)
  have h5 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h6 : p true 5 6 := Classical.byContradiction (fun t => c18444 h t _x19 _x31)
  have h7 : ¬ p true 0 2 := fun t => c18406 h t _x19 _x31
  have h8 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h7)
  have h9 : p true 0 4 := Classical.byContradiction (fun t => c17407 h t _x3 h8)
  have h10 : ¬ p true 2 3 := fun t => c717 h h4 h9 h2 t h5 h6
  have h11 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h10)
  have h12 : ¬ p true 1 3 := fun t => c10284 h h4 t
  have h13 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h12)
  have h14 : ¬ p false 0 4 := fun t => c18026 h t _x3 h8 h13
  have h15 : ¬ p false 3 5 := fun t => c18382 h t _x19 _x31
  have h16 : ¬ p false 4 6 := fun t => c164 h h8 _x1 h13 _x18 t _x13
  have h17 : ¬ p true 0 6 := fun t => c18448 h t _x1 _x3 _x18 _x13 _x19 _x31
  have h18 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h17)
  have h19 : ¬ p false 5 6 := fun t => c18435 h _x3 h18 t h3 h8 h15 h1 h5
  have h20 : ¬ p false 1 4 := fun t => c210 h h18 h8 _x13 t h13 _x18
  have h21 : ¬ p false 1 6 := fun t => c13133 h h11 _x13 h8 h18 t _x3 _x18 h0 h15 _x1
  have h22 : p false 2 5 := Classical.byContradiction (fun t => c1773 h h14 h20 h1 h16 h3 t h15 h19)
  have h23 : ¬ p false 2 6 := fun t => c17734 h _x1 h11 _x18 _x13 h20 h19 h18 h22 h15 h3 h13 t
  have h24 : p false 1 5 := Classical.byContradiction (fun t => c1774 h h14 h20 h1 h16 h3 t h15 h19)
  exact c15005 h h21 h23 h24 h1 _x19 h14 h22 h19 h8 h20 h13
theorem c18450 (_x39 : ¬ p true 3 6) (_x34 : ¬ p true 2 4) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h1 : p true 5 6 := Classical.byContradiction (fun t => c18444 h t _x19 _x31)
  have h2 : ¬ p false 0 5 := fun t => c18430 h t _x19 _x31
  have h3 : p true 0 5 := Classical.byContradiction (fun t => c5 h h2 t)
  have h4 : ¬ p true 1 3 := fun t => c10284 h h3 t
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h4)
  have h6 : ¬ p true 0 2 := fun t => c18406 h t _x19 _x31
  have h7 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h6)
  have h8 : ¬ p false 3 5 := fun t => c18382 h t _x19 _x31
  have h9 : p true 3 5 := Classical.byContradiction (fun t => c17 h h8 t)
  have h10 : ¬ p false 3 4 := fun t => c18282 h t _x19 _x31
  have h11 : p true 3 4 := Classical.byContradiction (fun t => c16 h h10 t)
  have h12 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h13 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h14 : ¬ p true 0 3 := fun t => c18447 h t _x39 _x34 _x19 _x31
  have h15 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h14)
  have h16 : p true 0 4 := Classical.byContradiction (fun t => c17407 h t h15 h7)
  have h17 : ¬ p false 0 4 := fun t => c18026 h t h15 h7 h5
  have h18 : ¬ p false 0 1 := fun t => c18449 h t h15 h13 h0 _x19 _x31
  have h19 : p true 0 1 := Classical.byContradiction (fun t => c1 h h18 t)
  have h20 : ¬ p true 1 6 := fun t => c547 h h16 h19 t h1 h9 h11
  have h21 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h20)
  have h22 : ¬ p false 4 6 := fun t => c216 h h15 h7 h0 t h21 h5
  have h23 : ¬ p false 1 4 := fun t => c212 h h15 h7 h0 t h21 h13
  have h24 : p true 4 6 := Classical.byContradiction (fun t => c20 h h22 t)
  have h25 : p false 5 6 := Classical.byContradiction (fun t => c8092 h h2 t h22 h10 h17 h15 h21 h8 h7 h23 h13)
  have h26 : ¬ p true 0 6 := fun t => c527 h t h19 _x31 h9 h11 h24
  have h27 : ¬ p false 0 6 := fun t => c18435 h h15 t h25 h2 h7 h8 h10 h12
  exact c6 h h27 h26
theorem c18451 (_x3 : p false 0 3) (_x34 : ¬ p true 2 4) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p false 3 4 := fun t => c18282 h t _x19 _x31
  have h1 : p true 3 4 := Classical.byContradiction (fun t => c16 h h0 t)
  have h2 : ¬ p false 3 5 := fun t => c18382 h t _x19 _x31
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h h2 t)
  have h4 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h5 : p true 5 6 := Classical.byContradiction (fun t => c18444 h t _x19 _x31)
  have h6 : p true 3 6 := Classical.byContradiction (fun t => c18450 h t _x34 _x19 _x31)
  have h7 : ¬ p true 4 6 := fun t => c2332 h h1 h3 h5 t h4 h6
  have h8 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h7)
  have h9 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h10 : ¬ p false 0 5 := fun t => c18430 h t _x19 _x31
  have h11 : p true 0 5 := Classical.byContradiction (fun t => c5 h h10 t)
  have h12 : ¬ p true 1 3 := fun t => c10284 h h11 t
  have h13 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h12)
  have h14 : ¬ p true 0 2 := fun t => c18406 h t _x19 _x31
  have h15 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h14)
  have h16 : p true 0 4 := Classical.byContradiction (fun t => c17407 h t _x3 h15)
  have h17 : ¬ p false 1 6 := fun t => c216 h _x3 h15 h9 h8 t h13
  have h18 : ¬ p true 1 6 := fun t => c601 h h11 h16 h1 h6 t _x31
  exact c11 h h17 h18
theorem c18452 (_x32 : p true 1 6) (_x34 : ¬ p true 2 4) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p false 0 3 := fun t => c18451 h t _x34 _x19 _x31
  have h1 : p true 0 3 := Classical.byContradiction (fun t => c3 h h0 t)
  have h2 : ¬ p false 3 4 := fun t => c18282 h t _x19 _x31
  have h3 : p true 3 4 := Classical.byContradiction (fun t => c16 h h2 t)
  have h4 : ¬ p false 3 5 := fun t => c18382 h t _x19 _x31
  have h5 : p true 3 5 := Classical.byContradiction (fun t => c17 h h4 t)
  have h6 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h7 : p true 5 6 := Classical.byContradiction (fun t => c18444 h t _x19 _x31)
  have h8 : p true 3 6 := Classical.byContradiction (fun t => c18450 h t _x34 _x19 _x31)
  have h9 : ¬ p true 4 6 := fun t => c2332 h h3 h5 h7 t h6 h8
  have h10 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h9)
  have h11 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h12 : ¬ p false 0 5 := fun t => c18430 h t _x19 _x31
  have h13 : p true 0 5 := Classical.byContradiction (fun t => c5 h h12 t)
  have h14 : ¬ p true 1 3 := fun t => c10284 h h13 t
  have h15 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h14)
  have h16 : ¬ p true 0 2 := fun t => c18406 h t _x19 _x31
  have h17 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h16)
  have h18 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h19 : ¬ p true 2 3 := fun t => c861 h _x32 _x31 h6 h3 t h18
  have h20 : ¬ p true 0 6 := fun t => c17785 h _x32 t h3 h5 h17 h6 _x31
  have h21 : ¬ p true 0 4 := fun t => c581 h t h1 h8 _x32 _x31 h6
  have h22 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h19)
  have h23 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h20)
  have h24 : p false 0 1 := Classical.byContradiction (fun t => c16879 h h21 t)
  exact c154 h h23 h24 h15 h22 h11 h10
theorem c18453 (_x21 : p false 5 6) (_x6 : p false 0 6) (_x12 : ¬ p false 2 3) (_x18 : ¬ p false 3 6) (_x1 : p false 0 1) (_x4 : p false 0 4) (_x3 : ¬ p false 0 3) (_x20 : p false 4 6) (_x13 : p false 2 4) (_x5 : ¬ p false 0 5) (_x16 : ¬ p false 3 4) (_x19 : ¬ p false 4 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 2 5 := fun t => c388 h _x4 _x1 h0 t _x21 _x20
  have h2 : ¬ p false 1 5 := fun t => c474 h _x6 _x4 _x13 h0 t _x21
  exact c1671 h _x3 _x12 _x16 _x18 _x5 h2 h1 _x19
theorem c18454 (_x25 : ¬ p true 0 4) (_x11 : p false 1 6) (_x3 : ¬ p false 0 3) (_x20 : p false 4 6) (_x13 : p false 2 4) (_x5 : ¬ p false 0 5) (_x2 : p false 0 2) (_x16 : ¬ p false 3 4) (_x36 : p true 2 6) (_x19 : ¬ p false 4 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h2 : ¬ p true 1 3 := fun t => c10284 h h1 t
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h2)
  have h4 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h5 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h6 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h7 : p false 0 1 := Classical.byContradiction (fun t => c16879 h _x25 t)
  have h8 : ¬ p false 3 6 := fun t => c192 h h6 _x2 h0 h3 t _x20
  have h9 : ¬ p false 2 3 := fun t => c204 h h6 _x2 t h3 _x11 _x20
  have h10 : p true 2 3 := Classical.byContradiction (fun t => c12 h h9 t)
  have h11 : ¬ p true 0 6 := fun t => c741 h t h1 h5 h4 h10 _x36
  have h12 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h11)
  have h13 : ¬ p false 5 6 := fun t => c18453 h t h12 h9 h8 h7 h6 _x3 _x20 _x13 _x5 _x16 _x19
  have h14 : p false 2 5 := Classical.byContradiction (fun t => c18353 h _x5 _x3 h6 h13 h3 _x2 h7 t _x16 _x36 _x19)
  have h15 : p false 1 5 := Classical.byContradiction (fun t => c10206 h _x5 _x3 h13 h9 _x19 t _x16 h7 _x13 _x2 _x20)
  exact c452 h h6 _x2 h14 h15 _x11 _x20
theorem c18455 (_x34 : ¬ p true 2 4) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p true 5 6 := Classical.byContradiction (fun t => c18444 h t _x19 _x31)
  have h1 : ¬ p false 0 5 := fun t => c18430 h t _x19 _x31
  have h2 : p true 0 5 := Classical.byContradiction (fun t => c5 h h1 t)
  have h3 : ¬ p true 1 3 := fun t => c10284 h h2 t
  have h4 : ¬ p true 0 2 := fun t => c18406 h t _x19 _x31
  have h5 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h4)
  have h6 : ¬ p false 3 5 := fun t => c18382 h t _x19 _x31
  have h7 : p true 3 5 := Classical.byContradiction (fun t => c17 h h6 t)
  have h8 : ¬ p false 3 4 := fun t => c18282 h t _x19 _x31
  have h9 : p true 3 4 := Classical.byContradiction (fun t => c16 h h8 t)
  have h10 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h11 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h12 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h13 : p true 3 6 := Classical.byContradiction (fun t => c18450 h t _x34 _x19 _x31)
  have h14 : ¬ p true 1 2 := fun t => c779 h _x31 t h10 h13 h9 h11
  have h15 : ¬ p true 4 6 := fun t => c2332 h h9 h7 h0 t h11 h13
  have h16 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h15)
  have h17 : ¬ p false 0 3 := fun t => c18451 h t _x34 _x19 _x31
  have h18 : p true 0 3 := Classical.byContradiction (fun t => c3 h h17 t)
  have h19 : ¬ p true 1 6 := fun t => c18452 h t _x34 _x19 _x31
  have h20 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h19)
  have h21 : p true 0 4 := Classical.byContradiction (fun t => c18454 h t h20 h17 h16 h12 h1 h5 h8 h10 _x19)
  have h22 : ¬ p true 1 4 := fun t => c585 h h21 h18 h13 h0 _x31 t
  have h23 : ¬ p true 2 3 := fun t => c681 h h21 h18 t h10 h0 h11
  have h24 : ¬ p true 0 1 := fun t => c17874 h h13 h14 _x34 h9 h18 h21 t h4 h11 _x31
  have h25 : ¬ p true 2 5 := fun t => c721 h h2 h21 h9 h13 h10 t
  exact c1206 h h24 h3 h22 h19 h4 h23 _x34 h25
theorem c18456 (_x9 : ¬ p false 1 4) (_x13 : ¬ p false 2 4) (_x18 : p false 3 6) (_x21 : ¬ p false 5 6) (_x3 : p false 0 3) (_x6 : p false 0 6) (_x11 : p false 1 6) (_x5 : ¬ p false 0 5) (_x2 : p false 0 2) (_x17 : ¬ p false 3 5) (_x16 : ¬ p false 3 4) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h2 : ¬ p true 1 3 := fun t => c10284 h h1 t
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h2)
  have h4 : ¬ p false 0 4 := fun t => c18026 h t _x3 _x2 h3
  have h5 : p false 1 5 := Classical.byContradiction (fun t => c1784 h h4 _x9 _x13 _x16 _x5 t _x17 _x21)
  have h6 : p false 2 5 := Classical.byContradiction (fun t => c2261 h _x13 h4 _x9 _x21 _x17 _x3 _x2 _x5 _x11 h0 t)
  exact c330 h _x6 _x2 h6 h5 h3 _x18
theorem c18457 (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h2 : ¬ p false 3 4 := fun t => c18282 h t _x19 _x31
  have h3 : p true 3 4 := Classical.byContradiction (fun t => c16 h h2 t)
  have h4 : ¬ p false 3 5 := fun t => c18382 h t _x19 _x31
  have h5 : p true 3 5 := Classical.byContradiction (fun t => c17 h h4 t)
  have h6 : ¬ p true 0 2 := fun t => c18406 h t _x19 _x31
  have h7 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h6)
  have h8 : ¬ p false 0 5 := fun t => c18430 h t _x19 _x31
  have h9 : p true 0 5 := Classical.byContradiction (fun t => c5 h h8 t)
  have h10 : ¬ p true 1 3 := fun t => c10284 h h9 t
  have h11 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h10)
  have h12 : p true 5 6 := Classical.byContradiction (fun t => c18444 h t _x19 _x31)
  have h13 : p true 2 4 := Classical.byContradiction (fun t => c18455 h t _x19 _x31)
  have h14 : ¬ p true 1 6 := fun t => c857 h t _x31 h5 h3 h13 h1
  have h15 : ¬ p true 0 6 := fun t => c737 h t h9 h5 h3 h13 h1
  have h16 : ¬ p true 0 3 := fun t => c685 h h9 t h3 h13 h1 h12
  have h17 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h14)
  have h18 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h15)
  have h19 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h16)
  have h20 : ¬ p false 5 6 := fun t => c18435 h h19 h18 t h8 h7 h4 h2 h1
  have h21 : p true 0 4 := Classical.byContradiction (fun t => c17407 h t h19 h7)
  have h22 : ¬ p false 0 4 := fun t => c18026 h t h19 h7 h11
  have h23 : ¬ p true 3 6 := fun t => c713 h h9 h21 h13 h1 t h5
  have h24 : ¬ p true 0 1 := fun t => c415 h h21 t _x31 h12 h1 h13
  have h25 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h23)
  have h26 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h24)
  have h27 : ¬ p false 2 4 := fun t => c18449 h h26 h19 h25 t _x19 _x31
  have h28 : p false 1 4 := Classical.byContradiction (fun t => c18456 h t h27 h25 h20 h19 h18 h17 h8 h7 h4 h2)
  have h29 : ¬ p false 4 6 := fun t => c196 h h19 h7 h0 h28 t h25
  have h30 : p false 2 5 := Classical.byContradiction (fun t => c1768 h h22 h27 h2 h29 h8 t h4 h20)
  have h31 : p false 1 5 := Classical.byContradiction (fun t => c1769 h h22 h27 h2 h29 h8 t h4 h20)
  exact c330 h h18 h7 h30 h31 h11 h25
theorem c18458 (_x14 : p false 2 5) (_x21 : ¬ p false 5 6) (_x1 : p false 0 1) (_x6 : p false 0 6) (_x18 : p false 3 6) (_x5 : ¬ p false 0 5) (_x16 : ¬ p false 3 4) (_x3 : p false 0 3) (_x11 : p false 1 6) (_x20 : ¬ p false 4 6) (_x2 : p false 0 2) (_x19 : p false 4 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h2 : ¬ p true 1 3 := fun t => c10284 h h1 t
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h2)
  have h4 : ¬ p false 0 4 := fun t => c18026 h t _x3 _x2 h3
  have h5 : ¬ p false 3 5 := fun t => c266 h _x6 _x1 h0 _x14 t _x18
  have h6 : ¬ p false 1 4 := fun t => c454 h _x6 _x2 _x14 _x19 t _x11
  exact c8092 h _x5 _x21 _x20 _x16 h4 _x3 _x11 h5 _x2 h6 _x18
theorem c18459 (_x14 : ¬ p false 2 5) (_x1 : p false 0 1) (_x6 : p false 0 6) (_x38 : p true 3 5) (_x18 : p false 3 6) (_x8 : p false 1 3) (_x3 : p false 0 3) (_x25 : p true 0 4) (_x11 : p false 1 6) (_x20 : ¬ p false 4 6) (_x2 : p false 0 2) : False := by
  have h0 : p false 2 6 := Classical.byContradiction (fun t => c12544 h _x38 _x14 t _x25 _x2 _x1 _x20)
  exact c18031 h _x18 _x3 _x6 _x11 _x14 _x2 _x8 h0
theorem c18460 (_x1 : p false 0 1) (_x6 : p false 0 6) (_x38 : p true 3 5) (_x18 : p false 3 6) (_x5 : ¬ p false 0 5) (_x16 : ¬ p false 3 4) (_x3 : p false 0 3) (_x25 : p true 0 4) (_x11 : p false 1 6) (_x20 : ¬ p false 4 6) (_x2 : p false 0 2) (_x19 : p false 4 5) : False := by
  have h0 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h1 : ¬ p true 1 3 := fun t => c10284 h h0 t
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h1)
  have h3 : p false 2 5 := Classical.byContradiction (fun t => c18459 h t _x1 _x6 _x38 _x18 h2 _x3 _x25 _x11 _x20 _x2)
  have h4 : ¬ p false 5 6 := fun t => c284 h _x2 _x1 h2 _x18 t h3
  exact c18458 h h3 h4 _x1 _x6 _x18 _x5 _x16 _x3 _x11 _x20 _x2 _x19
theorem c18461 (_x38 : p true 3 5) (_x39 : ¬ p true 3 6) (_x23 : ¬ p true 0 2) (_x36 : p true 2 6) (_x32 : ¬ p true 1 6) (_x5 : ¬ p false 0 5) (_x16 : ¬ p false 3 4) (_x3 : p false 0 3) (_x25 : p true 0 4) (_x11 : p false 1 6) (_x20 : ¬ p false 4 6) (_x34 : p true 2 4) (_x2 : p false 0 2) (_x31 : p true 1 5) : False := by
  have h0 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h1 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h2 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h3 : ¬ p true 1 2 := fun t => c489 h h2 _x25 h1 _x36 t _x31
  have h4 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h6 : ¬ p true 2 3 := fun t => c727 h h2 _x25 h1 _x36 t _x38
  have h7 : ¬ p true 0 6 := fun t => c737 h t h2 _x38 h4 _x34 _x36
  have h8 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h7)
  have h9 : ¬ p false 0 1 := fun t => c18460 h t h8 _x38 h0 _x5 _x16 _x3 _x25 _x11 _x20 _x2 h5
  have h10 : p true 0 1 := Classical.byContradiction (fun t => c1 h h9 t)
  have h11 : ¬ p true 5 6 := fun t => c415 h _x25 h10 _x31 t _x36 _x34
  have h12 : ¬ p true 2 5 := fun t => c409 h _x25 h10 _x31 t _x36 h1
  exact c1605 h _x23 h3 h6 h12 h7 _x32 _x39 h11
theorem c18462 (_x39 : ¬ p true 3 6) (_x23 : ¬ p true 0 2) (_x36 : p true 2 6) (_x32 : ¬ p true 1 6) (_x5 : ¬ p false 0 5) (_x16 : ¬ p false 3 4) (_x3 : p false 0 3) (_x25 : p true 0 4) (_x11 : p false 1 6) (_x20 : ¬ p false 4 6) (_x13 : ¬ p false 2 4) (_x2 : p false 0 2) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h4 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h5 : ¬ p true 3 5 := fun t => c18461 h t _x39 _x23 _x36 _x32 _x5 _x16 _x3 _x25 _x11 _x20 h2 _x2 _x31
  have h6 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h5)
  have h7 : ¬ p false 5 6 := fun t => c320 h _x3 _x2 h0 _x11 t h6
  have h8 : ¬ p false 1 4 := fun t => c76 h _x3 _x2 h0 t h3 h6
  have h9 : p true 5 6 := Classical.byContradiction (fun t => c21 h h7 t)
  have h10 : p true 1 4 := Classical.byContradiction (fun t => c9 h h8 t)
  have h11 : ¬ p true 0 1 := fun t => c415 h _x25 t _x31 h9 _x36 h2
  have h12 : ¬ p true 0 6 := fun t => c493 h t h1 _x31 h10 h2 _x36
  have h13 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h11)
  have h14 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h12)
  have h15 : ¬ p false 2 5 := fun t => c304 h _x2 h13 _x11 h4 h6 t
  exact c17993 h _x5 _x13 h8 h4 h7 _x20 _x16 h14 h15 _x2
theorem c18463 (_x23 : ¬ p true 0 2) (_x36 : p true 2 6) (_x32 : ¬ p true 1 6) (_x5 : ¬ p false 0 5) (_x16 : ¬ p false 3 4) (_x3 : p false 0 3) (_x25 : p true 0 4) (_x11 : p false 1 6) (_x20 : ¬ p false 4 6) (_x13 : ¬ p false 2 4) (_x2 : p false 0 2) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h2 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h3 : ¬ p true 1 2 := fun t => c489 h h2 _x25 h1 _x36 t _x31
  have h4 : ¬ p true 1 3 := fun t => c10284 h h2 t
  have h5 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h6 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h7 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h8 : p true 3 6 := Classical.byContradiction (fun t => c18462 h t _x23 _x36 _x32 _x5 _x16 _x3 _x25 _x11 _x20 _x13 _x2 _x31)
  have h9 : ¬ p true 3 5 := fun t => c713 h h2 _x25 h6 _x36 h8 t
  have h10 : ¬ p true 2 5 := fun t => c721 h h2 _x25 h5 h8 _x36 t
  have h11 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h9)
  have h12 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h10)
  have h13 : ¬ p false 5 6 := fun t => c320 h _x3 _x2 h0 _x11 t h11
  have h14 : ¬ p false 1 4 := fun t => c76 h _x3 _x2 h0 t h7 h11
  have h15 : p true 5 6 := Classical.byContradiction (fun t => c21 h h13 t)
  have h16 : p true 1 4 := Classical.byContradiction (fun t => c9 h h14 t)
  have h17 : ¬ p true 0 3 := fun t => c685 h h2 t h5 h6 _x36 h15
  exact c18240 h h17 h8 _x23 h16 _x2 h3 _x25 h11 h2 h4 h12 _x36 _x31
theorem c18464 (_x36 : p true 2 6) (_x32 : ¬ p true 1 6) (_x5 : ¬ p false 0 5) (_x16 : ¬ p false 3 4) (_x3 : p false 0 3) (_x25 : p true 0 4) (_x11 : p false 1 6) (_x20 : ¬ p false 4 6) (_x13 : ¬ p false 2 4) (_x2 : p false 0 2) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h2 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h3 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h5 : p true 0 2 := Classical.byContradiction (fun t => c18463 h t _x36 _x32 _x5 _x16 _x3 _x25 _x11 _x20 _x13 _x2 _x31)
  have h6 : ¬ p true 3 5 := fun t => c663 h h1 h5 _x36 h3 h2 t
  have h7 : ¬ p true 1 4 := fun t => c463 h h1 h5 _x36 h3 t _x31
  have h8 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h6)
  have h9 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h7)
  exact c76 h _x3 _x2 h0 h9 h4 h8
theorem c18465 (_x17 : p false 3 5) (_x36 : ¬ p true 2 6) (_x26 : p true 0 5) (_x16 : ¬ p false 3 4) (_x3 : p false 0 3) (_x25 : p true 0 4) (_x11 : p false 1 6) (_x13 : ¬ p false 2 4) (_x2 : p false 0 2) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h2 : ¬ p true 1 3 := fun t => c10284 h _x26 t
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h2)
  have h4 : ¬ p false 0 4 := fun t => c18026 h t _x3 _x2 h3
  have h5 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h6 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h7 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h8 : ¬ p false 5 6 := fun t => c320 h _x3 _x2 h0 _x11 t _x17
  have h9 : ¬ p false 1 4 := fun t => c76 h _x3 _x2 h0 t h7 _x17
  have h10 : ¬ p false 1 5 := fun t => c340 h _x3 _x2 h1 _x11 t _x17
  have h11 : p true 5 6 := Classical.byContradiction (fun t => c21 h h8 t)
  have h12 : p true 1 4 := Classical.byContradiction (fun t => c9 h h9 t)
  have h13 : p false 2 5 := Classical.byContradiction (fun t => c15405 h h8 _x11 _x13 h9 h4 h10 _x16 _x2 t h1 h3)
  have h14 : ¬ p false 0 6 := fun t => c364 h t _x3 _x17 h13 h0 _x11
  have h15 : ¬ p false 0 1 := fun t => c300 h _x3 t _x11 h1 h13 _x17
  have h16 : p true 0 6 := Classical.byContradiction (fun t => c6 h h14 t)
  have h17 : p true 0 1 := Classical.byContradiction (fun t => c1 h h15 t)
  have h18 : ¬ p true 0 3 := fun t => c563 h h16 t h5 h12 _x31 h11
  have h19 : ¬ p true 1 2 := fun t => c475 h h16 _x25 h6 t _x31 h11
  have h20 : ¬ p true 3 6 := fun t => c613 h h16 _x26 _x31 h12 h5 t
  have h21 : ¬ p true 0 2 := fun t => c443 h h16 t h6 h12 _x31 h11
  exact c17860 h h11 h20 h16 h19 h6 h5 h12 h18 h17 h21 h2 _x36
theorem c18466 (_x18 : p false 3 6) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) (_x15 : p false 2 6) (_x5 : ¬ p false 0 5) (_x16 : ¬ p false 3 4) (_x3 : p false 0 3) (_x11 : p false 1 6) (_x20 : ¬ p false 4 6) (_x13 : ¬ p false 2 4) (_x2 : p false 0 2) : False := by
  have h0 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h1 : ¬ p true 1 3 := fun t => c10284 h h0 t
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h1)
  have h3 : ¬ p false 0 4 := fun t => c18026 h t _x3 _x2 h2
  have h4 : p false 2 5 := Classical.byContradiction (fun t => c18029 h _x16 _x13 _x18 _x3 _x11 t _x2 h2 _x15)
  have h5 : p false 5 6 := Classical.byContradiction (fun t => c8092 h _x5 t _x20 _x16 h3 _x3 _x11 _x17 _x2 _x9 _x18)
  exact c336 h _x3 _x2 h4 h5 _x11 h2
theorem c18467 (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) (_x15 : p false 2 6) (_x5 : ¬ p false 0 5) (_x16 : ¬ p false 3 4) (_x3 : p false 0 3) (_x11 : p false 1 6) (_x20 : ¬ p false 4 6) (_x13 : ¬ p false 2 4) (_x2 : p false 0 2) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h2 : ¬ p true 1 3 := fun t => c10284 h h1 t
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h2)
  have h4 : ¬ p false 0 4 := fun t => c18026 h t _x3 _x2 h3
  have h5 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h6 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h7 : ¬ p false 3 6 := fun t => c18466 h t _x9 _x17 _x15 _x5 _x16 _x3 _x11 _x20 _x13 _x2
  have h8 : p true 3 6 := Classical.byContradiction (fun t => c18 h h7 t)
  have h9 : ¬ p true 0 6 := fun t => c613 h t h1 _x31 h6 h5 h8
  have h10 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h9)
  have h11 : p false 2 5 := Classical.byContradiction (fun t => c18045 h _x5 h10 _x9 _x16 _x3 t _x2 h3 _x15)
  have h12 : ¬ p false 5 6 := fun t => c346 h h10 _x3 h3 h0 h11 t
  have h13 : ¬ p false 1 5 := fun t => c350 h h10 _x3 h3 t h11 _x15
  exact c1769 h h4 _x13 _x16 _x20 _x5 h13 _x17 h12
theorem c18468 (_x36 : ¬ p true 2 6) (_x5 : ¬ p false 0 5) (_x16 : ¬ p false 3 4) (_x3 : p false 0 3) (_x25 : p true 0 4) (_x11 : p false 1 6) (_x20 : ¬ p false 4 6) (_x13 : ¬ p false 2 4) (_x2 : p false 0 2) (_x31 : p true 1 5) : False := by
  have h0 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h1 : ¬ p true 1 3 := fun t => c10284 h h0 t
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h1)
  have h3 : ¬ p false 0 4 := fun t => c18026 h t _x3 _x2 h2
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h5 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h6 : ¬ p false 3 5 := fun t => c18465 h t _x36 h0 _x16 _x3 _x25 _x11 _x13 _x2 _x31
  have h7 : p false 1 4 := Classical.byContradiction (fun t => c18467 h t h6 h5 _x5 _x16 _x3 _x11 _x20 _x13 _x2 _x31)
  have h8 : ¬ p false 2 5 := fun t => c104 h _x3 _x2 t h4 h7 h2
  have h9 : p false 5 6 := Classical.byContradiction (fun t => c1768 h h3 _x13 _x16 _x20 _x5 h8 h6 t)
  exact c17955 h h9 _x13 h3 _x16 _x20 _x3 _x11 h8 _x2 h2 h5
theorem c18469 (_x5 : ¬ p false 0 5) (_x16 : ¬ p false 3 4) (_x3 : p false 0 3) (_x25 : p true 0 4) (_x11 : p false 1 6) (_x20 : ¬ p false 4 6) (_x13 : ¬ p false 2 4) (_x2 : p false 0 2) (_x31 : p true 1 5) : False := by
  have h0 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h1 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c18468 h t _x5 _x16 _x3 _x25 _x11 _x20 _x13 _x2 _x31)
  have h3 : ¬ p true 1 6 := fun t => c481 h h1 _x25 h0 h2 t _x31
  exact c18464 h h2 h3 _x5 _x16 _x3 _x25 _x11 _x20 _x13 _x2 _x31
theorem c18470 (_x17 : ¬ p false 3 5) (_x26 : p true 0 5) (_x36 : p true 2 6) (_x5 : p false 0 5) (_x16 : ¬ p false 3 4) (_x3 : p false 0 3) (_x25 : p true 0 4) (_x11 : p false 1 6) (_x41 : p true 4 6) (_x34 : p true 2 4) (_x2 : p false 0 2) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p true 1 3 := fun t => c10284 h _x26 t
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h1)
  have h3 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h5 : ¬ p true 2 3 := fun t => c727 h _x26 _x25 _x41 _x36 t h4
  have h6 : ¬ p true 3 6 := fun t => c713 h _x26 _x25 _x34 _x36 t h4
  have h7 : ¬ p true 0 6 := fun t => c737 h t _x26 h4 h3 _x34 _x36
  have h8 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h5)
  have h9 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h6)
  have h10 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h7)
  have h11 : ¬ p false 5 6 := fun t => c356 h _x5 _x3 h8 h0 _x11 t
  exact c18412 h h8 _x3 h10 _x11 h2 h11 h9 _x5 _x2 _x17 _x16
theorem c18471 (_x26 : p true 0 5) (_x36 : p true 2 6) (_x5 : p false 0 5) (_x16 : ¬ p false 3 4) (_x3 : p false 0 3) (_x25 : p true 0 4) (_x11 : p false 1 6) (_x41 : p true 4 6) (_x13 : ¬ p false 2 4) (_x2 : p false 0 2) (_x19 : p false 4 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h3 : ¬ p true 1 3 := fun t => c10284 h _x26 t
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h3)
  have h5 : ¬ p false 0 4 := fun t => c18026 h t _x3 _x2 h4
  have h6 : p false 3 5 := Classical.byContradiction (fun t => c18470 h t _x26 _x36 _x5 _x16 _x3 _x25 _x11 _x41 h2 _x2)
  have h7 : ¬ p false 5 6 := fun t => c320 h _x3 _x2 h0 _x11 t h6
  have h8 : ¬ p false 3 6 := fun t => c318 h _x5 _x2 h0 _x11 t h6
  have h9 : ¬ p false 2 6 := fun t => c338 h _x5 _x2 t _x11 h4 h6
  have h10 : ¬ p false 1 4 := fun t => c76 h _x3 _x2 h0 t _x19 h6
  have h11 : p true 5 6 := Classical.byContradiction (fun t => c21 h h7 t)
  have h12 : p false 0 6 := Classical.byContradiction (fun t => c1833 h h5 h10 _x13 _x16 t h9 h8 h7)
  have h13 : ¬ p true 2 3 := fun t => c717 h _x26 _x25 h1 t _x36 h11
  have h14 : ¬ p false 2 3 := fun t => c380 h h12 _x5 h6 t h0 _x11
  exact c12 h h14 h13
theorem c18472 (_x17 : p false 3 5) (_x36 : p true 2 6) (_x5 : p false 0 5) (_x16 : ¬ p false 3 4) (_x3 : p false 0 3) (_x11 : p false 1 6) (_x13 : ¬ p false 2 4) (_x2 : p false 0 2) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h4 : ¬ p false 5 6 := fun t => c320 h _x3 _x2 h0 _x11 t _x17
  have h5 : ¬ p false 3 6 := fun t => c318 h _x5 _x2 h0 _x11 t _x17
  have h6 : ¬ p false 1 4 := fun t => c76 h _x3 _x2 h0 t h3 _x17
  have h7 : p true 5 6 := Classical.byContradiction (fun t => c21 h h4 t)
  have h8 : p true 3 6 := Classical.byContradiction (fun t => c18 h h5 t)
  have h9 : p true 1 4 := Classical.byContradiction (fun t => c9 h h6 t)
  have h10 : ¬ p true 1 3 := fun t => c805 h _x31 t h1 h2 _x36 h7
  have h11 : ¬ p true 2 3 := fun t => c829 h _x31 h9 h2 t h8 h7
  have h12 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h10)
  have h13 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h11)
  have h14 : ¬ p false 0 4 := fun t => c18026 h t _x3 _x2 h12
  have h15 : ¬ p false 2 6 := fun t => c338 h _x5 _x2 t _x11 h12 _x17
  have h16 : ¬ p false 0 6 := fun t => c380 h t _x5 _x17 h13 h0 _x11
  exact c1833 h h14 h6 _x13 _x16 h16 h15 h5 h4
theorem c18473 (_x30 : ¬ p true 1 4) (_x24 : ¬ p true 0 3) (_x23 : ¬ p true 0 2) (_x29 : ¬ p true 1 3) (_x28 : ¬ p true 1 2) (_x32 : ¬ p true 1 6) (_x38 : p true 3 5) (_x26 : ¬ p true 0 5) (_x36 : p true 2 6) (_x37 : p true 3 4) (_x3 : p false 0 3) (_x25 : p true 0 4) (_x2 : p false 0 2) (_x19 : p false 4 5) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h1 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c900 h _x23 _x24 _x26 t _x28 _x29 _x30 _x32)
  have h3 : ¬ p false 2 5 := fun t => c104 h _x3 _x2 t _x19 h1 h0
  have h4 : ¬ p true 2 5 := fun t => c719 h h2 _x25 _x37 _x38 t _x36
  exact c14 h h3 h4
theorem c18474 (_x21 : ¬ p false 5 6) (_x38 : p true 3 5) (_x26 : ¬ p true 0 5) (_x36 : p true 2 6) (_x5 : p false 0 5) (_x16 : ¬ p false 3 4) (_x3 : p false 0 3) (_x25 : p true 0 4) (_x11 : p false 1 6) (_x20 : ¬ p false 4 6) (_x34 : p true 2 4) (_x2 : p false 0 2) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h2 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h3 : ¬ p true 1 2 := fun t => c783 h _x31 t _x36 h2 h1 _x38
  have h4 : ¬ p true 1 6 := fun t => c857 h t _x31 _x38 h1 _x34 _x36
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h6 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h7 : ¬ p true 1 3 := fun t => c805 h _x31 t h1 _x34 _x36 h6
  have h8 : ¬ p true 0 1 := fun t => c415 h _x25 t _x31 h6 _x36 _x34
  have h9 : ¬ p true 0 2 := fun t => c667 h _x25 t _x36 h6 _x38 h1
  have h10 : ¬ p true 0 3 := fun t => c697 h _x25 t _x38 h6 _x36 _x34
  have h11 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h7)
  have h12 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h8)
  have h13 : ¬ p false 0 4 := fun t => c18026 h t _x3 _x2 h11
  have h14 : p true 1 4 := Classical.byContradiction (fun t => c18473 h t h10 h9 h7 h3 h4 _x38 _x26 _x36 h1 _x3 _x25 _x2 h5)
  have h15 : ¬ p true 3 6 := fun t => c833 h _x31 h14 _x34 _x36 t _x38
  have h16 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h15)
  have h17 : ¬ p false 1 4 := fun t => c578 h _x5 _x3 h16 _x11 t h5
  have h18 : ¬ p false 2 5 := fun t => c366 h _x5 _x3 h16 _x11 h0 t
  have h19 : p false 2 6 := Classical.byContradiction (fun t => c12544 h _x38 h18 t _x25 _x2 h12 _x20)
  exact c18024 h _x21 _x16 h19 h17 _x20 h13 h16 _x3 _x11 h18 _x2 h11
theorem c18475 (_x36 : p true 2 6) (_x16 : ¬ p false 3 4) (_x3 : p false 0 3) (_x25 : p true 0 4) (_x11 : p false 1 6) (_x20 : ¬ p false 4 6) (_x13 : ¬ p false 2 4) (_x2 : p false 0 2) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 0 5 := Classical.byContradiction (fun t => c18469 h t _x16 _x3 _x25 _x11 _x20 _x13 _x2 _x31)
  have h2 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h3 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h5 : ¬ p true 0 5 := fun t => c18471 h t _x36 h1 _x16 _x3 _x25 _x11 h2 _x13 _x2 h4
  have h6 : ¬ p false 3 5 := fun t => c18472 h t _x36 h1 _x16 _x3 _x11 _x13 _x2 _x31
  have h7 : p true 3 5 := Classical.byContradiction (fun t => c17 h h6 t)
  have h8 : p false 5 6 := Classical.byContradiction (fun t => c18474 h t h7 h5 _x36 h1 _x16 _x3 _x25 _x11 _x20 h3 _x2 _x31)
  have h9 : ¬ p false 2 3 := fun t => c356 h h1 _x3 t h0 _x11 h8
  have h10 : p true 2 3 := Classical.byContradiction (fun t => c12 h h9 t)
  have h11 : ¬ p true 1 4 := fun t => c847 h _x31 t h2 _x36 h10 h7
  have h12 : ¬ p true 0 1 := fun t => c63 h _x25 t _x31 h7 h10 h3
  have h13 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h11)
  have h14 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h12)
  have h15 : ¬ p false 2 6 := fun t => c458 h h1 _x2 t _x11 h13 h4
  have h16 : ¬ p false 0 6 := fun t => c430 h t _x2 h0 h13 h4 h8
  have h17 : p false 2 5 := Classical.byContradiction (fun t => c12544 h h7 t h15 _x25 _x2 h14 _x20)
  have h18 : ¬ p true 1 3 := fun t => c6727 h h6 h16 t
  have h19 : ¬ p false 1 3 := fun t => c336 h _x3 _x2 h17 h8 _x11 t
  exact c8 h h19 h18
theorem c18476 (_x8 : p false 1 3) (_x15 : p false 2 6) (_x5 : p false 0 5) (_x16 : ¬ p false 3 4) (_x3 : p false 0 3) (_x11 : p false 1 6) (_x20 : ¬ p false 4 6) (_x13 : ¬ p false 2 4) (_x2 : p false 0 2) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h2 : ¬ p false 1 4 := fun t => c458 h _x5 _x2 _x15 _x11 t h1
  have h3 : ¬ p false 0 4 := fun t => c18026 h t _x3 _x2 _x8
  have h4 : ¬ p false 5 6 := fun t => c348 h _x5 _x3 _x8 h0 _x15 t
  have h5 : ¬ p false 2 5 := fun t => c352 h _x5 _x3 _x8 _x11 _x15 t
  have h6 : ¬ p false 3 6 := fun t => c18024 h h4 _x16 _x15 h2 _x20 h3 t _x3 _x11 h5 _x2 _x8
  have h7 : ¬ p true 3 6 := fun t => c18033 h _x13 h4 h2 _x16 t _x3 _x11 h5 _x2 _x8 _x15 _x31
  exact c18 h h6 h7
theorem c18477 (_x16 : ¬ p false 3 4) (_x3 : p false 0 3) (_x25 : p true 0 4) (_x11 : p false 1 6) (_x20 : ¬ p false 4 6) (_x13 : ¬ p false 2 4) (_x2 : p false 0 2) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h4 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h5 : p false 0 5 := Classical.byContradiction (fun t => c18469 h t _x16 _x3 _x25 _x11 _x20 _x13 _x2 _x31)
  have h6 : ¬ p true 2 6 := fun t => c18475 h t _x16 _x3 _x25 _x11 _x20 _x13 _x2 _x31
  have h7 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h6)
  have h8 : ¬ p false 1 4 := fun t => c458 h h5 _x2 h7 _x11 t h3
  have h9 : p true 1 4 := Classical.byContradiction (fun t => c9 h h8 t)
  have h10 : ¬ p false 1 3 := fun t => c18476 h t h7 h5 _x16 _x3 _x11 _x20 _x13 _x2 _x31
  have h11 : p true 1 3 := Classical.byContradiction (fun t => c8 h h10 t)
  have h12 : p false 3 5 := Classical.byContradiction (fun t => c13058 h h8 _x13 h11 t)
  have h13 : ¬ p false 5 6 := fun t => c320 h _x3 _x2 h0 _x11 t h12
  have h14 : ¬ p false 3 6 := fun t => c318 h h5 _x2 h0 _x11 t h12
  have h15 : p true 5 6 := Classical.byContradiction (fun t => c21 h h13 t)
  have h16 : p true 3 6 := Classical.byContradiction (fun t => c18 h h14 t)
  have h17 : ¬ p true 0 6 := fun t => c595 h t _x25 h4 h11 _x31 h15
  have h18 : ¬ p true 2 5 := fun t => c823 h _x31 h11 h16 h1 h2 t
  exact c13366 h h2 h16 _x25 h15 h4 h9 h11 _x31 h17 h18
theorem c18478 (_x15 : p false 2 6) (_x5 : p false 0 5) (_x16 : p false 3 4) (_x3 : p false 0 3) (_x11 : p false 1 6) (_x20 : ¬ p false 4 6) (_x34 : p true 2 4) (_x2 : p false 0 2) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h2 : ¬ p false 1 3 := fun t => c70 h _x5 _x2 h0 t _x16 h1
  have h3 : p true 1 3 := Classical.byContradiction (fun t => c8 h h2 t)
  have h4 : ¬ p false 1 5 := fun t => c80 h _x3 _x2 h0 t h1 _x16
  have h5 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h6 : ¬ p false 1 4 := fun t => c220 h _x3 _x2 _x15 _x11 t _x16
  have h7 : p false 3 5 := Classical.byContradiction (fun t => c17413 h _x16 t _x3 _x11 h3 _x15)
  have h8 : ¬ p false 5 6 := fun t => c668 h _x3 _x2 _x15 t h1 _x16
  have h9 : ¬ p false 3 6 := fun t => c658 h _x5 _x2 _x15 t _x16 h1
  have h10 : p true 5 6 := Classical.byContradiction (fun t => c21 h h8 t)
  have h11 : ¬ p true 2 3 := fun t => c793 h _x31 h3 t _x34 h5 h10
  have h12 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h11)
  have h13 : ¬ p false 0 6 := fun t => c380 h t _x5 h7 h12 h0 _x11
  have h14 : ¬ p false 0 1 := fun t => c298 h _x5 t _x11 _x15 h12 h7
  exact c1368 h h14 h2 h6 h4 h13 h9 _x20 h8
theorem c18479 (_x9 : ¬ p false 1 4) (_x15 : ¬ p false 2 6) (_x5 : p false 0 5) (_x16 : p false 3 4) (_x3 : p false 0 3) (_x11 : p false 1 6) (_x20 : ¬ p false 4 6) (_x13 : ¬ p false 2 4) (_x2 : p false 0 2) (_x19 : p false 4 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 1 3 := fun t => c70 h _x5 _x2 h0 t _x16 _x19
  have h2 : p true 1 3 := Classical.byContradiction (fun t => c8 h h1 t)
  have h3 : ¬ p false 1 5 := fun t => c80 h _x3 _x2 h0 t _x19 _x16
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c13058 h _x9 _x13 h2 t)
  have h5 : ¬ p false 5 6 := fun t => c320 h _x3 _x2 h0 _x11 t h4
  have h6 : ¬ p false 3 6 := fun t => c318 h _x5 _x2 h0 _x11 t h4
  have h7 : p false 0 1 := Classical.byContradiction (fun t => c1367 h t h1 _x9 h3 _x15 h6 _x20 h5)
  have h8 : ¬ p false 2 5 := fun t => c32 h _x3 h7 h0 t _x19 _x16
  exact c5002 h h6 _x20 h8 _x15 _x3 _x2 h7
theorem c18480 (_x5 : p false 0 5) (_x3 : p false 0 3) (_x25 : p true 0 4) (_x11 : p false 1 6) (_x20 : ¬ p false 4 6) (_x13 : ¬ p false 2 4) (_x2 : p false 0 2) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c18477 h t _x3 _x25 _x11 _x20 _x13 _x2 _x31)
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h4 : ¬ p false 1 3 := fun t => c70 h _x5 _x2 h0 t h1 h3
  have h5 : p true 1 3 := Classical.byContradiction (fun t => c8 h h4 t)
  have h6 : ¬ p false 2 6 := fun t => c18478 h t _x5 h1 _x3 _x11 _x20 h2 _x2 _x31
  have h7 : p false 1 4 := Classical.byContradiction (fun t => c18479 h t h6 _x5 h1 _x3 _x11 _x20 _x13 _x2 h3)
  have h8 : ¬ p false 3 5 := fun t => c76 h _x3 _x2 h0 h7 h3 t
  have h9 : ¬ p false 2 3 := fun t => c114 h _x5 _x3 t h0 h7 h3
  have h10 : ¬ p false 5 6 := fun t => c564 h _x5 _x3 h1 h7 _x11 t
  have h11 : p true 3 5 := Classical.byContradiction (fun t => c17 h h8 t)
  have h12 : p true 0 6 := Classical.byContradiction (fun t => c11418 h h8 t h5)
  have h13 : p true 2 3 := Classical.byContradiction (fun t => c12 h h9 t)
  have h14 : p true 5 6 := Classical.byContradiction (fun t => c21 h h10 t)
  exact c707 h h12 _x25 h2 h13 h11 h14
theorem c18481 (_x9 : p false 1 4) (_x8 : p false 1 3) (_x16 : p false 3 4) (_x3 : p false 0 3) (_x25 : p true 0 4) (_x11 : p false 1 6) (_x20 : ¬ p false 4 6) (_x2 : p false 0 2) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h3 : ¬ p false 3 5 := fun t => c76 h _x3 _x2 h0 _x9 h2 t
  have h4 : ¬ p false 2 6 := fun t => c220 h _x3 _x2 t _x11 _x9 _x16
  have h5 : ¬ p false 2 5 := fun t => c104 h _x3 _x2 t h2 _x9 _x8
  have h6 : p true 3 5 := Classical.byContradiction (fun t => c17 h h3 t)
  have h7 : p true 2 6 := Classical.byContradiction (fun t => c15 h h4 t)
  have h8 : p true 2 5 := Classical.byContradiction (fun t => c14 h h5 t)
  have h9 : ¬ p false 0 1 := fun t => c12544 h h6 h5 h4 _x25 _x2 t _x20
  have h10 : ¬ p true 0 1 := fun t => c409 h _x25 t _x31 h8 h7 h1
  exact c1 h h9 h10
theorem c18482 (_x17 : ¬ p false 3 5) (_x9 : ¬ p false 1 4) (_x5 : ¬ p false 0 5) (_x10 : ¬ p false 1 5) (_x3 : p false 0 3) (_x11 : p false 1 6) (_x20 : ¬ p false 4 6) (_x13 : ¬ p false 2 4) (_x2 : p false 0 2) : False := by
  have h0 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h1 : ¬ p true 1 3 := fun t => c10284 h h0 t
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h1)
  have h3 : ¬ p false 0 4 := fun t => c18026 h t _x3 _x2 h2
  have h4 : p false 2 5 := Classical.byContradiction (fun t => c1781 h h3 _x9 _x13 _x20 _x5 _x10 t _x17)
  have h5 : p false 5 6 := Classical.byContradiction (fun t => c1779 h h3 _x9 _x13 _x20 _x5 _x10 _x17 t)
  exact c336 h _x3 _x2 h4 h5 _x11 h2
theorem c18483 (_x3 : p false 0 3) (_x25 : p true 0 4) (_x11 : p false 1 6) (_x20 : ¬ p false 4 6) (_x13 : ¬ p false 2 4) (_x2 : p false 0 2) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h3 : p false 3 4 := Classical.byContradiction (fun t => c18477 h t _x3 _x25 _x11 _x20 _x13 _x2 _x31)
  have h4 : ¬ p false 1 5 := fun t => c80 h _x3 _x2 h0 t h2 h3
  have h5 : ¬ p false 0 5 := fun t => c18480 h t _x3 _x25 _x11 _x20 _x13 _x2 _x31
  have h6 : p true 0 5 := Classical.byContradiction (fun t => c5 h h5 t)
  have h7 : ¬ p true 1 3 := fun t => c10284 h h6 t
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h7)
  have h9 : ¬ p false 0 4 := fun t => c18026 h t _x3 _x2 h8
  have h10 : ¬ p false 1 4 := fun t => c18481 h t h8 h3 _x3 _x25 _x11 _x20 _x2 _x31
  have h11 : p true 1 4 := Classical.byContradiction (fun t => c9 h h10 t)
  have h12 : p false 3 5 := Classical.byContradiction (fun t => c18482 h t h10 h5 h4 _x3 _x11 _x20 _x13 _x2)
  have h13 : ¬ p false 5 6 := fun t => c320 h _x3 _x2 h0 _x11 t h12
  have h14 : p false 2 5 := Classical.byContradiction (fun t => c1780 h h9 h10 _x13 _x20 h5 h4 t h13)
  have h15 : ¬ p false 0 6 := fun t => c364 h t _x3 h12 h14 h0 _x11
  have h16 : ¬ p false 2 6 := fun t => c806 h _x11 h8 h3 h2 h14 t
  have h17 : p true 0 6 := Classical.byContradiction (fun t => c6 h h15 t)
  have h18 : p true 2 6 := Classical.byContradiction (fun t => c15 h h16 t)
  exact c493 h h17 h6 _x31 h11 h1 h18
theorem c18484 (_x9 : ¬ p false 1 4) (_x8 : p false 1 3) (_x16 : p false 3 4) (_x24 : p true 0 3) (_x11 : p false 1 6) (_x20 : ¬ p false 4 6) (_x13 : ¬ p false 2 4) (_x2 : p false 0 2) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h2 : ¬ p false 0 5 := fun t => c70 h t _x2 h0 _x8 _x16 h1
  have h3 : p true 0 5 := Classical.byContradiction (fun t => c5 h h2 t)
  have h4 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h5 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h6 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h7 : ¬ p true 3 6 := fun t => c583 h h3 _x24 t h4 h6 _x31
  have h8 : ¬ p true 2 3 := fun t => c119 h h3 _x24 t h5 h6 _x31
  have h9 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h7)
  have h10 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h8)
  have h11 : ¬ p false 0 4 := fun t => c198 h t _x2 h0 _x11 h9 _x16
  have h12 : ¬ p false 2 5 := fun t => c770 h _x11 h0 t h1 _x16 h9
  have h13 : ¬ p false 5 6 := fun t => c742 h _x11 h0 h10 _x16 h1 t
  have h14 : p false 3 5 := Classical.byContradiction (fun t => c1778 h h11 _x9 _x13 _x20 h2 h12 t h13)
  have h15 : p false 1 5 := Classical.byContradiction (fun t => c1780 h h11 _x9 _x13 _x20 h2 t h12 h13)
  have h16 : ¬ p false 0 6 := fun t => c314 h t _x2 h0 h15 h14 h9
  have h17 : ¬ p false 2 6 := fun t => c778 h h15 h0 t h9 _x16 h1
  have h18 : ¬ p false 0 1 := fun t => c68 h _x2 t h15 h1 _x16 h10
  exact c17286 h h12 h17 h16 _x8 h18
theorem c18485 (_x14 : ¬ p false 2 5) (_x17 : p false 3 5) (_x9 : p false 1 4) (_x8 : p false 1 3) (_x16 : p false 3 4) (_x3 : ¬ p false 0 3) (_x41 : p true 4 6) (_x13 : ¬ p false 2 4) (_x2 : p false 0 2) (_x19 : p false 4 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 0 4 := fun t => c72 h t _x2 h0 _x8 _x17 _x19
  have h2 : ¬ p false 0 5 := fun t => c70 h t _x2 h0 _x8 _x16 _x19
  have h3 : p true 0 5 := Classical.byContradiction (fun t => c5 h h2 t)
  have h4 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h5 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h6 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h7 : ¬ p true 3 6 := fun t => c703 h h3 h4 t _x41 h5 h6
  have h8 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h7)
  have h9 : ¬ p false 0 6 := fun t => c194 h t _x2 h0 _x9 _x16 h8
  have h10 : ¬ p false 2 6 := fun t => c780 h _x9 h0 t h8 _x17 _x19
  have h11 : p false 0 1 := Classical.byContradiction (fun t => c17286 h _x14 h10 h9 _x8 t)
  have h12 : p false 2 3 := Classical.byContradiction (fun t => c912 h _x3 h1 h2 h9 t _x13 _x14 h10)
  exact c56 h _x2 h11 _x9 _x19 _x17 h12
theorem c18486 (_x14 : p false 2 5) (_x9 : p false 1 4) (_x8 : p false 1 3) (_x16 : p false 3 4) (_x24 : p true 0 3) (_x25 : p true 0 4) (_x11 : p false 1 6) (_x41 : p true 4 6) (_x34 : p true 2 4) (_x2 : p false 0 2) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h2 : ¬ p false 0 5 := fun t => c70 h t _x2 h0 _x8 _x16 h1
  have h3 : p true 0 5 := Classical.byContradiction (fun t => c5 h h2 t)
  have h4 : ¬ p true 1 3 := fun t => c10284 h h3 t
  have h5 : ¬ p false 0 6 := fun t => c454 h t _x2 _x14 h1 _x9 _x11
  have h6 : ¬ p false 2 6 := fun t => c806 h _x11 _x8 _x16 h1 _x14 t
  have h7 : ¬ p false 3 6 := fun t => c770 h _x11 h0 _x14 h1 _x16 t
  have h8 : ¬ p false 0 1 := fun t => c40 h _x2 t _x8 _x16 h1 _x14
  have h9 : p true 0 6 := Classical.byContradiction (fun t => c6 h h5 t)
  have h10 : p true 2 6 := Classical.byContradiction (fun t => c15 h h6 t)
  have h11 : p true 3 6 := Classical.byContradiction (fun t => c18 h h7 t)
  have h12 : p true 0 1 := Classical.byContradiction (fun t => c1 h h8 t)
  have h13 : ¬ p true 4 5 := fun t => c17382 h t _x2 h6 h5 _x8 h8
  have h14 : ¬ p true 1 2 := fun t => c491 h h9 h3 _x31 t _x34 _x41
  have h15 : ¬ p true 1 6 := fun t => c481 h h3 _x25 _x34 h10 t _x31
  have h16 : ¬ p true 1 4 := fun t => c493 h h9 h3 _x31 t _x34 h10
  have h17 : ¬ p true 3 5 := fun t => c713 h h3 _x25 _x34 h10 h11 t
  have h18 : ¬ p true 2 5 := fun t => c703 h h3 _x24 h11 _x41 _x34 t
  have h19 : ¬ p true 5 6 := fun t => c415 h _x25 h12 _x31 t h10 _x34
  exact c1337 h h14 h4 h16 h15 h18 h17 h13 h19
theorem c18487 (_x8 : p false 1 3) (_x16 : p false 3 4) (_x25 : p true 0 4) (_x11 : p false 1 6) (_x20 : ¬ p false 4 6) (_x13 : ¬ p false 2 4) (_x2 : p false 0 2) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 0 3 := fun t => c18483 h t _x25 _x11 _x20 _x13 _x2 _x31
  have h2 : p true 0 3 := Classical.byContradiction (fun t => c3 h h1 t)
  have h3 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h4 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h6 : ¬ p false 0 5 := fun t => c70 h t _x2 h0 _x8 _x16 h5
  have h7 : p true 0 5 := Classical.byContradiction (fun t => c5 h h6 t)
  have h8 : p false 1 4 := Classical.byContradiction (fun t => c18484 h t _x8 _x16 h2 _x11 _x20 _x13 _x2 _x31)
  have h9 : ¬ p false 2 5 := fun t => c18486 h t h8 _x8 _x16 h2 _x25 _x11 h3 h4 _x2 _x31
  have h10 : p true 2 5 := Classical.byContradiction (fun t => c14 h h9 t)
  have h11 : ¬ p false 3 5 := fun t => c18485 h h9 t h8 _x8 _x16 h1 h3 _x13 _x2 h5
  have h12 : ¬ p true 3 6 := fun t => c703 h h7 h2 t h3 h4 h10
  have h13 : p true 3 5 := Classical.byContradiction (fun t => c17 h h11 t)
  have h14 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h12)
  have h15 : ¬ p true 0 6 := fun t => c691 h t h2 h13 h10 h4 h3
  have h16 : ¬ p false 0 6 := fun t => c194 h t _x2 h0 h8 _x16 h14
  exact c6 h h16 h15
theorem c18488 (_x16 : p false 3 4) (_x25 : p true 0 4) (_x11 : p false 1 6) (_x20 : ¬ p false 4 6) (_x13 : ¬ p false 2 4) (_x2 : p false 0 2) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 0 3 := fun t => c18483 h t _x25 _x11 _x20 _x13 _x2 _x31
  have h2 : p true 0 3 := Classical.byContradiction (fun t => c3 h h1 t)
  have h3 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h4 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h6 : ¬ p false 1 3 := fun t => c18487 h t _x16 _x25 _x11 _x20 _x13 _x2 _x31
  have h7 : p true 1 3 := Classical.byContradiction (fun t => c8 h h6 t)
  have h8 : ¬ p true 0 5 := fun t => c10284 h t h7
  have h9 : ¬ p true 2 5 := fun t => c113 h _x25 h2 h7 _x31 t h4
  have h10 : ¬ p true 5 6 := fun t => c557 h _x25 h2 h7 _x31 t h3
  have h11 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h8)
  have h12 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h9)
  have h13 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h10)
  have h14 : ¬ p false 3 6 := fun t => c770 h _x11 h0 h12 h5 _x16 t
  have h15 : ¬ p false 0 4 := fun t => c440 h t _x2 h0 _x11 h13 h5
  have h16 : ¬ p false 2 3 := fun t => c742 h _x11 h0 t _x16 h5 h13
  have h17 : p false 1 4 := Classical.byContradiction (fun t => c1630 h h1 h6 h16 h14 h15 t _x13 _x20)
  have h18 : ¬ p false 3 5 := fun t => c74 h h11 _x2 h0 h17 _x16 t
  have h19 : ¬ p false 0 6 := fun t => c454 h t _x2 h12 h5 h17 _x11
  exact c6727 h h18 h19 h7
theorem c18489 (_x36 : p true 2 6) (_x40 : ¬ p true 4 5) (_x42 : ¬ p true 5 6) (_x28 : ¬ p true 1 2) (_x35 : ¬ p true 2 5) (_x27 : p true 0 6) (_x29 : p true 1 3) (_x37 : p true 3 4) (_x24 : p true 0 3) (_x25 : p true 0 4) (_x34 : p true 2 4) : False := by
  have h0 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h1 : ¬ p true 1 4 := fun t => c231 h _x27 _x24 _x29 t _x34 _x36
  have h2 : ¬ p true 1 6 := fun t => c233 h _x25 _x24 _x29 t _x36 _x34
  have h3 : ¬ p true 0 1 := fun t => c159 h _x27 t _x29 _x37 _x34 _x36
  exact c1349 h h3 _x28 h1 h2 h0 _x35 _x40 _x42
theorem c18490 (_x29 : p true 1 3) (_x25 : p true 0 4) (_x11 : p false 1 6) (_x20 : ¬ p false 4 6) (_x13 : ¬ p false 2 4) (_x2 : p false 0 2) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 3 4 := fun t => c18488 h t _x25 _x11 _x20 _x13 _x2 _x31
  have h2 : p true 3 4 := Classical.byContradiction (fun t => c16 h h1 t)
  have h3 : ¬ p false 0 3 := fun t => c18483 h t _x25 _x11 _x20 _x13 _x2 _x31
  have h4 : p true 0 3 := Classical.byContradiction (fun t => c3 h h3 t)
  have h5 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h6 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h7 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h8 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h9 : p true 0 6 := Classical.byContradiction (fun t => c11931 h h3 t _x29)
  have h10 : ¬ p true 2 5 := fun t => c113 h _x25 h4 _x29 _x31 t h6
  have h11 : ¬ p true 1 2 := fun t => c227 h h9 h4 _x29 t h6 h5
  have h12 : ¬ p true 5 6 := fun t => c557 h _x25 h4 _x29 _x31 t h5
  have h13 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h8)
  have h14 : ¬ p true 4 5 := fun t => c555 h h9 h4 _x29 _x31 t h5
  have h15 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h12)
  have h16 : ¬ p false 0 4 := fun t => c440 h t _x2 h0 _x11 h15 h7
  have h17 : ¬ p true 2 6 := fun t => c18489 h t h14 h12 h11 h10 h9 _x29 h2 h4 _x25 h6
  have h18 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h17)
  have h19 : ¬ p false 1 4 := fun t => c458 h h13 _x2 h18 _x11 t h7
  have h20 : p true 1 4 := Classical.byContradiction (fun t => c9 h h19 t)
  have h21 : p false 3 5 := Classical.byContradiction (fun t => c13058 h h19 _x13 _x29 t)
  have h22 : ¬ p true 3 5 := fun t => c571 h h9 h4 t _x31 h20 h5
  have h23 : ¬ p false 3 6 := fun t => c318 h h13 _x2 h0 _x11 t h21
  have h24 : p true 3 6 := Classical.byContradiction (fun t => c18 h h23 t)
  have h25 : ¬ p false 0 1 := fun t => c6750 h h13 h3 _x11 h16 h23 _x20 h18 t _x2 h7 h21
  have h26 : ¬ p true 0 2 := fun t => c211 h h9 t h6 h20 _x29 h24
  have h27 : p true 0 1 := Classical.byContradiction (fun t => c1 h h25 t)
  exact c16701 h h26 h20 h12 h22 h2 h14 h5 h4 h9 h24 _x29 h27
theorem c18491 (_x15 : p false 2 6) (_x21 : p false 5 6) (_x5 : p false 0 5) (_x8 : p false 1 3) (_x3 : ¬ p false 0 3) (_x11 : p false 1 6) (_x20 : ¬ p false 4 6) (_x13 : ¬ p false 2 4) (_x2 : p false 0 2) (_x19 : p false 4 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 3 6 := fun t => c312 h _x5 _x2 h0 _x8 t _x21
  have h2 : ¬ p false 2 3 := fun t => c324 h _x5 _x2 t _x8 _x11 _x21
  have h3 : ¬ p false 0 4 := fun t => c440 h t _x2 h0 _x11 _x21 _x19
  have h4 : ¬ p false 1 4 := fun t => c458 h _x5 _x2 _x15 _x11 t _x19
  have h5 : ¬ p false 3 5 := fun t => c338 h _x5 _x2 _x15 _x11 _x8 t
  exact c1620 h _x3 h2 h5 h1 h3 h4 _x13 _x20
theorem c18492 (_x30 : p true 1 4) (_x27 : p true 0 6) (_x39 : p true 3 6) (_x33 : p true 2 3) (_x42 : ¬ p true 5 6) (_x35 : ¬ p true 2 5) (_x26 : ¬ p true 0 5) (_x29 : ¬ p true 1 3) (_x24 : p true 0 3) (_x25 : p true 0 4) (_x41 : p true 4 6) (_x34 : p true 2 4) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p true 3 5 := fun t => c571 h _x27 _x24 t _x31 _x30 _x41
  have h1 : ¬ p true 0 1 := fun t => c167 h _x27 t _x30 _x34 _x33 _x39
  have h2 : ¬ p true 1 6 := fun t => c239 h _x27 _x24 _x33 _x34 _x30 t
  have h3 : ¬ p true 1 2 := fun t => c251 h _x27 _x25 _x30 t _x33 _x39
  exact c1355 h h1 h3 _x29 h2 _x26 _x35 h0 _x42
theorem c18493 (_x22 : ¬ p true 0 1) (_x30 : ¬ p true 1 4) (_x27 : p true 0 6) (_x36 : p true 2 6) (_x33 : p true 2 3) (_x42 : ¬ p true 5 6) (_x35 : ¬ p true 2 5) (_x26 : ¬ p true 0 5) (_x29 : ¬ p true 1 3) (_x37 : p true 3 4) (_x24 : p true 0 3) (_x25 : p true 0 4) (_x34 : p true 2 4) (_x31 : p true 1 5) : False := by
  have h0 : p true 1 6 := Classical.byContradiction (fun t => c14749 h _x33 _x35 _x29 t _x27 _x36 _x22 _x42 _x34 _x24 _x30 _x37)
  have h1 : ¬ p true 1 2 := fun t => c14747 h _x31 _x35 _x27 _x36 _x22 _x42 _x34 _x25 _x24 _x30 _x37 _x29 t
  have h2 : ¬ p true 4 5 := fun t => c861 h h0 _x31 t _x37 _x33 _x36
  exact c1359 h _x22 h1 _x29 _x30 _x26 _x35 h2 _x42
theorem c18494 (_x27 : p true 0 6) (_x36 : p true 2 6) (_x39 : p true 3 6) (_x33 : p true 2 3) (_x42 : ¬ p true 5 6) (_x35 : ¬ p true 2 5) (_x26 : ¬ p true 0 5) (_x29 : ¬ p true 1 3) (_x37 : p true 3 4) (_x24 : p true 0 3) (_x25 : p true 0 4) (_x41 : p true 4 6) (_x34 : p true 2 4) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p true 1 4 := fun t => c18492 h t _x27 _x39 _x33 _x42 _x35 _x26 _x29 _x24 _x25 _x41 _x34 _x31
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c18493 h t h0 _x27 _x36 _x33 _x42 _x35 _x26 _x29 _x37 _x24 _x25 _x34 _x31)
  have h2 : ¬ p true 4 5 := fun t => c411 h _x27 h1 _x31 t _x34 _x36
  have h3 : ¬ p true 3 5 := fun t => c291 h _x27 h1 _x31 t _x33 _x36
  have h4 : ¬ p true 1 6 := fun t => c181 h _x24 h1 t _x36 _x34 _x37
  have h5 : ¬ p true 1 2 := fun t => c153 h _x24 h1 t _x36 _x41 _x37
  exact c1337 h h5 _x29 h0 h4 _x35 h3 h2 _x42
theorem c18495 (_x42 : ¬ p true 5 6) (_x35 : ¬ p true 2 5) (_x26 : ¬ p true 0 5) (_x25 : p true 0 4) (_x11 : p false 1 6) (_x20 : ¬ p false 4 6) (_x13 : ¬ p false 2 4) (_x2 : p false 0 2) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h3 : ¬ p true 1 3 := fun t => c18490 h t _x25 _x11 _x20 _x13 _x2 _x31
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h3)
  have h5 : ¬ p false 3 4 := fun t => c18488 h t _x25 _x11 _x20 _x13 _x2 _x31
  have h6 : p true 3 4 := Classical.byContradiction (fun t => c16 h h5 t)
  have h7 : ¬ p false 0 3 := fun t => c18483 h t _x25 _x11 _x20 _x13 _x2 _x31
  have h8 : p true 0 3 := Classical.byContradiction (fun t => c3 h h7 t)
  have h9 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h10 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h11 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h12 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h13 : ¬ p false 0 4 := fun t => c440 h t _x2 h0 _x11 h12 h11
  have h14 : ¬ p false 2 3 := fun t => c324 h h2 _x2 t h4 _x11 h12
  have h15 : ¬ p false 3 6 := fun t => c312 h h2 _x2 h0 h4 t h12
  have h16 : p true 2 3 := Classical.byContradiction (fun t => c12 h h14 t)
  have h17 : p true 3 6 := Classical.byContradiction (fun t => c18 h h15 t)
  have h18 : ¬ p false 2 6 := fun t => c18491 h t h12 h2 h4 h7 _x11 _x20 _x13 _x2 h11
  have h19 : p true 2 6 := Classical.byContradiction (fun t => c15 h h18 t)
  have h20 : ¬ p true 0 6 := fun t => c18494 h t h19 h17 h16 _x42 _x35 _x26 h3 h6 h8 _x25 h9 h10 _x31
  have h21 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h20)
  have h22 : ¬ p false 1 4 := fun t => c430 h h21 _x2 h0 t h11 h12
  have h23 : ¬ p false 3 5 := fun t => c334 h h21 _x2 h1 t h4 _x11
  exact c1620 h h7 h14 h23 h15 h13 h22 _x13 _x20
theorem c18496 (_x6 : p false 0 6) (_x12 : ¬ p false 2 3) (_x14 : p false 2 5) (_x5 : p false 0 5) (_x8 : p false 1 3) (_x3 : ¬ p false 0 3) (_x11 : p false 1 6) (_x20 : ¬ p false 4 6) (_x13 : ¬ p false 2 4) (_x2 : p false 0 2) (_x19 : p false 4 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 0 4 := fun t => c484 h _x6 t _x19 _x14 h0 _x11
  have h2 : ¬ p false 1 4 := fun t => c454 h _x6 _x2 _x14 _x19 t _x11
  have h3 : ¬ p false 3 5 := fun t => c334 h _x6 _x2 _x14 t _x8 _x11
  have h4 : ¬ p false 3 6 := fun t => c374 h _x6 _x5 _x14 h0 _x8 t
  exact c1620 h _x3 _x12 h3 h4 h1 h2 _x13 _x20
theorem c18497 (_x12 : ¬ p false 2 3) (_x35 : ¬ p true 2 5) (_x26 : ¬ p true 0 5) (_x25 : p true 0 4) (_x11 : p false 1 6) (_x20 : ¬ p false 4 6) (_x13 : ¬ p false 2 4) (_x2 : p false 0 2) (_x31 : p true 1 5) : False := by
  have h0 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h1 : ¬ p false 3 4 := fun t => c18488 h t _x25 _x11 _x20 _x13 _x2 _x31
  have h2 : p true 3 4 := Classical.byContradiction (fun t => c16 h h1 t)
  have h3 : ¬ p false 0 3 := fun t => c18483 h t _x25 _x11 _x20 _x13 _x2 _x31
  have h4 : p true 0 3 := Classical.byContradiction (fun t => c3 h h3 t)
  have h5 : p true 5 6 := Classical.byContradiction (fun t => c18495 h t _x35 _x26 _x25 _x11 _x20 _x13 _x2 _x31)
  have h6 : ¬ p true 0 1 := fun t => c537 h h4 t _x31 h5 h0 h2
  have h7 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h8 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h9 : ¬ p true 1 3 := fun t => c18490 h t _x25 _x11 _x20 _x13 _x2 _x31
  have h10 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h9)
  have h11 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h12 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h13 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h14 : ¬ p true 1 2 := fun t => c745 h _x31 t h13 h2 h0 h5
  have h15 : ¬ p false 0 6 := fun t => c18496 h t _x12 h7 h8 h10 h3 _x11 _x20 _x13 _x2 h12
  have h16 : p true 0 6 := Classical.byContradiction (fun t => c6 h h15 t)
  have h17 : ¬ p true 1 4 := fun t => c563 h h16 h4 h2 t _x31 h5
  have h18 : ¬ p true 4 5 := fun t => c671 h h16 h4 h13 h11 t h5
  have h19 : ¬ p true 3 5 := fun t => c707 h h16 _x25 h11 h13 t h5
  exact c1361 h h6 h14 h9 h17 _x26 _x35 h19 h18
theorem c18498 (_x35 : ¬ p true 2 5) (_x26 : ¬ p true 0 5) (_x25 : p true 0 4) (_x11 : p false 1 6) (_x20 : ¬ p false 4 6) (_x13 : ¬ p false 2 4) (_x2 : p false 0 2) (_x31 : p true 1 5) : False := by
  have h0 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h1 : ¬ p true 1 3 := fun t => c18490 h t _x25 _x11 _x20 _x13 _x2 _x31
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h1)
  have h3 : ¬ p false 3 4 := fun t => c18488 h t _x25 _x11 _x20 _x13 _x2 _x31
  have h4 : p true 3 4 := Classical.byContradiction (fun t => c16 h h3 t)
  have h5 : ¬ p false 0 3 := fun t => c18483 h t _x25 _x11 _x20 _x13 _x2 _x31
  have h6 : p true 0 3 := Classical.byContradiction (fun t => c3 h h5 t)
  have h7 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h8 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h9 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h10 : p true 5 6 := Classical.byContradiction (fun t => c18495 h t _x35 _x26 _x25 _x11 _x20 _x13 _x2 _x31)
  have h11 : ¬ p true 0 1 := fun t => c537 h h6 t _x31 h10 h7 h4
  have h12 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h11)
  have h13 : p false 2 3 := Classical.byContradiction (fun t => c18497 h t _x35 _x26 _x25 _x11 _x20 _x13 _x2 _x31)
  have h14 : ¬ p false 1 4 := fun t => c82 h h0 _x2 h13 h2 t h8
  have h15 : ¬ p false 3 6 := fun t => c302 h h0 h12 _x11 t h13 h9
  have h16 : p true 1 4 := Classical.byContradiction (fun t => c9 h h14 t)
  have h17 : p true 3 6 := Classical.byContradiction (fun t => c18 h h15 t)
  exact c585 h _x25 h6 h17 h10 _x31 h16
theorem c18499 (_x12 : p false 2 3) (_x26 : ¬ p true 0 5) (_x25 : p true 0 4) (_x11 : p false 1 6) (_x20 : ¬ p false 4 6) (_x13 : ¬ p false 2 4) (_x2 : p false 0 2) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 0 3 := fun t => c18483 h t _x25 _x11 _x20 _x13 _x2 _x31
  have h2 : p true 0 3 := Classical.byContradiction (fun t => c3 h h1 t)
  have h3 : ¬ p false 3 4 := fun t => c18488 h t _x25 _x11 _x20 _x13 _x2 _x31
  have h4 : p true 3 4 := Classical.byContradiction (fun t => c16 h h3 t)
  have h5 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h6 : p true 2 5 := Classical.byContradiction (fun t => c18498 h t _x26 _x25 _x11 _x20 _x13 _x2 _x31)
  have h7 : ¬ p true 0 1 := fun t => c61 h h2 t _x31 h6 h5 h4
  have h8 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h7)
  have h9 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h10 : ¬ p true 1 3 := fun t => c18490 h t _x25 _x11 _x20 _x13 _x2 _x31
  have h11 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h10)
  have h12 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h13 : ¬ p false 1 4 := fun t => c82 h h9 _x2 _x12 h11 t h12
  have h14 : ¬ p false 5 6 := fun t => c324 h h9 _x2 _x12 h11 _x11 t
  have h15 : p true 1 4 := Classical.byContradiction (fun t => c9 h h13 t)
  have h16 : p true 5 6 := Classical.byContradiction (fun t => c21 h h14 t)
  have h17 : ¬ p true 3 6 := fun t => c585 h _x25 h2 t h16 _x31 h15
  have h18 : ¬ p true 0 6 := fun t => c563 h t h2 h4 h15 _x31 h16
  have h19 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h17)
  have h20 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h18)
  have h21 : ¬ p false 3 5 := fun t => c318 h h9 _x2 h0 _x11 h19 t
  have h22 : ¬ p false 2 5 := fun t => c302 h h9 h8 _x11 h19 _x12 t
  have h23 : ¬ p false 1 5 := fun t => c370 h h20 h9 t h0 _x12 h19
  exact c1762 h h13 _x13 h3 _x20 h23 h22 h21 h14
theorem c18500 (_x26 : ¬ p true 0 5) (_x25 : p true 0 4) (_x11 : p false 1 6) (_x20 : ¬ p false 4 6) (_x13 : ¬ p false 2 4) (_x2 : p false 0 2) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p true 1 3 := fun t => c18490 h t _x25 _x11 _x20 _x13 _x2 _x31
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h1)
  have h3 : ¬ p false 3 4 := fun t => c18488 h t _x25 _x11 _x20 _x13 _x2 _x31
  have h4 : p true 3 4 := Classical.byContradiction (fun t => c16 h h3 t)
  have h5 : ¬ p false 0 3 := fun t => c18483 h t _x25 _x11 _x20 _x13 _x2 _x31
  have h6 : p true 0 3 := Classical.byContradiction (fun t => c3 h h5 t)
  have h7 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h8 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h9 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h10 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h11 : p true 2 5 := Classical.byContradiction (fun t => c18498 h t _x26 _x25 _x11 _x20 _x13 _x2 _x31)
  have h12 : ¬ p true 0 1 := fun t => c61 h h6 t _x31 h11 h8 h4
  have h13 : ¬ p false 2 3 := fun t => c18499 h t _x26 _x25 _x11 _x20 _x13 _x2 _x31
  have h14 : p true 2 3 := Classical.byContradiction (fun t => c12 h h13 t)
  have h15 : ¬ p true 1 4 := fun t => c121 h _x25 h6 h14 h11 _x31 t
  have h16 : ¬ p true 5 6 := fun t => c677 h _x25 h6 h14 h11 t h7
  have h17 : ¬ p true 1 6 := fun t => c851 h t _x31 h11 h14 h4 h7
  have h18 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h15)
  have h19 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h16)
  have h20 : ¬ p false 2 6 := fun t => c458 h h10 _x2 t _x11 h18 h9
  have h21 : ¬ p false 3 6 := fun t => c312 h h10 _x2 h0 h2 t h19
  have h22 : p true 2 6 := Classical.byContradiction (fun t => c15 h h20 t)
  have h23 : p true 3 6 := Classical.byContradiction (fun t => c18 h h21 t)
  exact c14421 h h11 h12 h17 h23 h15 _x25 h8 _x26 h7 h6 h22 h1
theorem c18501 (_x33 : p true 2 3) (_x26 : p true 0 5) (_x29 : ¬ p true 1 3) (_x37 : p true 3 4) (_x24 : p true 0 3) (_x41 : p true 4 6) (_x34 : p true 2 4) (_x2 : p false 0 2) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p true 1 2 := fun t => c125 h _x26 _x24 _x37 _x34 t _x31
  have h2 : ¬ p true 1 6 := fun t => c569 h _x26 _x24 _x37 _x41 t _x31
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h4 : ¬ p true 1 4 := fun t => c119 h _x26 _x24 _x33 _x34 t _x31
  have h5 : ¬ p true 5 6 := fun t => c673 h _x26 _x24 _x33 _x34 _x41 t
  have h6 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h4)
  have h7 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h5)
  have h8 : ¬ p false 0 6 := fun t => c430 h t _x2 h0 h6 h3 h7
  have h9 : p true 0 6 := Classical.byContradiction (fun t => c6 h h8 t)
  have h10 : ¬ p true 2 5 := fun t => c731 h h9 _x26 t _x33 _x37 _x41
  have h11 : ¬ p true 3 5 := fun t => c735 h h9 _x26 t _x33 _x34 _x41
  have h12 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h11)
  have h13 : p true 4 5 := Classical.byContradiction (fun t => c1337 h h1 _x29 h4 h2 h10 h11 t h5)
  have h14 : ¬ p true 2 6 := fun t => c741 h h9 _x26 h13 _x37 _x33 t
  have h15 : ¬ p true 3 6 := fun t => c739 h h9 _x26 h13 _x34 _x33 t
  have h16 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h14)
  have h17 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h15)
  exact c780 h h6 h0 h16 h17 h12 h3
theorem c18502 (_x30 : ¬ p true 1 4) (_x42 : ¬ p true 5 6) (_x12 : p false 2 3) (_x28 : ¬ p true 1 2) (_x32 : ¬ p true 1 6) (_x26 : p true 0 5) (_x29 : ¬ p true 1 3) (_x37 : p true 3 4) (_x24 : p true 0 3) (_x34 : p true 2 4) (_x2 : p false 0 2) (_x19 : p false 4 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h4 : ¬ p false 2 6 := fun t => c800 h h3 h2 _x12 t h1 _x19
  have h5 : ¬ p false 3 6 := fun t => c752 h h3 h0 _x12 t h1 _x19
  have h6 : ¬ p false 0 6 := fun t => c430 h t _x2 h0 h3 _x19 h1
  have h7 : p true 2 6 := Classical.byContradiction (fun t => c15 h h4 t)
  have h8 : p true 3 6 := Classical.byContradiction (fun t => c18 h h5 t)
  have h9 : p true 0 6 := Classical.byContradiction (fun t => c6 h h6 t)
  exact c16740 h _x26 _x42 _x30 _x32 _x24 _x28 _x34 _x37 h7 h8 _x29 h9
theorem c18504 (_x27 : ¬ p true 0 6) (_x30 : p true 1 4) (_x5 : ¬ p false 0 5) (_x4 : ¬ p false 0 4) (_x42 : ¬ p true 5 6) (_x33 : ¬ p true 2 3) (_x26 : p true 0 5) (_x8 : p false 1 3) (_x16 : ¬ p false 3 4) (_x24 : p true 0 3) (_x20 : ¬ p false 4 6) (_x34 : p true 2 4) (_x2 : p false 0 2) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h3 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h4 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h5 : ¬ p true 3 6 := fun t => c583 h _x26 _x24 t h4 _x30 _x31
  have h6 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h5)
  have h7 : ¬ p false 1 4 := fun t => c752 h t h0 h3 h6 h1 h2
  have h8 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h9 : ¬ p true 1 2 := fun t => c125 h _x26 _x24 h8 _x34 t _x31
  have h10 : ¬ p true 1 6 := fun t => c569 h _x26 _x24 h8 h4 t _x31
  have h11 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h12 : p false 2 5 := Classical.byContradiction (fun t => c18012 h h1 h7 _x16 _x20 h3 _x5 _x4 h11 t _x2 _x8)
  have h13 : ¬ p false 3 5 := fun t => c310 h h11 _x2 h0 _x8 t h1
  have h14 : ¬ p false 0 1 := fun t => c274 h h11 t _x8 h3 h12 h1
  have h15 : p true 3 5 := Classical.byContradiction (fun t => c17 h h13 t)
  have h16 : p true 0 1 := Classical.byContradiction (fun t => c1 h h14 t)
  have h17 : ¬ p true 0 2 := fun t => c65 h t h16 _x31 h15 h8 _x34
  have h18 : ¬ p true 2 5 := fun t => c61 h _x24 h16 _x31 t _x34 h8
  exact c7292 h _x27 _x33 _x26 h10 _x24 _x42 _x31 h18 h17 h9 _x30
theorem c18505 (_x42 : ¬ p true 5 6) (_x25 : p true 0 4) (_x11 : p false 1 6) (_x20 : ¬ p false 4 6) (_x13 : ¬ p false 2 4) (_x2 : p false 0 2) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h2 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h3 : ¬ p false 0 3 := fun t => c18483 h t _x25 _x11 _x20 _x13 _x2 _x31
  have h4 : p true 0 3 := Classical.byContradiction (fun t => c3 h h3 t)
  have h5 : ¬ p false 3 4 := fun t => c18488 h t _x25 _x11 _x20 _x13 _x2 _x31
  have h6 : p true 3 4 := Classical.byContradiction (fun t => c16 h h5 t)
  have h7 : ¬ p true 1 3 := fun t => c18490 h t _x25 _x11 _x20 _x13 _x2 _x31
  have h8 : p true 0 5 := Classical.byContradiction (fun t => c18500 h t _x25 _x11 _x20 _x13 _x2 _x31)
  have h9 : ¬ p true 2 3 := fun t => c18501 h t h8 h7 h6 h4 h2 h1 _x2 _x31
  have h10 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h9)
  have h11 : ¬ p true 1 2 := fun t => c125 h h8 h4 h6 h1 t _x31
  have h12 : ¬ p true 1 6 := fun t => c569 h h8 h4 h6 h2 t _x31
  have h13 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h7)
  have h14 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h15 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h16 : ¬ p false 0 4 := fun t => c440 h t _x2 h0 _x11 h15 h14
  have h17 : ¬ p false 0 5 := fun t => c324 h t _x2 h10 h13 _x11 h15
  have h18 : p true 1 4 := Classical.byContradiction (fun t => c18502 h t _x42 h10 h11 h12 h8 h7 h6 h4 h1 _x2 h14)
  have h19 : ¬ p true 3 6 := fun t => c583 h h8 h4 t h2 h18 _x31
  have h20 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h19)
  have h21 : ¬ p false 1 4 := fun t => c752 h t h0 h10 h20 h15 h14
  have h22 : p true 0 6 := Classical.byContradiction (fun t => c18504 h t h18 h17 h16 _x42 h9 h8 h13 h5 h4 _x20 h1 _x2 _x31)
  have h23 : ¬ p true 3 5 := fun t => c571 h h22 h4 t _x31 h18 h2
  have h24 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h23)
  have h25 : ¬ p false 0 6 := fun t => c310 h t _x2 h0 h13 h24 h15
  have h26 : ¬ p false 0 1 := fun t => c308 h _x2 t _x11 h15 h24 h10
  exact c1020 h h26 h3 h17 h25 h21 _x13 h5 _x20
theorem c18506 (_x21 : p false 5 6) (_x9 : ¬ p false 1 4) (_x14 : ¬ p false 2 5) (_x6 : p false 0 6) (_x12 : p false 2 3) (_x8 : p false 1 3) (_x16 : ¬ p false 3 4) (_x11 : p false 1 6) (_x20 : ¬ p false 4 6) (_x2 : p false 0 2) (_x19 : p false 4 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 0 4 := fun t => c440 h t _x2 h0 _x11 _x21 _x19
  have h2 : ¬ p false 0 5 := fun t => c324 h t _x2 _x12 _x8 _x11 _x21
  exact c18012 h _x21 _x9 _x16 _x20 _x12 h2 h1 _x6 _x14 _x2 _x8
theorem c18507 (_x9 : ¬ p false 1 4) (_x14 : ¬ p false 2 5) (_x6 : p false 0 6) (_x18 : p false 3 6) (_x15 : p false 2 6) (_x12 : p false 2 3) (_x8 : p false 1 3) (_x16 : ¬ p false 3 4) (_x11 : p false 1 6) (_x20 : ¬ p false 4 6) (_x13 : ¬ p false 2 4) (_x2 : p false 0 2) (_x19 : p false 4 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 5 6 := fun t => c18506 h t _x9 _x14 _x6 _x12 _x8 _x16 _x11 _x20 _x2 _x19
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c17993 h t _x13 _x9 _x18 h1 _x20 _x16 _x6 _x14 _x2)
  have h3 : ¬ p false 3 5 := fun t => c318 h h2 _x2 h0 _x11 _x18 t
  have h4 : ¬ p false 1 5 := fun t => c342 h h2 _x2 _x15 _x18 _x8 t
  exact c1762 h _x9 _x13 _x16 _x20 h4 _x14 h3 h1
theorem c18508 (_x30 : p true 1 4) (_x25 : p true 0 4) (_x11 : p false 1 6) (_x20 : ¬ p false 4 6) (_x13 : ¬ p false 2 4) (_x2 : p false 0 2) (_x31 : p true 1 5) : False := by
  have h0 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h1 : ¬ p false 3 4 := fun t => c18488 h t _x25 _x11 _x20 _x13 _x2 _x31
  have h2 : p true 3 4 := Classical.byContradiction (fun t => c16 h h1 t)
  have h3 : ¬ p false 0 3 := fun t => c18483 h t _x25 _x11 _x20 _x13 _x2 _x31
  have h4 : p true 0 3 := Classical.byContradiction (fun t => c3 h h3 t)
  have h5 : p true 5 6 := Classical.byContradiction (fun t => c18505 h t _x25 _x11 _x20 _x13 _x2 _x31)
  have h6 : ¬ p true 0 1 := fun t => c537 h h4 t _x31 h5 h0 h2
  have h7 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h6)
  have h8 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h9 : p true 0 5 := Classical.byContradiction (fun t => c18500 h t _x25 _x11 _x20 _x13 _x2 _x31)
  have h10 : ¬ p true 2 6 := fun t => c685 h h9 h4 h2 h8 t h5
  have h11 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h10)
  have h12 : ¬ p true 1 3 := fun t => c18490 h t _x25 _x11 _x20 _x13 _x2 _x31
  have h13 : ¬ p true 2 3 := fun t => c18501 h t h9 h12 h2 h4 h0 h8 _x2 _x31
  have h14 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h13)
  have h15 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h12)
  have h16 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h17 : ¬ p true 3 6 := fun t => c583 h h9 h4 t h0 _x30 _x31
  have h18 : ¬ p true 0 6 := fun t => c563 h t h4 h2 _x30 _x31 h5
  have h19 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h17)
  have h20 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h18)
  have h21 : ¬ p false 2 5 := fun t => c17796 h h14 h19 h20 _x20 h7 t _x2 h15 h11
  have h22 : p false 1 4 := Classical.byContradiction (fun t => c18507 h t h21 h20 h19 h11 h14 h15 h1 _x11 _x20 _x13 _x2 h16)
  have h23 : ¬ p false 0 5 := fun t => c82 h t _x2 h14 h15 h22 h16
  have h24 : ¬ p false 5 6 := fun t => c800 h h22 h15 h14 h11 t h16
  have h25 : ¬ p false 0 4 := fun t => c252 h h20 t h22 h15 h14 h11
  have h26 : ¬ p false 3 5 := fun t => c844 h _x11 h22 h16 t h14 h11
  have h27 : ¬ p false 1 5 := fun t => c12541 h h11 h22 h2 h14 h25 _x2 t h7 _x20 h15 h20
  exact c1769 h h25 _x13 h1 _x20 h23 h27 h26 h24
theorem c18509 (_x25 : p true 0 4) (_x11 : p false 1 6) (_x20 : ¬ p false 4 6) (_x13 : ¬ p false 2 4) (_x2 : p false 0 2) (_x31 : p true 1 5) : False := by
  have h0 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h3 : ¬ p false 0 3 := fun t => c18483 h t _x25 _x11 _x20 _x13 _x2 _x31
  have h4 : p true 0 3 := Classical.byContradiction (fun t => c3 h h3 t)
  have h5 : ¬ p false 3 4 := fun t => c18488 h t _x25 _x11 _x20 _x13 _x2 _x31
  have h6 : p true 3 4 := Classical.byContradiction (fun t => c16 h h5 t)
  have h7 : ¬ p true 1 3 := fun t => c18490 h t _x25 _x11 _x20 _x13 _x2 _x31
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h7)
  have h9 : p true 0 5 := Classical.byContradiction (fun t => c18500 h t _x25 _x11 _x20 _x13 _x2 _x31)
  have h10 : ¬ p true 2 3 := fun t => c18501 h t h9 h7 h6 h4 h0 h1 _x2 _x31
  have h11 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h10)
  have h12 : p true 5 6 := Classical.byContradiction (fun t => c18505 h t _x25 _x11 _x20 _x13 _x2 _x31)
  have h13 : ¬ p true 2 6 := fun t => c685 h h9 h4 h6 h1 t h12
  have h14 : ¬ p true 0 1 := fun t => c537 h h4 t _x31 h12 h0 h6
  have h15 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h13)
  have h16 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h14)
  have h17 : ¬ p true 1 4 := fun t => c18508 h t _x25 _x11 _x20 _x13 _x2 _x31
  have h18 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h17)
  have h19 : ¬ p false 0 5 := fun t => c82 h t _x2 h11 h8 h18 h2
  have h20 : ¬ p false 5 6 := fun t => c800 h h18 h8 h11 h15 t h2
  have h21 : ¬ p false 3 5 := fun t => c844 h _x11 h18 h2 t h11 h15
  have h22 : p true 3 5 := Classical.byContradiction (fun t => c17 h h21 t)
  have h23 : ¬ p true 0 2 := fun t => c645 h h4 t h1 h0 h12 h22
  have h24 : ¬ p true 0 6 := fun t => c17804 h h1 t h12 h14 h4 _x25 h0 h22 h23 h7 h13 _x31
  have h25 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h24)
  have h26 : ¬ p false 0 4 := fun t => c252 h h25 t h18 h8 h11 h15
  have h27 : ¬ p false 1 5 := fun t => c12541 h h15 h18 h6 h11 h26 _x2 t h16 _x20 h8 h25
  exact c17653 h _x13 _x20 h27 h25 h20 h11 h5 h21 h19 h8 h15
theorem c18510 (_x27 : ¬ p true 0 6) (_x17 : ¬ p false 3 5) (_x12 : p false 2 3) (_x24 : p true 0 3) (_x4 : p false 0 4) (_x11 : p false 1 6) (_x20 : ¬ p false 4 6) (_x13 : ¬ p false 2 4) (_x2 : p false 0 2) (_x19 : p false 4 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 5 6 := fun t => c440 h _x4 _x2 h0 _x11 t _x19
  have h2 : p true 5 6 := Classical.byContradiction (fun t => c21 h h1 t)
  have h3 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h5 : ¬ p true 1 3 := fun t => c11418 h _x17 _x27 t
  have h6 : ¬ p false 3 4 := fun t => c260 h h4 _x4 t _x12 h0 _x11
  have h7 : ¬ p false 2 5 := fun t => c484 h h4 _x4 _x19 t h0 _x11
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h5)
  have h9 : p true 3 4 := Classical.byContradiction (fun t => c16 h h6 t)
  have h10 : ¬ p false 1 5 := fun t => c84 h _x4 _x2 _x12 h8 t _x19
  have h11 : p false 1 4 := Classical.byContradiction (fun t => c1762 h t _x13 h6 _x20 h10 h7 _x17 h1)
  have h12 : ¬ p false 0 5 := fun t => c82 h t _x2 _x12 h8 h11 _x19
  have h13 : ¬ p false 2 6 := fun t => c252 h h4 _x4 h11 h8 _x12 t
  have h14 : p true 0 5 := Classical.byContradiction (fun t => c5 h h12 t)
  have h15 : p true 2 6 := Classical.byContradiction (fun t => c15 h h13 t)
  exact c685 h h14 _x24 h9 h3 h15 h2
end A5.SevenCert
