import A5SevenCircS06
namespace A5.SevenCirc
variable {p:P} (h:Bad p)
include h
theorem c1344 (_x11 : ¬ p 1 6) (_x10 : ¬ p 1 5) (_x19 : ¬ p 4 5) (_x16 : ¬ p 3 4) (_x12 : ¬ p 2 3) (_x15 : ¬ p 2 6) : False := by
  exact (h.ban6 1 5 4 3 2 6 (by decide)).2 _x11 _x10 _x19 _x16 _x12 _x15
theorem c1379 (_x3 : p 0 3) (_x1 : p 0 1) (_x7 : p 1 2) (_x14 : p 2 5) (_x21 : p 5 6) (_x20 : p 4 6) (_x16 : p 3 4) : False := by
  exact (h.ban7 0 1 2 5 6 4 3 (by decide)).1 _x3 _x1 _x7 _x14 _x21 _x20 _x16
theorem c1391 (_x3 : p 0 3) (_x1 : p 0 1) (_x7 : p 1 2) (_x15 : p 2 6) (_x21 : p 5 6) (_x19 : p 4 5) (_x16 : p 3 4) : False := by
  exact (h.ban7 0 1 2 6 5 4 3 (by decide)).1 _x3 _x1 _x7 _x15 _x21 _x19 _x16
theorem c1425 (_x4 : p 0 4) (_x1 : p 0 1) (_x8 : p 1 3) (_x17 : p 3 5) (_x21 : p 5 6) (_x15 : p 2 6) (_x13 : p 2 4) : False := by
  exact (h.ban7 0 1 3 5 6 2 4 (by decide)).1 _x4 _x1 _x8 _x17 _x21 _x15 _x13
theorem c1527 (_x3 : p 0 3) (_x1 : p 0 1) (_x10 : p 1 5) (_x21 : p 5 6) (_x15 : p 2 6) (_x13 : p 2 4) (_x16 : p 3 4) : False := by
  exact (h.ban7 0 1 5 6 2 4 3 (by decide)).1 _x3 _x1 _x10 _x21 _x15 _x13 _x16
theorem c1532 (_x2 : ¬ p 0 2) (_x1 : ¬ p 0 1) (_x10 : ¬ p 1 5) (_x21 : ¬ p 5 6) (_x18 : ¬ p 3 6) (_x16 : ¬ p 3 4) (_x13 : ¬ p 2 4) : False := by
  exact (h.ban7 0 1 5 6 3 4 2 (by decide)).2 _x2 _x1 _x10 _x21 _x18 _x16 _x13
theorem c1547 (_x3 : p 0 3) (_x1 : p 0 1) (_x11 : p 1 6) (_x15 : p 2 6) (_x14 : p 2 5) (_x19 : p 4 5) (_x16 : p 3 4) : False := by
  exact (h.ban7 0 1 6 2 5 4 3 (by decide)).1 _x3 _x1 _x11 _x15 _x14 _x19 _x16
theorem c1631 (_x3 : p 0 3) (_x2 : p 0 2) (_x7 : p 1 2) (_x11 : p 1 6) (_x21 : p 5 6) (_x19 : p 4 5) (_x16 : p 3 4) : False := by
  exact (h.ban7 0 2 1 6 5 4 3 (by decide)).1 _x3 _x2 _x7 _x11 _x21 _x19 _x16
theorem c1682 (_x6 : ¬ p 0 6) (_x2 : ¬ p 0 2) (_x13 : ¬ p 2 4) (_x16 : ¬ p 3 4) (_x8 : ¬ p 1 3) (_x10 : ¬ p 1 5) (_x21 : ¬ p 5 6) : False := by
  exact (h.ban7 0 2 4 3 1 5 6 (by decide)).2 _x6 _x2 _x13 _x16 _x8 _x10 _x21
theorem c1751 (_x3 : p 0 3) (_x2 : p 0 2) (_x15 : p 2 6) (_x11 : p 1 6) (_x10 : p 1 5) (_x19 : p 4 5) (_x16 : p 3 4) : False := by
  exact (h.ban7 0 2 6 1 5 4 3 (by decide)).1 _x3 _x2 _x15 _x11 _x10 _x19 _x16
theorem c1770 (_x4 : ¬ p 0 4) (_x2 : ¬ p 0 2) (_x15 : ¬ p 2 6) (_x21 : ¬ p 5 6) (_x10 : ¬ p 1 5) (_x8 : ¬ p 1 3) (_x16 : ¬ p 3 4) : False := by
  exact (h.ban7 0 2 6 5 1 3 4 (by decide)).2 _x4 _x2 _x15 _x21 _x10 _x8 _x16
theorem c1797 (_x6 : p 0 6) (_x3 : p 0 3) (_x8 : p 1 3) (_x10 : p 1 5) (_x14 : p 2 5) (_x13 : p 2 4) (_x20 : p 4 6) : False := by
  exact (h.ban7 0 3 1 5 2 4 6 (by decide)).1 _x6 _x3 _x8 _x10 _x14 _x13 _x20
theorem c1832 (_x5 : ¬ p 0 5) (_x3 : ¬ p 0 3) (_x12 : ¬ p 2 3) (_x13 : ¬ p 2 4) (_x20 : ¬ p 4 6) (_x11 : ¬ p 1 6) (_x10 : ¬ p 1 5) : False := by
  exact (h.ban7 0 3 2 4 6 1 5 (by decide)).2 _x5 _x3 _x12 _x13 _x20 _x11 _x10
theorem c1865 (_x6 : p 0 6) (_x3 : p 0 3) (_x16 : p 3 4) (_x19 : p 4 5) (_x10 : p 1 5) (_x7 : p 1 2) (_x15 : p 2 6) : False := by
  exact (h.ban7 0 3 4 5 1 2 6 (by decide)).1 _x6 _x3 _x16 _x19 _x10 _x7 _x15
theorem c1868 (_x6 : ¬ p 0 6) (_x3 : ¬ p 0 3) (_x16 : ¬ p 3 4) (_x19 : ¬ p 4 5) (_x14 : ¬ p 2 5) (_x7 : ¬ p 1 2) (_x11 : ¬ p 1 6) : False := by
  exact (h.ban7 0 3 4 5 2 1 6 (by decide)).2 _x6 _x3 _x16 _x19 _x14 _x7 _x11
theorem c1918 (_x4 : ¬ p 0 4) (_x3 : ¬ p 0 3) (_x18 : ¬ p 3 6) (_x21 : ¬ p 5 6) (_x10 : ¬ p 1 5) (_x7 : ¬ p 1 2) (_x13 : ¬ p 2 4) : False := by
  exact (h.ban7 0 3 6 5 1 2 4 (by decide)).2 _x4 _x3 _x18 _x21 _x10 _x7 _x13
theorem c1999 (_x6 : p 0 6) (_x4 : p 0 4) (_x19 : p 4 5) (_x14 : p 2 5) (_x12 : p 2 3) (_x8 : p 1 3) (_x11 : p 1 6) : False := by
  exact (h.ban7 0 4 5 2 3 1 6 (by decide)).1 _x6 _x4 _x19 _x14 _x12 _x8 _x11
theorem c2003 (_x6 : p 0 6) (_x4 : p 0 4) (_x19 : p 4 5) (_x17 : p 3 5) (_x12 : p 2 3) (_x7 : p 1 2) (_x11 : p 1 6) : False := by
  exact (h.ban7 0 4 5 3 2 1 6 (by decide)).1 _x6 _x4 _x19 _x17 _x12 _x7 _x11
theorem c2012 (_x5 : ¬ p 0 5) (_x4 : ¬ p 0 4) (_x20 : ¬ p 4 6) (_x15 : ¬ p 2 6) (_x12 : ¬ p 2 3) (_x8 : ¬ p 1 3) (_x10 : ¬ p 1 5) : False := by
  exact (h.ban7 0 4 6 2 3 1 5 (by decide)).2 _x5 _x4 _x20 _x15 _x12 _x8 _x10
theorem c2065 (_x6 : p 0 6) (_x10 : ¬ p 1 5) (_x9 : ¬ p 1 4) (_x12 : ¬ p 2 3) (_x14 : ¬ p 2 5) (_x16 : p 3 4) (_x17 : p 3 5) (_x18 : p 3 6) (_x19 : p 4 5) (_x21 : p 5 6) : False := by
  have h0 : ¬ p 0 4 := fun t => c353 h _x6 t _x19 _x17 _x18
  have h1 : ¬ p 0 3 := fun t => c337 h _x6 t _x16 _x19 _x21
  exact c604 h h0 h1 _x12 _x14 _x10 _x9
theorem c2066 (_x4 : ¬ p 0 4) (_x10 : ¬ p 1 5) (_x9 : ¬ p 1 4) (_x12 : ¬ p 2 3) (_x14 : ¬ p 2 5) (_x15 : p 2 6) (_x16 : p 3 4) (_x20 : p 4 6) : False := by
  have h0 : p 0 2 := Classical.byContradiction (fun t => c92 h _x4 t _x14 _x10 _x9)
  have h1 : p 0 3 := Classical.byContradiction (fun t => c604 h _x4 t _x12 _x14 _x10 _x9)
  exact c275 h h1 h0 _x15 _x20 _x16
theorem c2067 (_x11 : p 1 6) (_x15 : p 2 6) (_x16 : p 3 4) (_x17 : p 3 5) (_x18 : p 3 6) (_x19 : p 4 5) (_x20 : p 4 6) (_x21 : p 5 6) : False := by
  have h0 : ¬ p 2 3 := fun t => c481 h _x15 t _x16 _x19 _x21
  have h1 : ¬ p 2 5 := fun t => c501 h _x15 t _x17 _x16 _x20
  have h2 : ¬ p 1 3 := fun t => c457 h _x11 t _x16 _x19 _x21
  have h3 : ¬ p 1 4 := fun t => c469 h _x11 t _x16 _x17 _x21
  have h4 : ¬ p 1 5 := fun t => c477 h _x11 t _x17 _x16 _x20
  have h5 : p 0 4 := Classical.byContradiction (fun t => c2066 h t h4 h3 h0 h1 _x15 _x16 _x20)
  have h6 : ¬ p 0 1 := fun t => c227 h h5 t _x11 _x21 _x19
  have h7 : ¬ p 0 5 := fun t => c355 h t h5 _x20 _x18 _x17
  exact c30 h h7 h6 h2 h0 h1
theorem c2068 (_x9 : ¬ p 1 4) (_x10 : ¬ p 1 5) (_x15 : p 2 6) (_x16 : p 3 4) (_x17 : p 3 5) (_x18 : p 3 6) (_x19 : p 4 5) (_x20 : p 4 6) (_x21 : p 5 6) : False := by
  have h0 : ¬ p 1 6 := fun t => c2067 h t _x15 _x16 _x17 _x18 _x19 _x20 _x21
  have h1 : ¬ p 2 3 := fun t => c481 h _x15 t _x16 _x19 _x21
  have h2 : ¬ p 2 5 := fun t => c501 h _x15 t _x17 _x16 _x20
  have h3 : ¬ p 2 4 := fun t => c493 h _x15 t _x16 _x17 _x21
  have h4 : ¬ p 0 6 := fun t => c2065 h t _x10 _x9 h1 h2 _x16 _x17 _x18 _x19 _x21
  have h5 : p 0 4 := Classical.byContradiction (fun t => c2066 h t _x10 _x9 h1 h2 _x15 _x16 _x20)
  have h6 : p 0 2 := Classical.byContradiction (fun t => c114 h h4 t h3 _x9 h0)
  exact c323 h h5 h6 _x15 _x21 _x19
theorem c2069 (_x4 : p 0 4) (_x8 : ¬ p 1 3) (_x10 : ¬ p 1 5) (_x12 : ¬ p 2 3) (_x15 : p 2 6) (_x17 : p 3 5) (_x18 : p 3 6) (_x19 : p 4 5) (_x20 : p 4 6) (_x21 : p 5 6) : False := by
  have h0 : ¬ p 0 2 := fun t => c323 h _x4 t _x15 _x21 _x19
  have h1 : ¬ p 0 5 := fun t => c355 h t _x4 _x20 _x18 _x17
  exact c42 h h1 h0 _x12 _x8 _x10
theorem c2070 (_x10 : ¬ p 1 5) (_x15 : p 2 6) (_x16 : p 3 4) (_x17 : p 3 5) (_x18 : p 3 6) (_x19 : p 4 5) (_x20 : p 4 6) (_x21 : p 5 6) : False := by
  have h0 : ¬ p 2 3 := fun t => c481 h _x15 t _x16 _x19 _x21
  have h1 : ¬ p 2 5 := fun t => c501 h _x15 t _x17 _x16 _x20
  have h2 : ¬ p 2 4 := fun t => c493 h _x15 t _x16 _x17 _x21
  have h3 : p 1 4 := Classical.byContradiction (fun t => c2068 h t _x10 _x15 _x16 _x17 _x18 _x19 _x20 _x21)
  have h4 : ¬ p 1 3 := fun t => c463 h h3 t _x17 _x21 _x20
  have h5 : ¬ p 0 4 := fun t => c2069 h t h4 _x10 h0 _x15 _x17 _x18 _x19 _x20 _x21
  have h6 : p 0 1 := Classical.byContradiction (fun t => c82 h h5 t _x10 h1 h2)
  have h7 : p 0 3 := Classical.byContradiction (fun t => c596 h h5 t h4 _x10 h1 h2)
  exact c175 h h7 h6 h3 _x20 _x18
theorem c2071 (_x4 : ¬ p 0 4) (_x8 : ¬ p 1 3) (_x7 : ¬ p 1 2) (_x10 : p 1 5) (_x12 : ¬ p 2 3) (_x13 : ¬ p 2 4) (_x18 : p 3 6) (_x21 : p 5 6) : False := by
  have h0 : p 0 1 := Classical.byContradiction (fun t => c6 h _x4 t _x8 _x12 _x13)
  have h1 : p 0 3 := Classical.byContradiction (fun t => c22 h _x4 t _x8 _x7 _x13)
  exact c199 h h1 h0 _x10 _x21 _x18
theorem c2072 (_x15 : p 2 6) (_x16 : p 3 4) (_x17 : p 3 5) (_x18 : p 3 6) (_x19 : p 4 5) (_x20 : p 4 6) (_x21 : p 5 6) : False := by
  have h0 : ¬ p 2 4 := fun t => c493 h _x15 t _x16 _x17 _x21
  have h1 : ¬ p 2 5 := fun t => c501 h _x15 t _x17 _x16 _x20
  have h2 : ¬ p 2 3 := fun t => c481 h _x15 t _x16 _x19 _x21
  have h3 : p 1 5 := Classical.byContradiction (fun t => c2070 h t _x15 _x16 _x17 _x18 _x19 _x20 _x21)
  have h4 : ¬ p 1 2 := fun t => c417 h h3 t _x15 _x18 _x17
  have h5 : ¬ p 1 3 := fun t => c459 h h3 t _x16 _x20 _x21
  have h6 : p 0 4 := Classical.byContradiction (fun t => c2071 h t h5 h4 h3 h2 h0 _x18 _x21)
  have h7 : ¬ p 0 1 := fun t => c223 h h6 t h3 _x21 _x20
  have h8 : ¬ p 0 5 := fun t => c355 h t h6 _x20 _x18 _x17
  exact c30 h h8 h7 h5 h2 h1
theorem c2073 (_x4 : p 0 4) (_x11 : ¬ p 1 6) (_x10 : p 1 5) (_x12 : ¬ p 2 3) (_x15 : ¬ p 2 6) (_x17 : p 3 5) (_x20 : p 4 6) (_x21 : p 5 6) : False := by
  have h0 : ¬ p 0 1 := fun t => c223 h _x4 t _x10 _x21 _x20
  have h1 : ¬ p 0 3 := fun t => c343 h _x4 t _x17 _x21 _x20
  exact c58 h h1 h0 _x11 _x15 _x12
theorem c2074 (_x10 : p 1 5) (_x12 : ¬ p 2 3) (_x16 : p 3 4) (_x17 : p 3 5) (_x18 : p 3 6) (_x19 : p 4 5) (_x20 : p 4 6) (_x21 : p 5 6) : False := by
  have h0 : ¬ p 2 6 := fun t => c2072 h t _x16 _x17 _x18 _x19 _x20 _x21
  have h1 : ¬ p 1 3 := fun t => c459 h _x10 t _x16 _x20 _x21
  have h2 : ¬ p 1 4 := fun t => c471 h _x10 t _x16 _x18 _x21
  have h3 : ¬ p 1 6 := fun t => c477 h t _x10 _x17 _x16 _x20
  have h4 : ¬ p 0 4 := fun t => c2073 h t h3 _x10 _x12 h0 _x17 _x20 _x21
  have h5 : p 0 3 := Classical.byContradiction (fun t => c724 h h4 t _x12 h0 h3 h2)
  have h6 : p 0 6 := Classical.byContradiction (fun t => c736 h t h4 h2 h1 _x12 h0)
  exact c341 h h6 h5 _x17 _x19 _x20
theorem c2075 (_x3 : p 0 3) (_x4 : ¬ p 0 4) (_x10 : ¬ p 1 5) (_x12 : ¬ p 2 3) (_x15 : ¬ p 2 6) (_x17 : p 3 5) (_x18 : p 3 6) (_x19 : p 4 5) (_x20 : p 4 6) (_x21 : p 5 6) : False := by
  have h0 : ¬ p 0 5 := fun t => c345 h t _x3 _x18 _x20 _x19
  have h1 : ¬ p 0 6 := fun t => c341 h t _x3 _x17 _x19 _x20
  have h2 : p 1 2 := Classical.byContradiction (fun t => c142 h h1 h0 _x10 t _x15)
  have h3 : p 1 3 := Classical.byContradiction (fun t => c856 h h1 h0 _x10 t _x12 _x15)
  have h4 : ¬ p 2 5 := fun t => c415 h h3 h2 t _x21 _x18
  have h5 : ¬ p 1 4 := fun t => c467 h t h3 _x18 _x21 _x19
  have h6 : ¬ p 1 6 := fun t => c461 h t h3 _x17 _x19 _x20
  exact c956 h h0 _x4 h5 h6 _x15 h4
theorem c2076 (_x11 : ¬ p 1 6) (_x3 : ¬ p 0 3) (_x4 : ¬ p 0 4) (_x10 : ¬ p 1 5) (_x12 : ¬ p 2 3) (_x15 : ¬ p 2 6) (_x20 : p 4 6) (_x21 : p 5 6) : False := by
  have h0 : p 0 5 := Classical.byContradiction (fun t => c844 h t _x3 _x12 _x15 _x11 _x10)
  have h1 : p 1 4 := Classical.byContradiction (fun t => c724 h _x4 _x3 _x12 _x15 _x11 t)
  have h2 : p 0 1 := Classical.byContradiction (fun t => c58 h _x3 t _x11 _x15 _x12)
  exact c219 h h0 h2 h1 _x20 _x21
theorem c2077 (_x4 : ¬ p 0 4) (_x12 : ¬ p 2 3) (_x16 : p 3 4) (_x17 : p 3 5) (_x18 : p 3 6) (_x19 : p 4 5) (_x20 : p 4 6) (_x21 : p 5 6) : False := by
  have h0 : ¬ p 1 5 := fun t => c2074 h t _x12 _x16 _x17 _x18 _x19 _x20 _x21
  have h1 : ¬ p 2 6 := fun t => c2072 h t _x16 _x17 _x18 _x19 _x20 _x21
  have h2 : ¬ p 0 3 := fun t => c2075 h t _x4 h0 _x12 h1 _x17 _x18 _x19 _x20 _x21
  have h3 : p 1 6 := Classical.byContradiction (fun t => c2076 h t h2 _x4 h0 _x12 h1 _x20 _x21)
  have h4 : ¬ p 1 3 := fun t => c457 h h3 t _x16 _x19 _x21
  have h5 : ¬ p 1 4 := fun t => c469 h h3 t _x16 _x17 _x21
  have h6 : p 0 2 := Classical.byContradiction (fun t => c18 h _x4 t _x12 h4 h5)
  have h7 : p 0 6 := Classical.byContradiction (fun t => c736 h t _x4 h5 h4 _x12 h1)
  have h8 : p 2 5 := Classical.byContradiction (fun t => c604 h _x4 h2 _x12 t h0 h5)
  exact c317 h h7 h6 h8 _x19 _x20
theorem c2078 (_x12 : ¬ p 2 3) (_x16 : p 3 4) (_x17 : p 3 5) (_x18 : p 3 6) (_x19 : p 4 5) (_x20 : p 4 6) (_x21 : p 5 6) : False := by
  have h0 : ¬ p 2 6 := fun t => c2072 h t _x16 _x17 _x18 _x19 _x20 _x21
  have h1 : ¬ p 1 5 := fun t => c2074 h t _x12 _x16 _x17 _x18 _x19 _x20 _x21
  have h2 : p 0 4 := Classical.byContradiction (fun t => c2077 h t _x12 _x16 _x17 _x18 _x19 _x20 _x21)
  have h3 : ¬ p 0 3 := fun t => c343 h h2 t _x17 _x21 _x20
  have h4 : ¬ p 0 6 := fun t => c353 h t h2 _x19 _x17 _x18
  have h5 : ¬ p 0 5 := fun t => c355 h t h2 _x20 _x18 _x17
  have h6 : p 1 6 := Classical.byContradiction (fun t => c844 h h5 h3 _x12 h0 t h1)
  have h7 : p 1 3 := Classical.byContradiction (fun t => c856 h h4 h5 h1 t _x12 h0)
  exact c457 h h6 h7 _x16 _x19 _x21
theorem c2079 (_x4 : p 0 4) (_x10 : ¬ p 1 5) (_x13 : ¬ p 2 4) (_x12 : p 2 3) (_x15 : ¬ p 2 6) (_x17 : p 3 5) (_x18 : p 3 6) (_x19 : p 4 5) (_x20 : p 4 6) : False := by
  have h0 : ¬ p 0 2 := fun t => c267 h _x4 t _x12 _x18 _x20
  have h1 : ¬ p 0 6 := fun t => c353 h t _x4 _x19 _x17 _x18
  have h2 : ¬ p 0 5 := fun t => c355 h t _x4 _x20 _x18 _x17
  have h3 : p 1 4 := Classical.byContradiction (fun t => c90 h h2 h0 _x13 t _x10)
  have h4 : p 1 2 := Classical.byContradiction (fun t => c142 h h1 h2 _x10 t _x15)
  exact c363 h h3 h4 _x12 _x17 _x19
theorem c2080 (_x6 : ¬ p 0 6) (_x4 : ¬ p 0 4) (_x10 : ¬ p 1 5) (_x13 : ¬ p 2 4) (_x14 : ¬ p 2 5) (_x15 : ¬ p 2 6) (_x16 : p 3 4) (_x17 : p 3 5) (_x21 : p 5 6) : False := by
  have h0 : p 1 6 := Classical.byContradiction (fun t => c962 h _x6 _x4 _x13 _x14 _x10 t)
  have h1 : p 1 4 := Classical.byContradiction (fun t => c954 h _x6 _x4 t _x10 _x14 _x15)
  exact c469 h h0 h1 _x16 _x17 _x21
theorem c2081 (_x10 : ¬ p 1 5) (_x16 : p 3 4) (_x17 : p 3 5) (_x18 : p 3 6) (_x19 : p 4 5) (_x20 : p 4 6) (_x21 : p 5 6) : False := by
  have h0 : p 2 3 := Classical.byContradiction (fun t => c2078 h t _x16 _x17 _x18 _x19 _x20 _x21)
  have h1 : ¬ p 2 4 := fun t => c487 h t h0 _x17 _x21 _x20
  have h2 : ¬ p 2 5 := fun t => c483 h t h0 _x16 _x20 _x21
  have h3 : ¬ p 2 6 := fun t => c2072 h t _x16 _x17 _x18 _x19 _x20 _x21
  have h4 : ¬ p 0 4 := fun t => c2079 h t _x10 h1 h0 h3 _x17 _x18 _x19 _x20
  have h5 : p 0 1 := Classical.byContradiction (fun t => c82 h h4 t _x10 h2 h1)
  have h6 : p 0 6 := Classical.byContradiction (fun t => c2080 h t h4 _x10 h1 h2 h3 _x16 _x17 _x21)
  have h7 : ¬ p 0 5 := fun t => c359 h h6 t _x19 _x16 _x18
  have h8 : ¬ p 1 4 := fun t => c217 h h6 h5 t _x19 _x21
  have h9 : ¬ p 1 2 := fun t => c49 h h6 h5 t h0 _x18
  exact c94 h h7 h4 h8 h9 h2
theorem c2082 (_x4 : ¬ p 0 4) (_x11 : ¬ p 1 6) (_x8 : ¬ p 1 3) (_x7 : ¬ p 1 2) (_x10 : p 1 5) (_x13 : ¬ p 2 4) (_x15 : ¬ p 2 6) (_x18 : p 3 6) (_x21 : p 5 6) : False := by
  have h0 : p 0 1 := Classical.byContradiction (fun t => c106 h _x4 t _x11 _x15 _x13)
  have h1 : p 0 3 := Classical.byContradiction (fun t => c22 h _x4 t _x8 _x7 _x13)
  exact c199 h h1 h0 _x10 _x21 _x18
theorem c2083 (_x16 : p 3 4) (_x17 : p 3 5) (_x21 : p 5 6) (_x18 : p 3 6) (_x19 : p 4 5) (_x20 : p 4 6) : False := by
  have h0 : ¬ p 2 6 := fun t => c2072 h t _x16 _x17 _x18 _x19 _x20 _x21
  have h1 : p 2 3 := Classical.byContradiction (fun t => c2078 h t _x16 _x17 _x18 _x19 _x20 _x21)
  have h2 : ¬ p 2 5 := fun t => c483 h t h1 _x16 _x20 _x21
  have h3 : ¬ p 2 4 := fun t => c487 h t h1 _x17 _x21 _x20
  have h4 : p 1 5 := Classical.byContradiction (fun t => c2081 h t _x16 _x17 _x18 _x19 _x20 _x21)
  have h5 : ¬ p 1 2 := fun t => c361 h h4 t h1 _x16 _x19
  have h6 : ¬ p 1 3 := fun t => c459 h h4 t _x16 _x20 _x21
  have h7 : ¬ p 1 6 := fun t => c477 h t h4 _x17 _x16 _x20
  have h8 : p 0 4 := Classical.byContradiction (fun t => c2082 h t h7 h6 h5 h4 h3 h0 _x18 _x21)
  have h9 : ¬ p 0 1 := fun t => c223 h h8 t h4 _x21 _x20
  have h10 : ¬ p 0 5 := fun t => c355 h t h8 _x20 _x18 _x17
  exact c130 h h10 h9 h7 h0 h2
theorem c2084 (_x4 : p 0 4) (_x10 : p 1 5) (_x13 : ¬ p 2 4) (_x15 : ¬ p 2 6) (_x17 : p 3 5) (_x18 : p 3 6) (_x19 : p 4 5) (_x20 : p 4 6) (_x21 : p 5 6) : False := by
  have h0 : ¬ p 1 4 := fun t => c475 h _x10 t _x20 _x18 _x17
  have h1 : ¬ p 0 1 := fun t => c223 h _x4 t _x10 _x21 _x20
  have h2 : ¬ p 0 6 := fun t => c353 h t _x4 _x19 _x17 _x18
  exact c102 h h2 h1 h0 _x13 _x15
theorem c2085 (_x10 : p 1 5) (_x12 : p 2 3) (_x15 : ¬ p 2 6) (_x17 : p 3 5) (_x18 : p 3 6) (_x19 : p 4 5) (_x20 : p 4 6) (_x21 : p 5 6) : False := by
  have h0 : ¬ p 2 5 := fun t => c489 h t _x12 _x18 _x20 _x19
  have h1 : ¬ p 2 4 := fun t => c487 h t _x12 _x17 _x21 _x20
  have h2 : ¬ p 1 2 := fun t => c411 h _x10 t _x12 _x18 _x21
  have h3 : ¬ p 1 3 := fun t => c465 h _x10 t _x18 _x20 _x19
  have h4 : ¬ p 1 4 := fun t => c475 h _x10 t _x20 _x18 _x17
  have h5 : ¬ p 0 4 := fun t => c2084 h t _x10 h1 _x15 _x17 _x18 _x19 _x20 _x21
  have h6 : p 0 5 := Classical.byContradiction (fun t => c94 h t h5 h4 h2 h0)
  have h7 : p 0 3 := Classical.byContradiction (fun t => c22 h h5 t h3 h2 h1)
  exact c345 h h6 h7 _x18 _x20 _x19
theorem c2086 (_x12 : p 2 3) (_x15 : ¬ p 2 6) (_x17 : p 3 5) (_x18 : p 3 6) (_x19 : p 4 5) (_x20 : p 4 6) (_x21 : p 5 6) : False := by
  have h0 : ¬ p 3 4 := fun t => c2083 h t _x17 _x21 _x18 _x19 _x20
  have h1 : ¬ p 2 4 := fun t => c487 h t _x12 _x17 _x21 _x20
  have h2 : ¬ p 2 5 := fun t => c489 h t _x12 _x18 _x20 _x19
  have h3 : ¬ p 1 5 := fun t => c2085 h t _x12 _x15 _x17 _x18 _x19 _x20 _x21
  have h4 : p 1 3 := Classical.byContradiction (fun t => c378 h h3 t h0 h1 h2)
  have h5 : ¬ p 0 4 := fun t => c2079 h t h3 h1 _x12 _x15 _x17 _x18 _x19 _x20
  have h6 : ¬ p 1 4 := fun t => c467 h t h4 _x18 _x21 _x19
  have h7 : p 0 1 := Classical.byContradiction (fun t => c82 h h5 t h3 h2 h1)
  have h8 : p 0 6 := Classical.byContradiction (fun t => c954 h t h5 h6 h3 h2 _x15)
  exact c193 h h8 h7 h4 _x17 _x21
theorem c2087 (_x4 : ¬ p 0 4) (_x10 : ¬ p 1 5) (_x15 : ¬ p 2 6) (_x17 : p 3 5) (_x18 : p 3 6) (_x19 : p 4 5) (_x20 : p 4 6) (_x21 : p 5 6) : False := by
  have h0 : ¬ p 2 3 := fun t => c2086 h t _x15 _x17 _x18 _x19 _x20 _x21
  have h1 : ¬ p 3 4 := fun t => c2083 h t _x17 _x21 _x18 _x19 _x20
  have h2 : ¬ p 0 3 := fun t => c2075 h t _x4 _x10 h0 _x15 _x17 _x18 _x19 _x20 _x21
  have h3 : p 1 6 := Classical.byContradiction (fun t => c2076 h t h2 _x4 _x10 h0 _x15 _x20 _x21)
  have h4 : ¬ p 1 3 := fun t => c461 h h3 t _x17 _x19 _x20
  have h5 : ¬ p 1 4 := fun t => c473 h h3 t _x19 _x17 _x18
  have h6 : p 0 5 := Classical.byContradiction (fun t => c168 h t _x4 h1 h4 _x10)
  have h7 : p 0 2 := Classical.byContradiction (fun t => c18 h _x4 t h0 h4 h5)
  have h8 : p 1 2 := Classical.byContradiction (fun t => c24 h _x4 h2 h0 t h5)
  exact c135 h h6 h7 h8 h3 _x21
theorem c2088 (_x10 : ¬ p 1 5) (_x15 : ¬ p 2 6) (_x17 : p 3 5) (_x18 : p 3 6) (_x19 : p 4 5) (_x20 : p 4 6) (_x21 : p 5 6) : False := by
  have h0 : ¬ p 2 3 := fun t => c2086 h t _x15 _x17 _x18 _x19 _x20 _x21
  have h1 : ¬ p 3 4 := fun t => c2083 h t _x17 _x21 _x18 _x19 _x20
  have h2 : p 0 4 := Classical.byContradiction (fun t => c2087 h t _x10 _x15 _x17 _x18 _x19 _x20 _x21)
  have h3 : ¬ p 0 3 := fun t => c343 h h2 t _x17 _x21 _x20
  have h4 : ¬ p 0 6 := fun t => c353 h t h2 _x19 _x17 _x18
  have h5 : ¬ p 0 5 := fun t => c355 h t h2 _x20 _x18 _x17
  have h6 : p 2 4 := Classical.byContradiction (fun t => c282 h h4 h3 h1 t _x15)
  have h7 : p 1 2 := Classical.byContradiction (fun t => c48 h h5 h3 h0 t _x10)
  have h8 : p 1 3 := Classical.byContradiction (fun t => c856 h h4 h5 _x10 t h0 _x15)
  exact c367 h h8 h7 h6 _x19 _x17
theorem c2089 (_x4 : p 0 4) (_x15 : ¬ p 2 6) (_x17 : p 3 5) (_x18 : p 3 6) (_x19 : p 4 5) (_x20 : p 4 6) (_x21 : p 5 6) : False := by
  have h0 : p 1 5 := Classical.byContradiction (fun t => c2088 h t _x15 _x17 _x18 _x19 _x20 _x21)
  have h1 : ¬ p 1 3 := fun t => c465 h h0 t _x18 _x20 _x19
  have h2 : ¬ p 2 3 := fun t => c2086 h t _x15 _x17 _x18 _x19 _x20 _x21
  have h3 : ¬ p 0 1 := fun t => c223 h _x4 t h0 _x21 _x20
  have h4 : ¬ p 0 6 := fun t => c353 h t _x4 _x19 _x17 _x18
  exact c54 h h4 h3 h1 h2 _x15
theorem c2090 (_x15 : ¬ p 2 6) (_x17 : p 3 5) (_x18 : p 3 6) (_x19 : p 4 5) (_x20 : p 4 6) (_x21 : p 5 6) : False := by
  have h0 : ¬ p 3 4 := fun t => c2083 h t _x17 _x21 _x18 _x19 _x20
  have h1 : ¬ p 2 3 := fun t => c2086 h t _x15 _x17 _x18 _x19 _x20 _x21
  have h2 : p 1 5 := Classical.byContradiction (fun t => c2088 h t _x15 _x17 _x18 _x19 _x20 _x21)
  have h3 : ¬ p 1 3 := fun t => c465 h h2 t _x18 _x20 _x19
  have h4 : ¬ p 1 4 := fun t => c475 h h2 t _x20 _x18 _x17
  have h5 : p 1 6 := Classical.byContradiction (fun t => c408 h t h4 h0 h1 _x15)
  have h6 : ¬ p 0 4 := fun t => c2089 h t _x15 _x17 _x18 _x19 _x20 _x21
  have h7 : p 0 6 := Classical.byContradiction (fun t => c288 h t h6 h0 h1 _x15)
  have h8 : p 0 2 := Classical.byContradiction (fun t => c18 h h6 t h1 h3 h4)
  have h9 : ¬ p 0 1 := fun t => c221 h h7 t h2 _x19 _x20
  have h10 : ¬ p 2 4 := fun t => c929 h h7 h8 t _x19 h2 h5
  exact c6 h h6 h9 h3 h1 h10
theorem c2091 (_x10 : p 1 5) (_x17 : p 3 5) (_x18 : p 3 6) (_x19 : p 4 5) (_x20 : p 4 6) (_x21 : p 5 6) : False := by
  have h0 : p 2 6 := Classical.byContradiction (fun t => c2090 h t _x17 _x18 _x19 _x20 _x21)
  have h1 : ¬ p 2 3 := fun t => c485 h h0 t _x17 _x19 _x20
  have h2 : ¬ p 2 4 := fun t => c497 h h0 t _x19 _x17 _x18
  have h3 : ¬ p 1 2 := fun t => c417 h _x10 t h0 _x18 _x17
  have h4 : ¬ p 1 3 := fun t => c465 h _x10 t _x18 _x20 _x19
  have h5 : ¬ p 1 4 := fun t => c475 h _x10 t _x20 _x18 _x17
  have h6 : p 0 4 := Classical.byContradiction (fun t => c2071 h t h4 h3 _x10 h1 h2 _x18 _x21)
  have h7 : ¬ p 0 1 := fun t => c223 h h6 t _x10 _x21 _x20
  have h8 : ¬ p 0 3 := fun t => c343 h h6 t _x17 _x21 _x20
  exact c10 h h8 h7 h5 h2 h1
theorem c2092 (_x4 : p 0 4) (_x17 : p 3 5) (_x18 : p 3 6) (_x19 : p 4 5) (_x20 : p 4 6) (_x21 : p 5 6) : False := by
  have h0 : ¬ p 1 5 := fun t => c2091 h t _x17 _x18 _x19 _x20 _x21
  have h1 : p 2 6 := Classical.byContradiction (fun t => c2090 h t _x17 _x18 _x19 _x20 _x21)
  have h2 : ¬ p 2 3 := fun t => c485 h h1 t _x17 _x19 _x20
  have h3 : ¬ p 2 4 := fun t => c497 h h1 t _x19 _x17 _x18
  have h4 : ¬ p 3 4 := fun t => c2083 h t _x17 _x21 _x18 _x19 _x20
  have h5 : ¬ p 0 3 := fun t => c343 h _x4 t _x17 _x21 _x20
  have h6 : ¬ p 0 5 := fun t => c355 h t _x4 _x20 _x18 _x17
  have h7 : p 1 3 := Classical.byContradiction (fun t => c2069 h _x4 t h0 h2 h1 _x17 _x18 _x19 _x20 _x21)
  have h8 : p 2 5 := Classical.byContradiction (fun t => c258 h h6 h5 h4 h3 t)
  have h9 : p 1 2 := Classical.byContradiction (fun t => c608 h h6 h5 h4 h3 t h0)
  exact c415 h h7 h9 h8 _x21 _x18
theorem c2093 (_x8 : p 1 3) (_x17 : p 3 5) (_x18 : p 3 6) (_x19 : p 4 5) (_x20 : p 4 6) (_x21 : p 5 6) : False := by
  have h0 : ¬ p 0 4 := fun t => c2092 h t _x17 _x18 _x19 _x20 _x21
  have h1 : ¬ p 1 5 := fun t => c2091 h t _x17 _x18 _x19 _x20 _x21
  have h2 : p 2 6 := Classical.byContradiction (fun t => c2090 h t _x17 _x18 _x19 _x20 _x21)
  have h3 : ¬ p 2 3 := fun t => c485 h h2 t _x17 _x19 _x20
  have h4 : ¬ p 2 4 := fun t => c497 h h2 t _x19 _x17 _x18
  have h5 : ¬ p 1 2 := fun t => c419 h _x8 t h2 _x21 _x17
  have h6 : ¬ p 1 4 := fun t => c467 h t _x8 _x18 _x21 _x19
  have h7 : p 0 5 := Classical.byContradiction (fun t => c96 h t h0 h4 h5 h1)
  have h8 : p 0 3 := Classical.byContradiction (fun t => c24 h h0 t h3 h5 h6)
  exact c345 h h7 h8 _x18 _x20 _x19
theorem c2094 (_x17 : p 3 5) (_x18 : p 3 6) (_x21 : p 5 6) (_x20 : p 4 6) (_x19 : p 4 5) : False := by
  have h0 : ¬ p 3 4 := fun t => c2083 h t _x17 _x21 _x18 _x19 _x20
  have h1 : p 2 6 := Classical.byContradiction (fun t => c2090 h t _x17 _x18 _x19 _x20 _x21)
  have h2 : ¬ p 2 4 := fun t => c497 h h1 t _x19 _x17 _x18
  have h3 : ¬ p 2 3 := fun t => c485 h h1 t _x17 _x19 _x20
  have h4 : ¬ p 1 5 := fun t => c2091 h t _x17 _x18 _x19 _x20 _x21
  have h5 : ¬ p 0 4 := fun t => c2092 h t _x17 _x18 _x19 _x20 _x21
  have h6 : ¬ p 1 3 := fun t => c2093 h t _x17 _x18 _x19 _x20 _x21
  have h7 : p 0 5 := Classical.byContradiction (fun t => c168 h t h5 h0 h6 h4)
  have h8 : p 0 1 := Classical.byContradiction (fun t => c6 h h5 t h6 h3 h2)
  have h9 : ¬ p 1 4 := fun t => c219 h h7 h8 t _x20 _x21
  have h10 : ¬ p 0 2 := fun t => c321 h h7 t h1 _x20 _x19
  have h11 : ¬ p 0 3 := fun t => c345 h h7 t _x18 _x20 _x19
  have h12 : ¬ p 1 2 := fun t => c123 h h7 h8 t h1 _x21
  exact c16 h h11 h10 h12 h9 h0
theorem c2095 (_x13 : ¬ p 2 4) (_x4 : ¬ p 0 4) (_x10 : ¬ p 1 5) (_x12 : ¬ p 2 3) (_x17 : ¬ p 3 5) (_x20 : p 4 6) (_x21 : p 5 6) : False := by
  have h0 : p 0 1 := Classical.byContradiction (fun t => c546 h _x4 t _x10 _x17 _x12 _x13)
  have h1 : p 1 4 := Classical.byContradiction (fun t => c382 h _x10 t _x13 _x12 _x17)
  have h2 : p 0 5 := Classical.byContradiction (fun t => c262 h t _x4 _x13 _x12 _x17)
  exact c219 h h2 h0 h1 _x20 _x21
theorem c2096 (_x5 : p 0 5) (_x8 : ¬ p 1 3) (_x4 : ¬ p 0 4) (_x10 : ¬ p 1 5) (_x12 : ¬ p 2 3) (_x18 : p 3 6) (_x19 : p 4 5) (_x20 : p 4 6) (_x21 : p 5 6) : False := by
  have h0 : ¬ p 3 5 := fun t => c2094 h t _x18 _x21 _x20 _x19
  have h1 : p 2 4 := Classical.byContradiction (fun t => c2095 h t _x4 _x10 _x12 h0 _x20 _x21)
  have h2 : ¬ p 0 2 := fun t => c315 h _x5 t h1 _x20 _x21
  have h3 : ¬ p 0 3 := fun t => c345 h _x5 t _x18 _x20 _x19
  have h4 : p 0 1 := Classical.byContradiction (fun t => c36 h h2 t _x10 h0 _x12)
  have h5 : p 1 4 := Classical.byContradiction (fun t => c18 h _x4 h2 _x12 _x8 t)
  have h6 : p 2 5 := Classical.byContradiction (fun t => c44 h h3 h2 t _x10 _x8)
  exact c77 h _x5 h4 h5 h1 h6
theorem c2097 (_x8 : ¬ p 1 3) (_x4 : ¬ p 0 4) (_x10 : ¬ p 1 5) (_x12 : ¬ p 2 3) (_x15 : p 2 6) (_x18 : p 3 6) (_x19 : p 4 5) (_x20 : p 4 6) (_x21 : p 5 6) : False := by
  have h0 : ¬ p 3 5 := fun t => c2094 h t _x18 _x21 _x20 _x19
  have h1 : ¬ p 0 5 := fun t => c2096 h t _x8 _x4 _x10 _x12 _x18 _x19 _x20 _x21
  have h2 : p 3 4 := Classical.byContradiction (fun t => c168 h h1 _x4 t _x8 _x10)
  have h3 : p 0 2 := Classical.byContradiction (fun t => c42 h h1 t _x12 _x8 _x10)
  have h4 : p 1 4 := Classical.byContradiction (fun t => c166 h h1 _x4 t _x8 h0)
  have h5 : ¬ p 2 5 := fun t => c503 h _x15 t _x19 h2 _x18
  have h6 : ¬ p 0 3 := fun t => c275 h t h3 _x15 _x20 h2
  have h7 : ¬ p 0 1 := fun t => c103 h h3 t h4 _x20 _x15
  have h8 : ¬ p 1 2 := fun t => c393 h h4 t _x15 _x18 h2
  exact c28 h h6 h7 h8 h5 h0
theorem c2098 (_x4 : ¬ p 0 4) (_x10 : ¬ p 1 5) (_x12 : ¬ p 2 3) (_x15 : p 2 6) (_x18 : p 3 6) (_x19 : p 4 5) (_x20 : p 4 6) (_x21 : p 5 6) : False := by
  have h0 : ¬ p 3 5 := fun t => c2094 h t _x18 _x21 _x20 _x19
  have h1 : p 2 4 := Classical.byContradiction (fun t => c2095 h t _x4 _x10 _x12 h0 _x20 _x21)
  have h2 : p 1 3 := Classical.byContradiction (fun t => c2097 h t _x4 _x10 _x12 _x15 _x18 _x19 _x20 _x21)
  have h3 : ¬ p 1 2 := fun t => c391 h h2 t h1 _x20 _x18
  have h4 : ¬ p 1 4 := fun t => c403 h t h2 _x18 _x15 h1
  have h5 : p 0 3 := Classical.byContradiction (fun t => c24 h _x4 t _x12 h3 h4)
  have h6 : p 0 5 := Classical.byContradiction (fun t => c614 h t _x4 h4 h3 _x12 h0)
  exact c345 h h6 h5 _x18 _x20 _x19
theorem c2099 (_x10 : ¬ p 1 5) (_x12 : ¬ p 2 3) (_x15 : p 2 6) (_x18 : p 3 6) (_x19 : p 4 5) (_x20 : p 4 6) (_x21 : p 5 6) : False := by
  have h0 : ¬ p 3 5 := fun t => c2094 h t _x18 _x21 _x20 _x19
  have h1 : p 0 4 := Classical.byContradiction (fun t => c2098 h t _x10 _x12 _x15 _x18 _x19 _x20 _x21)
  have h2 : ¬ p 0 2 := fun t => c323 h h1 t _x15 _x21 _x19
  have h3 : ¬ p 0 3 := fun t => c347 h h1 t _x18 _x21 _x19
  have h4 : p 0 1 := Classical.byContradiction (fun t => c36 h h2 t _x10 h0 _x12)
  have h5 : p 1 2 := Classical.byContradiction (fun t => c40 h h3 h2 t _x10 h0)
  exact c99 h h1 h4 h5 _x15 _x20
theorem c2100 (_x4 : p 0 4) (_x8 : ¬ p 1 3) (_x10 : p 1 5) (_x12 : ¬ p 2 3) (_x15 : p 2 6) (_x17 : ¬ p 3 5) (_x19 : p 4 5) (_x20 : p 4 6) (_x21 : p 5 6) : False := by
  have h0 : ¬ p 1 2 := fun t => c441 h _x10 t _x15 _x20 _x19
  have h1 : ¬ p 0 1 := fun t => c223 h _x4 t _x10 _x21 _x20
  have h2 : ¬ p 0 2 := fun t => c323 h _x4 t _x15 _x21 _x19
  have h3 : p 0 5 := Classical.byContradiction (fun t => c26 h t h1 h0 _x12 _x17)
  have h4 : p 2 5 := Classical.byContradiction (fun t => c32 h h2 h1 _x8 _x17 t)
  exact c331 h h3 _x4 _x20 _x15 h4
theorem c2101 (_x12 : ¬ p 2 3) (_x15 : p 2 6) (_x18 : p 3 6) (_x19 : p 4 5) (_x20 : p 4 6) (_x21 : p 5 6) : False := by
  have h0 : ¬ p 3 5 := fun t => c2094 h t _x18 _x21 _x20 _x19
  have h1 : p 1 5 := Classical.byContradiction (fun t => c2099 h t _x12 _x15 _x18 _x19 _x20 _x21)
  have h2 : ¬ p 1 2 := fun t => c441 h h1 t _x15 _x20 _x19
  have h3 : ¬ p 1 3 := fun t => c465 h h1 t _x18 _x20 _x19
  have h4 : ¬ p 0 4 := fun t => c2100 h t h3 h1 _x12 _x15 h0 _x19 _x20 _x21
  have h5 : p 2 4 := Classical.byContradiction (fun t => c2071 h h4 h3 h2 h1 _x12 t _x18 _x21)
  have h6 : ¬ p 1 4 := fun t => c447 h h1 t h5 _x15 _x21
  have h7 : p 0 5 := Classical.byContradiction (fun t => c166 h t h4 h6 h3 h0)
  have h8 : p 0 2 := Classical.byContradiction (fun t => c18 h h4 t _x12 h3 h6)
  exact c315 h h7 h8 h5 _x20 _x21
theorem c2102 (_x4 : ¬ p 0 4) (_x8 : ¬ p 1 3) (_x10 : p 1 5) (_x13 : ¬ p 2 4) (_x14 : ¬ p 2 5) (_x16 : ¬ p 3 4) (_x15 : p 2 6) (_x17 : ¬ p 3 5) (_x19 : p 4 5) (_x20 : p 4 6) : False := by
  have h0 : p 0 2 := Classical.byContradiction (fun t => c250 h _x4 t _x14 _x17 _x16)
  have h1 : p 0 1 := Classical.byContradiction (fun t => c526 h _x4 t _x8 _x17 _x14 _x13)
  exact c895 h h0 h1 _x10 _x19 _x20 _x15
theorem c2103 (_x10 : p 1 5) (_x13 : ¬ p 2 4) (_x14 : ¬ p 2 5) (_x12 : p 2 3) (_x15 : p 2 6) (_x17 : ¬ p 3 5) (_x19 : p 4 5) (_x20 : p 4 6) (_x21 : p 5 6) : False := by
  have h0 : ¬ p 3 4 := fun t => c481 h _x15 _x12 t _x19 _x21
  have h1 : ¬ p 1 3 := fun t => c423 h _x10 t _x12 _x15 _x21
  have h2 : p 0 4 := Classical.byContradiction (fun t => c2102 h t h1 _x10 _x13 _x14 h0 _x15 _x17 _x19 _x20)
  have h3 : ¬ p 0 1 := fun t => c223 h h2 t _x10 _x21 _x20
  have h4 : ¬ p 0 2 := fun t => c323 h h2 t _x15 _x21 _x19
  exact c32 h h4 h3 h1 _x17 _x14
theorem c2104 (_x4 : p 0 4) (_x8 : p 1 3) (_x10 : ¬ p 1 5) (_x13 : ¬ p 2 4) (_x16 : ¬ p 3 4) (_x15 : p 2 6) (_x17 : ¬ p 3 5) (_x18 : p 3 6) (_x19 : p 4 5) (_x21 : p 5 6) : False := by
  have h0 : ¬ p 0 2 := fun t => c323 h _x4 t _x15 _x21 _x19
  have h1 : ¬ p 0 1 := fun t => c995 h _x4 t _x8 _x18 _x21 _x19
  exact c548 h h0 h1 _x10 _x17 _x16 _x13
theorem c2105 (_x15 : p 2 6) (_x18 : p 3 6) (_x19 : p 4 5) (_x20 : p 4 6) (_x21 : p 5 6) : False := by
  have h0 : ¬ p 3 5 := fun t => c2094 h t _x18 _x21 _x20 _x19
  have h1 : p 2 3 := Classical.byContradiction (fun t => c2101 h t _x15 _x18 _x19 _x20 _x21)
  have h2 : ¬ p 3 4 := fun t => c481 h _x15 h1 t _x19 _x21
  have h3 : ¬ p 2 5 := fun t => c489 h t h1 _x18 _x20 _x19
  have h4 : ¬ p 2 4 := fun t => c491 h t h1 _x18 _x21 _x19
  have h5 : ¬ p 1 5 := fun t => c2103 h t h4 h3 h1 _x15 h0 _x19 _x20 _x21
  have h6 : p 1 3 := Classical.byContradiction (fun t => c378 h h5 t h2 h4 h3)
  have h7 : ¬ p 0 4 := fun t => c2104 h t h6 h5 h4 h2 _x15 h0 _x18 _x19 _x21
  have h8 : p 0 1 := Classical.byContradiction (fun t => c154 h h7 t h5 h0 h2)
  have h9 : p 0 2 := Classical.byContradiction (fun t => c250 h h7 t h3 h0 h2)
  exact c55 h h9 h8 h6 _x18 _x15
theorem c2106 (_x4 : ¬ p 0 4) (_x10 : ¬ p 1 5) (_x13 : ¬ p 2 4) (_x12 : p 2 3) (_x15 : ¬ p 2 6) (_x17 : ¬ p 3 5) (_x18 : p 3 6) (_x19 : p 4 5) (_x20 : p 4 6) : False := by
  have h0 : ¬ p 2 5 := fun t => c489 h t _x12 _x18 _x20 _x19
  have h1 : p 0 1 := Classical.byContradiction (fun t => c82 h _x4 t _x10 h0 _x13)
  have h2 : p 0 3 := Classical.byContradiction (fun t => c260 h _x4 t _x17 h0 _x13)
  have h3 : ¬ p 0 5 := fun t => c345 h t h2 _x18 _x20 _x19
  have h4 : ¬ p 1 4 := fun t => c175 h h2 h1 t _x20 _x18
  have h5 : p 1 6 := Classical.byContradiction (fun t => c956 h h3 _x4 h4 t _x15 h0)
  have h6 : p 1 2 := Classical.byContradiction (fun t => c96 h h3 _x4 _x13 t _x10)
  have h7 : p 0 6 := Classical.byContradiction (fun t => c976 h t h3 _x10 h4 _x13 _x15)
  exact c71 h h7 h2 _x12 h6 h5
theorem c2107 (_x10 : ¬ p 1 5) (_x12 : p 2 3) (_x18 : p 3 6) (_x19 : p 4 5) (_x20 : p 4 6) (_x21 : p 5 6) : False := by
  have h0 : ¬ p 2 4 := fun t => c491 h t _x12 _x18 _x21 _x19
  have h1 : ¬ p 2 5 := fun t => c489 h t _x12 _x18 _x20 _x19
  have h2 : ¬ p 2 6 := fun t => c2105 h t _x18 _x19 _x20 _x21
  have h3 : ¬ p 3 5 := fun t => c2094 h t _x18 _x21 _x20 _x19
  have h4 : p 0 4 := Classical.byContradiction (fun t => c2106 h t _x10 h0 _x12 h2 h3 _x18 _x19 _x20)
  have h5 : ¬ p 0 3 := fun t => c347 h h4 t _x18 _x21 _x19
  have h6 : ¬ p 0 2 := fun t => c267 h h4 t _x12 _x18 _x20
  have h7 : p 1 3 := Classical.byContradiction (fun t => c44 h h5 h6 h1 _x10 t)
  have h8 : p 1 4 := Classical.byContradiction (fun t => c576 h h5 h6 h0 t _x10 h3)
  exact c467 h h8 h7 _x18 _x21 _x19
theorem c2108 (_x4 : p 0 4) (_x8 : ¬ p 1 3) (_x10 : p 1 5) (_x14 : ¬ p 2 5) (_x12 : p 2 3) (_x17 : ¬ p 3 5) (_x18 : p 3 6) (_x20 : p 4 6) (_x21 : p 5 6) : False := by
  have h0 : ¬ p 0 1 := fun t => c223 h _x4 t _x10 _x21 _x20
  have h1 : ¬ p 0 2 := fun t => c267 h _x4 t _x12 _x18 _x20
  exact c32 h h1 h0 _x8 _x17 _x14
theorem c2109 (_x12 : p 2 3) (_x18 : p 3 6) (_x19 : p 4 5) (_x20 : p 4 6) (_x21 : p 5 6) : False := by
  have h0 : ¬ p 3 5 := fun t => c2094 h t _x18 _x21 _x20 _x19
  have h1 : ¬ p 2 5 := fun t => c489 h t _x12 _x18 _x20 _x19
  have h2 : ¬ p 2 4 := fun t => c491 h t _x12 _x18 _x21 _x19
  have h3 : p 1 5 := Classical.byContradiction (fun t => c2107 h t _x12 _x18 _x19 _x20 _x21)
  have h4 : ¬ p 1 3 := fun t => c465 h h3 t _x18 _x20 _x19
  have h5 : ¬ p 0 4 := fun t => c2108 h t h4 h3 h1 _x12 h0 _x18 _x20 _x21
  have h6 : p 0 1 := Classical.byContradiction (fun t => c526 h h5 t h4 h0 h1 h2)
  have h7 : p 0 3 := Classical.byContradiction (fun t => c260 h h5 t h0 h1 h2)
  exact c199 h h7 h6 h3 _x21 _x18
theorem c2110 (_x14 : ¬ p 2 5) (_x4 : ¬ p 0 4) (_x10 : p 1 5) (_x12 : ¬ p 2 3) (_x15 : ¬ p 2 6) (_x17 : ¬ p 3 5) (_x18 : p 3 6) (_x19 : p 4 5) (_x20 : p 4 6) : False := by
  have h0 : ¬ p 1 3 := fun t => c465 h _x10 t _x18 _x20 _x19
  have h1 : p 1 6 := Classical.byContradiction (fun t => c426 h t h0 _x17 _x14 _x15)
  have h2 : ¬ p 3 4 := fun t => c479 h h1 _x10 _x19 t _x18
  have h3 : p 0 6 := Classical.byContradiction (fun t => c288 h t _x4 h2 _x12 _x15)
  have h4 : p 0 2 := Classical.byContradiction (fun t => c250 h _x4 t _x14 _x17 h2)
  have h5 : ¬ p 0 1 := fun t => c221 h h3 t _x10 _x19 _x20
  have h6 : ¬ p 2 4 := fun t => c929 h h3 h4 t _x19 _x10 h1
  exact c6 h _x4 h5 h0 _x12 h6
theorem c2111 (_x1 : ¬ p 0 1) (_x14 : p 2 5) (_x4 : ¬ p 0 4) (_x8 : ¬ p 1 3) (_x10 : p 1 5) (_x12 : ¬ p 2 3) (_x18 : p 3 6) (_x20 : p 4 6) (_x21 : p 5 6) : False := by
  have h0 : p 2 4 := Classical.byContradiction (fun t => c6 h _x4 _x1 _x8 _x12 t)
  have h1 : ¬ p 1 2 := fun t => c435 h _x10 t h0 _x20 _x21
  have h2 : ¬ p 3 4 := fun t => c495 h _x14 h0 t _x18 _x21
  exact c2 h _x4 _x1 h1 _x12 h2
theorem c2112 (_x4 : ¬ p 0 4) (_x10 : p 1 5) (_x18 : p 3 6) (_x19 : p 4 5) (_x20 : p 4 6) (_x21 : p 5 6) : False := by
  have h0 : ¬ p 1 3 := fun t => c465 h _x10 t _x18 _x20 _x19
  have h1 : ¬ p 2 3 := fun t => c2109 h t _x18 _x19 _x20 _x21
  have h2 : ¬ p 2 6 := fun t => c2105 h t _x18 _x19 _x20 _x21
  have h3 : ¬ p 3 5 := fun t => c2094 h t _x18 _x21 _x20 _x19
  have h4 : p 2 5 := Classical.byContradiction (fun t => c2110 h t _x4 _x10 h1 h2 h3 _x18 _x19 _x20)
  have h5 : p 0 1 := Classical.byContradiction (fun t => c2111 h t h4 _x4 h0 _x10 h1 _x18 _x20 _x21)
  have h6 : ¬ p 0 6 := fun t => c221 h t h5 _x10 _x19 _x20
  have h7 : p 0 5 := Classical.byContradiction (fun t => c312 h h6 t h3 h1 h2)
  have h8 : p 1 4 := Classical.byContradiction (fun t => c736 h h6 _x4 t h0 h1 h2)
  exact c219 h h7 h5 h8 _x20 _x21
theorem c2113 (_x10 : p 1 5) (_x18 : p 3 6) (_x19 : p 4 5) (_x20 : p 4 6) (_x21 : p 5 6) : False := by
  have h0 : ¬ p 2 3 := fun t => c2109 h t _x18 _x19 _x20 _x21
  have h1 : ¬ p 2 6 := fun t => c2105 h t _x18 _x19 _x20 _x21
  have h2 : ¬ p 1 3 := fun t => c465 h _x10 t _x18 _x20 _x19
  have h3 : p 0 4 := Classical.byContradiction (fun t => c2112 h t _x10 _x18 _x19 _x20 _x21)
  have h4 : ¬ p 0 1 := fun t => c223 h h3 t _x10 _x21 _x20
  have h5 : ¬ p 0 3 := fun t => c347 h h3 t _x18 _x21 _x19
  have h6 : p 0 6 := Classical.byContradiction (fun t => c54 h t h4 h2 h0 h1)
  have h7 : p 1 6 := Classical.byContradiction (fun t => c58 h h5 h4 t h1 h0)
  exact c233 h h6 h3 _x19 _x10 h7
theorem c2114 (_x4 : p 0 4) (_x18 : p 3 6) (_x19 : p 4 5) (_x20 : p 4 6) (_x21 : p 5 6) : False := by
  have h0 : ¬ p 2 6 := fun t => c2105 h t _x18 _x19 _x20 _x21
  have h1 : ¬ p 2 3 := fun t => c2109 h t _x18 _x19 _x20 _x21
  have h2 : ¬ p 3 5 := fun t => c2094 h t _x18 _x21 _x20 _x19
  have h3 : ¬ p 1 5 := fun t => c2113 h t _x18 _x19 _x20 _x21
  have h4 : p 1 6 := Classical.byContradiction (fun t => c432 h t h3 h2 h1 h0)
  have h5 : ¬ p 0 3 := fun t => c347 h _x4 t _x18 _x21 _x19
  have h6 : ¬ p 0 1 := fun t => c227 h _x4 t h4 _x21 _x19
  have h7 : p 2 5 := Classical.byContradiction (fun t => c34 h h5 h6 h3 t h1)
  have h8 : p 0 2 := Classical.byContradiction (fun t => c36 h t h6 h3 h2 h1)
  exact c319 h _x4 h8 h7 _x21 _x20
theorem c2115 (_x1 : ¬ p 0 1) (_x13 : p 2 4) (_x10 : ¬ p 1 5) (_x12 : ¬ p 2 3) (_x15 : ¬ p 2 6) (_x17 : ¬ p 3 5) (_x19 : p 4 5) (_x21 : p 5 6) : False := by
  have h0 : p 0 2 := Classical.byContradiction (fun t => c36 h t _x1 _x10 _x17 _x12)
  have h1 : p 0 6 := Classical.byContradiction (fun t => c774 h t _x1 _x10 _x17 _x12 _x15)
  exact c313 h h1 h0 _x13 _x19 _x21
theorem c2116 (_x18 : p 3 6) (_x19 : p 4 5) (_x21 : p 5 6) (_x20 : p 4 6) : False := by
  have h0 : ¬ p 3 5 := fun t => c2094 h t _x18 _x21 _x20 _x19
  have h1 : ¬ p 2 6 := fun t => c2105 h t _x18 _x19 _x20 _x21
  have h2 : ¬ p 2 3 := fun t => c2109 h t _x18 _x19 _x20 _x21
  have h3 : ¬ p 1 5 := fun t => c2113 h t _x18 _x19 _x20 _x21
  have h4 : p 1 6 := Classical.byContradiction (fun t => c432 h t h3 h0 h2 h1)
  have h5 : ¬ p 0 4 := fun t => c2114 h t _x18 _x19 _x20 _x21
  have h6 : p 2 4 := Classical.byContradiction (fun t => c2095 h t h5 h3 h2 h0 _x20 _x21)
  have h7 : ¬ p 1 2 := fun t => c433 h h4 t h6 _x19 _x21
  have h8 : p 0 1 := Classical.byContradiction (fun t => c2115 h t h6 h3 h2 h1 h0 _x19 _x21)
  have h9 : ¬ p 0 2 := fun t => c911 h t h8 h4 _x21 _x19 h6
  have h10 : ¬ p 0 5 := fun t => c225 h t h8 h4 _x20 _x19
  have h11 : p 1 4 := Classical.byContradiction (fun t => c572 h h5 h9 h2 h0 h3 t)
  have h12 : p 1 3 := Classical.byContradiction (fun t => c38 h h10 h9 h7 t h0)
  exact c467 h h11 h12 _x18 _x21 _x19
theorem c2117 (_x2 : ¬ p 0 2) (_x17 : ¬ p 3 5) (_x1 : p 0 1) (_x4 : ¬ p 0 4) (_x10 : ¬ p 1 5) (_x12 : ¬ p 2 3) (_x19 : p 4 5) (_x20 : p 4 6) (_x21 : p 5 6) : False := by
  have h0 : ¬ p 3 6 := fun t => c2116 h t _x19 _x21 _x20
  have h1 : p 1 4 := Classical.byContradiction (fun t => c572 h _x4 _x2 _x12 _x17 _x10 t)
  have h2 : ¬ p 0 5 := fun t => c219 h t _x1 h1 _x20 _x21
  have h3 : ¬ p 0 6 := fun t => c217 h t _x1 h1 _x19 _x21
  have h4 : p 2 6 := Classical.byContradiction (fun t => c298 h h2 _x2 t h0 _x17)
  have h5 : p 1 2 := Classical.byContradiction (fun t => c854 h h3 h2 _x10 t _x12 h0)
  exact c443 h h1 h5 h4 _x21 _x19
theorem c2118 (_x17 : ¬ p 3 5) (_x1 : p 0 1) (_x4 : ¬ p 0 4) (_x10 : ¬ p 1 5) (_x12 : ¬ p 2 3) (_x19 : p 4 5) (_x20 : p 4 6) (_x21 : p 5 6) : False := by
  have h0 : ¬ p 3 6 := fun t => c2116 h t _x19 _x21 _x20
  have h1 : p 2 4 := Classical.byContradiction (fun t => c2095 h t _x4 _x10 _x12 _x17 _x20 _x21)
  have h2 : p 0 2 := Classical.byContradiction (fun t => c2117 h t _x17 _x1 _x4 _x10 _x12 _x19 _x20 _x21)
  have h3 : ¬ p 0 6 := fun t => c313 h t h2 h1 _x19 _x21
  have h4 : ¬ p 0 5 := fun t => c315 h t h2 h1 _x20 _x21
  have h5 : ¬ p 1 6 := fun t => c107 h h2 _x1 t _x20 h1
  have h6 : p 2 5 := Classical.byContradiction (fun t => c310 h h3 h4 t _x12 h0)
  have h7 : p 3 4 := Classical.byContradiction (fun t => c1084 h h4 _x4 t h0 h5 _x10)
  have h8 : p 1 3 := Classical.byContradiction (fun t => c214 h h3 h4 _x10 t h0)
  have h9 : p 1 2 := Classical.byContradiction (fun t => c854 h h3 h4 _x10 t _x12 h0)
  exact c371 h h8 h9 h6 _x19 h7
theorem c2119 (_x6 : ¬ p 0 6) (_x7 : p 1 2) (_x5 : ¬ p 0 5) (_x17 : p 3 5) (_x4 : ¬ p 0 4) (_x10 : ¬ p 1 5) (_x12 : ¬ p 2 3) (_x18 : ¬ p 3 6) (_x19 : p 4 5) : False := by
  have h0 : p 2 4 := Classical.byContradiction (fun t => c286 h _x6 _x4 t _x12 _x18)
  have h1 : p 1 3 := Classical.byContradiction (fun t => c214 h _x6 _x5 _x10 t _x18)
  exact c367 h h1 _x7 h0 _x19 _x17
theorem c2120 (_x6 : p 0 6) (_x2 : p 0 2) (_x17 : p 3 5) (_x1 : p 0 1) (_x4 : ¬ p 0 4) (_x10 : ¬ p 1 5) (_x19 : p 4 5) (_x20 : p 4 6) (_x21 : p 5 6) : False := by
  have h0 : ¬ p 0 3 := fun t => c341 h _x6 t _x17 _x19 _x20
  have h1 : ¬ p 1 3 := fun t => c193 h _x6 _x1 t _x17 _x21
  have h2 : ¬ p 2 4 := fun t => c313 h _x6 _x2 t _x19 _x21
  have h3 : ¬ p 2 5 := fun t => c317 h _x6 _x2 t _x19 _x20
  exact c596 h _x4 h0 h1 _x10 h3 h2
theorem c2121 (_x5 : ¬ p 0 5) (_x6 : ¬ p 0 6) (_x17 : p 3 5) (_x4 : ¬ p 0 4) (_x10 : ¬ p 1 5) (_x12 : ¬ p 2 3) (_x18 : ¬ p 3 6) (_x19 : p 4 5) : False := by
  have h0 : p 1 2 := Classical.byContradiction (fun t => c854 h _x6 _x5 _x10 t _x12 _x18)
  exact c2119 h _x6 h0 _x5 _x17 _x4 _x10 _x12 _x18 _x19
theorem c2122 (_x2 : p 0 2) (_x1 : p 0 1) (_x4 : ¬ p 0 4) (_x10 : ¬ p 1 5) (_x12 : ¬ p 2 3) (_x19 : p 4 5) (_x20 : p 4 6) (_x21 : p 5 6) : False := by
  have h0 : p 3 5 := Classical.byContradiction (fun t => c2118 h t _x1 _x4 _x10 _x12 _x19 _x20 _x21)
  have h1 : ¬ p 3 6 := fun t => c2116 h t _x19 _x21 _x20
  have h2 : ¬ p 0 6 := fun t => c2120 h t _x2 h0 _x1 _x4 _x10 _x19 _x20 _x21
  have h3 : p 2 4 := Classical.byContradiction (fun t => c286 h h2 _x4 t _x12 h1)
  have h4 : p 0 5 := Classical.byContradiction (fun t => c2121 h t h2 h0 _x4 _x10 _x12 h1 _x19)
  exact c315 h h4 _x2 h3 _x20 _x21
theorem c2123 (_x5 : p 0 5) (_x2 : ¬ p 0 2) (_x1 : p 0 1) (_x4 : ¬ p 0 4) (_x12 : ¬ p 2 3) (_x19 : p 4 5) (_x20 : p 4 6) (_x21 : p 5 6) : False := by
  have h0 : ¬ p 3 6 := fun t => c2116 h t _x19 _x21 _x20
  have h1 : ¬ p 1 4 := fun t => c219 h _x5 _x1 t _x20 _x21
  have h2 : ¬ p 1 6 := fun t => c225 h _x5 _x1 t _x20 _x19
  exact c692 h _x4 _x2 _x12 h0 h2 h1
theorem c2124 (_x1 : p 0 1) (_x4 : ¬ p 0 4) (_x10 : ¬ p 1 5) (_x12 : ¬ p 2 3) (_x19 : p 4 5) (_x20 : p 4 6) (_x21 : p 5 6) : False := by
  have h0 : ¬ p 3 6 := fun t => c2116 h t _x19 _x21 _x20
  have h1 : p 3 5 := Classical.byContradiction (fun t => c2118 h t _x1 _x4 _x10 _x12 _x19 _x20 _x21)
  have h2 : ¬ p 0 2 := fun t => c2122 h t _x1 _x4 _x10 _x12 _x19 _x20 _x21
  have h3 : ¬ p 0 5 := fun t => c2123 h t h2 _x1 _x4 _x12 _x19 _x20 _x21
  have h4 : p 1 6 := Classical.byContradiction (fun t => c812 h h3 h2 _x12 h0 t _x10)
  have h5 : p 1 3 := Classical.byContradiction (fun t => c42 h h3 h2 _x12 t _x10)
  exact c461 h h4 h5 h1 _x19 _x20
theorem c2125 (_x2 : ¬ p 0 2) (_x5 : ¬ p 0 5) (_x1 : ¬ p 0 1) (_x10 : ¬ p 1 5) (_x12 : ¬ p 2 3) (_x18 : ¬ p 3 6) (_x19 : p 4 5) (_x20 : p 4 6) : False := by
  have h0 : p 1 6 := Classical.byContradiction (fun t => c60 h _x2 _x1 t _x18 _x12)
  have h1 : p 3 5 := Classical.byContradiction (fun t => c36 h _x2 _x1 _x10 t _x12)
  have h2 : p 1 3 := Classical.byContradiction (fun t => c42 h _x5 _x2 _x12 t _x10)
  exact c461 h h0 h2 h1 _x19 _x20
theorem c2126 (_x17 : p 3 5) (_x11 : p 1 6) (_x5 : ¬ p 0 5) (_x4 : ¬ p 0 4) (_x10 : ¬ p 1 5) (_x12 : ¬ p 2 3) (_x19 : p 4 5) (_x20 : p 4 6) (_x21 : p 5 6) : False := by
  have h0 : ¬ p 3 6 := fun t => c2116 h t _x19 _x21 _x20
  have h1 : ¬ p 0 1 := fun t => c2124 h t _x4 _x10 _x12 _x19 _x20 _x21
  have h2 : p 0 2 := Classical.byContradiction (fun t => c2125 h t _x5 h1 _x10 _x12 h0 _x19 _x20)
  have h3 : p 0 6 := Classical.byContradiction (fun t => c2121 h _x5 t _x17 _x4 _x10 _x12 h0 _x19)
  have h4 : ¬ p 1 3 := fun t => c461 h _x11 t _x17 _x19 _x20
  have h5 : ¬ p 0 3 := fun t => c341 h h3 t _x17 _x19 _x20
  have h6 : ¬ p 2 4 := fun t => c313 h h3 h2 t _x19 _x21
  have h7 : ¬ p 2 5 := fun t => c317 h h3 h2 t _x19 _x20
  exact c596 h _x4 h5 h4 _x10 h7 h6
theorem c2127 (_x17 : ¬ p 3 5) (_x2 : p 0 2) (_x4 : ¬ p 0 4) (_x10 : ¬ p 1 5) (_x12 : ¬ p 2 3) (_x19 : p 4 5) (_x20 : p 4 6) (_x21 : p 5 6) : False := by
  have h0 : ¬ p 0 1 := fun t => c2124 h t _x4 _x10 _x12 _x19 _x20 _x21
  have h1 : ¬ p 3 6 := fun t => c2116 h t _x19 _x21 _x20
  have h2 : p 2 4 := Classical.byContradiction (fun t => c2095 h t _x4 _x10 _x12 _x17 _x20 _x21)
  have h3 : p 0 6 := Classical.byContradiction (fun t => c198 h t h0 _x10 _x17 h1)
  exact c313 h h3 _x2 h2 _x19 _x21
theorem c2128 (_x5 : ¬ p 0 5) (_x4 : ¬ p 0 4) (_x10 : ¬ p 1 5) (_x12 : ¬ p 2 3) (_x19 : p 4 5) (_x20 : p 4 6) (_x21 : p 5 6) : False := by
  have h0 : ¬ p 0 1 := fun t => c2124 h t _x4 _x10 _x12 _x19 _x20 _x21
  have h1 : ¬ p 3 6 := fun t => c2116 h t _x19 _x21 _x20
  have h2 : p 0 2 := Classical.byContradiction (fun t => c2125 h t _x5 h0 _x10 _x12 h1 _x19 _x20)
  have h3 : p 3 5 := Classical.byContradiction (fun t => c2127 h t h2 _x4 _x10 _x12 _x19 _x20 _x21)
  have h4 : p 0 6 := Classical.byContradiction (fun t => c2121 h _x5 t h3 _x4 _x10 _x12 h1 _x19)
  have h5 : ¬ p 1 6 := fun t => c2126 h h3 t _x5 _x4 _x10 _x12 _x19 _x20 _x21
  have h6 : ¬ p 2 5 := fun t => c317 h h4 h2 t _x19 _x20
  exact c430 h h5 _x10 h6 _x12 h1
theorem c2129 (_x2 : p 0 2) (_x4 : ¬ p 0 4) (_x10 : ¬ p 1 5) (_x12 : ¬ p 2 3) (_x19 : p 4 5) (_x20 : p 4 6) (_x21 : p 5 6) : False := by
  have h0 : p 0 5 := Classical.byContradiction (fun t => c2128 h t _x4 _x10 _x12 _x19 _x20 _x21)
  have h1 : ¬ p 0 1 := fun t => c2124 h t _x4 _x10 _x12 _x19 _x20 _x21
  have h2 : p 3 5 := Classical.byContradiction (fun t => c2127 h t _x2 _x4 _x10 _x12 _x19 _x20 _x21)
  have h3 : ¬ p 2 6 := fun t => c321 h h0 _x2 t _x20 _x19
  have h4 : ¬ p 2 4 := fun t => c315 h h0 _x2 t _x20 _x21
  have h5 : p 1 3 := Classical.byContradiction (fun t => c6 h _x4 h1 t _x12 h4)
  have h6 : p 1 6 := Classical.byContradiction (fun t => c106 h _x4 h1 t h3 h4)
  exact c461 h h6 h5 h2 _x19 _x20
theorem c2130 (_x4 : ¬ p 0 4) (_x10 : ¬ p 1 5) (_x12 : ¬ p 2 3) (_x19 : p 4 5) (_x20 : p 4 6) (_x21 : p 5 6) : False := by
  have h0 : ¬ p 3 6 := fun t => c2116 h t _x19 _x21 _x20
  have h1 : ¬ p 0 1 := fun t => c2124 h t _x4 _x10 _x12 _x19 _x20 _x21
  have h2 : ¬ p 0 2 := fun t => c2129 h t _x4 _x10 _x12 _x19 _x20 _x21
  have h3 : p 1 6 := Classical.byContradiction (fun t => c60 h h2 h1 t h0 _x12)
  have h4 : p 3 5 := Classical.byContradiction (fun t => c36 h h2 h1 _x10 t _x12)
  have h5 : ¬ p 1 3 := fun t => c461 h h3 t h4 _x19 _x20
  have h6 : p 2 6 := Classical.byContradiction (fun t => c56 h h2 h1 h5 h0 t)
  have h7 : p 1 4 := Classical.byContradiction (fun t => c18 h _x4 h2 _x12 h5 t)
  have h8 : p 2 4 := Classical.byContradiction (fun t => c6 h _x4 h1 h5 _x12 t)
  have h9 : ¬ p 3 4 := fun t => c493 h h6 h8 t h4 _x21
  have h10 : ¬ p 2 5 := fun t => c445 h h3 h7 h8 t _x21
  exact c542 h _x4 h1 _x10 h10 _x12 h9
theorem c2131 (_x11 : p 1 6) (_x2 : ¬ p 0 2) (_x10 : ¬ p 1 5) (_x12 : ¬ p 2 3) (_x19 : p 4 5) (_x20 : p 4 6) (_x21 : p 5 6) : False := by
  have h0 : p 0 4 := Classical.byContradiction (fun t => c2130 h t _x10 _x12 _x19 _x20 _x21)
  have h1 : ¬ p 3 6 := fun t => c2116 h t _x19 _x21 _x20
  have h2 : ¬ p 0 1 := fun t => c227 h h0 t _x11 _x21 _x19
  have h3 : p 3 5 := Classical.byContradiction (fun t => c36 h _x2 h2 _x10 t _x12)
  have h4 : p 0 5 := Classical.byContradiction (fun t => c2125 h _x2 t h2 _x10 _x12 h1 _x19 _x20)
  have h5 : ¬ p 0 3 := fun t => c343 h h0 t h3 _x21 _x20
  have h6 : ¬ p 1 3 := fun t => c461 h _x11 t h3 _x19 _x20
  have h7 : ¬ p 1 4 := fun t => c231 h h4 h0 t _x11 _x21
  have h8 : p 2 5 := Classical.byContradiction (fun t => c34 h h5 h2 _x10 t _x12)
  have h9 : p 2 6 := Classical.byContradiction (fun t => c56 h _x2 h2 h6 h1 t)
  have h10 : p 3 4 := Classical.byContradiction (fun t => c12 h _x2 h2 h7 t _x12)
  exact c501 h h9 h8 h3 h10 _x20
theorem c2132 (_x2 : ¬ p 0 2) (_x10 : ¬ p 1 5) (_x12 : ¬ p 2 3) (_x19 : p 4 5) (_x20 : p 4 6) (_x21 : p 5 6) : False := by
  have h0 : p 0 4 := Classical.byContradiction (fun t => c2130 h t _x10 _x12 _x19 _x20 _x21)
  have h1 : ¬ p 3 6 := fun t => c2116 h t _x19 _x21 _x20
  have h2 : ¬ p 1 6 := fun t => c2131 h t _x2 _x10 _x12 _x19 _x20 _x21
  have h3 : p 2 5 := Classical.byContradiction (fun t => c430 h h2 _x10 t _x12 h1)
  have h4 : p 0 5 := Classical.byContradiction (fun t => c812 h t _x2 _x12 h1 h2 _x10)
  have h5 : p 0 1 := Classical.byContradiction (fun t => c60 h _x2 t h2 h1 _x12)
  have h6 : ¬ p 2 6 := fun t => c331 h h4 h0 _x20 t h3
  have h7 : ¬ p 1 2 := fun t => c871 h h0 h5 t h3 _x21 _x20
  have h8 : p 3 5 := Classical.byContradiction (fun t => c432 h h2 _x10 t _x12 h6)
  have h9 : p 0 3 := Classical.byContradiction (fun t => c64 h t _x2 h7 h2 h1)
  exact c343 h h0 h9 h8 _x21 _x20
theorem c2133 (_x10 : ¬ p 1 5) (_x12 : ¬ p 2 3) (_x19 : p 4 5) (_x20 : p 4 6) (_x21 : p 5 6) : False := by
  have h0 : ¬ p 3 6 := fun t => c2116 h t _x19 _x21 _x20
  have h1 : p 0 4 := Classical.byContradiction (fun t => c2130 h t _x10 _x12 _x19 _x20 _x21)
  have h2 : p 0 2 := Classical.byContradiction (fun t => c2132 h t _x10 _x12 _x19 _x20 _x21)
  have h3 : ¬ p 2 6 := fun t => c323 h h1 h2 t _x21 _x19
  have h4 : ¬ p 2 5 := fun t => c319 h h1 h2 t _x21 _x20
  have h5 : p 1 6 := Classical.byContradiction (fun t => c430 h t _x10 h4 _x12 h0)
  have h6 : p 1 3 := Classical.byContradiction (fun t => c428 h _x10 t h0 h3 h4)
  have h7 : ¬ p 0 1 := fun t => c227 h h1 t h5 _x21 _x19
  have h8 : ¬ p 0 3 := fun t => c1043 h h1 t h6 h5 _x21 _x19
  exact c34 h h8 h7 _x10 h4 _x12
theorem c2134 (_x2 : p 0 2) (_x1 : ¬ p 0 1) (_x4 : p 0 4) (_x10 : p 1 5) (_x12 : ¬ p 2 3) (_x18 : ¬ p 3 6) (_x19 : p 4 5) (_x21 : p 5 6) : False := by
  have h0 : ¬ p 1 2 := fun t => c87 h _x4 _x2 t _x10 _x19
  have h1 : p 0 6 := Classical.byContradiction (fun t => c50 h t _x1 h0 _x12 _x18)
  have h2 : ¬ p 1 4 := fun t => c229 h h1 _x4 t _x10 _x21
  have h3 : ¬ p 1 6 := fun t => c233 h h1 _x4 _x19 _x10 t
  have h4 : ¬ p 2 4 := fun t => c313 h h1 _x2 t _x19 _x21
  exact c406 h h3 h2 h4 _x12 _x18
theorem c2135 (_x4 : p 0 4) (_x12 : ¬ p 2 3) (_x19 : p 4 5) (_x20 : p 4 6) (_x21 : p 5 6) : False := by
  have h0 : p 1 5 := Classical.byContradiction (fun t => c2133 h t _x12 _x19 _x20 _x21)
  have h1 : ¬ p 3 6 := fun t => c2116 h t _x19 _x21 _x20
  have h2 : ¬ p 0 1 := fun t => c223 h _x4 t h0 _x21 _x20
  have h3 : ¬ p 0 2 := fun t => c2134 h t h2 _x4 h0 _x12 h1 _x19 _x21
  have h4 : p 1 6 := Classical.byContradiction (fun t => c60 h h3 h2 t h1 _x12)
  have h5 : ¬ p 0 5 := fun t => c235 h t _x4 _x20 h4 h0
  have h6 : ¬ p 0 6 := fun t => c233 h t _x4 _x19 h0 h4
  have h7 : p 2 5 := Classical.byContradiction (fun t => c310 h h6 h5 t _x12 h1)
  have h8 : p 1 2 := Classical.byContradiction (fun t => c50 h h6 h2 t _x12 h1)
  exact c437 h h4 h8 h7 _x19 _x20
theorem c2136 (_x7 : p 1 2) (_x1 : ¬ p 0 1) (_x12 : ¬ p 2 3) (_x19 : p 4 5) (_x20 : p 4 6) (_x21 : p 5 6) : False := by
  have h0 : ¬ p 0 4 := fun t => c2135 h t _x12 _x19 _x20 _x21
  have h1 : p 1 5 := Classical.byContradiction (fun t => c2133 h t _x12 _x19 _x20 _x21)
  have h2 : ¬ p 3 6 := fun t => c2116 h t _x19 _x21 _x20
  have h3 : ¬ p 2 4 := fun t => c435 h h1 _x7 t _x20 _x21
  have h4 : ¬ p 2 6 := fun t => c441 h h1 _x7 t _x20 _x19
  have h5 : p 1 3 := Classical.byContradiction (fun t => c6 h h0 _x1 t _x12 h3)
  have h6 : p 0 3 := Classical.byContradiction (fun t => c284 h h0 t h2 h4 h3)
  have h7 : p 0 6 := Classical.byContradiction (fun t => c286 h t h0 h3 _x12 h2)
  exact c205 h h7 h6 h5 h1 _x21
theorem c2137 (_x1 : ¬ p 0 1) (_x11 : p 1 6) (_x2 : ¬ p 0 2) (_x12 : ¬ p 2 3) (_x19 : p 4 5) (_x20 : p 4 6) (_x21 : p 5 6) : False := by
  have h0 : ¬ p 0 4 := fun t => c2135 h t _x12 _x19 _x20 _x21
  have h1 : p 1 5 := Classical.byContradiction (fun t => c2133 h t _x12 _x19 _x20 _x21)
  have h2 : ¬ p 3 6 := fun t => c2116 h t _x19 _x21 _x20
  have h3 : ¬ p 1 2 := fun t => c2136 h t _x1 _x12 _x19 _x20 _x21
  have h4 : p 3 4 := Classical.byContradiction (fun t => c2 h h0 _x1 h3 _x12 t)
  have h5 : ¬ p 1 3 := fun t => c457 h _x11 t h4 _x19 _x21
  have h6 : p 2 6 := Classical.byContradiction (fun t => c56 h _x2 _x1 h5 h2 t)
  have h7 : p 1 4 := Classical.byContradiction (fun t => c18 h h0 _x2 _x12 h5 t)
  have h8 : p 2 4 := Classical.byContradiction (fun t => c6 h h0 _x1 h5 _x12 t)
  exact c447 h h1 h7 h8 h6 _x21
theorem c2138 (_x11 : p 1 6) (_x2 : ¬ p 0 2) (_x12 : ¬ p 2 3) (_x19 : p 4 5) (_x20 : p 4 6) (_x21 : p 5 6) : False := by
  have h0 : ¬ p 0 4 := fun t => c2135 h t _x12 _x19 _x20 _x21
  have h1 : p 1 5 := Classical.byContradiction (fun t => c2133 h t _x12 _x19 _x20 _x21)
  have h2 : ¬ p 3 6 := fun t => c2116 h t _x19 _x21 _x20
  have h3 : p 0 1 := Classical.byContradiction (fun t => c2137 h t _x11 _x2 _x12 _x19 _x20 _x21)
  have h4 : ¬ p 0 6 := fun t => c221 h t h3 h1 _x19 _x20
  have h5 : ¬ p 0 5 := fun t => c2123 h t _x2 h3 h0 _x12 _x19 _x20 _x21
  have h6 : p 2 4 := Classical.byContradiction (fun t => c286 h h4 h0 t _x12 h2)
  have h7 : p 2 5 := Classical.byContradiction (fun t => c310 h h4 h5 t _x12 h2)
  exact c453 h _x11 h1 h7 h6 _x20
theorem c2139 (_x2 : ¬ p 0 2) (_x12 : ¬ p 2 3) (_x19 : p 4 5) (_x20 : p 4 6) (_x21 : p 5 6) : False := by
  have h0 : ¬ p 0 4 := fun t => c2135 h t _x12 _x19 _x20 _x21
  have h1 : p 1 5 := Classical.byContradiction (fun t => c2133 h t _x12 _x19 _x20 _x21)
  have h2 : ¬ p 3 6 := fun t => c2116 h t _x19 _x21 _x20
  have h3 : ¬ p 1 6 := fun t => c2138 h t _x2 _x12 _x19 _x20 _x21
  have h4 : p 1 4 := Classical.byContradiction (fun t => c692 h h0 _x2 _x12 h2 h3 t)
  have h5 : p 0 1 := Classical.byContradiction (fun t => c60 h _x2 t h3 h2 _x12)
  have h6 : ¬ p 0 5 := fun t => c219 h t h5 h4 _x20 _x21
  have h7 : ¬ p 0 6 := fun t => c217 h t h5 h4 _x19 _x21
  have h8 : p 2 4 := Classical.byContradiction (fun t => c286 h h7 h0 t _x12 h2)
  have h9 : p 1 3 := Classical.byContradiction (fun t => c66 h h7 _x2 _x12 t h3)
  have h10 : ¬ p 1 2 := fun t => c435 h h1 t h8 _x20 _x21
  have h11 : ¬ p 3 5 := fun t => c463 h h4 h9 t _x21 _x20
  exact c864 h h7 h6 h11 _x12 h10 h3
theorem c2140 (_x1 : p 0 1) (_x12 : ¬ p 2 3) (_x19 : p 4 5) (_x20 : p 4 6) (_x21 : p 5 6) : False := by
  have h0 : p 0 2 := Classical.byContradiction (fun t => c2139 h t _x12 _x19 _x20 _x21)
  have h1 : ¬ p 0 4 := fun t => c2135 h t _x12 _x19 _x20 _x21
  have h2 : p 1 5 := Classical.byContradiction (fun t => c2133 h t _x12 _x19 _x20 _x21)
  have h3 : ¬ p 3 6 := fun t => c2116 h t _x19 _x21 _x20
  have h4 : ¬ p 0 6 := fun t => c221 h t _x1 h2 _x19 _x20
  have h5 : ¬ p 2 4 := fun t => c899 h h0 _x1 h2 _x21 _x20 t
  exact c286 h h4 h1 h5 _x12 h3
theorem c2141 (_x12 : ¬ p 2 3) (_x19 : p 4 5) (_x20 : p 4 6) (_x21 : p 5 6) : False := by
  have h0 : ¬ p 3 6 := fun t => c2116 h t _x19 _x21 _x20
  have h1 : p 1 5 := Classical.byContradiction (fun t => c2133 h t _x12 _x19 _x20 _x21)
  have h2 : ¬ p 0 4 := fun t => c2135 h t _x12 _x19 _x20 _x21
  have h3 : p 0 2 := Classical.byContradiction (fun t => c2139 h t _x12 _x19 _x20 _x21)
  have h4 : ¬ p 0 1 := fun t => c2140 h t _x12 _x19 _x20 _x21
  have h5 : ¬ p 1 2 := fun t => c2136 h t h4 _x12 _x19 _x20 _x21
  have h6 : p 0 6 := Classical.byContradiction (fun t => c50 h t h4 h5 _x12 h0)
  have h7 : p 3 4 := Classical.byContradiction (fun t => c2 h h2 h4 h5 _x12 t)
  have h8 : ¬ p 2 4 := fun t => c313 h h6 h3 t _x19 _x21
  have h9 : ¬ p 1 3 := fun t => c459 h h1 t h7 _x20 _x21
  exact c6 h h2 h4 h9 _x12 h8
theorem c2142 (_x6 : p 0 6) (_x2 : p 0 2) (_x13 : ¬ p 2 4) (_x1 : ¬ p 0 1) (_x4 : ¬ p 0 4) (_x10 : p 1 5) (_x19 : p 4 5) (_x20 : p 4 6) (_x21 : p 5 6) : False := by
  have h0 : p 2 3 := Classical.byContradiction (fun t => c2141 h t _x19 _x20 _x21)
  have h1 : ¬ p 3 5 := fun t => c289 h _x6 _x2 h0 t _x21
  have h2 : ¬ p 2 5 := fun t => c317 h _x6 _x2 t _x19 _x20
  have h3 : ¬ p 1 3 := fun t => c805 h _x6 _x2 h0 t _x10 _x21
  exact c526 h _x4 _x1 h3 h1 h2 _x13
theorem c2143 (_x8 : ¬ p 1 3) (_x6 : ¬ p 0 6) (_x13 : ¬ p 2 4) (_x1 : ¬ p 0 1) (_x4 : ¬ p 0 4) (_x10 : p 1 5) (_x18 : ¬ p 3 6) (_x19 : p 4 5) (_x20 : p 4 6) : False := by
  have h0 : p 2 6 := Classical.byContradiction (fun t => c646 h _x4 _x1 _x8 _x18 t _x13)
  have h1 : p 1 2 := Classical.byContradiction (fun t => c738 h _x6 _x4 _x13 t _x8 _x18)
  exact c441 h _x10 h1 h0 _x20 _x19
theorem c2144 (_x2 : p 0 2) (_x13 : ¬ p 2 4) (_x1 : ¬ p 0 1) (_x4 : ¬ p 0 4) (_x10 : p 1 5) (_x19 : p 4 5) (_x20 : p 4 6) (_x21 : p 5 6) : False := by
  have h0 : p 2 3 := Classical.byContradiction (fun t => c2141 h t _x19 _x20 _x21)
  have h1 : ¬ p 3 6 := fun t => c2116 h t _x19 _x21 _x20
  have h2 : ¬ p 0 6 := fun t => c2142 h t _x2 _x13 _x1 _x4 _x10 _x19 _x20 _x21
  have h3 : p 1 3 := Classical.byContradiction (fun t => c2143 h t h2 _x13 _x1 _x4 _x10 h1 _x19 _x20)
  have h4 : ¬ p 2 6 := fun t => c423 h _x10 h3 h0 t _x21
  have h5 : ¬ p 3 4 := fun t => c459 h _x10 h3 t _x20 _x21
  have h6 : ¬ p 0 5 := fun t => c41 h t _x2 h0 h3 _x10
  have h7 : p 0 3 := Classical.byContradiction (fun t => c284 h _x4 t h1 h4 _x13)
  have h8 : p 1 6 := Classical.byContradiction (fun t => c106 h _x4 _x1 t h4 _x13)
  have h9 : p 2 5 := Classical.byContradiction (fun t => c1204 h h6 _x4 h5 h1 h4 t)
  exact c819 h h7 _x2 h9 _x21 h8 h3
theorem c2146 (_x8 : p 1 3) (_x2 : ¬ p 0 2) (_x4 : ¬ p 0 4) (_x10 : p 1 5) (_x19 : p 4 5) (_x20 : p 4 6) (_x21 : p 5 6) : False := by
  have h0 : p 2 3 := Classical.byContradiction (fun t => c2141 h t _x19 _x20 _x21)
  have h1 : ¬ p 3 6 := fun t => c2116 h t _x19 _x21 _x20
  have h2 : ¬ p 2 6 := fun t => c423 h _x10 _x8 h0 t _x21
  have h3 : ¬ p 3 4 := fun t => c459 h _x10 _x8 t _x20 _x21
  exact c274 h _x4 _x2 h2 h1 h3
theorem c2147 (_x13 : ¬ p 2 4) (_x1 : ¬ p 0 1) (_x4 : ¬ p 0 4) (_x10 : p 1 5) (_x19 : p 4 5) (_x20 : p 4 6) (_x21 : p 5 6) : False := by
  have h0 : p 2 3 := Classical.byContradiction (fun t => c2141 h t _x19 _x20 _x21)
  have h1 : ¬ p 3 6 := fun t => c2116 h t _x19 _x21 _x20
  have h2 : ¬ p 0 2 := fun t => c2144 h t _x13 _x1 _x4 _x10 _x19 _x20 _x21
  have h3 : ¬ p 1 3 := fun t => c2146 h t h2 _x4 _x10 _x19 _x20 _x21
  have h4 : p 2 6 := Classical.byContradiction (fun t => c56 h h2 _x1 h3 h1 t)
  have h5 : p 3 4 := Classical.byContradiction (fun t => c8 h h2 _x1 h3 t _x13)
  exact c481 h h4 h0 h5 _x19 _x21
theorem c2148 (_x2 : ¬ p 0 2) (_x8 : ¬ p 1 3) (_x7 : ¬ p 1 2) (_x17 : ¬ p 3 5) (_x1 : ¬ p 0 1) (_x4 : ¬ p 0 4) (_x12 : p 2 3) (_x20 : p 4 6) (_x21 : p 5 6) : False := by
  have h0 : p 2 5 := Classical.byContradiction (fun t => c32 h _x2 _x1 _x8 _x17 t)
  have h1 : p 3 4 := Classical.byContradiction (fun t => c14 h _x4 _x2 _x7 _x8 t)
  exact c483 h h0 _x12 h1 _x20 _x21
theorem c2149 (_x1 : ¬ p 0 1) (_x4 : ¬ p 0 4) (_x10 : p 1 5) (_x19 : p 4 5) (_x20 : p 4 6) (_x21 : p 5 6) : False := by
  have h0 : p 2 3 := Classical.byContradiction (fun t => c2141 h t _x19 _x20 _x21)
  have h1 : ¬ p 3 6 := fun t => c2116 h t _x19 _x21 _x20
  have h2 : p 2 4 := Classical.byContradiction (fun t => c2147 h t _x1 _x4 _x10 _x19 _x20 _x21)
  have h3 : ¬ p 3 5 := fun t => c487 h h2 h0 t _x21 _x20
  have h4 : ¬ p 1 2 := fun t => c435 h _x10 t h2 _x20 _x21
  have h5 : ¬ p 1 3 := fun t => c373 h _x10 t h0 h2 _x19
  have h6 : p 0 2 := Classical.byContradiction (fun t => c2148 h t h5 h4 h3 _x1 _x4 h0 _x20 _x21)
  have h7 : ¬ p 0 6 := fun t => c313 h t h6 h2 _x19 _x21
  have h8 : ¬ p 0 5 := fun t => c315 h t h6 h2 _x20 _x21
  have h9 : p 2 5 := Classical.byContradiction (fun t => c750 h h7 _x1 h4 t h3 h1)
  have h10 : p 1 4 := Classical.byContradiction (fun t => c190 h h7 _x4 t h5 h1)
  have h11 : p 1 6 := Classical.byContradiction (fun t => c202 h h8 _x1 t h1 h3)
  exact c445 h h11 h10 h2 h9 _x21
theorem c2150 (_x13 : p 2 4) (_x1 : p 0 1) (_x10 : p 1 5) (_x19 : p 4 5) (_x20 : p 4 6) (_x21 : p 5 6) : False := by
  have h0 : ¬ p 0 6 := fun t => c221 h t _x1 _x10 _x19 _x20
  have h1 : p 2 3 := Classical.byContradiction (fun t => c2141 h t _x19 _x20 _x21)
  have h2 : ¬ p 3 6 := fun t => c2116 h t _x19 _x21 _x20
  have h3 : ¬ p 1 2 := fun t => c435 h _x10 t _x13 _x20 _x21
  have h4 : ¬ p 1 3 := fun t => c373 h _x10 t h1 _x13 _x19
  have h5 : ¬ p 0 2 := fun t => c899 h t _x1 _x10 _x21 _x20 _x13
  exact c62 h h0 h5 h3 h4 h2
theorem c2151 (_x2 : ¬ p 0 2) (_x4 : ¬ p 0 4) (_x10 : p 1 5) (_x19 : p 4 5) (_x20 : p 4 6) (_x21 : p 5 6) : False := by
  have h0 : p 0 1 := Classical.byContradiction (fun t => c2149 h t _x4 _x10 _x19 _x20 _x21)
  have h1 : ¬ p 2 4 := fun t => c2150 h t h0 _x10 _x19 _x20 _x21
  have h2 : ¬ p 0 6 := fun t => c221 h t h0 _x10 _x19 _x20
  have h3 : p 2 3 := Classical.byContradiction (fun t => c2141 h t _x19 _x20 _x21)
  have h4 : ¬ p 3 6 := fun t => c2116 h t _x19 _x21 _x20
  have h5 : ¬ p 1 3 := fun t => c2146 h t _x2 _x4 _x10 _x19 _x20 _x21
  have h6 : p 3 4 := Classical.byContradiction (fun t => c270 h h2 _x2 h1 t h4)
  have h7 : p 1 2 := Classical.byContradiction (fun t => c738 h h2 _x4 h1 t h5 h4)
  exact c361 h _x10 h7 h3 h6 _x19
theorem c2152 (_x4 : ¬ p 0 4) (_x10 : p 1 5) (_x19 : p 4 5) (_x20 : p 4 6) (_x21 : p 5 6) : False := by
  have h0 : p 2 3 := Classical.byContradiction (fun t => c2141 h t _x19 _x20 _x21)
  have h1 : p 0 1 := Classical.byContradiction (fun t => c2149 h t _x4 _x10 _x19 _x20 _x21)
  have h2 : ¬ p 0 6 := fun t => c221 h t h1 _x10 _x19 _x20
  have h3 : ¬ p 2 4 := fun t => c2150 h t h1 _x10 _x19 _x20 _x21
  have h4 : p 0 2 := Classical.byContradiction (fun t => c2151 h t _x4 _x10 _x19 _x20 _x21)
  have h5 : ¬ p 3 4 := fun t => c551 h h4 h1 _x10 _x19 t h0
  have h6 : ¬ p 3 5 := fun t => c35 h h4 h1 _x10 t h0
  have h7 : ¬ p 2 6 := fun t => c895 h h4 h1 _x10 _x19 _x20 t
  have h8 : p 0 3 := Classical.byContradiction (fun t => c282 h h2 t h5 h3 h7)
  have h9 : p 2 5 := Classical.byContradiction (fun t => c1202 h h2 _x4 h5 h6 t h7)
  exact c33 h h8 h1 _x10 h9 h0
theorem c2153 (_x2 : p 0 2) (_x10 : p 1 5) (_x19 : p 4 5) (_x20 : p 4 6) (_x21 : p 5 6) : False := by
  have h0 : p 0 4 := Classical.byContradiction (fun t => c2152 h t _x10 _x19 _x20 _x21)
  have h1 : ¬ p 0 1 := fun t => c223 h h0 t _x10 _x21 _x20
  have h2 : p 2 3 := Classical.byContradiction (fun t => c2141 h t _x19 _x20 _x21)
  have h3 : ¬ p 3 6 := fun t => c2116 h t _x19 _x21 _x20
  have h4 : ¬ p 2 6 := fun t => c323 h h0 _x2 t _x21 _x19
  have h5 : ¬ p 1 2 := fun t => c87 h h0 _x2 t _x10 _x19
  have h6 : ¬ p 2 5 := fun t => c319 h h0 _x2 t _x21 _x20
  have h7 : ¬ p 3 5 := fun t => c243 h h0 _x2 h2 t _x19
  have h8 : ¬ p 1 3 := fun t => c567 h h0 _x2 h2 t _x10 _x19
  have h9 : p 0 5 := Classical.byContradiction (fun t => c754 h t h1 h5 h4 h3 h7)
  have h10 : p 1 6 := Classical.byContradiction (fun t => c426 h t h8 h7 h6 h4)
  exact c235 h h9 h0 _x20 h10 _x10
theorem c2154 (_x17 : ¬ p 3 5) (_x14 : ¬ p 2 5) (_x2 : ¬ p 0 2) (_x1 : ¬ p 0 1) (_x4 : p 0 4) (_x10 : p 1 5) (_x18 : ¬ p 3 6) (_x19 : p 4 5) : False := by
  have h0 : p 0 6 := Classical.byContradiction (fun t => c294 h t _x2 _x14 _x17 _x18)
  have h1 : p 1 6 := Classical.byContradiction (fun t => c788 h _x2 _x1 t _x18 _x17 _x14)
  exact c233 h h0 _x4 _x19 _x10 h1
theorem c2155 (_x17 : p 3 5) (_x13 : ¬ p 2 4) (_x10 : p 1 5) (_x19 : p 4 5) (_x20 : p 4 6) (_x21 : p 5 6) : False := by
  have h0 : p 0 4 := Classical.byContradiction (fun t => c2152 h t _x10 _x19 _x20 _x21)
  have h1 : ¬ p 0 1 := fun t => c223 h h0 t _x10 _x21 _x20
  have h2 : p 2 3 := Classical.byContradiction (fun t => c2141 h t _x19 _x20 _x21)
  have h3 : ¬ p 3 6 := fun t => c2116 h t _x19 _x21 _x20
  have h4 : ¬ p 0 3 := fun t => c343 h h0 t _x17 _x21 _x20
  have h5 : ¬ p 2 6 := fun t => c485 h t h2 _x17 _x19 _x20
  have h6 : p 1 2 := Classical.byContradiction (fun t => c52 h h4 h1 t h5 h3)
  have h7 : p 1 4 := Classical.byContradiction (fun t => c652 h h4 h1 t _x13 h5 h3)
  exact c363 h h7 h6 h2 _x17 _x19
theorem c2156 (_x13 : ¬ p 2 4) (_x10 : p 1 5) (_x19 : p 4 5) (_x20 : p 4 6) (_x21 : p 5 6) : False := by
  have h0 : ¬ p 0 2 := fun t => c2153 h t _x10 _x19 _x20 _x21
  have h1 : p 0 4 := Classical.byContradiction (fun t => c2152 h t _x10 _x19 _x20 _x21)
  have h2 : ¬ p 0 1 := fun t => c223 h h1 t _x10 _x21 _x20
  have h3 : p 2 3 := Classical.byContradiction (fun t => c2141 h t _x19 _x20 _x21)
  have h4 : ¬ p 3 6 := fun t => c2116 h t _x19 _x21 _x20
  have h5 : ¬ p 3 5 := fun t => c2155 h t _x13 _x10 _x19 _x20 _x21
  have h6 : p 2 5 := Classical.byContradiction (fun t => c2154 h h5 t h0 h2 h1 _x10 h4 _x19)
  have h7 : ¬ p 3 4 := fun t => c483 h h6 h3 t _x20 _x21
  have h8 : p 1 3 := Classical.byContradiction (fun t => c8 h h0 h2 t h7 _x13)
  have h9 : p 1 6 := Classical.byContradiction (fun t => c668 h h0 h2 t h4 h7 _x13)
  have h10 : p 0 6 := Classical.byContradiction (fun t => c270 h t h0 _x13 h7 h4)
  exact c1999 h h10 h1 _x19 h6 h3 h8 h9
theorem c2157 (_x10 : p 1 5) (_x19 : p 4 5) (_x20 : p 4 6) (_x21 : p 5 6) : False := by
  have h0 : p 2 3 := Classical.byContradiction (fun t => c2141 h t _x19 _x20 _x21)
  have h1 : ¬ p 3 6 := fun t => c2116 h t _x19 _x21 _x20
  have h2 : p 0 4 := Classical.byContradiction (fun t => c2152 h t _x10 _x19 _x20 _x21)
  have h3 : ¬ p 0 1 := fun t => c223 h h2 t _x10 _x21 _x20
  have h4 : ¬ p 0 2 := fun t => c2153 h t _x10 _x19 _x20 _x21
  have h5 : p 2 4 := Classical.byContradiction (fun t => c2156 h t _x10 _x19 _x20 _x21)
  have h6 : ¬ p 3 5 := fun t => c487 h h5 h0 t _x21 _x20
  have h7 : ¬ p 1 2 := fun t => c435 h _x10 t h5 _x20 _x21
  have h8 : ¬ p 1 3 := fun t => c373 h _x10 t h0 h5 _x19
  have h9 : p 2 5 := Classical.byContradiction (fun t => c2154 h h6 t h4 h3 h2 _x10 h1 _x19)
  have h10 : p 0 6 := Classical.byContradiction (fun t => c62 h t h4 h7 h8 h1)
  exact c325 h h10 h2 h5 h9 _x21
theorem c2158 (_x17 : ¬ p 3 5) (_x16 : ¬ p 3 4) (_x14 : p 2 5) (_x1 : ¬ p 0 1) (_x2 : ¬ p 0 2) (_x4 : p 0 4) (_x10 : ¬ p 1 5) (_x18 : ¬ p 3 6) (_x21 : p 5 6) : False := by
  have h0 : p 0 6 := Classical.byContradiction (fun t => c198 h t _x1 _x10 _x17 _x18)
  have h1 : p 2 4 := Classical.byContradiction (fun t => c548 h _x2 _x1 _x10 _x17 _x16 t)
  exact c325 h h0 _x4 h1 _x14 _x21
theorem c2159 (_x14 : p 2 5) (_x1 : ¬ p 0 1) (_x2 : ¬ p 0 2) (_x4 : p 0 4) (_x19 : p 4 5) (_x20 : p 4 6) (_x21 : p 5 6) : False := by
  have h0 : ¬ p 1 5 := fun t => c2157 h t _x19 _x20 _x21
  have h1 : p 2 3 := Classical.byContradiction (fun t => c2141 h t _x19 _x20 _x21)
  have h2 : ¬ p 3 6 := fun t => c2116 h t _x19 _x21 _x20
  have h3 : ¬ p 3 4 := fun t => c483 h _x14 h1 t _x20 _x21
  have h4 : ¬ p 0 3 := fun t => c255 h _x4 t h1 _x14 _x19
  have h5 : p 3 5 := Classical.byContradiction (fun t => c2158 h t h3 _x14 _x1 _x2 _x4 h0 h2 _x21)
  have h6 : ¬ p 2 6 := fun t => c485 h t h1 h5 _x19 _x20
  have h7 : ¬ p 2 4 := fun t => c487 h t h1 h5 _x21 _x20
  have h8 : p 1 3 := Classical.byContradiction (fun t => c56 h _x2 _x1 t h2 h6)
  have h9 : p 1 6 := Classical.byContradiction (fun t => c664 h h4 _x1 t h6 h7 h3)
  exact c461 h h9 h8 h5 _x19 _x20
theorem c2160 (_x17 : p 3 5) (_x14 : ¬ p 2 5) (_x1 : ¬ p 0 1) (_x4 : p 0 4) (_x19 : p 4 5) (_x20 : p 4 6) (_x21 : p 5 6) : False := by
  have h0 : ¬ p 1 5 := fun t => c2157 h t _x19 _x20 _x21
  have h1 : p 2 3 := Classical.byContradiction (fun t => c2141 h t _x19 _x20 _x21)
  have h2 : ¬ p 3 6 := fun t => c2116 h t _x19 _x21 _x20
  have h3 : ¬ p 0 3 := fun t => c343 h _x4 t _x17 _x21 _x20
  have h4 : ¬ p 2 6 := fun t => c485 h t h1 _x17 _x19 _x20
  exact c772 h h3 _x1 h0 _x14 h4 h2
theorem c2161 (_x1 : ¬ p 0 1) (_x2 : ¬ p 0 2) (_x4 : p 0 4) (_x19 : p 4 5) (_x20 : p 4 6) (_x21 : p 5 6) : False := by
  have h0 : ¬ p 1 5 := fun t => c2157 h t _x19 _x20 _x21
  have h1 : p 2 3 := Classical.byContradiction (fun t => c2141 h t _x19 _x20 _x21)
  have h2 : ¬ p 3 6 := fun t => c2116 h t _x19 _x21 _x20
  have h3 : ¬ p 2 5 := fun t => c2159 h t _x1 _x2 _x4 _x19 _x20 _x21
  have h4 : ¬ p 3 5 := fun t => c2160 h t h3 _x1 _x4 _x19 _x20 _x21
  have h5 : p 0 6 := Classical.byContradiction (fun t => c198 h t _x1 h0 h4 h2)
  have h6 : p 2 6 := Classical.byContradiction (fun t => c776 h _x2 _x1 h0 h4 h2 t)
  have h7 : p 1 3 := Classical.byContradiction (fun t => c32 h _x2 _x1 t h4 h3)
  have h8 : ¬ p 1 4 := fun t => c399 h t h7 h1 h6 _x20
  have h9 : ¬ p 3 4 := fun t => c287 h h5 _x4 t h1 h6
  exact c536 h _x2 _x1 h8 h9 h4 h3
theorem c2162 (_x14 : ¬ p 2 5) (_x2 : ¬ p 0 2) (_x4 : p 0 4) (_x19 : p 4 5) (_x20 : p 4 6) (_x21 : p 5 6) : False := by
  have h0 : p 0 1 := Classical.byContradiction (fun t => c2161 h t _x2 _x4 _x19 _x20 _x21)
  have h1 : ¬ p 1 6 := fun t => c227 h _x4 h0 t _x21 _x19
  have h2 : ¬ p 1 5 := fun t => c2157 h t _x19 _x20 _x21
  have h3 : p 2 3 := Classical.byContradiction (fun t => c2141 h t _x19 _x20 _x21)
  have h4 : ¬ p 3 6 := fun t => c2116 h t _x19 _x21 _x20
  have h5 : p 0 6 := Classical.byContradiction (fun t => c138 h t _x2 _x14 h2 h1)
  have h6 : p 0 3 := Classical.byContradiction (fun t => c816 h t _x2 _x14 h2 h1 h4)
  have h7 : ¬ p 1 4 := fun t => c217 h h5 h0 t _x19 _x21
  have h8 : ¬ p 3 5 := fun t => c341 h h5 h6 t _x19 _x20
  have h9 : ¬ p 2 4 := fun t => c277 h h5 h6 h3 t _x20
  have h10 : ¬ p 2 6 := fun t => c279 h _x4 h6 h3 t _x20
  exact c1316 h h2 h7 h9 h10 h4 h8
theorem c2163 (_x2 : ¬ p 0 2) (_x4 : p 0 4) (_x19 : p 4 5) (_x20 : p 4 6) (_x21 : p 5 6) : False := by
  have h0 : p 2 3 := Classical.byContradiction (fun t => c2141 h t _x19 _x20 _x21)
  have h1 : ¬ p 3 6 := fun t => c2116 h t _x19 _x21 _x20
  have h2 : p 0 1 := Classical.byContradiction (fun t => c2161 h t _x2 _x4 _x19 _x20 _x21)
  have h3 : ¬ p 1 6 := fun t => c227 h _x4 h2 t _x21 _x19
  have h4 : p 2 5 := Classical.byContradiction (fun t => c2162 h t _x2 _x4 _x19 _x20 _x21)
  have h5 : ¬ p 0 3 := fun t => c255 h _x4 t h0 h4 _x19
  have h6 : ¬ p 1 2 := fun t => c871 h _x4 h2 t h4 _x21 _x20
  exact c64 h h5 _x2 h6 h3 h1
theorem c2164 (_x4 : p 0 4) (_x19 : p 4 5) (_x20 : p 4 6) (_x21 : p 5 6) : False := by
  have h0 : ¬ p 1 5 := fun t => c2157 h t _x19 _x20 _x21
  have h1 : p 2 3 := Classical.byContradiction (fun t => c2141 h t _x19 _x20 _x21)
  have h2 : ¬ p 3 6 := fun t => c2116 h t _x19 _x21 _x20
  have h3 : p 0 2 := Classical.byContradiction (fun t => c2163 h t _x4 _x19 _x20 _x21)
  have h4 : ¬ p 2 6 := fun t => c323 h _x4 h3 t _x21 _x19
  have h5 : ¬ p 2 5 := fun t => c319 h _x4 h3 t _x21 _x20
  have h6 : ¬ p 3 5 := fun t => c243 h _x4 h3 h1 t _x19
  have h7 : p 1 3 := Classical.byContradiction (fun t => c428 h h0 t h2 h4 h5)
  have h8 : p 1 2 := Classical.byContradiction (fun t => c418 h h0 t h4 h2 h6)
  have h9 : ¬ p 1 6 := fun t => c687 h _x4 h3 h1 h7 t _x20
  have h10 : ¬ p 3 4 := fun t => c13 h _x4 h3 h8 h7 t
  have h11 : ¬ p 1 4 := fun t => c17 h _x4 h3 h1 h7 t
  exact c1322 h h9 h11 h10 h6 h5 h4
theorem c2165 (_x9 : ¬ p 1 4) (_x8 : p 1 3) (_x15 : ¬ p 2 6) (_x17 : ¬ p 3 5) (_x7 : p 1 2) (_x4 : ¬ p 0 4) (_x10 : ¬ p 1 5) (_x18 : ¬ p 3 6) (_x20 : p 4 6) : False := by
  have h0 : p 2 4 := Classical.byContradiction (fun t => c1316 h _x10 _x9 t _x15 _x18 _x17)
  have h1 : p 0 3 := Classical.byContradiction (fun t => c164 h _x4 t _x17 _x10 _x9)
  have h2 : p 0 6 := Classical.byContradiction (fun t => c1074 h t _x4 _x9 _x10 _x17 _x18)
  exact c709 h h2 h1 _x8 _x7 h0 _x20
theorem c2166 (_x15 : ¬ p 2 6) (_x17 : ¬ p 3 5) (_x7 : p 1 2) (_x11 : ¬ p 1 6) (_x14 : ¬ p 2 5) (_x2 : p 0 2) (_x4 : ¬ p 0 4) (_x10 : ¬ p 1 5) (_x12 : p 2 3) (_x18 : ¬ p 3 6) (_x19 : p 4 5) (_x20 : p 4 6) : False := by
  have h0 : p 1 3 := Classical.byContradiction (fun t => c428 h _x10 t _x18 _x15 _x14)
  have h1 : p 1 4 := Classical.byContradiction (fun t => c2165 h t h0 _x15 _x17 _x7 _x4 _x10 _x18 _x20)
  have h2 : ¬ p 0 5 := fun t => c85 h t _x2 _x7 h1 _x19
  have h3 : p 0 3 := Classical.byContradiction (fun t => c212 h h2 t _x18 _x11 _x10)
  have h4 : p 0 1 := Classical.byContradiction (fun t => c202 h h2 t _x11 _x18 _x17)
  have h5 : p 2 4 := Classical.byContradiction (fun t => c964 h h2 _x4 t _x15 _x11 _x10)
  exact c9 h h3 h4 h1 h5 _x12
theorem c2167 (_x15 : p 2 6) (_x11 : ¬ p 1 6) (_x2 : p 0 2) (_x19 : p 4 5) (_x20 : p 4 6) (_x21 : p 5 6) : False := by
  have h0 : ¬ p 0 4 := fun t => c2164 h t _x19 _x20 _x21
  have h1 : ¬ p 1 5 := fun t => c2157 h t _x19 _x20 _x21
  have h2 : p 2 3 := Classical.byContradiction (fun t => c2141 h t _x19 _x20 _x21)
  have h3 : ¬ p 3 6 := fun t => c2116 h t _x19 _x21 _x20
  have h4 : ¬ p 0 5 := fun t => c321 h t _x2 _x15 _x20 _x19
  have h5 : ¬ p 3 4 := fun t => c481 h _x15 h2 t _x19 _x21
  exact c1084 h h4 h0 h5 h3 _x11 h1
theorem c2168 (_x7 : p 1 2) (_x11 : ¬ p 1 6) (_x14 : ¬ p 2 5) (_x2 : p 0 2) (_x19 : p 4 5) (_x20 : p 4 6) (_x21 : p 5 6) : False := by
  have h0 : ¬ p 1 5 := fun t => c2157 h t _x19 _x20 _x21
  have h1 : ¬ p 3 6 := fun t => c2116 h t _x19 _x21 _x20
  have h2 : ¬ p 2 6 := fun t => c2167 h t _x11 _x2 _x19 _x20 _x21
  have h3 : p 1 3 := Classical.byContradiction (fun t => c428 h h0 t h1 h2 _x14)
  have h4 : ¬ p 0 4 := fun t => c2164 h t _x19 _x20 _x21
  have h5 : p 2 3 := Classical.byContradiction (fun t => c2141 h t _x19 _x20 _x21)
  have h6 : p 3 5 := Classical.byContradiction (fun t => c2166 h h2 t _x7 _x11 _x14 _x2 h4 h0 h5 h1 _x19 _x20)
  have h7 : ¬ p 1 4 := fun t => c463 h t h3 h6 _x21 _x20
  have h8 : ¬ p 2 4 := fun t => c487 h t h5 h6 _x21 _x20
  have h9 : ¬ p 0 6 := fun t => c289 h t _x2 h5 h6 _x21
  have h10 : ¬ p 0 5 := fun t => c37 h t _x2 _x7 h3 h6
  exact c980 h h9 h10 _x14 h8 h7 _x11
theorem c2169 (_x11 : ¬ p 1 6) (_x14 : ¬ p 2 5) (_x2 : p 0 2) (_x19 : p 4 5) (_x20 : p 4 6) (_x21 : p 5 6) : False := by
  have h0 : ¬ p 0 4 := fun t => c2164 h t _x19 _x20 _x21
  have h1 : ¬ p 1 5 := fun t => c2157 h t _x19 _x20 _x21
  have h2 : p 2 3 := Classical.byContradiction (fun t => c2141 h t _x19 _x20 _x21)
  have h3 : ¬ p 3 6 := fun t => c2116 h t _x19 _x21 _x20
  have h4 : ¬ p 2 6 := fun t => c2167 h t _x11 _x2 _x19 _x20 _x21
  have h5 : ¬ p 1 2 := fun t => c2168 h t _x11 _x14 _x2 _x19 _x20 _x21
  have h6 : p 3 5 := Classical.byContradiction (fun t => c418 h h1 h5 h4 h3 t)
  have h7 : ¬ p 2 4 := fun t => c487 h t h2 h6 _x21 _x20
  have h8 : ¬ p 0 6 := fun t => c289 h t _x2 h2 h6 _x21
  exact c962 h h8 h0 h7 _x14 h1 _x11
theorem c2170 (_x17 : p 3 5) (_x11 : p 1 6) (_x14 : ¬ p 2 5) (_x10 : ¬ p 1 5) (_x12 : p 2 3) (_x18 : ¬ p 3 6) (_x19 : p 4 5) (_x20 : p 4 6) : False := by
  have h0 : ¬ p 2 6 := fun t => c485 h t _x12 _x17 _x19 _x20
  have h1 : ¬ p 1 3 := fun t => c461 h _x11 t _x17 _x19 _x20
  exact c428 h _x10 h1 _x18 h0 _x14
theorem c2171 (_x7 : ¬ p 1 2) (_x14 : ¬ p 2 5) (_x2 : p 0 2) (_x19 : p 4 5) (_x20 : p 4 6) (_x21 : p 5 6) : False := by
  have h0 : ¬ p 3 6 := fun t => c2116 h t _x19 _x21 _x20
  have h1 : p 2 3 := Classical.byContradiction (fun t => c2141 h t _x19 _x20 _x21)
  have h2 : ¬ p 1 5 := fun t => c2157 h t _x19 _x20 _x21
  have h3 : p 1 6 := Classical.byContradiction (fun t => c2169 h t _x14 _x2 _x19 _x20 _x21)
  have h4 : ¬ p 3 5 := fun t => c2170 h t h3 _x14 h2 h1 h0 _x19 _x20
  have h5 : ¬ p 0 4 := fun t => c2164 h t _x19 _x20 _x21
  have h6 : p 2 6 := Classical.byContradiction (fun t => c418 h h2 _x7 t h0 h4)
  have h7 : ¬ p 0 5 := fun t => c321 h t _x2 h6 _x20 _x19
  have h8 : ¬ p 3 4 := fun t => c481 h h6 h1 t _x19 _x21
  have h9 : p 1 4 := Classical.byContradiction (fun t => c94 h h7 h5 t _x7 _x14)
  have h10 : p 0 1 := Classical.byContradiction (fun t => c154 h h5 t h2 h4 h8)
  exact c103 h _x2 h10 h9 _x20 h6
theorem c2172 (_x14 : ¬ p 2 5) (_x2 : p 0 2) (_x19 : p 4 5) (_x20 : p 4 6) (_x21 : p 5 6) : False := by
  have h0 : ¬ p 0 4 := fun t => c2164 h t _x19 _x20 _x21
  have h1 : ¬ p 1 5 := fun t => c2157 h t _x19 _x20 _x21
  have h2 : p 2 3 := Classical.byContradiction (fun t => c2141 h t _x19 _x20 _x21)
  have h3 : ¬ p 3 6 := fun t => c2116 h t _x19 _x21 _x20
  have h4 : p 1 6 := Classical.byContradiction (fun t => c2169 h t _x14 _x2 _x19 _x20 _x21)
  have h5 : ¬ p 3 5 := fun t => c2170 h t h4 _x14 h1 h2 h3 _x19 _x20
  have h6 : p 1 2 := Classical.byContradiction (fun t => c2171 h t _x14 _x2 _x19 _x20 _x21)
  have h7 : ¬ p 2 4 := fun t => c433 h h4 h6 t _x19 _x21
  have h8 : ¬ p 0 5 := fun t => c135 h t _x2 h6 h4 _x21
  have h9 : p 0 1 := Classical.byContradiction (fun t => c82 h h0 t h1 _x14 h7)
  have h10 : p 0 3 := Classical.byContradiction (fun t => c260 h h0 t h5 _x14 h7)
  have h11 : p 2 6 := Classical.byContradiction (fun t => c1196 h h8 h0 h7 t h3 h5)
  exact c57 h h10 h9 h4 h11 h2
theorem c2173 (_x17 : ¬ p 3 5) (_x6 : ¬ p 0 6) (_x16 : ¬ p 3 4) (_x14 : p 2 5) (_x2 : p 0 2) (_x4 : ¬ p 0 4) (_x10 : ¬ p 1 5) (_x18 : ¬ p 3 6) (_x19 : p 4 5) : False := by
  have h0 : p 0 1 := Classical.byContradiction (fun t => c154 h _x4 t _x10 _x17 _x16)
  have h1 : p 1 4 := Classical.byContradiction (fun t => c1074 h _x6 _x4 t _x10 _x17 _x18)
  exact c79 h _x2 h0 h1 _x19 _x14
theorem c2174 (_x1 : p 0 1) (_x3 : p 0 3) (_x17 : p 3 5) (_x16 : ¬ p 3 4) (_x14 : p 2 5) (_x2 : p 0 2) (_x4 : ¬ p 0 4) (_x19 : p 4 5) (_x20 : p 4 6) : False := by
  have h0 : ¬ p 0 6 := fun t => c317 h t _x2 _x14 _x19 _x20
  have h1 : ¬ p 1 6 := fun t => c1027 h _x3 _x1 t _x20 _x19 _x17
  have h2 : ¬ p 1 3 := fun t => c31 h _x2 _x1 t _x17 _x14
  exact c192 h h0 _x4 _x16 h2 h1
theorem c2175 (_x2 : p 0 2) (_x19 : p 4 5) (_x20 : p 4 6) (_x21 : p 5 6) : False := by
  have h0 : ¬ p 0 4 := fun t => c2164 h t _x19 _x20 _x21
  have h1 : ¬ p 1 5 := fun t => c2157 h t _x19 _x20 _x21
  have h2 : p 2 3 := Classical.byContradiction (fun t => c2141 h t _x19 _x20 _x21)
  have h3 : ¬ p 3 6 := fun t => c2116 h t _x19 _x21 _x20
  have h4 : p 2 5 := Classical.byContradiction (fun t => c2172 h t _x2 _x19 _x20 _x21)
  have h5 : ¬ p 3 4 := fun t => c483 h h4 h2 t _x20 _x21
  have h6 : ¬ p 0 6 := fun t => c317 h t _x2 h4 _x19 _x20
  have h7 : p 3 5 := Classical.byContradiction (fun t => c2173 h t h6 h5 h4 _x2 h0 h1 h3 _x19)
  have h8 : ¬ p 2 6 := fun t => c485 h t h2 h7 _x19 _x20
  have h9 : ¬ p 2 4 := fun t => c487 h t h2 h7 _x21 _x20
  have h10 : p 0 3 := Classical.byContradiction (fun t => c284 h h0 t h3 h8 h9)
  have h11 : ¬ p 0 1 := fun t => c2174 h t h10 h7 h5 h4 _x2 h0 _x19 _x20
  have h12 : p 1 6 := Classical.byContradiction (fun t => c178 h h0 h11 t h3 h5)
  have h13 : p 1 3 := Classical.byContradiction (fun t => c642 h h6 h11 t h5 h9 h8)
  exact c1277 h h12 h13 h2 h4 _x19 _x20
theorem c2176 (_x14 : p 2 5) (_x19 : p 4 5) (_x20 : p 4 6) (_x21 : p 5 6) : False := by
  have h0 : ¬ p 0 2 := fun t => c2175 h t _x19 _x20 _x21
  have h1 : ¬ p 0 4 := fun t => c2164 h t _x19 _x20 _x21
  have h2 : ¬ p 1 5 := fun t => c2157 h t _x19 _x20 _x21
  have h3 : p 2 3 := Classical.byContradiction (fun t => c2141 h t _x19 _x20 _x21)
  have h4 : ¬ p 3 6 := fun t => c2116 h t _x19 _x21 _x20
  have h5 : ¬ p 3 4 := fun t => c483 h _x14 h3 t _x20 _x21
  have h6 : p 2 6 := Classical.byContradiction (fun t => c274 h h1 h0 t h4 h5)
  have h7 : ¬ p 3 5 := fun t => c485 h h6 h3 t _x19 _x20
  have h8 : p 0 1 := Classical.byContradiction (fun t => c154 h h1 t h2 h7 h5)
  have h9 : p 1 2 := Classical.byContradiction (fun t => c562 h h1 h0 t h2 h7 h5)
  have h10 : ¬ p 0 5 := fun t => c123 h t h8 h9 h6 _x21
  have h11 : ¬ p 1 6 := fun t => c437 h t h9 _x14 _x19 _x20
  exact c1084 h h10 h1 h5 h4 h11 h2
theorem c2177 (_x17 : ¬ p 3 5) (_x14 : ¬ p 2 5) (_x2 : ¬ p 0 2) (_x4 : ¬ p 0 4) (_x10 : ¬ p 1 5) (_x12 : p 2 3) (_x18 : ¬ p 3 6) (_x19 : p 4 5) (_x21 : p 5 6) : False := by
  have h0 : p 1 4 := Classical.byContradiction (fun t => c92 h _x4 _x2 _x14 _x10 t)
  have h1 : p 3 4 := Classical.byContradiction (fun t => c250 h _x4 _x2 _x14 _x17 t)
  have h2 : p 0 6 := Classical.byContradiction (fun t => c294 h t _x2 _x14 _x17 _x18)
  have h3 : ¬ p 2 6 := fun t => c481 h t _x12 h1 _x19 _x21
  have h4 : ¬ p 0 1 := fun t => c217 h h2 t h0 _x19 _x21
  exact c776 h _x2 h4 _x10 _x17 _x18 h3
theorem c2178 (_x19 : p 4 5) (_x20 : p 4 6) (_x21 : p 5 6) : False := by
  have h0 : ¬ p 3 6 := fun t => c2116 h t _x19 _x21 _x20
  have h1 : p 2 3 := Classical.byContradiction (fun t => c2141 h t _x19 _x20 _x21)
  have h2 : ¬ p 1 5 := fun t => c2157 h t _x19 _x20 _x21
  have h3 : ¬ p 0 4 := fun t => c2164 h t _x19 _x20 _x21
  have h4 : ¬ p 0 2 := fun t => c2175 h t _x19 _x20 _x21
  have h5 : ¬ p 2 5 := fun t => c2176 h t _x19 _x20 _x21
  have h6 : p 1 4 := Classical.byContradiction (fun t => c92 h h3 h4 h5 h2 t)
  have h7 : p 3 5 := Classical.byContradiction (fun t => c2177 h t h5 h4 h3 h2 h1 h0 _x19 _x21)
  have h8 : ¬ p 2 6 := fun t => c485 h t h1 h7 _x19 _x20
  have h9 : ¬ p 1 3 := fun t => c463 h h6 t h7 _x21 _x20
  exact c428 h h2 h9 h0 h8 h5
theorem c2179 (_x4 : ¬ p 0 4) (_x12 : p 2 3) (_x2 : ¬ p 0 2) (_x17 : p 3 5) (_x10 : ¬ p 1 5) (_x14 : ¬ p 2 5) (_x20 : p 4 6) (_x21 : p 5 6) : False := by
  have h0 : ¬ p 4 5 := fun t => c2178 h t _x20 _x21
  have h1 : p 1 4 := Classical.byContradiction (fun t => c92 h _x4 _x2 _x14 _x10 t)
  have h2 : p 1 2 := Classical.byContradiction (fun t => c88 h _x4 _x2 t _x10 h0)
  exact c1231 h h1 h2 _x12 _x17 _x21 _x20
theorem c2180 (_x12 : p 2 3) (_x2 : ¬ p 0 2) (_x17 : p 3 5) (_x10 : ¬ p 1 5) (_x14 : ¬ p 2 5) (_x20 : p 4 6) (_x21 : p 5 6) : False := by
  have h0 : ¬ p 4 5 := fun t => c2178 h t _x20 _x21
  have h1 : ¬ p 2 4 := fun t => c487 h t _x12 _x17 _x21 _x20
  have h2 : p 0 1 := Classical.byContradiction (fun t => c84 h _x2 t _x10 h0 h1)
  have h3 : p 0 4 := Classical.byContradiction (fun t => c2179 h t _x12 _x2 _x17 _x10 _x14 _x20 _x21)
  have h4 : ¬ p 0 3 := fun t => c343 h h3 t _x17 _x21 _x20
  have h5 : ¬ p 1 3 := fun t => c991 h h3 h2 t _x17 _x21 _x20
  exact c580 h h4 _x2 h1 h0 _x10 h5
theorem c2181 (_x4 : p 0 4) (_x11 : p 1 6) (_x2 : ¬ p 0 2) (_x17 : p 3 5) (_x10 : ¬ p 1 5) (_x14 : ¬ p 2 5) (_x20 : p 4 6) (_x21 : p 5 6) : False := by
  have h0 : ¬ p 2 3 := fun t => c2180 h t _x2 _x17 _x10 _x14 _x20 _x21
  have h1 : ¬ p 4 5 := fun t => c2178 h t _x20 _x21
  have h2 : ¬ p 0 3 := fun t => c343 h _x4 t _x17 _x21 _x20
  have h3 : p 3 4 := Classical.byContradiction (fun t => c252 h h2 _x2 _x14 h1 t)
  have h4 : p 0 1 := Classical.byContradiction (fun t => c34 h h2 t _x10 _x14 h0)
  exact c1029 h _x4 h4 _x11 _x21 _x17 h3
theorem c2182 (_x2 : ¬ p 0 2) (_x17 : p 3 5) (_x10 : ¬ p 1 5) (_x18 : ¬ p 3 6) (_x14 : ¬ p 2 5) (_x20 : p 4 6) (_x21 : p 5 6) : False := by
  have h0 : ¬ p 4 5 := fun t => c2178 h t _x20 _x21
  have h1 : ¬ p 2 3 := fun t => c2180 h t _x2 _x17 _x10 _x14 _x20 _x21
  have h2 : p 1 6 := Classical.byContradiction (fun t => c430 h t _x10 _x14 h1 _x18)
  have h3 : ¬ p 0 4 := fun t => c2181 h t h2 _x2 _x17 _x10 _x14 _x20 _x21
  have h4 : p 0 3 := Classical.byContradiction (fun t => c256 h h3 t h1 _x14 h0)
  have h5 : p 1 4 := Classical.byContradiction (fun t => c92 h h3 _x2 _x14 _x10 t)
  have h6 : p 1 3 := Classical.byContradiction (fun t => c568 h h3 _x2 h1 t _x10 h0)
  have h7 : p 0 6 := Classical.byContradiction (fun t => c1206 h t h3 h0 _x14 h1 _x18)
  exact c181 h h7 h4 h6 h5 _x20
theorem c2183 (_x4 : ¬ p 0 4) (_x11 : p 1 6) (_x12 : ¬ p 2 3) (_x2 : p 0 2) (_x17 : p 3 5) (_x10 : ¬ p 1 5) (_x14 : ¬ p 2 5) (_x20 : p 4 6) (_x21 : p 5 6) : False := by
  have h0 : ¬ p 4 5 := fun t => c2178 h t _x20 _x21
  have h1 : p 0 3 := Classical.byContradiction (fun t => c256 h _x4 t _x12 _x14 h0)
  have h2 : ¬ p 2 4 := fun t => c1127 h h1 _x2 t _x20 _x21 _x17
  have h3 : ¬ p 0 1 := fun t => c203 h h1 t _x11 _x21 _x17
  exact c82 h _x4 h3 _x10 _x14 h2
theorem c2184 (_x12 : ¬ p 2 3) (_x17 : p 3 5) (_x10 : ¬ p 1 5) (_x18 : ¬ p 3 6) (_x14 : ¬ p 2 5) (_x20 : p 4 6) (_x21 : p 5 6) : False := by
  have h0 : p 0 2 := Classical.byContradiction (fun t => c2182 h t _x17 _x10 _x18 _x14 _x20 _x21)
  have h1 : ¬ p 4 5 := fun t => c2178 h t _x20 _x21
  have h2 : p 1 6 := Classical.byContradiction (fun t => c430 h t _x10 _x14 _x12 _x18)
  have h3 : p 0 4 := Classical.byContradiction (fun t => c2183 h t h2 _x12 h0 _x17 _x10 _x14 _x20 _x21)
  have h4 : ¬ p 0 3 := fun t => c343 h h3 t _x17 _x21 _x20
  have h5 : ¬ p 1 2 := fun t => c111 h h3 h0 t h2 _x20
  have h6 : p 0 1 := Classical.byContradiction (fun t => c34 h h4 t _x10 _x14 _x12)
  have h7 : p 3 4 := Classical.byContradiction (fun t => c362 h _x10 h5 _x12 t h1)
  have h8 : p 0 5 := Classical.byContradiction (fun t => c48 h t h4 _x12 h5 _x10)
  exact c1025 h h8 h6 h2 _x20 h7 _x17
theorem c2185 (_x17 : p 3 5) (_x10 : ¬ p 1 5) (_x18 : ¬ p 3 6) (_x14 : ¬ p 2 5) (_x20 : p 4 6) (_x21 : p 5 6) : False := by
  have h0 : ¬ p 4 5 := fun t => c2178 h t _x20 _x21
  have h1 : p 0 2 := Classical.byContradiction (fun t => c2182 h t _x17 _x10 _x18 _x14 _x20 _x21)
  have h2 : p 2 3 := Classical.byContradiction (fun t => c2184 h t _x17 _x10 _x18 _x14 _x20 _x21)
  have h3 : ¬ p 2 4 := fun t => c487 h t h2 _x17 _x21 _x20
  have h4 : ¬ p 0 4 := fun t => c1111 h t h1 h2 _x17 _x21 _x20
  have h5 : ¬ p 0 6 := fun t => c289 h t h1 h2 _x17 _x21
  have h6 : p 0 1 := Classical.byContradiction (fun t => c82 h h4 t _x10 _x14 h3)
  have h7 : p 1 6 := Classical.byContradiction (fun t => c234 h h5 h4 h0 _x10 t)
  exact c791 h h1 h6 h7 _x21 _x17 h2
theorem c2186 (_x4 : ¬ p 0 4) (_x12 : p 2 3) (_x2 : p 0 2) (_x17 : ¬ p 3 5) (_x10 : ¬ p 1 5) (_x18 : ¬ p 3 6) (_x14 : ¬ p 2 5) (_x19 : ¬ p 4 5) (_x20 : p 4 6) : False := by
  have h0 : p 0 6 := Classical.byContradiction (fun t => c354 h t _x4 _x19 _x17 _x18)
  have h1 : ¬ p 3 4 := fun t => c265 h h0 _x2 _x12 t _x20
  have h2 : p 2 6 := Classical.byContradiction (fun t => c504 h t _x14 _x19 h1 _x18)
  have h3 : p 1 6 := Classical.byContradiction (fun t => c480 h t _x10 _x19 h1 _x18)
  have h4 : p 0 1 := Classical.byContradiction (fun t => c154 h _x4 t _x10 _x17 h1)
  have h5 : ¬ p 1 4 := fun t => c103 h _x2 h4 t _x20 h2
  have h6 : ¬ p 0 3 := fun t => c57 h t h4 h3 h2 _x12
  exact c164 h _x4 h6 _x17 _x10 h5
end A5.SevenCirc
