import A5Seven009
namespace A5.SevenCert
variable {p : Coloring} (h : Bad p)
include h
theorem c2015 (_x13 : p false 2 4) (_x8 : p false 1 3) (_x1 : p false 0 1) (_x3 : p false 0 3) (_x5 : p false 0 5) (_x12 : p false 2 3) (_x7 : p false 1 2) (_x10 : p false 1 5) (_x2 : p false 0 2) (_x14 : p false 2 5) : False := by
  have h0 : ¬ p false 0 6 := fun t => c2012 h t _x8 _x1 _x3 _x5 _x12 _x7 _x10 _x2 _x14
  have h1 : ¬ p false 3 4 := fun t => c124 h _x5 _x3 t _x13 _x7 _x10
  have h2 : ¬ p false 4 5 := fun t => c66 h _x3 _x1 _x10 t _x13 _x12
  have h3 : ¬ p false 1 4 := fun t => c118 h _x5 _x3 _x12 _x13 t _x10
  have h4 : ¬ p false 0 4 := fun t => c136 h _x5 t _x13 _x12 _x8 _x10
  have h5 : p false 1 6 := Classical.byContradiction (fun t => c2014 h t h4 h3 h2 h1 h0 _x8 _x1 _x3 _x5 _x7 _x2 _x14)
  have h6 : ¬ p false 3 6 := fun t => c328 h _x5 _x2 _x12 t h5 _x10
  have h7 : ¬ p false 5 6 := fun t => c306 h _x3 _x1 h5 t _x14 _x12
  have h8 : ¬ p false 2 6 := fun t => c360 h _x5 _x3 _x12 t h5 _x10
  exact c2003 h _x13 h8 h0 h7 _x8 _x3 _x1 h6 _x12 _x5 _x7 _x10
theorem c2016 (_x11 : p false 1 6) (_x8 : p false 1 3) (_x1 : p false 0 1) (_x3 : p false 0 3) (_x5 : p false 0 5) (_x12 : p false 2 3) (_x7 : p false 1 2) (_x10 : p false 1 5) (_x2 : p false 0 2) (_x14 : p false 2 5) : False := by
  have h0 : ¬ p false 2 4 := fun t => c2015 h t _x8 _x1 _x3 _x5 _x12 _x7 _x10 _x2 _x14
  have h1 : ¬ p false 0 6 := fun t => c2012 h t _x8 _x1 _x3 _x5 _x12 _x7 _x10 _x2 _x14
  have h2 : ¬ p false 3 6 := fun t => c328 h _x5 _x2 _x12 t _x11 _x10
  have h3 : ¬ p false 5 6 := fun t => c306 h _x3 _x1 _x11 t _x14 _x12
  have h4 : ¬ p false 2 6 := fun t => c360 h _x5 _x3 _x12 t _x11 _x10
  have h5 : p false 1 4 := Classical.byContradiction (fun t => c2005 h t h0 h4 h1 h3 _x8 _x1 h2 _x12 _x5 _x7 _x10 _x2 _x14)
  have h6 : ¬ p false 4 5 := fun t => c54 h _x3 _x1 h5 t _x14 _x12
  have h7 : ¬ p false 3 4 := fun t => c50 h _x5 _x1 h5 t _x12 _x14
  have h8 : ¬ p false 0 4 := fun t => c120 h t _x3 _x12 _x14 _x10 h5
  exact c1818 h h8 h0 h7 h6 h1 h4 h2 h3
theorem c2017 (_x18 : ¬ p false 3 6) (_x4 : ¬ p false 0 4) (_x16 : ¬ p false 3 4) (_x19 : ¬ p false 4 5) (_x11 : ¬ p false 1 6) (_x13 : ¬ p false 2 4) (_x6 : ¬ p false 0 6) (_x8 : p false 1 3) (_x3 : p false 0 3) (_x5 : p false 0 5) (_x7 : p false 1 2) : False := by
  have h0 : p false 5 6 := Classical.byContradiction (fun t => c1819 h _x4 _x13 _x16 _x19 _x6 _x11 _x18 t)
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c1821 h _x4 _x13 _x16 _x19 _x6 _x11 t _x18)
  exact c348 h _x5 _x3 _x8 _x7 h1 h0
theorem c2018 (_x9 : p false 1 4) (_x8 : p false 1 3) (_x1 : p false 0 1) (_x3 : p false 0 3) (_x5 : p false 0 5) (_x12 : p false 2 3) (_x7 : p false 1 2) (_x10 : p false 1 5) (_x2 : p false 0 2) (_x14 : p false 2 5) : False := by
  have h0 : ¬ p false 1 6 := fun t => c2016 h t _x8 _x1 _x3 _x5 _x12 _x7 _x10 _x2 _x14
  have h1 : ¬ p false 2 4 := fun t => c2015 h t _x8 _x1 _x3 _x5 _x12 _x7 _x10 _x2 _x14
  have h2 : ¬ p false 0 6 := fun t => c2012 h t _x8 _x1 _x3 _x5 _x12 _x7 _x10 _x2 _x14
  have h3 : ¬ p false 4 5 := fun t => c54 h _x3 _x1 _x9 t _x14 _x12
  have h4 : ¬ p false 3 4 := fun t => c50 h _x5 _x1 _x9 t _x12 _x14
  have h5 : ¬ p false 0 4 := fun t => c120 h t _x3 _x12 _x14 _x10 _x9
  have h6 : p false 3 6 := Classical.byContradiction (fun t => c2017 h t h5 h4 h3 h0 h1 h2 _x8 _x3 _x5 _x7)
  have h7 : ¬ p false 5 6 := fun t => c312 h _x5 _x2 _x7 _x8 h6 t
  have h8 : ¬ p false 2 6 := fun t => c282 h _x5 _x1 _x8 h6 t _x14
  exact c1820 h h5 h1 h4 h3 h2 h0 h8 h7
theorem c2019 (_x18 : p false 3 6) (_x4 : ¬ p false 0 4) (_x9 : ¬ p false 1 4) (_x11 : ¬ p false 1 6) (_x13 : ¬ p false 2 4) (_x6 : ¬ p false 0 6) (_x8 : p false 1 3) (_x1 : p false 0 1) (_x5 : p false 0 5) (_x7 : p false 1 2) (_x2 : p false 0 2) (_x14 : p false 2 5) : False := by
  have h0 : ¬ p false 5 6 := fun t => c312 h _x5 _x2 _x7 _x8 _x18 t
  have h1 : ¬ p false 2 6 := fun t => c282 h _x5 _x1 _x8 _x18 t _x14
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c1830 h _x4 _x9 _x13 t _x6 _x11 h1 h0)
  have h3 : p false 3 4 := Classical.byContradiction (fun t => c1835 h _x4 _x9 _x13 t _x6 _x11 h1 h0)
  exact c70 h _x5 _x2 _x7 _x8 h3 h2
theorem c2020 (_x16 : ¬ p false 3 4) (_x18 : ¬ p false 3 6) (_x4 : ¬ p false 0 4) (_x9 : ¬ p false 1 4) (_x11 : ¬ p false 1 6) (_x13 : ¬ p false 2 4) (_x6 : ¬ p false 0 6) (_x8 : p false 1 3) (_x3 : p false 0 3) (_x5 : p false 0 5) (_x7 : p false 1 2) : False := by
  have h0 : p false 5 6 := Classical.byContradiction (fun t => c1834 h _x4 _x9 _x13 _x16 _x6 _x11 _x18 t)
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c1836 h _x4 _x9 _x13 _x16 _x6 _x11 t _x18)
  exact c348 h _x5 _x3 _x8 _x7 h1 h0
theorem c2021 (_x4 : ¬ p false 0 4) (_x9 : ¬ p false 1 4) (_x11 : ¬ p false 1 6) (_x13 : ¬ p false 2 4) (_x6 : ¬ p false 0 6) (_x8 : p false 1 3) (_x1 : p false 0 1) (_x3 : p false 0 3) (_x5 : p false 0 5) (_x7 : p false 1 2) (_x2 : p false 0 2) (_x14 : p false 2 5) : False := by
  have h0 : ¬ p false 3 6 := fun t => c2019 h t _x4 _x9 _x11 _x13 _x6 _x8 _x1 _x5 _x7 _x2 _x14
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c2020 h t h0 _x4 _x9 _x11 _x13 _x6 _x8 _x3 _x5 _x7)
  have h2 : ¬ p false 4 5 := fun t => c70 h _x5 _x2 _x7 _x8 h1 t
  have h3 : p false 5 6 := Classical.byContradiction (fun t => c1829 h _x4 _x9 _x13 h2 _x6 _x11 h0 t)
  have h4 : p false 2 6 := Classical.byContradiction (fun t => c1831 h _x4 _x9 _x13 h2 _x6 _x11 t h0)
  exact c348 h _x5 _x3 _x8 _x7 h4 h3
theorem c2022 (_x18 : ¬ p false 3 6) (_x16 : ¬ p false 3 4) (_x19 : ¬ p false 4 5) (_x9 : ¬ p false 1 4) (_x11 : ¬ p false 1 6) (_x13 : ¬ p false 2 4) (_x6 : ¬ p false 0 6) (_x8 : p false 1 3) (_x3 : p false 0 3) (_x5 : p false 0 5) (_x7 : p false 1 2) : False := by
  have h0 : p false 2 6 := Classical.byContradiction (fun t => c1816 h _x9 _x13 _x16 _x19 _x6 _x11 t _x18)
  have h1 : p false 5 6 := Classical.byContradiction (fun t => c1814 h _x9 _x13 _x16 _x19 _x6 _x11 _x18 t)
  exact c348 h _x5 _x3 _x8 _x7 h0 h1
theorem c2023 (_x8 : p false 1 3) (_x1 : p false 0 1) (_x14 : p false 2 5) (_x3 : p false 0 3) (_x5 : p false 0 5) (_x12 : p false 2 3) (_x7 : p false 1 2) (_x10 : p false 1 5) (_x2 : p false 0 2) : False := by
  have h0 : ¬ p false 0 6 := fun t => c2012 h t _x8 _x1 _x3 _x5 _x12 _x7 _x10 _x2 _x14
  have h1 : ¬ p false 2 4 := fun t => c2015 h t _x8 _x1 _x3 _x5 _x12 _x7 _x10 _x2 _x14
  have h2 : ¬ p false 1 6 := fun t => c2016 h t _x8 _x1 _x3 _x5 _x12 _x7 _x10 _x2 _x14
  have h3 : ¬ p false 1 4 := fun t => c2018 h t _x8 _x1 _x3 _x5 _x12 _x7 _x10 _x2 _x14
  have h4 : p false 0 4 := Classical.byContradiction (fun t => c2021 h t h3 h2 h1 h0 _x8 _x1 _x3 _x5 _x7 _x2 _x14)
  have h5 : ¬ p false 4 5 := fun t => c36 h h4 _x1 _x8 _x12 _x14 t
  have h6 : ¬ p false 3 4 := fun t => c98 h h4 _x2 _x14 _x10 _x8 t
  have h7 : p false 3 6 := Classical.byContradiction (fun t => c2022 h t h6 h5 h3 h2 h1 h0 _x8 _x3 _x5 _x7)
  have h8 : ¬ p false 5 6 := fun t => c312 h _x5 _x2 _x7 _x8 h7 t
  have h9 : ¬ p false 2 6 := fun t => c282 h _x5 _x1 _x8 h7 t _x14
  exact c1815 h h3 h1 h6 h5 h0 h2 h9 h8
theorem c2024 (_x30 : p true 1 4) (_x25 : p true 0 4) (_x36 : p true 2 6) (_x37 : p true 3 4) (_x38 : p true 3 5) (_x39 : p true 3 6) (_x40 : p true 4 5) (_x41 : p true 4 6) (_x42 : p true 5 6) : False := by
  have h0 : ¬ p true 1 5 := fun t => c2000 h t _x25 _x36 _x37 _x38 _x39 _x40 _x41 _x42
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h0)
  have h2 : ¬ p true 0 2 := fun t => c667 h _x25 t _x36 _x42 _x38 _x37
  have h3 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h2)
  have h4 : ¬ p true 2 5 := fun t => c1994 h t _x36 _x42 _x37 _x38 _x39 _x40 _x41
  have h5 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h4)
  have h6 : ¬ p true 1 2 := fun t => c787 h _x30 t _x36 _x42 _x38 _x37
  have h7 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h6)
  have h8 : p true 1 6 := Classical.byContradiction (fun t => c2008 h t _x30 _x25 _x36 _x37 _x38 _x39 _x40 _x41 _x42)
  have h9 : ¬ p true 2 3 := fun t => c845 h h8 _x30 _x40 _x38 t _x36
  have h10 : ¬ p true 0 5 := fun t => c593 h t _x25 _x30 h8 _x39 _x38
  have h11 : ¬ p true 0 3 := fun t => c577 h _x25 t _x38 _x42 h8 _x30
  have h12 : ¬ p true 0 1 := fun t => c547 h _x25 t h8 _x42 _x38 _x37
  have h13 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h9)
  have h14 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h10)
  have h15 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h11)
  have h16 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h12)
  have h17 : ¬ p false 1 3 := fun t => c2023 h t h16 h5 h15 h14 h13 h7 h1 h3
  have h18 : p true 1 3 := Classical.byContradiction (fun t => c8 h h17 t)
  have h19 : ¬ p true 0 6 := fun t => c605 h t _x25 _x40 _x38 h18 h8
  have h20 : ¬ p true 2 4 := fun t => c815 h h8 h18 _x38 _x40 t _x36
  exact c951 h h12 h11 h10 h19 h6 h9 h20 h4
theorem c2025 (_x3 : p false 0 3) (_x12 : p false 2 3) (_x1 : p false 0 1) (_x7 : p false 1 2) (_x5 : p false 0 5) (_x9 : p false 1 4) (_x10 : p false 1 5) (_x2 : p false 0 2) (_x14 : p false 2 5) (_x36 : p true 2 6) (_x38 : p true 3 5) (_x40 : p true 4 5) : False := by
  have h0 : ¬ p false 3 4 := fun t => c50 h _x5 _x1 _x9 t _x12 _x14
  have h1 : ¬ p false 2 4 := fun t => c118 h _x5 _x3 _x12 t _x9 _x10
  have h2 : ¬ p false 0 4 := fun t => c120 h t _x3 _x12 _x14 _x10 _x9
  have h3 : ¬ p false 1 3 := fun t => c2023 h t _x1 _x14 _x3 _x5 _x12 _x7 _x10 _x2
  have h4 : ¬ p false 4 5 := fun t => c54 h _x3 _x1 _x9 t _x14 _x12
  have h5 : p true 2 4 := Classical.byContradiction (fun t => c13 h h1 t)
  have h6 : p true 1 3 := Classical.byContradiction (fun t => c8 h h3 t)
  have h7 : ¬ p true 1 6 := fun t => c815 h t h6 _x38 _x40 h5 _x36
  have h8 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h7)
  have h9 : ¬ p false 3 6 := fun t => c328 h _x5 _x2 _x12 t h8 _x10
  have h10 : ¬ p false 5 6 := fun t => c306 h _x3 _x1 h8 t _x14 _x12
  have h11 : ¬ p false 0 6 := fun t => c358 h t _x3 _x12 _x14 _x10 h8
  have h12 : ¬ p false 2 6 := fun t => c360 h _x5 _x3 _x12 t h8 _x10
  exact c1818 h h2 h1 h0 h4 h11 h12 h9 h10
theorem c2026 (_x29 : p true 1 3) (_x33 : ¬ p true 2 3) (_x34 : ¬ p true 2 4) (_x24 : p true 0 3) (_x30 : ¬ p true 1 4) (_x31 : ¬ p true 1 5) (_x23 : ¬ p true 0 2) (_x25 : p true 0 4) (_x35 : ¬ p true 2 5) (_x38 : p true 3 5) (_x40 : p true 4 5) (_x41 : p true 4 6) (_x42 : p true 5 6) : False := by
  have h0 : ¬ p true 1 6 := fun t => c561 h _x25 _x24 _x29 t _x42 _x40
  have h1 : ¬ p true 0 1 := fun t => c509 h _x25 t _x29 _x38 _x42 _x41
  exact c1196 h h1 _x30 _x31 h0 _x23 _x33 _x34 _x35
theorem c2027 (_x24 : p true 0 3) (_x30 : ¬ p true 1 4) (_x31 : ¬ p true 1 5) (_x25 : p true 0 4) (_x35 : ¬ p true 2 5) (_x36 : p true 2 6) (_x37 : p true 3 4) (_x38 : p true 3 5) (_x40 : p true 4 5) (_x41 : p true 4 6) (_x42 : p true 5 6) : False := by
  have h0 : ¬ p true 0 2 := fun t => c667 h _x25 t _x36 _x42 _x38 _x37
  have h1 : ¬ p true 2 4 := fun t => c697 h _x25 _x24 _x38 _x42 _x36 t
  have h2 : ¬ p true 2 3 := fun t => c681 h _x25 _x24 t _x36 _x42 _x40
  have h3 : ¬ p true 1 3 := fun t => c2026 h t h2 h1 _x24 _x30 _x31 h0 _x25 _x35 _x38 _x40 _x41 _x42
  have h4 : p true 1 6 := Classical.byContradiction (fun t => c1191 h h3 _x30 _x31 t h0 h2 h1 _x35)
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c1211 h t h3 _x30 _x31 h0 h2 h1 _x35)
  exact c547 h _x25 h5 h4 _x42 _x38 _x37
theorem c2028 (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) (_x33 : p true 2 3) (_x26 : ¬ p true 0 5) (_x24 : ¬ p true 0 3) (_x30 : ¬ p true 1 4) (_x31 : ¬ p true 1 5) (_x23 : ¬ p true 0 2) (_x38 : p true 3 5) (_x40 : p true 4 5) (_x41 : p true 4 6) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c901 h _x23 _x24 _x26 _x27 t _x29 _x30 _x31)
  have h1 : p true 1 6 := Classical.byContradiction (fun t => c897 h _x23 _x24 _x26 _x27 _x29 _x30 _x31 t)
  exact c747 h h1 h0 _x33 _x38 _x40 _x41
theorem c2029 (_x1 : p false 0 1) (_x7 : p false 1 2) (_x26 : ¬ p true 0 5) (_x24 : ¬ p true 0 3) (_x30 : ¬ p true 1 4) (_x31 : ¬ p true 1 5) (_x25 : p true 0 4) (_x14 : p false 2 5) (_x36 : p true 2 6) (_x37 : p true 3 4) (_x38 : p true 3 5) (_x40 : p true 4 5) (_x41 : p true 4 6) (_x42 : p true 5 6) : False := by
  have h0 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h1 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h3 : ¬ p true 0 2 := fun t => c667 h _x25 t _x36 _x42 _x38 _x37
  have h4 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h3)
  have h5 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h6 : ¬ p false 3 4 := fun t => c100 h h5 h4 _x14 h2 h1 t
  have h7 : ¬ p false 2 3 := fun t => c2025 h h5 t _x1 _x7 h0 h1 h2 h4 _x14 _x36 _x38 _x40
  have h8 : p true 2 3 := Classical.byContradiction (fun t => c12 h h7 t)
  have h9 : ¬ p true 0 6 := fun t => c725 h t _x25 _x40 _x38 h8 _x36
  have h10 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h9)
  have h11 : ¬ p false 4 6 := fun t => c494 h h10 h0 _x14 _x7 h1 t
  have h12 : p true 1 3 := Classical.byContradiction (fun t => c2028 h t h9 h8 _x26 _x24 _x30 _x31 h3 _x38 _x40 _x41)
  have h13 : ¬ p true 1 2 := fun t => c789 h h12 t _x36 _x42 _x40 _x37
  have h14 : p true 1 6 := Classical.byContradiction (fun t => c898 h h3 _x24 _x26 h9 h13 _x30 _x31 t)
  have h15 : ¬ p true 2 4 := fun t => c815 h h14 h12 _x38 _x40 t _x36
  have h16 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h15)
  have h17 : ¬ p false 1 3 := fun t => c110 h h0 h5 t h1 h16 _x14
  have h18 : ¬ p false 3 5 := fun t => c48 h h5 _x1 h1 h16 _x14 t
  have h19 : ¬ p false 1 6 := fun t => c496 h h10 h0 _x14 h16 h1 t
  have h20 : ¬ p false 5 6 := fun t => c394 h h10 _x1 h1 h16 _x14 t
  have h21 : ¬ p false 2 6 := fun t => c492 h h10 h0 h2 h1 h16 t
  exact c1712 h h17 h7 h6 h18 h19 h21 h11 h20
theorem c2030 (_x22 : p true 0 1) (_x26 : ¬ p true 0 5) (_x24 : ¬ p true 0 3) (_x30 : ¬ p true 1 4) (_x31 : ¬ p true 1 5) (_x25 : p true 0 4) (_x14 : p false 2 5) (_x36 : p true 2 6) (_x37 : p true 3 4) (_x38 : p true 3 5) (_x39 : p true 3 6) (_x40 : p true 4 5) (_x42 : p true 5 6) : False := by
  have h0 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h1 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h3 : ¬ p true 0 2 := fun t => c667 h _x25 t _x36 _x42 _x38 _x37
  have h4 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h3)
  have h5 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h6 : ¬ p false 3 4 := fun t => c100 h h5 h4 _x14 h2 h1 t
  have h7 : ¬ p true 1 3 := fun t => c513 h _x25 _x22 t _x39 _x42 _x40
  have h8 : ¬ p true 1 2 := fun t => c151 h _x25 _x22 t _x36 _x39 _x37
  have h9 : ¬ p true 1 6 := fun t => c541 h _x25 _x22 t _x39 _x38 _x40
  have h10 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h7)
  have h11 : p true 0 6 := Classical.byContradiction (fun t => c901 h h3 _x24 _x26 t h8 h7 _x30 _x31)
  have h12 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h9)
  have h13 : ¬ p false 2 4 := fun t => c110 h h0 h5 h10 h1 t _x14
  have h14 : ¬ p false 4 5 := fun t => c104 h h5 h4 _x14 t h1 h10
  have h15 : ¬ p true 2 3 := fun t => c725 h h11 _x25 _x40 _x38 t _x36
  have h16 : ¬ p false 3 6 := fun t => c332 h h5 h4 _x14 h2 h12 t
  have h17 : ¬ p false 2 6 := fun t => c352 h h0 h5 h10 h12 t _x14
  have h18 : ¬ p false 5 6 := fun t => c336 h h5 h4 _x14 t h12 h10
  have h19 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h15)
  have h20 : ¬ p false 0 4 := fun t => c120 h t h5 h19 _x14 h2 h1
  have h21 : ¬ p false 0 6 := fun t => c376 h t h0 _x14 h19 h10 h12
  exact c1818 h h20 h13 h6 h14 h21 h17 h16 h18
theorem c2031 (_x26 : ¬ p true 0 5) (_x25 : p true 0 4) (_x36 : p true 2 6) (_x37 : p true 3 4) (_x38 : p true 3 5) (_x39 : p true 3 6) (_x40 : p true 4 5) (_x41 : p true 4 6) (_x42 : p true 5 6) : False := by
  have h0 : ¬ p true 2 5 := fun t => c1994 h t _x36 _x42 _x37 _x38 _x39 _x40 _x41
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h0)
  have h2 : ¬ p true 1 4 := fun t => c2024 h t _x25 _x36 _x37 _x38 _x39 _x40 _x41 _x42
  have h3 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h2)
  have h4 : ¬ p true 1 5 := fun t => c2000 h t _x25 _x36 _x37 _x38 _x39 _x40 _x41 _x42
  have h5 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h4)
  have h6 : ¬ p true 0 2 := fun t => c667 h _x25 t _x36 _x42 _x38 _x37
  have h7 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h6)
  have h8 : ¬ p true 0 3 := fun t => c2027 h t h2 h4 _x25 h0 _x36 _x37 _x38 _x40 _x41 _x42
  have h9 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h8)
  have h10 : ¬ p false 3 4 := fun t => c100 h h9 h7 h1 h5 h3 t
  have h11 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h12 : ¬ p true 0 1 := fun t => c2030 h t _x26 h8 h2 h4 _x25 h1 _x36 _x37 _x38 _x39 _x40 _x42
  have h13 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h12)
  have h14 : ¬ p false 1 2 := fun t => c2029 h h13 t _x26 h8 h2 h4 _x25 h1 _x36 _x37 _x38 _x40 _x41 _x42
  have h15 : p true 1 2 := Classical.byContradiction (fun t => c7 h h14 t)
  have h16 : ¬ p true 1 3 := fun t => c785 h t h15 _x36 _x41 _x40 _x38
  have h17 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h16)
  have h18 : ¬ p false 2 4 := fun t => c110 h h11 h9 h17 h3 t h1
  have h19 : ¬ p false 4 5 := fun t => c104 h h9 h7 h1 t h3 h17
  have h20 : p true 2 4 := Classical.byContradiction (fun t => c13 h h18 t)
  have h21 : ¬ p true 1 6 := fun t => c755 h t h15 h20 _x37 _x38 _x42
  have h22 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h21)
  have h23 : p true 0 6 := Classical.byContradiction (fun t => c897 h h6 h8 _x26 t h16 h2 h4 h21)
  have h24 : ¬ p false 3 6 := fun t => c332 h h9 h7 h1 h5 h22 t
  have h25 : ¬ p false 2 6 := fun t => c352 h h11 h9 h17 h22 t h1
  have h26 : ¬ p false 5 6 := fun t => c336 h h9 h7 h1 t h22 h17
  have h27 : ¬ p true 2 3 := fun t => c725 h h23 _x25 _x40 _x38 t _x36
  have h28 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h27)
  have h29 : ¬ p false 0 4 := fun t => c120 h t h9 h28 h1 h5 h3
  have h30 : ¬ p false 0 6 := fun t => c376 h t h11 h1 h28 h17 h22
  exact c1818 h h29 h18 h10 h19 h30 h25 h24 h26
theorem c2032 (_x29 : ¬ p true 1 3) (_x33 : ¬ p true 2 3) (_x34 : ¬ p true 2 4) (_x26 : p true 0 5) (_x30 : ¬ p true 1 4) (_x31 : ¬ p true 1 5) (_x23 : ¬ p true 0 2) (_x35 : ¬ p true 2 5) (_x37 : p true 3 4) (_x39 : p true 3 6) (_x40 : p true 4 5) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1211 h t _x29 _x30 _x31 _x23 _x33 _x34 _x35)
  have h1 : p true 1 6 := Classical.byContradiction (fun t => c1191 h _x29 _x30 _x31 t _x23 _x33 _x34 _x35)
  exact c539 h _x26 h0 h1 _x39 _x37 _x40
theorem c2033 (_x25 : p true 0 4) (_x36 : p true 2 6) (_x37 : p true 3 4) (_x38 : p true 3 5) (_x39 : p true 3 6) (_x40 : p true 4 5) (_x41 : p true 4 6) (_x42 : p true 5 6) : False := by
  have h0 : ¬ p true 2 5 := fun t => c1994 h t _x36 _x42 _x37 _x38 _x39 _x40 _x41
  have h1 : ¬ p true 0 2 := fun t => c667 h _x25 t _x36 _x42 _x38 _x37
  have h2 : ¬ p true 1 5 := fun t => c2000 h t _x25 _x36 _x37 _x38 _x39 _x40 _x41 _x42
  have h3 : ¬ p true 1 4 := fun t => c2024 h t _x25 _x36 _x37 _x38 _x39 _x40 _x41 _x42
  have h4 : p true 0 5 := Classical.byContradiction (fun t => c2031 h t _x25 _x36 _x37 _x38 _x39 _x40 _x41 _x42)
  have h5 : ¬ p true 2 4 := fun t => c713 h h4 _x25 t _x36 _x39 _x38
  have h6 : ¬ p true 2 3 := fun t => c717 h h4 _x25 _x37 t _x36 _x42
  have h7 : p true 1 3 := Classical.byContradiction (fun t => c2032 h t h6 h5 h4 h3 h2 h1 h0 _x37 _x39 _x40)
  have h8 : ¬ p true 1 6 := fun t => c597 h h4 _x25 _x37 h7 t _x42
  have h9 : ¬ p true 0 1 := fun t => c509 h _x25 t h7 _x38 _x42 _x41
  exact c1196 h h9 h3 h2 h8 h1 h6 h5 h0
theorem c2034 (_x26 : p true 0 5) (_x24 : p true 0 3) (_x33 : ¬ p true 2 3) (_x31 : ¬ p true 1 5) (_x23 : ¬ p true 0 2) (_x32 : ¬ p true 1 6) (_x30 : ¬ p true 1 4) (_x29 : p true 1 3) (_x35 : ¬ p true 2 5) (_x36 : p true 2 6) (_x37 : p true 3 4) (_x41 : p true 4 6) (_x42 : p true 5 6) : False := by
  have h0 : ¬ p true 2 4 := fun t => c685 h _x26 _x24 _x37 t _x36 _x42
  have h1 : ¬ p true 0 1 := fun t => c505 h _x26 t _x29 _x37 _x41 _x42
  exact c1196 h h1 _x30 _x31 _x32 _x23 _x33 h0 _x35
theorem c2035 (_x33 : ¬ p true 2 3) (_x31 : ¬ p true 1 5) (_x23 : ¬ p true 0 2) (_x32 : ¬ p true 1 6) (_x30 : ¬ p true 1 4) (_x29 : p true 1 3) (_x25 : ¬ p true 0 4) (_x35 : ¬ p true 2 5) (_x36 : p true 2 6) (_x37 : p true 3 4) (_x38 : p true 3 5) (_x40 : p true 4 5) (_x41 : p true 4 6) (_x42 : p true 5 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h1 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h2 : ¬ p true 1 2 := fun t => c789 h _x29 t _x36 _x42 _x40 _x37
  have h3 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h4 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h5 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h6 : ¬ p false 0 3 := fun t => c120 h h3 t h5 h4 h0 h1
  have h7 : p true 0 3 := Classical.byContradiction (fun t => c3 h h6 t)
  have h8 : ¬ p true 0 5 := fun t => c2034 h t h7 _x33 _x31 _x23 _x32 _x30 _x29 _x35 _x36 _x37 _x41 _x42
  have h9 : p true 0 6 := Classical.byContradiction (fun t => c893 h _x23 _x25 h8 t h2 _x30 _x31 _x32)
  have h10 : ¬ p true 2 4 := fun t => c695 h h9 h7 _x38 _x40 t _x36
  have h11 : ¬ p true 0 1 := fun t => c503 h h9 t _x29 _x37 _x40 _x42
  exact c1196 h h11 _x30 _x31 _x32 _x23 _x33 h10 _x35
theorem c2036 (_x12 : p false 2 3) (_x3 : ¬ p false 0 3) (_x6 : ¬ p false 0 6) (_x15 : ¬ p false 2 6) (_x5 : p false 0 5) (_x20 : ¬ p false 4 6) (_x10 : p false 1 5) (_x21 : ¬ p false 5 6) (_x2 : p false 0 2) (_x9 : p false 1 4) (_x4 : p false 0 4) (_x14 : p false 2 5) : False := by
  have h0 : ¬ p false 3 5 := fun t => c88 h _x4 _x2 _x12 t _x10 _x9
  have h1 : ¬ p false 3 4 := fun t => c86 h _x5 _x2 _x12 t _x9 _x10
  have h2 : ¬ p false 1 3 := fun t => c132 h _x5 _x4 _x9 t _x12 _x14
  exact c1723 h _x3 h2 h1 h0 _x6 _x15 _x20 _x21
theorem c2037 (_x8 : ¬ p false 1 3) (_x12 : ¬ p false 2 3) (_x3 : ¬ p false 0 3) (_x6 : ¬ p false 0 6) (_x1 : p false 0 1) (_x15 : ¬ p false 2 6) (_x20 : ¬ p false 4 6) (_x21 : ¬ p false 5 6) (_x2 : p false 0 2) (_x9 : p false 1 4) (_x14 : p false 2 5) : False := by
  have h0 : p false 3 5 := Classical.byContradiction (fun t => c1728 h _x3 _x8 _x12 t _x6 _x15 _x20 _x21)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c1733 h _x3 _x8 _x12 t _x6 _x15 _x20 _x21)
  exact c52 h _x2 _x1 _x9 h1 h0 _x14
theorem c2038 (_x3 : ¬ p false 0 3) (_x6 : ¬ p false 0 6) (_x1 : p false 0 1) (_x13 : p false 2 4) (_x15 : ¬ p false 2 6) (_x5 : p false 0 5) (_x20 : ¬ p false 4 6) (_x10 : p false 1 5) (_x21 : ¬ p false 5 6) (_x2 : p false 0 2) (_x9 : p false 1 4) (_x7 : p false 1 2) (_x4 : p false 0 4) (_x14 : p false 2 5) : False := by
  have h0 : ¬ p false 2 3 := fun t => c2036 h t _x3 _x6 _x15 _x5 _x20 _x10 _x21 _x2 _x9 _x4 _x14
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c2037 h t h0 _x3 _x6 _x1 _x15 _x20 _x21 _x2 _x9 _x14)
  have h2 : ¬ p false 3 5 := fun t => c90 h _x5 _x2 _x13 _x9 h1 t
  have h3 : ¬ p false 3 4 := fun t => c138 h _x5 _x4 t h1 _x7 _x14
  exact c1718 h _x3 h0 h3 h2 _x6 _x15 _x20 _x21
theorem c2039 (_x6 : ¬ p false 0 6) (_x1 : p false 0 1) (_x14 : p false 2 5) (_x13 : p false 2 4) (_x15 : ¬ p false 2 6) (_x5 : p false 0 5) (_x20 : ¬ p false 4 6) (_x10 : p false 1 5) (_x21 : ¬ p false 5 6) (_x2 : p false 0 2) (_x9 : p false 1 4) (_x7 : p false 1 2) (_x4 : p false 0 4) : False := by
  have h0 : p false 0 3 := Classical.byContradiction (fun t => c2038 h t _x6 _x1 _x13 _x15 _x5 _x20 _x10 _x21 _x2 _x9 _x7 _x4 _x14)
  have h1 : ¬ p false 3 4 := fun t => c100 h h0 _x2 _x14 _x10 _x9 t
  have h2 : ¬ p false 2 3 := fun t => c120 h _x4 h0 t _x14 _x10 _x9
  have h3 : ¬ p false 3 5 := fun t => c128 h _x4 h0 t _x14 _x7 _x9
  have h4 : ¬ p false 1 3 := fun t => c112 h _x4 h0 t _x10 _x14 _x13
  exact c1713 h h4 h2 h1 h3 _x6 _x15 _x20 _x21
theorem c2040 (_x26 : ¬ p true 0 5) (_x31 : ¬ p true 1 5) (_x23 : ¬ p true 0 2) (_x32 : ¬ p true 1 6) (_x30 : ¬ p true 1 4) (_x29 : p true 1 3) (_x25 : ¬ p true 0 4) (_x14 : p false 2 5) (_x36 : p true 2 6) (_x37 : p true 3 4) (_x38 : p true 3 5) (_x40 : p true 4 5) (_x42 : p true 5 6) : False := by
  have h0 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h1 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h3 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h4 : ¬ p false 4 6 := fun t => c452 h h1 h2 _x14 h3 h0 t
  have h5 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h6 : ¬ p false 5 6 := fun t => c456 h h1 h2 _x14 t h0 h5
  have h7 : ¬ p true 1 2 := fun t => c789 h _x29 t _x36 _x42 _x40 _x37
  have h8 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h7)
  have h9 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h10 : p true 0 3 := Classical.byContradiction (fun t => c908 h _x23 t _x25 _x26 h7 _x30 _x31 _x32)
  have h11 : p true 0 6 := Classical.byContradiction (fun t => c893 h _x23 _x25 _x26 t h7 _x30 _x31 _x32)
  have h12 : ¬ p false 2 6 := fun t => c472 h h9 h1 h5 h0 t _x14
  have h13 : ¬ p true 2 4 := fun t => c695 h h11 h10 _x38 _x40 t _x36
  have h14 : ¬ p true 0 1 := fun t => c503 h h11 t _x29 _x37 _x40 _x42
  have h15 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h13)
  have h16 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h14)
  have h17 : ¬ p false 0 6 := fun t => c478 h t h1 h15 _x14 h3 h0
  exact c2039 h h17 h16 _x14 h15 h12 h9 h4 h3 h6 h2 h5 h8 h1
theorem c2041 (_x31 : ¬ p true 1 5) (_x23 : ¬ p true 0 2) (_x32 : ¬ p true 1 6) (_x30 : ¬ p true 1 4) (_x29 : p true 1 3) (_x25 : ¬ p true 0 4) (_x35 : ¬ p true 2 5) (_x36 : p true 2 6) (_x37 : p true 3 4) (_x38 : p true 3 5) (_x40 : p true 4 5) (_x41 : p true 4 6) (_x42 : p true 5 6) : False := by
  have h0 : ¬ p true 1 2 := fun t => c789 h _x29 t _x36 _x42 _x40 _x37
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h2 : p true 2 3 := Classical.byContradiction (fun t => c2035 h t _x31 _x23 _x32 _x30 _x29 _x25 _x35 _x36 _x37 _x38 _x40 _x41 _x42)
  have h3 : p true 0 5 := Classical.byContradiction (fun t => c2040 h t _x31 _x23 _x32 _x30 _x29 _x25 h1 _x36 _x37 _x38 _x40 _x42)
  have h4 : ¬ p true 0 6 := fun t => c741 h t h3 _x40 _x37 h2 _x36
  have h5 : ¬ p true 0 3 := fun t => c679 h h3 t h2 _x36 _x41 _x40
  exact c903 h _x23 h5 _x25 h4 h0 _x30 _x31 _x32
theorem c2042 (_x6 : p false 0 6) (_x12 : p false 2 3) (_x13 : p false 2 4) (_x2 : p false 0 2) (_x11 : p false 1 6) (_x9 : p false 1 4) (_x4 : p false 0 4) (_x14 : p false 2 5) : False := by
  have h0 : ¬ p false 3 6 := fun t => c208 h _x4 _x2 _x12 t _x11 _x9
  have h1 : ¬ p false 5 6 := fun t => c456 h _x4 _x2 _x14 t _x11 _x9
  have h2 : ¬ p false 3 4 := fun t => c206 h _x6 _x2 _x12 t _x9 _x11
  have h3 : ¬ p false 0 3 := fun t => c238 h _x6 t _x12 _x13 _x9 _x11
  have h4 : ¬ p false 0 5 := fun t => c496 h _x6 t _x14 _x13 _x9 _x11
  have h5 : ¬ p false 4 5 := fun t => c454 h _x6 _x2 _x14 t _x9 _x11
  have h6 : ¬ p false 1 5 := fun t => c478 h _x6 _x4 _x13 _x14 t _x11
  have h7 : ¬ p false 1 3 := fun t => c256 h _x6 _x4 _x13 _x12 t _x11
  exact c1674 h h3 h7 h2 h0 h4 h6 h5 h1
theorem c2043 (_x23 : ¬ p true 0 2) (_x32 : ¬ p true 1 6) (_x30 : ¬ p true 1 4) (_x29 : p true 1 3) (_x36 : p true 2 6) (_x37 : p true 3 4) (_x38 : p true 3 5) (_x39 : p true 3 6) (_x40 : p true 4 5) (_x41 : p true 4 6) (_x42 : p true 5 6) : False := by
  have h0 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h1 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h2 : ¬ p true 1 2 := fun t => c789 h _x29 t _x36 _x42 _x40 _x37
  have h3 : ¬ p true 0 4 := fun t => c2033 h t _x36 _x37 _x38 _x39 _x40 _x41 _x42
  have h4 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h3)
  have h5 : ¬ p true 2 5 := fun t => c1994 h t _x36 _x42 _x37 _x38 _x39 _x40 _x41
  have h6 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h5)
  have h7 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h8 : p true 1 5 := Classical.byContradiction (fun t => c2041 h t _x23 _x32 _x30 _x29 h3 h5 _x36 _x37 _x38 _x40 _x41 _x42)
  have h9 : ¬ p true 2 4 := fun t => c819 h h8 _x29 _x39 _x36 t _x40
  have h10 : ¬ p true 2 3 := fun t => c799 h h8 _x29 t _x36 _x41 _x40
  have h11 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h9)
  have h12 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h10)
  have h13 : ¬ p false 0 6 := fun t => c2042 h t h12 h11 h7 h0 h1 h4 h6
  have h14 : p true 0 6 := Classical.byContradiction (fun t => c6 h h13 t)
  have h15 : ¬ p true 0 1 := fun t => c503 h h14 t _x29 _x37 _x40 _x42
  have h16 : ¬ p true 0 5 := fun t => c611 h h14 t h8 _x29 _x37 _x41
  have h17 : ¬ p true 0 3 := fun t => c555 h h14 t _x29 h8 _x40 _x41
  exact c961 h h15 h17 h3 h16 h2 h10 h9 h5
theorem c2044 (_x27 : p true 0 6) (_x22 : ¬ p true 0 1) (_x24 : ¬ p true 0 3) (_x26 : ¬ p true 0 5) (_x23 : p true 0 2) (_x28 : ¬ p true 1 2) (_x25 : ¬ p true 0 4) (_x35 : ¬ p true 2 5) (_x37 : p true 3 4) (_x38 : p true 3 5) (_x39 : p true 3 6) (_x40 : p true 4 5) (_x42 : p true 5 6) : False := by
  have h0 : ¬ p true 2 4 := fun t => c639 h _x27 _x23 t _x40 _x38 _x39
  have h1 : ¬ p true 2 3 := fun t => c623 h _x27 _x23 t _x37 _x40 _x42
  exact c961 h _x22 _x24 _x25 _x26 _x28 h1 h0 _x35
theorem c2045 (_x32 : ¬ p true 1 6) (_x30 : ¬ p true 1 4) (_x29 : p true 1 3) (_x36 : p true 2 6) (_x37 : p true 3 4) (_x38 : p true 3 5) (_x39 : p true 3 6) (_x40 : p true 4 5) (_x41 : p true 4 6) (_x42 : p true 5 6) : False := by
  have h0 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h1 : ¬ p true 1 2 := fun t => c789 h _x29 t _x36 _x42 _x40 _x37
  have h2 : ¬ p true 0 4 := fun t => c2033 h t _x36 _x37 _x38 _x39 _x40 _x41 _x42
  have h3 : ¬ p true 2 5 := fun t => c1994 h t _x36 _x42 _x37 _x38 _x39 _x40 _x41
  have h4 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h3)
  have h5 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h6 : p true 0 2 := Classical.byContradiction (fun t => c2043 h t _x32 _x30 _x29 _x36 _x37 _x38 _x39 _x40 _x41 _x42)
  have h7 : ¬ p true 0 5 := fun t => c659 h t h6 _x36 _x39 _x37 _x40
  have h8 : ¬ p true 0 3 := fun t => c665 h t h6 _x36 _x41 _x40 _x38
  have h9 : ¬ p true 0 1 := fun t => c281 h h6 t _x29 _x38 _x42 _x36
  have h10 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h7)
  have h11 : ¬ p true 0 6 := fun t => c2044 h t h9 h8 h7 h6 h1 h2 h3 _x37 _x38 _x39 _x40 _x42
  have h12 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h11)
  have h13 : p true 1 5 := Classical.byContradiction (fun t => c888 h h8 h2 h7 h11 h1 _x30 t _x32)
  have h14 : ¬ p false 2 4 := fun t => c496 h h12 h10 h4 t h0 h5
  have h15 : ¬ p true 2 4 := fun t => c819 h h13 _x29 _x39 _x36 t _x40
  exact c13 h h14 h15
theorem c2046 (_x23 : p true 0 2) (_x30 : ¬ p true 1 4) (_x29 : p true 1 3) (_x36 : p true 2 6) (_x37 : p true 3 4) (_x38 : p true 3 5) (_x39 : p true 3 6) (_x40 : p true 4 5) (_x41 : p true 4 6) (_x42 : p true 5 6) : False := by
  have h0 : p true 1 6 := Classical.byContradiction (fun t => c2045 h t _x30 _x29 _x36 _x37 _x38 _x39 _x40 _x41 _x42)
  have h1 : ¬ p true 2 4 := fun t => c815 h h0 _x29 _x38 _x40 t _x36
  have h2 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h1)
  have h3 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h4 : ¬ p true 1 2 := fun t => c789 h _x29 t _x36 _x42 _x40 _x37
  have h5 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h4)
  have h6 : ¬ p true 0 4 := fun t => c2033 h t _x36 _x37 _x38 _x39 _x40 _x41 _x42
  have h7 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h6)
  have h8 : ¬ p true 2 5 := fun t => c1994 h t _x36 _x42 _x37 _x38 _x39 _x40 _x41
  have h9 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h8)
  have h10 : ¬ p true 0 5 := fun t => c659 h t _x23 _x36 _x39 _x37 _x40
  have h11 : ¬ p true 0 3 := fun t => c665 h t _x23 _x36 _x41 _x40 _x38
  have h12 : ¬ p true 0 1 := fun t => c281 h _x23 t _x29 _x38 _x42 _x36
  have h13 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h10)
  have h14 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h11)
  have h15 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h12)
  have h16 : ¬ p true 0 6 := fun t => c2044 h t h12 h11 h10 _x23 h4 h6 h8 _x37 _x38 _x39 _x40 _x42
  have h17 : p true 2 3 := Classical.byContradiction (fun t => c961 h h12 h11 h6 h10 h4 t h1 h8)
  have h18 : ¬ p false 3 4 := fun t => c122 h h13 h14 t h3 h5 h9
  have h19 : ¬ p false 3 5 := fun t => c128 h h7 h14 t h9 h5 h3
  have h20 : ¬ p false 1 3 := fun t => c110 h h13 h14 t h3 h2 h9
  have h21 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h16)
  have h22 : ¬ p true 1 5 := fun t => c861 h h0 t _x40 _x37 h17 _x36
  have h23 : ¬ p false 1 6 := fun t => c496 h h21 h13 h9 h2 h3 t
  have h24 : ¬ p false 5 6 := fun t => c394 h h21 h15 h3 h2 h9 t
  have h25 : ¬ p false 4 6 := fun t => c494 h h21 h13 h9 h5 h3 t
  have h26 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h22)
  have h27 : ¬ p false 2 3 := fun t => c120 h h7 h14 t h9 h26 h3
  have h28 : ¬ p false 2 6 := fun t => c492 h h21 h13 h26 h3 h2 t
  exact c1712 h h20 h27 h18 h19 h23 h28 h25 h24
theorem c2047 (_x24 : ¬ p true 0 3) (_x26 : ¬ p true 0 5) (_x27 : ¬ p true 0 6) (_x34 : ¬ p true 2 4) (_x32 : p true 1 6) (_x9 : p false 1 4) (_x28 : ¬ p true 1 2) (_x25 : ¬ p true 0 4) (_x35 : ¬ p true 2 5) (_x36 : p true 2 6) (_x37 : p true 3 4) (_x40 : p true 4 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c7 h t _x28)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h4 : ¬ p false 4 6 := fun t => c494 h h1 h3 h2 h0 _x9 t
  have h5 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h6 : ¬ p false 1 6 := fun t => c496 h h1 h3 h2 h5 _x9 t
  have h7 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h8 : ¬ p false 5 6 := fun t => c466 h h1 h7 _x9 h0 h2 t
  have h9 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h10 : p true 2 3 := Classical.byContradiction (fun t => c941 h _x24 _x25 _x26 _x27 _x28 t _x34 _x35)
  have h11 : ¬ p false 3 4 := fun t => c122 h h3 h9 t _x9 h0 h2
  have h12 : ¬ p false 3 5 := fun t => c128 h h7 h9 t h2 h0 _x9
  have h13 : ¬ p false 1 3 := fun t => c110 h h3 h9 t _x9 h5 h2
  have h14 : ¬ p true 1 5 := fun t => c861 h _x32 t _x40 _x37 h10 _x36
  have h15 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h14)
  have h16 : ¬ p false 2 3 := fun t => c120 h h7 h9 t h2 h15 _x9
  have h17 : ¬ p false 2 6 := fun t => c492 h h1 h3 h15 _x9 h5 t
  exact c1712 h h13 h16 h11 h12 h6 h17 h4 h8
theorem c2048 (_x3 : p false 0 3) (_x12 : ¬ p false 2 3) (_x15 : ¬ p false 2 6) (_x20 : ¬ p false 4 6) (_x11 : ¬ p false 1 6) (_x5 : p false 0 5) (_x21 : ¬ p false 5 6) (_x13 : p false 2 4) (_x9 : p false 1 4) (_x7 : p false 1 2) (_x4 : p false 0 4) (_x14 : p false 2 5) : False := by
  have h0 : ¬ p false 3 4 := fun t => c122 h _x5 _x3 t _x9 _x7 _x14
  have h1 : ¬ p false 3 5 := fun t => c128 h _x4 _x3 t _x14 _x7 _x9
  have h2 : ¬ p false 1 3 := fun t => c110 h _x5 _x3 t _x9 _x13 _x14
  exact c1712 h h2 _x12 h0 h1 _x11 _x15 _x20 _x21
theorem c2049 (_x8 : ¬ p false 1 3) (_x3 : ¬ p false 0 3) (_x12 : ¬ p false 2 3) (_x15 : ¬ p false 2 6) (_x1 : p false 0 1) (_x20 : ¬ p false 4 6) (_x11 : ¬ p false 1 6) (_x21 : ¬ p false 5 6) (_x2 : p false 0 2) (_x9 : p false 1 4) (_x14 : p false 2 5) : False := by
  have h0 : p false 3 5 := Classical.byContradiction (fun t => c1727 h _x3 _x8 _x12 t _x11 _x15 _x20 _x21)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c1732 h _x3 _x8 _x12 t _x11 _x15 _x20 _x21)
  exact c52 h _x2 _x1 _x9 h1 h0 _x14
theorem c2050 (_x12 : ¬ p false 2 3) (_x15 : ¬ p false 2 6) (_x1 : p false 0 1) (_x20 : ¬ p false 4 6) (_x11 : ¬ p false 1 6) (_x5 : p false 0 5) (_x21 : ¬ p false 5 6) (_x2 : p false 0 2) (_x13 : p false 2 4) (_x9 : p false 1 4) (_x7 : p false 1 2) (_x4 : p false 0 4) (_x14 : p false 2 5) : False := by
  have h0 : ¬ p false 0 3 := fun t => c2048 h t _x12 _x15 _x20 _x11 _x5 _x21 _x13 _x9 _x7 _x4 _x14
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c2049 h t h0 _x12 _x15 _x1 _x20 _x11 _x21 _x2 _x9 _x14)
  have h2 : ¬ p false 3 5 := fun t => c90 h _x5 _x2 _x13 _x9 h1 t
  have h3 : ¬ p false 3 4 := fun t => c138 h _x5 _x4 t h1 _x7 _x14
  exact c1717 h h0 _x12 h3 h2 _x11 _x15 _x20 _x21
theorem c2051 (_x26 : ¬ p true 0 5) (_x27 : ¬ p true 0 6) (_x2 : p false 0 2) (_x34 : ¬ p true 2 4) (_x32 : p true 1 6) (_x9 : p false 1 4) (_x28 : ¬ p true 1 2) (_x25 : ¬ p true 0 4) (_x35 : ¬ p true 2 5) (_x36 : p true 2 6) (_x37 : p true 3 4) (_x40 : p true 4 5) (_x42 : p true 5 6) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c7 h t _x28)
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h2 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h4 : ¬ p false 5 6 := fun t => c466 h h3 h2 _x9 h0 h1 t
  have h5 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h6 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h7 : ¬ p false 1 6 := fun t => c496 h h3 h6 h1 h5 _x9 t
  have h8 : ¬ p false 4 6 := fun t => c494 h h3 h6 h1 h0 _x9 t
  have h9 : p true 0 3 := Classical.byContradiction (fun t => c2047 h t _x26 _x27 _x34 _x32 _x9 _x28 _x25 _x35 _x36 _x37 _x40)
  have h10 : ¬ p true 0 1 := fun t => c549 h h9 t _x32 _x42 _x40 _x37
  have h11 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h10)
  have h12 : p true 2 3 := Classical.byContradiction (fun t => c946 h h10 _x25 _x26 _x27 _x28 t _x34 _x35)
  have h13 : ¬ p true 1 5 := fun t => c861 h _x32 t _x40 _x37 h12 _x36
  have h14 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h13)
  have h15 : ¬ p false 2 6 := fun t => c492 h h3 h6 h14 _x9 h5 t
  have h16 : p false 2 3 := Classical.byContradiction (fun t => c2050 h t h15 h11 h8 h7 h6 h4 _x2 h5 _x9 h0 h2 h1)
  have h17 : ¬ p false 3 4 := fun t => c86 h h6 _x2 h16 t _x9 h14
  have h18 : ¬ p false 1 3 := fun t => c132 h h6 h2 _x9 t h16 h1
  have h19 : ¬ p false 3 5 := fun t => c130 h h6 h2 _x9 h0 h16 t
  have h20 : ¬ p false 0 3 := fun t => c118 h h6 t h16 h5 _x9 h14
  exact c1722 h h20 h18 h17 h19 h7 h15 h8 h4
theorem c2052 (_x27 : ¬ p true 0 6) (_x2 : p false 0 2) (_x34 : ¬ p true 2 4) (_x32 : p true 1 6) (_x9 : p false 1 4) (_x29 : p true 1 3) (_x25 : ¬ p true 0 4) (_x35 : ¬ p true 2 5) (_x36 : p true 2 6) (_x37 : p true 3 4) (_x40 : p true 4 5) (_x41 : p true 4 6) (_x42 : p true 5 6) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h1 : ¬ p true 1 2 := fun t => c789 h _x29 t _x36 _x42 _x40 _x37
  have h2 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h1)
  have h3 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h4 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h6 : ¬ p false 5 6 := fun t => c466 h h5 h3 _x9 h2 h4 t
  have h7 : p true 0 5 := Classical.byContradiction (fun t => c2051 h t _x27 _x2 _x34 _x32 _x9 h1 _x25 _x35 _x36 _x37 _x40 _x42)
  have h8 : ¬ p true 0 1 := fun t => c505 h h7 t _x29 _x37 _x41 _x42
  have h9 : ¬ p true 0 3 := fun t => c559 h h7 t _x29 _x32 _x41 _x40
  have h10 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h8)
  have h11 : p true 2 3 := Classical.byContradiction (fun t => c956 h h8 h9 _x25 _x27 h1 t _x34 _x35)
  have h12 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h9)
  have h13 : ¬ p true 1 5 := fun t => c861 h _x32 t _x40 _x37 h11 _x36
  have h14 : ¬ p false 3 5 := fun t => c128 h h3 h12 t h4 h2 _x9
  have h15 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h13)
  have h16 : ¬ p false 1 6 := fun t => c478 h h5 h3 h0 h4 h15 t
  have h17 : ¬ p false 4 6 := fun t => c450 h h5 _x2 h4 h15 _x9 t
  have h18 : ¬ p false 2 6 := fun t => c470 h h5 h3 _x9 h15 h4 t
  have h19 : ¬ p false 3 4 := fun t => c60 h h12 h10 h15 h4 h0 t
  have h20 : ¬ p false 2 3 := fun t => c120 h h3 h12 t h4 h15 _x9
  have h21 : ¬ p false 1 3 := fun t => c112 h h3 h12 t h15 h4 h0
  exact c1712 h h21 h20 h19 h14 h16 h18 h17 h6
theorem c2053 (_x12 : ¬ p false 2 3) (_x6 : p false 0 6) (_x11 : ¬ p false 1 6) (_x1 : p false 0 1) (_x5 : p false 0 5) (_x2 : p false 0 2) (_x13 : p false 2 4) (_x32 : p true 1 6) (_x9 : p false 1 4) (_x7 : p false 1 2) (_x4 : p false 0 4) (_x14 : p false 2 5) (_x36 : p true 2 6) (_x37 : p true 3 4) (_x40 : p true 4 5) : False := by
  have h0 : ¬ p false 4 6 := fun t => c494 h _x6 _x5 _x14 _x7 _x9 t
  have h1 : ¬ p false 5 6 := fun t => c466 h _x6 _x4 _x9 _x7 _x14 t
  have h2 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h3 : p false 2 6 := Classical.byContradiction (fun t => c2050 h _x12 t _x1 h0 _x11 _x5 h1 _x2 _x13 _x9 _x7 _x4 _x14)
  have h4 : ¬ p true 1 5 := fun t => c861 h _x32 t _x40 _x37 h2 _x36
  have h5 : ¬ p false 1 5 := fun t => c470 h _x6 _x4 _x9 t _x14 h3
  exact c10 h h5 h4
theorem c2054 (_x31 : p true 1 5) (_x22 : ¬ p true 0 1) (_x27 : p true 0 6) (_x34 : ¬ p true 2 4) (_x32 : p true 1 6) (_x28 : ¬ p true 1 2) (_x29 : p true 1 3) (_x25 : ¬ p true 0 4) (_x35 : ¬ p true 2 5) (_x36 : p true 2 6) (_x37 : p true 3 4) (_x40 : p true 4 5) (_x41 : p true 4 6) : False := by
  have h0 : ¬ p true 0 5 := fun t => c621 h _x27 t _x40 _x37 _x29 _x32
  have h1 : ¬ p true 2 3 := fun t => c799 h _x31 _x29 t _x36 _x41 _x40
  have h2 : ¬ p true 0 3 := fun t => c567 h _x27 t _x37 _x40 _x31 _x32
  exact c961 h _x22 h2 _x25 h0 _x28 h1 _x34 _x35
theorem c2055 (_x6 : p false 0 6) (_x11 : ¬ p false 1 6) (_x10 : p false 1 5) (_x1 : p false 0 1) (_x5 : p false 0 5) (_x2 : p false 0 2) (_x13 : p false 2 4) (_x32 : p true 1 6) (_x9 : p false 1 4) (_x7 : p false 1 2) (_x4 : p false 0 4) (_x14 : p false 2 5) (_x36 : p true 2 6) (_x37 : p true 3 4) (_x40 : p true 4 5) : False := by
  have h0 : ¬ p false 5 6 := fun t => c466 h _x6 _x4 _x9 _x7 _x14 t
  have h1 : ¬ p false 4 6 := fun t => c494 h _x6 _x5 _x14 _x7 _x9 t
  have h2 : p false 2 3 := Classical.byContradiction (fun t => c2053 h t _x6 _x11 _x1 _x5 _x2 _x13 _x32 _x9 _x7 _x4 _x14 _x36 _x37 _x40)
  have h3 : ¬ p false 1 3 := fun t => c132 h _x5 _x4 _x9 t h2 _x14
  have h4 : ¬ p false 3 5 := fun t => c130 h _x5 _x4 _x9 _x7 h2 t
  have h5 : ¬ p false 3 4 := fun t => c50 h _x5 _x1 _x9 t h2 _x14
  have h6 : ¬ p false 2 6 := fun t => c470 h _x6 _x4 _x9 _x10 _x14 t
  have h7 : ¬ p false 0 3 := fun t => c120 h _x4 t h2 _x14 _x10 _x9
  exact c1722 h h7 h3 h5 h4 _x11 h6 h1 h0
theorem c2056 (_x21 : ¬ p false 5 6) (_x3 : ¬ p false 0 3) (_x16 : ¬ p false 3 4) (_x17 : ¬ p false 3 5) (_x8 : ¬ p false 1 3) (_x6 : ¬ p false 0 6) (_x11 : ¬ p false 1 6) (_x1 : p false 0 1) (_x5 : p false 0 5) (_x9 : p false 1 4) (_x14 : p false 2 5) : False := by
  have h0 : p false 4 6 := Classical.byContradiction (fun t => c1724 h _x3 _x8 _x16 _x17 _x6 _x11 t _x21)
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c1725 h _x3 _x8 _x16 _x17 _x6 _x11 t _x21)
  exact c402 h _x5 _x1 _x9 h0 h1 _x14
theorem c2057 (_x12 : p false 2 3) (_x6 : ¬ p false 0 6) (_x11 : ¬ p false 1 6) (_x10 : p false 1 5) (_x1 : p false 0 1) (_x5 : p false 0 5) (_x9 : p false 1 4) (_x7 : p false 1 2) (_x4 : p false 0 4) (_x14 : p false 2 5) : False := by
  have h0 : ¬ p false 1 3 := fun t => c132 h _x5 _x4 _x9 t _x12 _x14
  have h1 : ¬ p false 3 5 := fun t => c130 h _x5 _x4 _x9 _x7 _x12 t
  have h2 : ¬ p false 3 4 := fun t => c50 h _x5 _x1 _x9 t _x12 _x14
  have h3 : ¬ p false 0 3 := fun t => c120 h _x4 t _x12 _x14 _x10 _x9
  have h4 : p false 5 6 := Classical.byContradiction (fun t => c2056 h t h3 h2 h1 h0 _x6 _x11 _x1 _x5 _x9 _x14)
  have h5 : ¬ p false 4 6 := fun t => c388 h _x4 _x1 _x7 _x14 h4 t
  have h6 : ¬ p false 2 6 := fun t => c468 h _x5 _x4 _x9 _x7 t h4
  exact c1726 h h3 h0 h2 h1 _x6 _x11 h6 h5
theorem c2058 (_x8 : ¬ p false 1 3) (_x3 : ¬ p false 0 3) (_x15 : ¬ p false 2 6) (_x20 : ¬ p false 4 6) (_x12 : ¬ p false 2 3) (_x6 : ¬ p false 0 6) (_x11 : ¬ p false 1 6) (_x1 : p false 0 1) (_x2 : p false 0 2) (_x9 : p false 1 4) (_x14 : p false 2 5) : False := by
  have h0 : p false 3 5 := Classical.byContradiction (fun t => c1731 h _x3 _x8 _x12 t _x6 _x11 _x15 _x20)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c1736 h _x3 _x8 _x12 t _x6 _x11 _x15 _x20)
  exact c52 h _x2 _x1 _x9 h1 h0 _x14
theorem c2059 (_x3 : ¬ p false 0 3) (_x21 : p false 5 6) (_x12 : ¬ p false 2 3) (_x6 : ¬ p false 0 6) (_x11 : ¬ p false 1 6) (_x1 : p false 0 1) (_x5 : p false 0 5) (_x2 : p false 0 2) (_x13 : p false 2 4) (_x9 : p false 1 4) (_x7 : p false 1 2) (_x4 : p false 0 4) (_x14 : p false 2 5) : False := by
  have h0 : ¬ p false 2 6 := fun t => c468 h _x5 _x4 _x9 _x7 t _x21
  have h1 : ¬ p false 4 6 := fun t => c388 h _x4 _x1 _x7 _x14 _x21 t
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c2058 h t _x3 h0 h1 _x12 _x6 _x11 _x1 _x2 _x9 _x14)
  have h3 : ¬ p false 3 5 := fun t => c90 h _x5 _x2 _x13 _x9 h2 t
  have h4 : ¬ p false 3 4 := fun t => c138 h _x5 _x4 t h2 _x7 _x14
  exact c1721 h _x3 _x12 h4 h3 _x6 _x11 h0 h1
theorem c2060 (_x21 : p false 5 6) (_x12 : ¬ p false 2 3) (_x6 : ¬ p false 0 6) (_x11 : ¬ p false 1 6) (_x1 : p false 0 1) (_x5 : p false 0 5) (_x2 : p false 0 2) (_x13 : p false 2 4) (_x9 : p false 1 4) (_x7 : p false 1 2) (_x4 : p false 0 4) (_x14 : p false 2 5) : False := by
  have h0 : ¬ p false 4 6 := fun t => c388 h _x4 _x1 _x7 _x14 _x21 t
  have h1 : ¬ p false 2 6 := fun t => c468 h _x5 _x4 _x9 _x7 t _x21
  have h2 : p false 0 3 := Classical.byContradiction (fun t => c2059 h t _x21 _x12 _x6 _x11 _x1 _x5 _x2 _x13 _x9 _x7 _x4 _x14)
  have h3 : ¬ p false 3 5 := fun t => c128 h _x4 h2 t _x14 _x7 _x9
  have h4 : ¬ p false 3 4 := fun t => c122 h _x5 h2 t _x9 _x7 _x14
  have h5 : ¬ p false 1 3 := fun t => c110 h _x5 h2 t _x9 _x13 _x14
  exact c1716 h h5 _x12 h4 h3 _x6 _x11 h1 h0
theorem c2061 (_x3 : p false 0 3) (_x15 : ¬ p false 2 6) (_x21 : ¬ p false 5 6) (_x12 : ¬ p false 2 3) (_x6 : ¬ p false 0 6) (_x11 : ¬ p false 1 6) (_x5 : p false 0 5) (_x13 : p false 2 4) (_x9 : p false 1 4) (_x7 : p false 1 2) (_x4 : p false 0 4) (_x14 : p false 2 5) : False := by
  have h0 : ¬ p false 3 5 := fun t => c128 h _x4 _x3 t _x14 _x7 _x9
  have h1 : ¬ p false 3 4 := fun t => c122 h _x5 _x3 t _x9 _x7 _x14
  have h2 : ¬ p false 1 3 := fun t => c110 h _x5 _x3 t _x9 _x13 _x14
  exact c1715 h h2 _x12 h1 h0 _x6 _x11 _x15 _x21
theorem c2062 (_x8 : ¬ p false 1 3) (_x3 : ¬ p false 0 3) (_x15 : ¬ p false 2 6) (_x21 : ¬ p false 5 6) (_x12 : ¬ p false 2 3) (_x6 : ¬ p false 0 6) (_x11 : ¬ p false 1 6) (_x1 : p false 0 1) (_x2 : p false 0 2) (_x9 : p false 1 4) (_x14 : p false 2 5) : False := by
  have h0 : p false 3 5 := Classical.byContradiction (fun t => c1730 h _x3 _x8 _x12 t _x6 _x11 _x15 _x21)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c1735 h _x3 _x8 _x12 t _x6 _x11 _x15 _x21)
  exact c52 h _x2 _x1 _x9 h1 h0 _x14
theorem c2063 (_x15 : ¬ p false 2 6) (_x12 : ¬ p false 2 3) (_x6 : ¬ p false 0 6) (_x11 : ¬ p false 1 6) (_x1 : p false 0 1) (_x5 : p false 0 5) (_x2 : p false 0 2) (_x13 : p false 2 4) (_x9 : p false 1 4) (_x7 : p false 1 2) (_x4 : p false 0 4) (_x14 : p false 2 5) : False := by
  have h0 : ¬ p false 5 6 := fun t => c2060 h t _x12 _x6 _x11 _x1 _x5 _x2 _x13 _x9 _x7 _x4 _x14
  have h1 : ¬ p false 0 3 := fun t => c2061 h t _x15 h0 _x12 _x6 _x11 _x5 _x13 _x9 _x7 _x4 _x14
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c2062 h t h1 _x15 h0 _x12 _x6 _x11 _x1 _x2 _x9 _x14)
  have h3 : ¬ p false 3 5 := fun t => c90 h _x5 _x2 _x13 _x9 h2 t
  have h4 : ¬ p false 3 4 := fun t => c138 h _x5 _x4 t h2 _x7 _x14
  exact c1720 h h1 _x12 h4 h3 _x6 _x11 _x15 h0
theorem c2064 (_x8 : p false 1 3) (_x3 : ¬ p false 0 3) (_x20 : ¬ p false 4 6) (_x21 : ¬ p false 5 6) (_x12 : ¬ p false 2 3) (_x6 : ¬ p false 0 6) (_x11 : ¬ p false 1 6) (_x5 : p false 0 5) (_x2 : p false 0 2) (_x13 : p false 2 4) (_x9 : p false 1 4) (_x7 : p false 1 2) (_x4 : p false 0 4) (_x14 : p false 2 5) : False := by
  have h0 : ¬ p false 3 5 := fun t => c90 h _x5 _x2 _x13 _x9 _x8 t
  have h1 : ¬ p false 3 4 := fun t => c138 h _x5 _x4 t _x8 _x7 _x14
  exact c1719 h _x3 _x12 h1 h0 _x6 _x11 _x20 _x21
theorem c2065 (_x3 : ¬ p false 0 3) (_x20 : ¬ p false 4 6) (_x14 : p false 2 5) (_x21 : ¬ p false 5 6) (_x12 : ¬ p false 2 3) (_x6 : ¬ p false 0 6) (_x11 : ¬ p false 1 6) (_x5 : p false 0 5) (_x2 : p false 0 2) (_x13 : p false 2 4) (_x9 : p false 1 4) (_x7 : p false 1 2) (_x4 : p false 0 4) : False := by
  have h0 : ¬ p false 1 3 := fun t => c2064 h t _x3 _x20 _x21 _x12 _x6 _x11 _x5 _x2 _x13 _x9 _x7 _x4 _x14
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c1734 h _x3 h0 _x12 t _x6 _x11 _x20 _x21)
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c1729 h _x3 h0 _x12 t _x6 _x11 _x20 _x21)
  exact c74 h _x5 _x2 _x7 _x9 h1 h2
theorem c2066 (_x20 : ¬ p false 4 6) (_x21 : ¬ p false 5 6) (_x14 : p false 2 5) (_x4 : p false 0 4) (_x12 : ¬ p false 2 3) (_x6 : ¬ p false 0 6) (_x11 : ¬ p false 1 6) (_x5 : p false 0 5) (_x2 : p false 0 2) (_x13 : p false 2 4) (_x9 : p false 1 4) (_x7 : p false 1 2) : False := by
  have h0 : p false 0 3 := Classical.byContradiction (fun t => c2065 h t _x20 _x14 _x21 _x12 _x6 _x11 _x5 _x2 _x13 _x9 _x7 _x4)
  have h1 : ¬ p false 3 5 := fun t => c128 h _x4 h0 t _x14 _x7 _x9
  have h2 : ¬ p false 3 4 := fun t => c122 h _x5 h0 t _x9 _x7 _x14
  have h3 : ¬ p false 1 3 := fun t => c110 h _x5 h0 t _x9 _x13 _x14
  exact c1714 h h3 _x12 h2 h1 _x6 _x11 _x20 _x21
theorem c2067 (_x11 : ¬ p false 1 6) (_x10 : p false 1 5) (_x40 : p true 4 5) (_x1 : p false 0 1) (_x5 : p false 0 5) (_x2 : p false 0 2) (_x13 : p false 2 4) (_x32 : p true 1 6) (_x9 : p false 1 4) (_x7 : p false 1 2) (_x4 : p false 0 4) (_x14 : p false 2 5) (_x36 : p true 2 6) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p false 0 6 := fun t => c2055 h t _x11 _x10 _x1 _x5 _x2 _x13 _x32 _x9 _x7 _x4 _x14 _x36 _x37 _x40
  have h1 : ¬ p false 2 3 := fun t => c2057 h t h0 _x11 _x10 _x1 _x5 _x9 _x7 _x4 _x14
  have h2 : ¬ p false 5 6 := fun t => c2060 h t h1 h0 _x11 _x1 _x5 _x2 _x13 _x9 _x7 _x4 _x14
  have h3 : p false 2 6 := Classical.byContradiction (fun t => c2063 h t h1 h0 _x11 _x1 _x5 _x2 _x13 _x9 _x7 _x4 _x14)
  have h4 : ¬ p false 4 6 := fun t => c488 h _x5 _x4 t h3 _x7 _x10
  exact c2066 h h4 h2 _x14 _x4 h1 h0 _x11 _x5 _x2 _x13 _x9 _x7
theorem c2068 (_x10 : p false 1 5) (_x1 : p false 0 1) (_x40 : p true 4 5) (_x37 : p true 3 4) (_x5 : p false 0 5) (_x2 : p false 0 2) (_x13 : p false 2 4) (_x32 : p true 1 6) (_x9 : p false 1 4) (_x7 : p false 1 2) (_x4 : p false 0 4) (_x14 : p false 2 5) (_x36 : p true 2 6) : False := by
  have h0 : p false 1 6 := Classical.byContradiction (fun t => c2067 h t _x10 _x40 _x1 _x5 _x2 _x13 _x32 _x9 _x7 _x4 _x14 _x36 _x37)
  have h1 : ¬ p false 2 6 := fun t => c480 h _x5 _x4 _x13 t h0 _x10
  have h2 : ¬ p false 4 6 := fun t => c448 h _x5 _x2 _x13 t h0 _x10
  have h3 : ¬ p false 5 6 := fun t => c476 h _x5 _x4 _x13 _x7 h0 t
  have h4 : ¬ p false 0 6 := fun t => c496 h t _x5 _x14 _x13 _x9 h0
  exact c2039 h h4 _x1 _x14 _x13 h1 _x5 h2 _x10 h3 _x2 _x9 _x7 _x4
theorem c2069 (_x30 : ¬ p true 1 4) (_x29 : p true 1 3) (_x36 : p true 2 6) (_x37 : p true 3 4) (_x38 : p true 3 5) (_x39 : p true 3 6) (_x40 : p true 4 5) (_x41 : p true 4 6) (_x42 : p true 5 6) : False := by
  have h0 : ¬ p true 1 2 := fun t => c789 h _x29 t _x36 _x42 _x40 _x37
  have h1 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h0)
  have h2 : ¬ p true 0 4 := fun t => c2033 h t _x36 _x37 _x38 _x39 _x40 _x41 _x42
  have h3 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h2)
  have h4 : ¬ p true 2 5 := fun t => c1994 h t _x36 _x42 _x37 _x38 _x39 _x40 _x41
  have h5 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h4)
  have h6 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h7 : p true 1 6 := Classical.byContradiction (fun t => c2045 h t _x30 _x29 _x36 _x37 _x38 _x39 _x40 _x41 _x42)
  have h8 : ¬ p true 2 4 := fun t => c815 h h7 _x29 _x38 _x40 t _x36
  have h9 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h8)
  have h10 : ¬ p true 0 2 := fun t => c2046 h t _x30 _x29 _x36 _x37 _x38 _x39 _x40 _x41 _x42
  have h11 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h10)
  have h12 : p true 0 6 := Classical.byContradiction (fun t => c2052 h t h11 h8 h7 h6 _x29 h2 h4 _x36 _x37 _x40 _x41 _x42)
  have h13 : ¬ p true 0 5 := fun t => c621 h h12 t _x40 _x37 _x29 h7
  have h14 : ¬ p true 0 1 := fun t => c503 h h12 t _x29 _x37 _x40 _x42
  have h15 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h13)
  have h16 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h14)
  have h17 : ¬ p true 1 5 := fun t => c2054 h t h14 h12 h8 h7 h0 _x29 h2 h4 _x36 _x37 _x40 _x41
  have h18 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h17)
  exact c2068 h h18 h16 _x40 _x37 h15 h11 h9 h7 h6 h1 h3 h5 _x36
theorem c2070 (_x24 : p true 0 3) (_x33 : ¬ p true 2 3) (_x34 : ¬ p true 2 4) (_x30 : p true 1 4) (_x28 : ¬ p true 1 2) (_x29 : p true 1 3) (_x25 : ¬ p true 0 4) (_x35 : ¬ p true 2 5) (_x39 : p true 3 6) (_x40 : p true 4 5) (_x41 : p true 4 6) (_x42 : p true 5 6) : False := by
  have h0 : ¬ p true 0 5 := fun t => c553 h t _x24 _x29 _x30 _x41 _x42
  have h1 : ¬ p true 0 6 := fun t => c551 h t _x24 _x29 _x30 _x40 _x42
  have h2 : ¬ p true 0 1 := fun t => c521 h _x24 t _x30 _x40 _x42 _x39
  exact c946 h h2 _x25 h0 h1 _x28 _x33 _x34 _x35
theorem c2071 (_x26 : ¬ p true 0 5) (_x24 : ¬ p true 0 3) (_x33 : ¬ p true 2 3) (_x34 : ¬ p true 2 4) (_x28 : ¬ p true 1 2) (_x29 : p true 1 3) (_x25 : ¬ p true 0 4) (_x35 : ¬ p true 2 5) (_x37 : p true 3 4) (_x40 : p true 4 5) (_x42 : p true 5 6) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c941 h _x24 _x25 _x26 t _x28 _x33 _x34 _x35)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c961 h t _x24 _x25 _x26 _x28 _x33 _x34 _x35)
  exact c503 h h0 h1 _x29 _x37 _x40 _x42
theorem c2072 (_x29 : p true 1 3) (_x36 : p true 2 6) (_x37 : p true 3 4) (_x38 : p true 3 5) (_x39 : p true 3 6) (_x40 : p true 4 5) (_x41 : p true 4 6) (_x42 : p true 5 6) : False := by
  have h0 : ¬ p true 0 4 := fun t => c2033 h t _x36 _x37 _x38 _x39 _x40 _x41 _x42
  have h1 : ¬ p true 2 5 := fun t => c1994 h t _x36 _x42 _x37 _x38 _x39 _x40 _x41
  have h2 : ¬ p true 1 2 := fun t => c789 h _x29 t _x36 _x42 _x40 _x37
  have h3 : p true 1 4 := Classical.byContradiction (fun t => c2069 h t _x29 _x36 _x37 _x38 _x39 _x40 _x41 _x42)
  have h4 : ¬ p true 2 4 := fun t => c817 h h3 _x29 _x38 _x42 _x36 t
  have h5 : ¬ p true 2 3 := fun t => c801 h h3 _x29 t _x36 _x42 _x40
  have h6 : ¬ p true 0 3 := fun t => c2070 h t h5 h4 h3 h2 _x29 h0 h1 _x39 _x40 _x41 _x42
  have h7 : p true 0 5 := Classical.byContradiction (fun t => c2071 h t h6 h5 h4 h2 _x29 h0 h1 _x37 _x40 _x42)
  have h8 : ¬ p true 0 1 := fun t => c523 h h7 t h3 _x41 _x39 _x38
  have h9 : p true 0 6 := Classical.byContradiction (fun t => c956 h h8 h6 h0 t h2 h5 h4 h1)
  exact c615 h h9 h7 _x38 _x29 h3 _x41
theorem c2073 (_x27 : p true 0 6) (_x34 : ¬ p true 2 4) (_x22 : ¬ p true 0 1) (_x23 : ¬ p true 0 2) (_x26 : p true 0 5) (_x30 : p true 1 4) (_x29 : ¬ p true 1 3) (_x35 : ¬ p true 2 5) (_x36 : p true 2 6) (_x37 : p true 3 4) (_x38 : p true 3 5) (_x39 : p true 3 6) (_x40 : p true 4 5) : False := by
  have h0 : ¬ p true 1 6 := fun t => c617 h _x27 _x26 _x38 _x37 _x30 t
  have h1 : ¬ p true 2 3 := fun t => c741 h _x27 _x26 _x40 _x37 t _x36
  have h2 : ¬ p true 1 5 := fun t => c613 h _x27 _x26 t _x30 _x37 _x39
  exact c1201 h _x22 _x29 h2 h0 _x23 h1 _x34 _x35
theorem c2074 (_x33 : ¬ p true 2 3) (_x27 : ¬ p true 0 6) (_x34 : ¬ p true 2 4) (_x22 : ¬ p true 0 1) (_x26 : p true 0 5) (_x30 : p true 1 4) (_x28 : ¬ p true 1 2) (_x8 : p false 1 3) (_x25 : ¬ p true 0 4) (_x35 : ¬ p true 2 5) (_x37 : p true 3 4) (_x42 : p true 5 6) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h2 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h3 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h4 : p true 0 3 := Classical.byContradiction (fun t => c956 h _x22 t _x25 _x27 _x28 _x33 _x34 _x35)
  have h5 : ¬ p false 1 6 := fun t => c256 h h0 h2 h1 h3 _x8 t
  have h6 : ¬ p true 1 6 := fun t => c565 h _x26 h4 _x37 _x30 t _x42
  exact c11 h h5 h6
theorem c2075 (_x34 : ¬ p true 2 4) (_x26 : p true 0 5) (_x30 : p true 1 4) (_x28 : ¬ p true 1 2) (_x36 : p true 2 6) (_x37 : p true 3 4) (_x38 : p true 3 5) (_x39 : p true 3 6) (_x40 : p true 4 5) (_x41 : p true 4 6) (_x42 : p true 5 6) : False := by
  have h0 : ¬ p true 0 1 := fun t => c523 h _x26 t _x30 _x41 _x39 _x38
  have h1 : ¬ p true 0 2 := fun t => c663 h _x26 t _x36 _x41 _x37 _x38
  have h2 : ¬ p true 1 3 := fun t => c2072 h t _x36 _x37 _x38 _x39 _x40 _x41 _x42
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h2)
  have h4 : ¬ p true 0 4 := fun t => c2033 h t _x36 _x37 _x38 _x39 _x40 _x41 _x42
  have h5 : ¬ p true 2 5 := fun t => c1994 h t _x36 _x42 _x37 _x38 _x39 _x40 _x41
  have h6 : ¬ p true 0 6 := fun t => c2073 h t _x34 h0 h1 _x26 _x30 h2 h5 _x36 _x37 _x38 _x39 _x40
  have h7 : p true 2 3 := Classical.byContradiction (fun t => c2074 h t h6 _x34 h0 _x26 _x30 _x28 h3 h4 h5 _x37 _x42)
  have h8 : ¬ p true 1 5 := fun t => c837 h t _x30 _x37 h7 _x36 _x42
  have h9 : ¬ p true 1 6 := fun t => c845 h t _x30 _x40 _x38 h7 _x36
  have h10 : ¬ p true 0 3 := fun t => c679 h _x26 t h7 _x36 _x41 _x40
  exact c904 h h1 h10 h4 h6 _x28 h2 h8 h9
theorem c2076 (_x26 : p true 0 5) (_x30 : p true 1 4) (_x28 : ¬ p true 1 2) (_x36 : p true 2 6) (_x37 : p true 3 4) (_x38 : p true 3 5) (_x39 : p true 3 6) (_x40 : p true 4 5) (_x41 : p true 4 6) (_x42 : p true 5 6) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c7 h t _x28)
  have h1 : ¬ p true 1 3 := fun t => c2072 h t _x36 _x37 _x38 _x39 _x40 _x41 _x42
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h1)
  have h3 : ¬ p true 0 4 := fun t => c2033 h t _x36 _x37 _x38 _x39 _x40 _x41 _x42
  have h4 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h3)
  have h5 : ¬ p true 2 5 := fun t => c1994 h t _x36 _x42 _x37 _x38 _x39 _x40 _x41
  have h6 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h5)
  have h7 : ¬ p true 0 2 := fun t => c663 h _x26 t _x36 _x41 _x37 _x38
  have h8 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h7)
  have h9 : p true 2 4 := Classical.byContradiction (fun t => c2075 h t _x26 _x30 _x28 _x36 _x37 _x38 _x39 _x40 _x41 _x42)
  have h10 : ¬ p true 1 5 := fun t => c833 h t _x30 h9 _x36 _x39 _x38
  have h11 : ¬ p true 0 3 := fun t => c699 h _x26 t _x39 _x36 h9 _x40
  have h12 : ¬ p true 0 6 := fun t => c737 h t _x26 _x38 _x37 h9 _x36
  have h13 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h10)
  have h14 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h11)
  have h15 : p true 1 6 := Classical.byContradiction (fun t => c904 h h7 h11 h3 h12 _x28 h1 h10 t)
  have h16 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h12)
  have h17 : ¬ p false 3 4 := fun t => c98 h h4 h8 h6 h13 h2 t
  have h18 : ¬ p false 3 6 := fun t => c330 h h16 h8 h6 h13 h2 t
  have h19 : ¬ p false 2 4 := fun t => c112 h h4 h14 h2 h13 h6 t
  have h20 : ¬ p false 4 5 := fun t => c108 h h4 h14 h2 h0 h6 t
  have h21 : ¬ p false 2 6 := fun t => c350 h h16 h14 h2 h13 h6 t
  have h22 : ¬ p false 5 6 := fun t => c346 h h16 h14 h2 h0 h6 t
  have h23 : ¬ p true 2 3 := fun t => c845 h h15 _x30 _x40 _x38 t _x36
  have h24 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h23)
  have h25 : ¬ p false 1 4 := fun t => c120 h h4 h14 h24 h6 h13 t
  have h26 : ¬ p false 1 6 := fun t => c358 h h16 h14 h24 h6 h13 t
  exact c1812 h h25 h19 h17 h20 h26 h21 h18 h22
theorem c2077 (_x2 : p false 0 2) (_x15 : ¬ p false 2 6) (_x11 : ¬ p false 1 6) (_x9 : ¬ p false 1 4) (_x13 : ¬ p false 2 4) (_x12 : p false 2 3) (_x18 : ¬ p false 3 6) (_x6 : p false 0 6) (_x10 : p false 1 5) (_x16 : ¬ p false 3 4) (_x8 : p false 1 3) (_x4 : p false 0 4) : False := by
  have h0 : ¬ p false 4 5 := fun t => c84 h _x4 _x2 _x12 _x8 _x10 t
  have h1 : ¬ p false 5 6 := fun t => c322 h _x6 _x2 _x12 _x8 _x10 t
  exact c1812 h _x9 _x13 _x16 h0 _x11 _x15 _x18 h1
theorem c2078 (_x12 : p false 2 3) (_x18 : ¬ p false 3 6) (_x6 : p false 0 6) (_x10 : p false 1 5) (_x34 : p true 2 4) (_x16 : ¬ p false 3 4) (_x5 : p false 0 5) (_x8 : p false 1 3) (_x4 : p false 0 4) (_x14 : p false 2 5) (_x40 : p true 4 5) (_x42 : p true 5 6) : False := by
  have h0 : ¬ p false 2 4 := fun t => c136 h _x5 _x4 t _x12 _x8 _x10
  have h1 : ¬ p false 1 4 := fun t => c132 h _x5 _x4 t _x8 _x12 _x14
  have h2 : ¬ p false 1 6 := fun t => c376 h _x6 _x5 _x14 _x12 _x8 t
  have h3 : ¬ p false 2 6 := fun t => c372 h _x6 _x5 _x10 _x8 _x12 t
  have h4 : p true 1 6 := Classical.byContradiction (fun t => c11 h h2 t)
  have h5 : ¬ p false 0 2 := fun t => c2077 h t h3 h2 h1 h0 _x12 _x18 _x6 _x10 _x16 _x8 _x4
  have h6 : p true 0 2 := Classical.byContradiction (fun t => c2 h h5 t)
  have h7 : ¬ p true 0 1 := fun t => c429 h h6 t h4 _x42 _x40 _x34
  have h8 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h7)
  have h9 : ¬ p false 4 5 := fun t => c36 h _x4 h8 _x8 _x12 _x14 t
  have h10 : ¬ p false 5 6 := fun t => c274 h _x6 h8 _x8 _x12 _x14 t
  exact c1812 h h1 h0 _x16 h9 h2 h3 _x18 h10
theorem c2079 (_x27 : ¬ p true 0 6) (_x31 : ¬ p true 1 5) (_x34 : p true 2 4) (_x26 : ¬ p true 0 5) (_x30 : p true 1 4) (_x28 : ¬ p true 1 2) (_x29 : ¬ p true 1 3) (_x25 : ¬ p true 0 4) (_x14 : p false 2 5) (_x36 : p true 2 6) (_x38 : p true 3 5) (_x40 : p true 4 5) (_x41 : p true 4 6) (_x42 : p true 5 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h1 : p false 1 2 := Classical.byContradiction (fun t => c7 h t _x28)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h5 : ¬ p false 3 4 := fun t => c138 h h4 h3 t h2 h1 _x14
  have h6 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h7 : ¬ p false 3 6 := fun t => c374 h h6 h4 _x14 h1 h2 t
  have h8 : ¬ p false 2 3 := fun t => c2078 h t h7 h6 h0 _x34 h5 h4 h2 h3 _x14 _x40 _x42
  have h9 : p true 2 3 := Classical.byContradiction (fun t => c12 h h8 t)
  have h10 : ¬ p true 1 6 := fun t => c827 h t _x30 _x34 h9 _x38 _x42
  have h11 : p true 0 2 := Classical.byContradiction (fun t => c894 h t _x25 _x26 _x27 _x28 _x29 _x31 h10)
  have h12 : p true 0 3 := Classical.byContradiction (fun t => c889 h t _x25 _x26 _x27 _x28 _x29 _x31 h10)
  exact c665 h h12 h11 _x36 _x41 _x40 _x38
theorem c2080 (_x34 : p true 2 4) (_x26 : ¬ p true 0 5) (_x30 : p true 1 4) (_x28 : ¬ p true 1 2) (_x29 : ¬ p true 1 3) (_x25 : ¬ p true 0 4) (_x14 : p false 2 5) (_x36 : p true 2 6) (_x38 : p true 3 5) (_x39 : p true 3 6) (_x40 : p true 4 5) (_x41 : p true 4 6) (_x42 : p true 5 6) : False := by
  have h0 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h1 : p false 1 2 := Classical.byContradiction (fun t => c7 h t _x28)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : ¬ p true 1 5 := fun t => c833 h t _x30 _x34 _x36 _x39 _x38
  have h4 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h3)
  have h5 : p true 0 6 := Classical.byContradiction (fun t => c2079 h t h3 _x34 _x26 _x30 _x28 _x29 _x25 _x14 _x36 _x38 _x40 _x41 _x42)
  have h6 : ¬ p true 0 2 := fun t => c639 h h5 t _x34 _x40 _x38 _x39
  have h7 : ¬ p true 0 3 := fun t => c695 h h5 t _x38 _x40 _x34 _x36
  have h8 : ¬ p true 0 1 := fun t => c519 h h5 t _x30 _x40 _x38 _x39
  have h9 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h6)
  have h10 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h7)
  have h11 : p true 1 6 := Classical.byContradiction (fun t => c909 h h6 h7 _x25 _x26 _x28 _x29 h3 t)
  have h12 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h8)
  have h13 : ¬ p true 2 3 := fun t => c845 h h11 _x30 _x40 _x38 t _x36
  have h14 : ¬ p false 2 3 := fun t => c2023 h h2 h12 _x14 h10 h0 t h1 h4 h9
  exact c12 h h14 h13
theorem c2081 (_x33 : ¬ p true 2 3) (_x22 : ¬ p true 0 1) (_x27 : p true 0 6) (_x34 : ¬ p true 2 4) (_x26 : ¬ p true 0 5) (_x30 : p true 1 4) (_x28 : ¬ p true 1 2) (_x8 : p false 1 3) (_x25 : ¬ p true 0 4) (_x35 : ¬ p true 2 5) (_x38 : p true 3 5) (_x41 : p true 4 6) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h1 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h2 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h3 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h4 : p true 0 3 := Classical.byContradiction (fun t => c961 h _x22 t _x25 _x26 _x28 _x33 _x34 _x35)
  have h5 : ¬ p false 1 5 := fun t => c136 h h1 h2 h0 h3 _x8 t
  have h6 : ¬ p true 1 5 := fun t => c571 h _x27 h4 _x38 t _x30 _x41
  exact c10 h h5 h6
theorem c2082 (_x33 : p true 2 3) (_x13 : p false 2 4) (_x5 : p false 0 5) (_x30 : p true 1 4) (_x7 : p false 1 2) (_x8 : p false 1 3) (_x4 : p false 0 4) (_x14 : p false 2 5) (_x36 : p true 2 6) (_x37 : p true 3 4) (_x38 : p true 3 5) (_x40 : p true 4 5) (_x42 : p true 5 6) : False := by
  have h0 : ¬ p false 3 5 := fun t => c134 h _x5 _x4 _x13 _x7 _x8 t
  have h1 : ¬ p false 3 4 := fun t => c138 h _x5 _x4 t _x8 _x7 _x14
  have h2 : ¬ p true 1 5 := fun t => c837 h t _x30 _x37 _x33 _x36 _x42
  have h3 : ¬ p true 1 6 := fun t => c845 h t _x30 _x40 _x38 _x33 _x36
  have h4 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h2)
  have h5 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h3)
  have h6 : ¬ p false 0 3 := fun t => c112 h _x4 t _x8 h4 _x14 _x13
  have h7 : ¬ p false 2 3 := fun t => c136 h _x5 _x4 _x13 t _x8 h4
  have h8 : ¬ p false 4 6 := fun t => c486 h _x5 _x4 t h5 _x7 _x14
  have h9 : ¬ p false 0 6 := fun t => c478 h t _x4 _x13 _x14 h4 h5
  have h10 : ¬ p false 2 6 := fun t => c480 h _x5 _x4 _x13 t h5 h4
  have h11 : ¬ p false 5 6 := fun t => c476 h _x5 _x4 _x13 _x7 h5 t
  exact c1718 h h6 h7 h1 h0 h9 h10 h8 h11
theorem c2083 (_x27 : p true 0 6) (_x33 : ¬ p true 2 3) (_x34 : ¬ p true 2 4) (_x26 : ¬ p true 0 5) (_x30 : p true 1 4) (_x28 : ¬ p true 1 2) (_x8 : p false 1 3) (_x25 : ¬ p true 0 4) (_x35 : ¬ p true 2 5) (_x38 : p true 3 5) (_x39 : p true 3 6) (_x40 : p true 4 5) (_x41 : p true 4 6) : False := by
  have h0 : ¬ p true 0 1 := fun t => c519 h _x27 t _x30 _x40 _x38 _x39
  exact c2081 h _x33 h0 _x27 _x34 _x26 _x30 _x28 _x8 _x25 _x35 _x38 _x41
theorem c2084 (_x30 : p true 1 4) (_x28 : ¬ p true 1 2) (_x36 : p true 2 6) (_x37 : p true 3 4) (_x38 : p true 3 5) (_x39 : p true 3 6) (_x40 : p true 4 5) (_x41 : p true 4 6) (_x42 : p true 5 6) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c7 h t _x28)
  have h1 : ¬ p true 1 3 := fun t => c2072 h t _x36 _x37 _x38 _x39 _x40 _x41 _x42
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h1)
  have h3 : ¬ p true 0 4 := fun t => c2033 h t _x36 _x37 _x38 _x39 _x40 _x41 _x42
  have h4 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h3)
  have h5 : ¬ p true 2 5 := fun t => c1994 h t _x36 _x42 _x37 _x38 _x39 _x40 _x41
  have h6 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h5)
  have h7 : ¬ p true 0 5 := fun t => c2076 h t _x30 _x28 _x36 _x37 _x38 _x39 _x40 _x41 _x42
  have h8 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h7)
  have h9 : ¬ p true 2 4 := fun t => c2080 h t h7 _x30 _x28 h1 h3 h6 _x36 _x38 _x39 _x40 _x41 _x42
  have h10 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h9)
  have h11 : ¬ p true 2 3 := fun t => c2082 h t h10 h8 _x30 h0 h2 h4 h6 _x36 _x37 _x38 _x40 _x42
  have h12 : ¬ p true 0 6 := fun t => c2083 h t h11 h9 h7 _x30 _x28 h2 h3 h5 _x38 _x39 _x40 _x41
  have h13 : p true 0 1 := Classical.byContradiction (fun t => c946 h t h3 h7 h12 _x28 h11 h9 h5)
  have h14 : p true 0 3 := Classical.byContradiction (fun t => c941 h t h3 h7 h12 _x28 h11 h9 h5)
  exact c521 h h14 h13 _x30 _x40 _x42 _x39
theorem c2085 (_x34 : ¬ p true 2 4) (_x23 : ¬ p true 0 2) (_x33 : ¬ p true 2 3) (_x6 : p false 0 6) (_x30 : ¬ p true 1 4) (_x7 : p false 1 2) (_x29 : ¬ p true 1 3) (_x4 : p false 0 4) (_x35 : ¬ p true 2 5) (_x37 : p true 3 4) (_x38 : p true 3 5) (_x39 : p true 3 6) (_x40 : p true 4 5) (_x41 : p true 4 6) : False := by
  have h0 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h3 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h4 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h5 : ¬ p false 0 5 := fun t => c132 h t _x4 h3 h1 h4 h2
  have h6 : p true 0 5 := Classical.byContradiction (fun t => c5 h h5 t)
  have h7 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h8 : p true 1 5 := Classical.byContradiction (fun t => c2032 h _x29 _x33 _x34 h6 _x30 t _x23 _x35 _x37 _x39 _x40)
  have h9 : ¬ p false 1 6 := fun t => c2042 h _x6 h4 h7 h0 t h3 _x4 h2
  have h10 : p true 1 6 := Classical.byContradiction (fun t => c11 h h9 t)
  have h11 : ¬ p false 0 3 := fun t => c1959 h _x6 _x4 t h4 h3 h1 _x7 h10 h7 _x37 _x38 _x41
  have h12 : ¬ p true 0 3 := fun t => c569 h h6 t _x37 _x41 h10 h8
  exact c3 h h11 h12
theorem c2086 (_x33 : ¬ p true 2 3) (_x27 : ¬ p true 0 6) (_x30 : ¬ p true 1 4) (_x28 : ¬ p true 1 2) (_x29 : ¬ p true 1 3) (_x25 : ¬ p true 0 4) (_x35 : ¬ p true 2 5) (_x36 : p true 2 6) (_x37 : p true 3 4) (_x38 : p true 3 5) (_x39 : p true 3 6) (_x40 : p true 4 5) (_x41 : p true 4 6) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h1 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h2 : p false 1 2 := Classical.byContradiction (fun t => c7 h t _x28)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h5 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h6 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h7 : ¬ p false 0 5 := fun t => c132 h t h4 h1 h3 h6 h5
  have h8 : p true 0 5 := Classical.byContradiction (fun t => c5 h h7 t)
  have h9 : ¬ p true 0 2 := fun t => c663 h h8 t _x36 _x41 _x37 _x38
  have h10 : p true 2 4 := Classical.byContradiction (fun t => c2085 h t h9 _x33 h0 _x30 h2 _x29 h4 _x35 _x37 _x38 _x39 _x40 _x41)
  have h11 : ¬ p true 0 3 := fun t => c699 h h8 t _x39 _x36 h10 _x40
  have h12 : p true 1 5 := Classical.byContradiction (fun t => c906 h h9 h11 _x25 _x27 _x28 _x29 _x30 t)
  have h13 : p true 1 6 := Classical.byContradiction (fun t => c905 h h9 h11 _x25 _x27 _x28 _x29 _x30 t)
  exact c857 h h13 h12 _x38 _x37 h10 _x36
theorem c2087 (_x26 : p true 0 5) (_x33 : p true 2 3) (_x27 : ¬ p true 0 6) (_x30 : ¬ p true 1 4) (_x28 : ¬ p true 1 2) (_x29 : ¬ p true 1 3) (_x25 : ¬ p true 0 4) (_x36 : p true 2 6) (_x37 : p true 3 4) (_x38 : p true 3 5) (_x40 : p true 4 5) (_x41 : p true 4 6) : False := by
  have h0 : ¬ p true 0 2 := fun t => c663 h _x26 t _x36 _x41 _x37 _x38
  have h1 : ¬ p true 0 3 := fun t => c679 h _x26 t _x33 _x36 _x41 _x40
  have h2 : p true 1 5 := Classical.byContradiction (fun t => c906 h h0 h1 _x25 _x27 _x28 _x29 _x30 t)
  have h3 : p true 1 6 := Classical.byContradiction (fun t => c905 h h0 h1 _x25 _x27 _x28 _x29 _x30 t)
  exact c861 h h3 h2 _x40 _x37 _x33 _x36
theorem c2088 (_x24 : ¬ p true 0 3) (_x26 : ¬ p true 0 5) (_x33 : p true 2 3) (_x27 : ¬ p true 0 6) (_x30 : ¬ p true 1 4) (_x28 : ¬ p true 1 2) (_x29 : ¬ p true 1 3) (_x25 : ¬ p true 0 4) (_x36 : p true 2 6) (_x37 : p true 3 4) (_x40 : p true 4 5) : False := by
  have h0 : p true 1 6 := Classical.byContradiction (fun t => c890 h _x24 _x25 _x26 _x27 _x28 _x29 _x30 t)
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c891 h _x24 _x25 _x26 _x27 _x28 _x29 _x30 t)
  exact c861 h h0 h1 _x40 _x37 _x33 _x36
theorem c2089 (_x27 : ¬ p true 0 6) (_x28 : ¬ p true 1 2) (_x36 : p true 2 6) (_x37 : p true 3 4) (_x38 : p true 3 5) (_x39 : p true 3 6) (_x40 : p true 4 5) (_x41 : p true 4 6) (_x42 : p true 5 6) : False := by
  have h0 : ¬ p true 1 4 := fun t => c2084 h t _x28 _x36 _x37 _x38 _x39 _x40 _x41 _x42
  have h1 : ¬ p true 1 3 := fun t => c2072 h t _x36 _x37 _x38 _x39 _x40 _x41 _x42
  have h2 : ¬ p true 0 4 := fun t => c2033 h t _x36 _x37 _x38 _x39 _x40 _x41 _x42
  have h3 : ¬ p true 2 5 := fun t => c1994 h t _x36 _x42 _x37 _x38 _x39 _x40 _x41
  have h4 : p true 2 3 := Classical.byContradiction (fun t => c2086 h t _x27 h0 _x28 h1 h2 h3 _x36 _x37 _x38 _x39 _x40 _x41)
  have h5 : ¬ p true 0 5 := fun t => c2087 h t h4 _x27 h0 _x28 h1 h2 _x36 _x37 _x38 _x40 _x41
  have h6 : p true 0 3 := Classical.byContradiction (fun t => c2088 h t h5 h4 _x27 h0 _x28 h1 h2 _x36 _x37 _x40)
  have h7 : ¬ p true 0 2 := fun t => c669 h h6 t _x36 _x42 _x40 _x37
  have h8 : p true 1 6 := Classical.byContradiction (fun t => c895 h h7 h2 h5 _x27 _x28 h1 h0 t)
  have h9 : p true 1 5 := Classical.byContradiction (fun t => c896 h h7 h2 h5 _x27 _x28 h1 h0 t)
  exact c861 h h8 h9 _x40 _x37 h4 _x36
theorem c2090 (_x11 : p false 1 6) (_x3 : ¬ p false 0 3) (_x13 : p false 2 4) (_x12 : ¬ p false 2 3) (_x16 : ¬ p false 3 4) (_x17 : ¬ p false 3 5) (_x5 : p false 0 5) (_x9 : p false 1 4) (_x7 : p false 1 2) (_x4 : p false 0 4) (_x14 : p false 2 5) : False := by
  have h0 : ¬ p false 4 6 := fun t => c486 h _x5 _x4 t _x11 _x7 _x14
  have h1 : ¬ p false 0 6 := fun t => c496 h t _x5 _x14 _x13 _x9 _x11
  have h2 : ¬ p false 5 6 := fun t => c476 h _x5 _x4 _x13 _x7 _x11 t
  have h3 : ¬ p false 2 6 := fun t => c472 h _x5 _x4 _x9 _x11 t _x14
  exact c1718 h _x3 _x12 _x16 _x17 h1 h3 h0 h2
theorem c2091 (_x24 : p true 0 3) (_x2 : p false 0 2) (_x33 : p true 2 3) (_x27 : p true 0 6) (_x9 : p false 1 4) (_x7 : p false 1 2) (_x8 : p false 1 3) (_x4 : p false 0 4) (_x14 : p false 2 5) (_x36 : p true 2 6) (_x37 : p true 3 4) (_x38 : p true 3 5) (_x40 : p true 4 5) (_x42 : p true 5 6) : False := by
  have h0 : ¬ p true 0 5 := fun t => c741 h _x27 t _x40 _x37 _x33 _x36
  have h1 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h0)
  have h2 : ¬ p false 2 3 := fun t => c132 h h1 _x4 _x9 _x8 t _x14
  have h3 : ¬ p false 3 4 := fun t => c138 h h1 _x4 t _x8 _x7 _x14
  have h4 : ¬ p false 3 5 := fun t => c102 h _x4 _x2 _x14 t _x8 _x9
  have h5 : ¬ p true 2 4 := fun t => c695 h _x27 _x24 _x38 _x40 t _x36
  have h6 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h5)
  have h7 : ¬ p false 0 3 := fun t => c110 h h1 t _x8 _x9 h6 _x14
  have h8 : ¬ p false 1 6 := fun t => c2090 h t h7 h6 h2 h3 h4 h1 _x9 _x7 _x4 _x14
  have h9 : p true 1 6 := Classical.byContradiction (fun t => c11 h h8 t)
  have h10 : ¬ p true 1 5 := fun t => c861 h h9 t _x40 _x37 _x33 _x36
  have h11 : ¬ p true 0 1 := fun t => c549 h _x24 t h9 _x42 _x40 _x37
  have h12 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h10)
  have h13 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h11)
  exact c2068 h h12 h13 _x40 _x37 h1 _x2 h6 h9 _x9 _x7 _x4 _x14 _x36
theorem c2092 (_x33 : p true 2 3) (_x27 : p true 0 6) (_x30 : ¬ p true 1 4) (_x28 : ¬ p true 1 2) (_x29 : ¬ p true 1 3) (_x25 : ¬ p true 0 4) (_x14 : p false 2 5) (_x36 : p true 2 6) (_x37 : p true 3 4) (_x38 : p true 3 5) (_x40 : p true 4 5) (_x41 : p true 4 6) (_x42 : p true 5 6) : False := by
  have h0 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h1 : p false 1 2 := Classical.byContradiction (fun t => c7 h t _x28)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h4 : ¬ p true 0 2 := fun t => c627 h _x27 t _x33 _x38 _x40 _x41
  have h5 : ¬ p true 0 5 := fun t => c741 h _x27 t _x40 _x37 _x33 _x36
  have h6 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h4)
  have h7 : ¬ p true 0 3 := fun t => c2091 h t h6 _x33 _x27 h0 h1 h2 h3 _x14 _x36 _x37 _x38 _x40 _x42
  have h8 : p true 1 5 := Classical.byContradiction (fun t => c911 h h4 h7 _x25 h5 _x28 _x29 _x30 t)
  have h9 : p true 1 6 := Classical.byContradiction (fun t => c910 h h4 h7 _x25 h5 _x28 _x29 _x30 t)
  exact c861 h h9 h8 _x40 _x37 _x33 _x36
theorem c2093 (_x28 : ¬ p true 1 2) (_x36 : p true 2 6) (_x37 : p true 3 4) (_x38 : p true 3 5) (_x39 : p true 3 6) (_x40 : p true 4 5) (_x41 : p true 4 6) (_x42 : p true 5 6) : False := by
  have h0 : ¬ p true 1 3 := fun t => c2072 h t _x36 _x37 _x38 _x39 _x40 _x41 _x42
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h0)
  have h2 : ¬ p true 0 4 := fun t => c2033 h t _x36 _x37 _x38 _x39 _x40 _x41 _x42
  have h3 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h2)
  have h4 : ¬ p true 2 5 := fun t => c1994 h t _x36 _x42 _x37 _x38 _x39 _x40 _x41
  have h5 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h4)
  have h6 : p false 1 2 := Classical.byContradiction (fun t => c7 h t _x28)
  have h7 : ¬ p true 1 4 := fun t => c2084 h t _x28 _x36 _x37 _x38 _x39 _x40 _x41 _x42
  have h8 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h7)
  have h9 : p true 0 6 := Classical.byContradiction (fun t => c2089 h t _x28 _x36 _x37 _x38 _x39 _x40 _x41 _x42)
  have h10 : ¬ p true 2 3 := fun t => c2092 h t h9 h7 _x28 h0 h2 h5 _x36 _x37 _x38 _x40 _x41 _x42
  have h11 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h10)
  have h12 : ¬ p false 0 5 := fun t => c132 h t h3 h8 h1 h11 h5
  have h13 : p true 0 5 := Classical.byContradiction (fun t => c5 h h12 t)
  have h14 : ¬ p true 0 2 := fun t => c663 h h13 t _x36 _x41 _x37 _x38
  have h15 : ¬ p true 2 4 := fun t => c737 h h9 h13 _x38 _x37 t _x36
  have h16 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h15)
  have h17 : p true 1 5 := Classical.byContradiction (fun t => c2032 h h0 h10 h15 h13 h7 t h14 h4 _x37 _x39 _x40)
  have h18 : ¬ p false 0 6 := fun t => c2085 h h15 h14 h10 t h7 h6 h0 h3 h4 _x37 _x38 _x39 _x40 _x41
  have h19 : ¬ p true 0 1 := fun t => c531 h h9 t h17 _x40 _x37 _x39
  have h20 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h19)
  have h21 : p true 1 6 := Classical.byContradiction (fun t => c1206 h h19 h0 h7 t h14 h10 h15 h4)
  have h22 : ¬ p false 0 3 := fun t => c1972 h h20 h18 h16 h3 t h11 h8 h1 h6
  have h23 : ¬ p true 0 3 := fun t => c569 h h13 t _x37 _x41 h21 h17
  exact c3 h h22 h23
theorem c2094 (_x32 : p true 1 6) (_x36 : p true 2 6) (_x37 : p true 3 4) (_x38 : p true 3 5) (_x39 : p true 3 6) (_x40 : p true 4 5) (_x41 : p true 4 6) (_x42 : p true 5 6) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c2093 h t _x36 _x37 _x38 _x39 _x40 _x41 _x42)
  have h1 : ¬ p true 1 5 := fun t => c779 h t h0 _x36 _x39 _x37 _x40
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h1)
  have h3 : ¬ p true 1 4 := fun t => c781 h t h0 _x36 _x39 _x38 _x40
  have h4 : ¬ p true 1 3 := fun t => c2072 h t _x36 _x37 _x38 _x39 _x40 _x41 _x42
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h4)
  have h6 : ¬ p true 0 4 := fun t => c2033 h t _x36 _x37 _x38 _x39 _x40 _x41 _x42
  have h7 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h6)
  have h8 : ¬ p true 2 5 := fun t => c1994 h t _x36 _x42 _x37 _x38 _x39 _x40 _x41
  have h9 : ¬ p true 2 4 := fun t => c755 h _x32 h0 t _x37 _x38 _x42
  have h10 : ¬ p true 2 3 := fun t => c743 h _x32 h0 t _x37 _x40 _x42
  have h11 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h9)
  have h12 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h10)
  have h13 : ¬ p false 0 5 := fun t => c136 h t h7 h11 h12 h5 h2
  have h14 : p true 0 5 := Classical.byContradiction (fun t => c5 h h13 t)
  have h15 : ¬ p true 0 2 := fun t => c663 h h14 t _x36 _x41 _x37 _x38
  exact c2032 h h4 h10 h9 h14 h3 h1 h15 h8 _x37 _x39 _x40
theorem c2095 (_x33 : ¬ p true 2 3) (_x36 : p true 2 6) (_x37 : p true 3 4) (_x38 : p true 3 5) (_x39 : p true 3 6) (_x40 : p true 4 5) (_x41 : p true 4 6) (_x42 : p true 5 6) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c2093 h t _x36 _x37 _x38 _x39 _x40 _x41 _x42)
  have h1 : ¬ p true 1 4 := fun t => c781 h t h0 _x36 _x39 _x38 _x40
  have h2 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h1)
  have h3 : ¬ p true 1 5 := fun t => c779 h t h0 _x36 _x39 _x37 _x40
  have h4 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h3)
  have h5 : ¬ p true 1 3 := fun t => c2072 h t _x36 _x37 _x38 _x39 _x40 _x41 _x42
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h5)
  have h7 : ¬ p true 0 4 := fun t => c2033 h t _x36 _x37 _x38 _x39 _x40 _x41 _x42
  have h8 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h7)
  have h9 : ¬ p true 2 5 := fun t => c1994 h t _x36 _x42 _x37 _x38 _x39 _x40 _x41
  have h10 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h9)
  have h11 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h12 : ¬ p false 0 5 := fun t => c132 h t h8 h2 h6 h11 h10
  have h13 : ¬ p false 0 3 := fun t => c120 h h8 t h11 h10 h4 h2
  have h14 : p true 0 5 := Classical.byContradiction (fun t => c5 h h12 t)
  have h15 : p true 0 3 := Classical.byContradiction (fun t => c3 h h13 t)
  have h16 : ¬ p true 0 2 := fun t => c663 h h14 t _x36 _x41 _x37 _x38
  have h17 : ¬ p true 2 4 := fun t => c685 h h14 h15 _x37 t _x36 _x42
  exact c2032 h h5 _x33 h17 h14 h1 h3 h16 h9 _x37 _x39 _x40
theorem c2096 (_x26 : p true 0 5) (_x23 : ¬ p true 0 2) (_x33 : p true 2 3) (_x32 : ¬ p true 1 6) (_x30 : ¬ p true 1 4) (_x31 : ¬ p true 1 5) (_x29 : ¬ p true 1 3) (_x25 : ¬ p true 0 4) (_x36 : p true 2 6) (_x37 : p true 3 4) (_x40 : p true 4 5) (_x41 : p true 4 6) : False := by
  have h0 : ¬ p true 0 3 := fun t => c679 h _x26 t _x33 _x36 _x41 _x40
  have h1 : ¬ p true 0 6 := fun t => c741 h t _x26 _x40 _x37 _x33 _x36
  exact c902 h _x23 h0 _x25 h1 _x29 _x30 _x31 _x32
theorem c2097 (_x23 : ¬ p true 0 2) (_x33 : p true 2 3) (_x32 : ¬ p true 1 6) (_x30 : ¬ p true 1 4) (_x31 : ¬ p true 1 5) (_x29 : ¬ p true 1 3) (_x25 : ¬ p true 0 4) (_x14 : p false 2 5) (_x36 : p true 2 6) (_x37 : p true 3 4) (_x38 : p true 3 5) (_x40 : p true 4 5) (_x41 : p true 4 6) : False := by
  have h0 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h1 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h5 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h6 : ¬ p false 3 5 := fun t => c102 h h4 h5 _x14 t h3 h1
  have h7 : ¬ p false 3 4 := fun t => c98 h h4 h5 _x14 h2 h3 t
  have h8 : ¬ p false 4 6 := fun t => c452 h h4 h5 _x14 h2 h0 t
  have h9 : ¬ p false 5 6 := fun t => c456 h h4 h5 _x14 t h0 h1
  have h10 : ¬ p true 0 5 := fun t => c2096 h t _x23 _x33 _x32 _x30 _x31 _x29 _x25 _x36 _x37 _x40 _x41
  have h11 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h10)
  have h12 : p true 0 3 := Classical.byContradiction (fun t => c907 h _x23 t _x25 h10 _x29 _x30 _x31 _x32)
  have h13 : p true 0 6 := Classical.byContradiction (fun t => c892 h _x23 _x25 h10 t _x29 _x30 _x31 _x32)
  have h14 : ¬ p false 2 3 := fun t => c132 h h11 h4 h1 h3 t _x14
  have h15 : ¬ p false 2 6 := fun t => c472 h h11 h4 h1 h0 t _x14
  have h16 : ¬ p true 2 4 := fun t => c695 h h13 h12 _x38 _x40 t _x36
  have h17 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h16)
  have h18 : ¬ p false 0 3 := fun t => c112 h h4 t h3 h2 _x14 h17
  have h19 : ¬ p false 0 6 := fun t => c496 h t h11 _x14 h17 h1 h0
  exact c1718 h h18 h14 h7 h6 h19 h15 h8 h9
theorem c2098 (_x36 : p true 2 6) (_x37 : p true 3 4) (_x42 : p true 5 6) (_x41 : p true 4 6) (_x38 : p true 3 5) (_x39 : p true 3 6) (_x40 : p true 4 5) : False := by
  have h0 : ¬ p true 2 5 := fun t => c1994 h t _x36 _x42 _x37 _x38 _x39 _x40 _x41
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h0)
  have h2 : ¬ p true 0 4 := fun t => c2033 h t _x36 _x37 _x38 _x39 _x40 _x41 _x42
  have h3 : ¬ p true 1 3 := fun t => c2072 h t _x36 _x37 _x38 _x39 _x40 _x41 _x42
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c2093 h t _x36 _x37 _x38 _x39 _x40 _x41 _x42)
  have h5 : ¬ p true 1 5 := fun t => c779 h t h4 _x36 _x39 _x37 _x40
  have h6 : ¬ p true 1 4 := fun t => c781 h t h4 _x36 _x39 _x38 _x40
  have h7 : ¬ p true 1 6 := fun t => c2094 h t _x36 _x37 _x38 _x39 _x40 _x41 _x42
  have h8 : p true 2 3 := Classical.byContradiction (fun t => c2095 h t _x36 _x37 _x38 _x39 _x40 _x41 _x42)
  have h9 : p true 0 2 := Classical.byContradiction (fun t => c2097 h t h8 h7 h6 h5 h3 h2 h1 _x36 _x37 _x38 _x40 _x41)
  have h10 : ¬ p true 0 5 := fun t => c659 h t h9 _x36 _x39 _x37 _x40
  have h11 : ¬ p true 0 3 := fun t => c665 h t h9 _x36 _x41 _x40 _x38
  have h12 : ¬ p true 0 6 := fun t => c623 h t h9 h8 _x37 _x40 _x42
  exact c887 h h11 h2 h10 h12 h3 h6 h5 h7
theorem c2099 (_x23 : p true 0 2) (_x31 : ¬ p true 1 5) (_x33 : p true 2 3) (_x29 : ¬ p true 1 3) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) (_x38 : p true 3 5) (_x39 : p true 3 6) (_x40 : p true 4 5) (_x41 : p true 4 6) (_x42 : p true 5 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h1 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h2 : ¬ p true 2 6 := fun t => c2098 h t _x37 _x42 _x41 _x38 _x39 _x40
  have h3 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h2)
  have h4 : ¬ p true 0 4 := fun t => c633 h t _x23 _x33 _x39 _x42 _x40
  have h5 : ¬ p true 0 6 := fun t => c623 h t _x23 _x33 _x37 _x40 _x42
  have h6 : ¬ p true 0 5 := fun t => c631 h t _x23 _x33 _x39 _x41 _x40
  have h7 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h4)
  have h8 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h5)
  have h9 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h6)
  have h10 : ¬ p false 2 5 := fun t => c470 h h8 h7 h1 h0 t h3
  have h11 : ¬ p false 2 4 := fun t => c492 h h8 h9 h0 h1 t h3
  have h12 : p true 2 5 := Classical.byContradiction (fun t => c14 h h10 t)
  have h13 : p true 2 4 := Classical.byContradiction (fun t => c13 h h11 t)
  have h14 : p true 1 6 := Classical.byContradiction (fun t => c1918 h h4 h6 h5 _x29 _x30 _x31 t h12 _x37 _x41 _x42)
  have h15 : p true 1 2 := Classical.byContradiction (fun t => c1913 h h4 h6 h5 _x31 _x30 _x29 t h12 _x37 _x41 _x42)
  exact c755 h h14 h15 h13 _x37 _x38 _x42
theorem c2100 (_x25 : ¬ p true 0 4) (_x32 : ¬ p true 1 6) (_x26 : ¬ p true 0 5) (_x23 : ¬ p true 0 2) (_x31 : ¬ p true 1 5) (_x33 : p true 2 3) (_x29 : ¬ p true 1 3) (_x30 : ¬ p true 1 4) (_x15 : p false 2 6) (_x40 : p true 4 5) (_x42 : p true 5 6) : False := by
  have h0 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h1 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h3 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h4 : p true 0 3 := Classical.byContradiction (fun t => c907 h _x23 t _x25 _x26 _x29 _x30 _x31 _x32)
  have h5 : p true 0 6 := Classical.byContradiction (fun t => c892 h _x23 _x25 _x26 t _x29 _x30 _x31 _x32)
  have h6 : ¬ p false 2 4 := fun t => c480 h h1 h3 t _x15 h0 h2
  have h7 : ¬ p true 2 4 := fun t => c671 h h5 h4 _x33 t _x40 _x42
  exact c13 h h6 h7
theorem c2101 (_x27 : p true 0 6) (_x25 : p true 0 4) (_x32 : ¬ p true 1 6) (_x23 : ¬ p true 0 2) (_x31 : ¬ p true 1 5) (_x33 : p true 2 3) (_x29 : ¬ p true 1 3) (_x30 : ¬ p true 1 4) (_x36 : ¬ p true 2 6) (_x37 : p true 3 4) (_x38 : p true 3 5) (_x42 : p true 5 6) : False := by
  have h0 : ¬ p true 2 5 := fun t => c715 h _x27 _x25 _x37 _x33 t _x42
  have h1 : ¬ p true 2 4 := fun t => c707 h _x27 _x25 t _x33 _x38 _x42
  exact c1188 h _x29 _x30 _x31 _x32 _x23 h1 h0 _x36
theorem c2102 (_x32 : ¬ p true 1 6) (_x26 : ¬ p true 0 5) (_x23 : ¬ p true 0 2) (_x31 : ¬ p true 1 5) (_x33 : p true 2 3) (_x29 : ¬ p true 1 3) (_x30 : ¬ p true 1 4) (_x36 : ¬ p true 2 6) (_x37 : p true 3 4) (_x38 : p true 3 5) (_x40 : p true 4 5) (_x41 : p true 4 6) (_x42 : p true 5 6) : False := by
  have h0 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h2 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h3 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h5 : ¬ p false 4 6 := fun t => c462 h h4 h3 h2 t h0 h1
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h7 : ¬ p false 3 6 := fun t => c342 h h4 h3 h2 t h6 h1
  have h8 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h9 : ¬ p false 4 5 := fun t => c458 h h4 h3 h2 h8 h0 t
  have h10 : ¬ p false 3 5 := fun t => c338 h h4 h3 h2 h8 h6 t
  have h11 : p true 0 4 := Classical.byContradiction (fun t => c2100 h t _x32 _x26 _x23 _x31 _x33 _x29 _x30 h2 _x40 _x42)
  have h12 : ¬ p true 0 6 := fun t => c2101 h t h11 _x32 _x23 _x31 _x33 _x29 _x30 _x36 _x37 _x38 _x42
  have h13 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h12)
  have h14 : p true 0 3 := Classical.byContradiction (fun t => c897 h _x23 t _x26 h12 _x29 _x30 _x31 _x32)
  have h15 : ¬ p false 2 4 := fun t => c492 h h13 h4 h1 h0 t h2
  have h16 : ¬ p false 2 3 := fun t => c372 h h13 h4 h1 h6 t h2
  have h17 : ¬ p true 2 5 := fun t => c677 h h11 h14 _x33 t _x42 _x41
  have h18 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h17)
  have h19 : ¬ p false 0 4 := fun t => c470 h h13 t h0 h1 h18 h2
  have h20 : ¬ p false 0 3 := fun t => c352 h h4 t h6 h8 h2 h18
  exact c1618 h h20 h16 h10 h7 h19 h15 h9 h5
theorem c2103 (_x27 : ¬ p true 0 6) (_x25 : p true 0 4) (_x28 : ¬ p true 1 2) (_x26 : ¬ p true 0 5) (_x23 : ¬ p true 0 2) (_x31 : ¬ p true 1 5) (_x33 : p true 2 3) (_x29 : ¬ p true 1 3) (_x30 : ¬ p true 1 4) (_x15 : p false 2 6) (_x41 : p true 4 6) (_x42 : p true 5 6) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c7 h t _x28)
  have h1 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h3 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h5 : ¬ p false 4 6 := fun t => c462 h h4 h3 _x15 t h1 h2
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h7 : ¬ p false 3 6 := fun t => c342 h h4 h3 _x15 t h6 h2
  have h8 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h9 : p true 0 3 := Classical.byContradiction (fun t => c901 h _x23 t _x26 _x27 _x28 _x29 _x30 _x31)
  have h10 : ¬ p false 2 4 := fun t => c492 h h8 h4 h2 h1 t _x15
  have h11 : ¬ p false 2 3 := fun t => c372 h h8 h4 h2 h6 t _x15
  have h12 : ¬ p false 4 5 := fun t => c498 h h8 h4 t h1 h0 _x15
  have h13 : ¬ p false 3 5 := fun t => c378 h h8 h4 t h6 h0 _x15
  have h14 : ¬ p true 2 5 := fun t => c677 h _x25 h9 _x33 t _x42 _x41
  have h15 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h14)
  have h16 : ¬ p false 0 4 := fun t => c470 h h8 t h1 h2 h15 _x15
  have h17 : ¬ p false 0 3 := fun t => c350 h h8 t h6 h2 h15 _x15
  exact c1618 h h17 h11 h13 h7 h16 h10 h12 h5
theorem c2104 (_x25 : p true 0 4) (_x28 : ¬ p true 1 2) (_x32 : p true 1 6) (_x26 : ¬ p true 0 5) (_x23 : ¬ p true 0 2) (_x31 : ¬ p true 1 5) (_x33 : p true 2 3) (_x29 : ¬ p true 1 3) (_x30 : ¬ p true 1 4) (_x36 : ¬ p true 2 6) (_x37 : p true 3 4) (_x38 : p true 3 5) (_x41 : p true 4 6) (_x42 : p true 5 6) : False := by
  have h0 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h1 : ¬ p true 0 1 := fun t => c547 h _x25 t _x32 _x42 _x38 _x37
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c2103 h t _x25 _x28 _x26 _x23 _x31 _x33 _x29 _x30 h0 _x41 _x42)
  have h3 : ¬ p true 2 5 := fun t => c715 h h2 _x25 _x37 _x33 t _x42
  have h4 : ¬ p true 2 4 := fun t => c707 h h2 _x25 t _x33 _x38 _x42
  exact c1208 h h1 _x29 _x30 _x31 _x23 h4 h3 _x36
theorem c2105 (_x26 : ¬ p true 0 5) (_x23 : ¬ p true 0 2) (_x42 : p true 5 6) (_x31 : ¬ p true 1 5) (_x33 : p true 2 3) (_x29 : ¬ p true 1 3) (_x30 : ¬ p true 1 4) (_x36 : ¬ p true 2 6) (_x37 : p true 3 4) (_x38 : p true 3 5) (_x40 : p true 4 5) (_x41 : p true 4 6) : False := by
  have h0 : p true 1 6 := Classical.byContradiction (fun t => c2102 h t _x26 _x23 _x31 _x33 _x29 _x30 _x36 _x37 _x38 _x40 _x41 _x42)
  have h1 : ¬ p true 1 2 := fun t => c743 h h0 t _x33 _x37 _x40 _x42
  have h2 : ¬ p true 0 4 := fun t => c2104 h t h1 h0 _x26 _x23 _x31 _x33 _x29 _x30 _x36 _x37 _x38 _x41 _x42
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c896 h _x23 h2 _x26 t h1 _x29 _x30 _x31)
  have h4 : p true 0 3 := Classical.byContradiction (fun t => c911 h _x23 t h2 _x26 h1 _x29 _x30 _x31)
  have h5 : ¬ p true 2 4 := fun t => c671 h h3 h4 _x33 t _x40 _x42
  have h6 : ¬ p true 0 1 := fun t => c549 h h4 t h0 _x42 _x40 _x37
  have h7 : ¬ p true 2 5 := fun t => c675 h h3 h4 _x33 t _x40 _x41
  exact c1208 h h6 _x29 _x30 _x31 _x23 h5 h7 _x36
theorem c2106 (_x27 : p true 0 6) (_x22 : ¬ p true 0 1) (_x26 : p true 0 5) (_x23 : ¬ p true 0 2) (_x31 : ¬ p true 1 5) (_x33 : p true 2 3) (_x29 : ¬ p true 1 3) (_x30 : ¬ p true 1 4) (_x36 : ¬ p true 2 6) (_x37 : p true 3 4) (_x39 : p true 3 6) (_x40 : p true 4 5) (_x41 : p true 4 6) : False := by
  have h0 : ¬ p true 2 4 := fun t => c739 h _x27 _x26 _x40 t _x33 _x39
  have h1 : ¬ p true 2 5 := fun t => c731 h _x27 _x26 t _x33 _x37 _x41
  exact c1208 h _x22 _x29 _x30 _x31 _x23 h0 h1 _x36
theorem c2107 (_x25 : ¬ p true 0 4) (_x27 : ¬ p true 0 6) (_x28 : ¬ p true 1 2) (_x26 : p true 0 5) (_x23 : ¬ p true 0 2) (_x31 : ¬ p true 1 5) (_x33 : p true 2 3) (_x29 : ¬ p true 1 3) (_x30 : ¬ p true 1 4) (_x15 : p false 2 6) (_x41 : p true 4 6) (_x42 : p true 5 6) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h1 : p false 1 2 := Classical.byContradiction (fun t => c7 h t _x28)
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h3 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h5 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h6 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h7 : ¬ p false 3 6 := fun t => c222 h h6 h2 _x15 t h4 h5
  have h8 : ¬ p false 5 6 := fun t => c464 h h6 h2 _x15 t h3 h5
  have h9 : p true 0 3 := Classical.byContradiction (fun t => c906 h _x23 t _x25 _x27 _x28 _x29 _x30 _x31)
  have h10 : ¬ p false 4 5 := fun t => c482 h h0 h6 t h3 h1 _x15
  have h11 : ¬ p false 2 5 := fun t => c470 h h0 h6 h5 h3 t _x15
  have h12 : ¬ p false 2 3 := fun t => c252 h h0 h6 h5 h4 t _x15
  have h13 : ¬ p false 3 4 := fun t => c258 h h0 h6 t h4 h1 _x15
  have h14 : ¬ p true 2 4 := fun t => c673 h _x26 h9 _x33 t _x41 _x42
  have h15 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h14)
  have h16 : ¬ p false 0 3 := fun t => c230 h h0 t h4 h5 h15 _x15
  have h17 : ¬ p false 0 5 := fun t => c492 h h0 t h3 h5 h15 _x15
  exact c1668 h h16 h12 h13 h7 h17 h11 h10 h8
theorem c2108 (_x22 : ¬ p true 0 1) (_x28 : ¬ p true 1 2) (_x26 : p true 0 5) (_x23 : ¬ p true 0 2) (_x31 : ¬ p true 1 5) (_x33 : p true 2 3) (_x29 : ¬ p true 1 3) (_x30 : ¬ p true 1 4) (_x36 : ¬ p true 2 6) (_x37 : p true 3 4) (_x39 : p true 3 6) (_x40 : p true 4 5) (_x41 : p true 4 6) (_x42 : p true 5 6) : False := by
  have h0 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h1 : ¬ p true 0 6 := fun t => c2106 h t _x22 _x26 _x23 _x31 _x33 _x29 _x30 _x36 _x37 _x39 _x40 _x41
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c2107 h t h1 _x28 _x26 _x23 _x31 _x33 _x29 _x30 h0 _x41 _x42)
  have h3 : ¬ p true 2 5 := fun t => c729 h _x26 h2 _x41 _x39 _x33 t
  have h4 : ¬ p true 2 4 := fun t => c709 h _x26 h2 t _x33 _x39 _x42
  exact c1208 h _x22 _x29 _x30 _x31 _x23 h4 h3 _x36
theorem c2109 (_x25 : p true 0 4) (_x32 : ¬ p true 1 6) (_x26 : p true 0 5) (_x23 : ¬ p true 0 2) (_x31 : ¬ p true 1 5) (_x33 : p true 2 3) (_x29 : ¬ p true 1 3) (_x30 : ¬ p true 1 4) (_x36 : ¬ p true 2 6) (_x39 : p true 3 6) (_x41 : p true 4 6) (_x42 : p true 5 6) : False := by
  have h0 : ¬ p true 2 5 := fun t => c729 h _x26 _x25 _x41 _x39 _x33 t
  have h1 : ¬ p true 2 4 := fun t => c709 h _x26 _x25 t _x33 _x39 _x42
  exact c1188 h _x29 _x30 _x31 _x32 _x23 h1 h0 _x36
theorem c2110 (_x28 : ¬ p true 1 2) (_x26 : p true 0 5) (_x23 : ¬ p true 0 2) (_x31 : ¬ p true 1 5) (_x33 : p true 2 3) (_x29 : ¬ p true 1 3) (_x30 : ¬ p true 1 4) (_x36 : ¬ p true 2 6) (_x37 : p true 3 4) (_x39 : p true 3 6) (_x40 : p true 4 5) (_x41 : p true 4 6) (_x42 : p true 5 6) : False := by
  have h0 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c2108 h t _x28 _x26 _x23 _x31 _x33 _x29 _x30 _x36 _x37 _x39 _x40 _x41 _x42)
  have h2 : ¬ p true 1 6 := fun t => c539 h _x26 h1 t _x39 _x37 _x40
  have h3 : ¬ p true 0 4 := fun t => c2109 h t h2 _x26 _x23 _x31 _x33 _x29 _x30 _x36 _x39 _x41 _x42
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c2107 h h3 t _x28 _x26 _x23 _x31 _x33 _x29 _x30 h0 _x41 _x42)
  have h5 : ¬ p true 2 4 := fun t => c739 h h4 _x26 _x40 t _x33 _x39
  have h6 : ¬ p true 2 5 := fun t => c731 h h4 _x26 t _x33 _x37 _x41
  exact c1188 h _x29 _x30 _x31 h2 _x23 h5 h6 _x36
theorem c2111 (_x31 : ¬ p true 1 5) (_x33 : p true 2 3) (_x29 : ¬ p true 1 3) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) (_x38 : p true 3 5) (_x39 : p true 3 6) (_x40 : p true 4 5) (_x41 : p true 4 6) (_x42 : p true 5 6) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h1 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h2 : ¬ p true 2 6 := fun t => c2098 h t _x37 _x42 _x41 _x38 _x39 _x40
  have h3 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h2)
  have h4 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h5 : ¬ p true 0 2 := fun t => c2099 h t _x31 _x33 _x29 _x30 _x37 _x38 _x39 _x40 _x41 _x42
  have h6 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h5)
  have h7 : p true 0 5 := Classical.byContradiction (fun t => c2105 h t h5 _x42 _x31 _x33 _x29 _x30 h2 _x37 _x38 _x40 _x41)
  have h8 : p true 1 2 := Classical.byContradiction (fun t => c2110 h t h7 h5 _x31 _x33 _x29 _x30 h2 _x37 _x39 _x40 _x41 _x42)
  have h9 : ¬ p true 1 6 := fun t => c747 h t h8 _x33 _x38 _x40 _x41
  have h10 : ¬ p true 0 1 := fun t => c23 h h7 t h8 _x33 _x37 _x40
  have h11 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h9)
  have h12 : ¬ p true 0 4 := fun t => c2109 h t h9 h7 h5 _x31 _x33 _x29 _x30 h2 _x39 _x41 _x42
  have h13 : ¬ p true 0 6 := fun t => c2106 h t h10 h7 h5 _x31 _x33 _x29 _x30 h2 _x37 _x39 _x40 _x41
  have h14 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h12)
  have h15 : p true 0 3 := Classical.byContradiction (fun t => c902 h h5 t h12 h13 _x29 _x30 _x31 h9)
  have h16 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h13)
  have h17 : ¬ p false 3 6 := fun t => c222 h h14 h6 h3 t h0 h1
  have h18 : ¬ p false 5 6 := fun t => c464 h h14 h6 h3 t h4 h1
  have h19 : ¬ p false 4 5 := fun t => c460 h h14 h6 h3 h11 h4 t
  have h20 : ¬ p false 3 4 := fun t => c218 h h14 h6 h3 h11 h0 t
  have h21 : ¬ p true 2 4 := fun t => c673 h h7 h15 _x33 t _x41 _x42
  have h22 : ¬ p false 2 5 := fun t => c470 h h16 h14 h1 h4 t h3
  have h23 : ¬ p false 2 3 := fun t => c252 h h16 h14 h1 h0 t h3
  have h24 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h21)
  have h25 : ¬ p false 0 3 := fun t => c230 h h16 t h0 h1 h24 h3
  have h26 : ¬ p false 0 5 := fun t => c492 h h16 t h4 h1 h24 h3
  exact c1668 h h25 h23 h20 h17 h26 h22 h19 h18
theorem c2112 (_x10 : p false 1 5) (_x5 : ¬ p false 0 5) (_x12 : ¬ p false 2 3) (_x4 : p false 0 4) (_x16 : ¬ p false 3 4) (_x1 : p false 0 1) (_x18 : ¬ p false 3 6) (_x3 : ¬ p false 0 3) (_x13 : p false 2 4) (_x6 : p false 0 6) (_x2 : p false 0 2) (_x9 : p false 1 4) (_x15 : p false 2 6) : False := by
  have h0 : ¬ p false 4 5 := fun t => c410 h _x6 _x1 _x10 t _x13 _x15
  have h1 : ¬ p false 5 6 := fun t => c442 h _x6 _x2 _x13 _x9 _x10 t
  have h2 : ¬ p false 2 5 := fun t => c470 h _x6 _x4 _x9 _x10 t _x15
  exact c1668 h _x3 _x12 _x16 _x18 _x5 h2 h0 h1
theorem c2113 (_x14 : ¬ p false 2 5) (_x10 : ¬ p false 1 5) (_x5 : ¬ p false 0 5) (_x12 : ¬ p false 2 3) (_x16 : ¬ p false 3 4) (_x18 : ¬ p false 3 6) (_x3 : ¬ p false 0 3) (_x6 : p false 0 6) (_x2 : p false 0 2) (_x7 : p false 1 2) (_x9 : p false 1 4) : False := by
  have h0 : p false 5 6 := Classical.byContradiction (fun t => c1670 h _x3 _x12 _x16 _x18 _x5 _x10 _x14 t)
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c1671 h _x3 _x12 _x16 _x18 _x5 _x10 _x14 t)
  exact c430 h _x6 _x2 _x7 _x9 h1 h0
theorem c2114 (_x5 : ¬ p false 0 5) (_x12 : ¬ p false 2 3) (_x4 : p false 0 4) (_x16 : ¬ p false 3 4) (_x1 : p false 0 1) (_x11 : p false 1 6) (_x18 : ¬ p false 3 6) (_x3 : ¬ p false 0 3) (_x13 : p false 2 4) (_x6 : p false 0 6) (_x2 : p false 0 2) (_x7 : p false 1 2) (_x9 : p false 1 4) (_x15 : p false 2 6) : False := by
  have h0 : ¬ p false 1 5 := fun t => c2112 h t _x5 _x12 _x4 _x16 _x1 _x18 _x3 _x13 _x6 _x2 _x9 _x15
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c2113 h t h0 _x5 _x12 _x16 _x18 _x3 _x6 _x2 _x7 _x9)
  have h2 : ¬ p false 5 6 := fun t => c456 h _x4 _x2 h1 t _x11 _x9
  have h3 : ¬ p false 4 5 := fun t => c398 h _x6 _x1 _x9 t h1 _x15
  exact c1669 h _x3 _x12 _x16 _x18 _x5 h0 h3 h2
theorem c2115 (_x12 : ¬ p false 2 3) (_x4 : p false 0 4) (_x15 : p false 2 6) (_x16 : ¬ p false 3 4) (_x1 : p false 0 1) (_x11 : p false 1 6) (_x18 : ¬ p false 3 6) (_x3 : ¬ p false 0 3) (_x13 : p false 2 4) (_x6 : p false 0 6) (_x2 : p false 0 2) (_x7 : p false 1 2) (_x9 : p false 1 4) : False := by
  have h0 : p false 0 5 := Classical.byContradiction (fun t => c2114 h t _x12 _x4 _x16 _x1 _x11 _x18 _x3 _x13 _x6 _x2 _x7 _x9 _x15)
  have h1 : ¬ p false 1 5 := fun t => c492 h _x6 h0 t _x9 _x13 _x15
  have h2 : ¬ p false 4 5 := fun t => c498 h _x6 h0 t _x9 _x7 _x15
  have h3 : ¬ p false 2 5 := fun t => c496 h _x6 h0 t _x13 _x9 _x11
  have h4 : ¬ p false 5 6 := fun t => c476 h h0 _x4 _x13 _x7 _x11 t
  exact c1667 h _x3 _x12 _x16 _x18 h1 h3 h2 h4
theorem c2116 (_x34 : ¬ p true 2 4) (_x6 : p false 0 6) (_x26 : p true 0 5) (_x23 : ¬ p true 0 2) (_x31 : p true 1 5) (_x33 : p true 2 3) (_x29 : ¬ p true 1 3) (_x30 : ¬ p true 1 4) (_x36 : ¬ p true 2 6) (_x37 : p true 3 4) (_x41 : p true 4 6) (_x42 : p true 5 6) : False := by
  have h0 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h1 : ¬ p true 1 2 := fun t => c745 h _x31 t _x33 _x37 _x41 _x42
  have h2 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h1)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h5 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h6 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h7 : ¬ p false 0 3 := fun t => c230 h _x6 t h3 h4 h6 h5
  have h8 : ¬ p false 3 6 := fun t => c210 h _x6 h0 h6 h4 h3 t
  have h9 : p true 0 3 := Classical.byContradiction (fun t => c3 h h7 t)
  have h10 : ¬ p true 1 6 := fun t => c569 h _x26 h9 _x37 _x41 t _x31
  have h11 : ¬ p true 0 1 := fun t => c537 h h9 t _x31 _x42 _x41 _x37
  have h12 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h10)
  have h13 : p true 2 5 := Classical.byContradiction (fun t => c1203 h h11 _x29 _x30 h10 _x23 _x34 t _x36)
  have h14 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h11)
  have h15 : ¬ p false 3 4 := fun t => c214 h _x6 h0 h6 t h3 h12
  have h16 : ¬ p true 0 4 := fun t => c677 h t h9 _x33 h13 _x42 _x41
  have h17 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h16)
  have h18 : ¬ p false 2 3 := fun t => c252 h _x6 h17 h4 h3 t h5
  exact c2115 h h18 h17 h5 h15 h14 h12 h8 h7 h6 _x6 h0 h2 h4
theorem c2117 (_x27 : ¬ p true 0 6) (_x26 : p true 0 5) (_x23 : ¬ p true 0 2) (_x31 : p true 1 5) (_x33 : p true 2 3) (_x29 : ¬ p true 1 3) (_x30 : ¬ p true 1 4) (_x36 : ¬ p true 2 6) (_x37 : p true 3 4) (_x39 : p true 3 6) (_x40 : p true 4 5) (_x41 : p true 4 6) (_x42 : p true 5 6) : False := by
  have h0 : ¬ p true 1 2 := fun t => c745 h _x31 t _x33 _x37 _x41 _x42
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c2116 h t h1 _x26 _x23 _x31 _x33 _x29 _x30 _x36 _x37 _x41 _x42)
  have h3 : ¬ p true 0 4 := fun t => c709 h _x26 t h2 _x33 _x39 _x42
  have h4 : ¬ p true 0 3 := fun t => c673 h _x26 t _x33 h2 _x41 _x42
  have h5 : ¬ p true 1 6 := fun t => c859 h t _x31 _x40 h2 _x33 _x39
  exact c905 h _x23 h4 h3 _x27 h0 _x29 _x30 h5
theorem c2118 (_x26 : p true 0 5) (_x23 : ¬ p true 0 2) (_x31 : p true 1 5) (_x33 : p true 2 3) (_x29 : ¬ p true 1 3) (_x30 : ¬ p true 1 4) (_x36 : ¬ p true 2 6) (_x37 : p true 3 4) (_x39 : p true 3 6) (_x40 : p true 4 5) (_x41 : p true 4 6) (_x42 : p true 5 6) : False := by
  have h0 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h1 : ¬ p true 1 2 := fun t => c745 h _x31 t _x33 _x37 _x41 _x42
  have h2 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h1)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h5 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h6 : p true 0 6 := Classical.byContradiction (fun t => c2117 h t _x26 _x23 _x31 _x33 _x29 _x30 _x36 _x37 _x39 _x40 _x41 _x42)
  have h7 : ¬ p true 2 4 := fun t => c739 h h6 _x26 _x40 t _x33 _x39
  have h8 : ¬ p true 2 5 := fun t => c731 h h6 _x26 t _x33 _x37 _x41
  have h9 : ¬ p true 0 1 := fun t => c531 h h6 t _x31 _x40 _x37 _x39
  have h10 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h7)
  have h11 : ¬ p false 0 6 := fun t => c2116 h h7 t _x26 _x23 _x31 _x33 _x29 _x30 _x36 _x37 _x41 _x42
  have h12 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h8)
  have h13 : p true 1 6 := Classical.byContradiction (fun t => c1203 h h9 _x29 _x30 t _x23 h7 h8 _x36)
  have h14 : ¬ p true 0 3 := fun t => c569 h _x26 t _x37 _x41 h13 _x31
  have h15 : ¬ p true 0 4 := fun t => c601 h _x26 t _x37 _x39 h13 _x31
  have h16 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h14)
  have h17 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h15)
  have h18 : ¬ p false 4 5 := fun t => c108 h h17 h16 h3 h2 h12 t
  have h19 : ¬ p false 3 5 := fun t => c128 h h17 h16 t h12 h2 h4
  have h20 : ¬ p false 0 5 := fun t => c110 h t h16 h3 h4 h10 h12
  have h21 : ¬ p false 1 5 := fun t => c112 h h17 h16 h3 t h12 h10
  have h22 : ¬ p false 3 6 := fun t => c248 h h17 h16 t h5 h2 h4
  have h23 : ¬ p false 4 6 := fun t => c224 h h16 h0 h5 t h4 h3
  exact c1964 h h22 h23 h21 h19 h18 h20 h11 h17 h16 h3 h10
theorem c2119 (_x32 : p true 1 6) (_x25 : ¬ p true 0 4) (_x34 : ¬ p true 2 4) (_x22 : ¬ p true 0 1) (_x27 : p true 0 6) (_x26 : ¬ p true 0 5) (_x28 : ¬ p true 1 2) (_x31 : p true 1 5) (_x33 : p true 2 3) (_x36 : ¬ p true 2 6) (_x37 : p true 3 4) (_x40 : p true 4 5) (_x41 : p true 4 6) : False := by
  have h0 : ¬ p true 2 5 := fun t => c851 h _x32 _x31 t _x33 _x37 _x41
  have h1 : ¬ p true 0 3 := fun t => c567 h _x27 t _x37 _x40 _x31 _x32
  exact c958 h _x22 h1 _x25 _x26 _x28 _x34 h0 _x36
theorem c2120 (_x25 : ¬ p true 0 4) (_x34 : ¬ p true 2 4) (_x22 : ¬ p true 0 1) (_x27 : p true 0 6) (_x26 : ¬ p true 0 5) (_x23 : ¬ p true 0 2) (_x28 : ¬ p true 1 2) (_x31 : p true 1 5) (_x33 : p true 2 3) (_x29 : ¬ p true 1 3) (_x30 : ¬ p true 1 4) (_x36 : ¬ p true 2 6) (_x37 : p true 3 4) (_x40 : p true 4 5) (_x41 : p true 4 6) : False := by
  have h0 : ¬ p true 1 6 := fun t => c2119 h t _x25 _x34 _x22 _x27 _x26 _x28 _x31 _x33 _x36 _x37 _x40 _x41
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c1203 h _x22 _x29 _x30 h0 _x23 _x34 t _x36)
  have h2 : p true 0 3 := Classical.byContradiction (fun t => c910 h _x23 t _x25 _x26 _x28 _x29 _x30 h0)
  exact c675 h _x27 h2 _x33 h1 _x40 _x41
theorem c2121 (_x34 : ¬ p true 2 4) (_x22 : ¬ p true 0 1) (_x27 : p true 0 6) (_x26 : ¬ p true 0 5) (_x23 : ¬ p true 0 2) (_x31 : p true 1 5) (_x33 : p true 2 3) (_x29 : ¬ p true 1 3) (_x30 : ¬ p true 1 4) (_x36 : ¬ p true 2 6) (_x37 : p true 3 4) (_x38 : p true 3 5) (_x40 : p true 4 5) (_x41 : p true 4 6) (_x42 : p true 5 6) : False := by
  have h0 : ¬ p true 1 2 := fun t => c745 h _x31 t _x33 _x37 _x41 _x42
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c2120 h t _x34 _x22 _x27 _x26 _x23 h0 _x31 _x33 _x29 _x30 _x36 _x37 _x40 _x41)
  have h2 : ¬ p true 1 6 := fun t => c599 h _x27 h1 _x37 _x38 _x31 t
  have h3 : ¬ p true 2 5 := fun t => c715 h _x27 h1 _x37 _x33 t _x42
  exact c1203 h _x22 _x29 _x30 h2 _x23 _x34 h3 _x36
theorem c2122 (_x27 : p true 0 6) (_x23 : ¬ p true 0 2) (_x33 : p true 2 3) (_x29 : ¬ p true 1 3) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) (_x38 : p true 3 5) (_x39 : p true 3 6) (_x40 : p true 4 5) (_x41 : p true 4 6) (_x42 : p true 5 6) : False := by
  have h0 : ¬ p true 2 6 := fun t => c2098 h t _x37 _x42 _x41 _x38 _x39 _x40
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c2111 h t _x33 _x29 _x30 _x37 _x38 _x39 _x40 _x41 _x42)
  have h2 : ¬ p true 0 5 := fun t => c2118 h t _x23 h1 _x33 _x29 _x30 h0 _x37 _x39 _x40 _x41 _x42
  have h3 : ¬ p true 1 2 := fun t => c745 h h1 t _x33 _x37 _x41 _x42
  have h4 : ¬ p true 0 1 := fun t => c531 h _x27 t h1 _x40 _x37 _x39
  have h5 : p true 2 4 := Classical.byContradiction (fun t => c2121 h t h4 _x27 h2 _x23 h1 _x33 _x29 _x30 h0 _x37 _x38 _x40 _x41 _x42)
  have h6 : ¬ p true 1 6 := fun t => c859 h t h1 _x40 h5 _x33 _x39
  have h7 : ¬ p true 0 3 := fun t => c671 h _x27 t _x33 h5 _x40 _x42
  have h8 : ¬ p true 0 4 := fun t => c707 h _x27 t h5 _x33 _x38 _x42
  exact c910 h _x23 h7 h8 h2 h3 _x29 _x30 h6
theorem c2123 (_x34 : p true 2 4) (_x27 : ¬ p true 0 6) (_x26 : ¬ p true 0 5) (_x23 : ¬ p true 0 2) (_x28 : ¬ p true 1 2) (_x31 : p true 1 5) (_x33 : p true 2 3) (_x29 : ¬ p true 1 3) (_x30 : ¬ p true 1 4) (_x15 : p false 2 6) (_x37 : p true 3 4) (_x39 : p true 3 6) (_x40 : p true 4 5) (_x42 : p true 5 6) : False := by
  have h0 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h1 : p false 1 2 := Classical.byContradiction (fun t => c7 h t _x28)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h4 : ¬ p false 3 5 := fun t => c378 h h3 h0 t h2 h1 _x15
  have h5 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h6 : ¬ p false 4 5 := fun t => c498 h h3 h0 t h5 h1 _x15
  have h7 : ¬ p true 1 6 := fun t => c859 h t _x31 _x40 _x34 _x33 _x39
  have h8 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h7)
  have h9 : p true 0 4 := Classical.byContradiction (fun t => c895 h _x23 t _x26 _x27 _x28 _x29 _x30 h7)
  have h10 : p true 0 3 := Classical.byContradiction (fun t => c900 h _x23 t _x26 _x27 _x28 _x29 _x30 h7)
  have h11 : ¬ p true 0 1 := fun t => c535 h h9 t _x31 _x42 _x39 _x37
  have h12 : ¬ p true 2 5 := fun t => c705 h h9 h10 _x39 _x42 t _x34
  have h13 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h11)
  have h14 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h12)
  have h15 : ¬ p false 3 6 := fun t => c374 h h3 h0 h14 h1 h2 t
  have h16 : ¬ p false 2 4 := fun t => c496 h h3 h0 h14 t h5 h8
  have h17 : ¬ p false 0 4 := fun t => c472 h h0 t h5 h8 _x15 h14
  have h18 : ¬ p false 4 6 := fun t => c402 h h0 h13 h5 t _x15 h14
  have h19 : ¬ p false 2 3 := fun t => c376 h h3 h0 h14 t h2 h8
  have h20 : ¬ p false 0 3 := fun t => c352 h h0 t h2 h8 _x15 h14
  exact c1618 h h20 h19 h4 h15 h17 h16 h6 h18
theorem c2124 (_x25 : p true 0 4) (_x22 : ¬ p true 0 1) (_x24 : p true 0 3) (_x34 : ¬ p true 2 4) (_x23 : ¬ p true 0 2) (_x31 : p true 1 5) (_x33 : p true 2 3) (_x29 : ¬ p true 1 3) (_x30 : ¬ p true 1 4) (_x36 : ¬ p true 2 6) (_x39 : p true 3 6) (_x40 : p true 4 5) (_x41 : p true 4 6) (_x42 : p true 5 6) : False := by
  have h0 : ¬ p true 1 6 := fun t => c581 h _x25 _x24 _x39 t _x31 _x40
  have h1 : ¬ p true 2 5 := fun t => c677 h _x25 _x24 _x33 t _x42 _x41
  exact c1203 h _x22 _x29 _x30 h0 _x23 _x34 h1 _x36
theorem c2125 (_x23 : ¬ p true 0 2) (_x33 : p true 2 3) (_x29 : ¬ p true 1 3) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) (_x38 : p true 3 5) (_x39 : p true 3 6) (_x40 : p true 4 5) (_x41 : p true 4 6) (_x42 : p true 5 6) : False := by
  have h0 : p true 1 5 := Classical.byContradiction (fun t => c2111 h t _x33 _x29 _x30 _x37 _x38 _x39 _x40 _x41 _x42)
  have h1 : ¬ p true 1 2 := fun t => c745 h h0 t _x33 _x37 _x41 _x42
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h4 : ¬ p true 2 6 := fun t => c2098 h t _x37 _x42 _x41 _x38 _x39 _x40
  have h5 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h4)
  have h6 : ¬ p true 0 5 := fun t => c2118 h t _x23 h0 _x33 _x29 _x30 h4 _x37 _x39 _x40 _x41 _x42
  have h7 : ¬ p true 0 6 := fun t => c2122 h t _x23 _x33 _x29 _x30 _x37 _x38 _x39 _x40 _x41 _x42
  have h8 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h7)
  have h9 : ¬ p true 2 4 := fun t => c2123 h t h7 h6 _x23 h1 h0 _x33 _x29 _x30 h5 _x37 _x39 _x40 _x42
  have h10 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h9)
  have h11 : ¬ p false 0 3 := fun t => c230 h h8 t h2 h3 h10 h5
  have h12 : p true 0 3 := Classical.byContradiction (fun t => c3 h h11 t)
  have h13 : ¬ p true 0 1 := fun t => c537 h h12 t h0 _x42 _x41 _x37
  have h14 : ¬ p true 0 4 := fun t => c2124 h t h13 h12 h9 _x23 h0 _x33 _x29 _x30 h4 _x39 _x40 _x41 _x42
  have h15 : p true 2 5 := Classical.byContradiction (fun t => c943 h h13 h14 h6 h7 h1 h9 t h4)
  have h16 : p true 1 6 := Classical.byContradiction (fun t => c895 h _x23 h14 h6 h7 h1 _x29 _x30 t)
  exact c851 h h16 h0 h15 _x33 _x37 _x41
theorem c2126 (_x35 : p true 2 5) (_x26 : ¬ p true 0 5) (_x27 : ¬ p true 0 6) (_x25 : ¬ p true 0 4) (_x31 : p true 1 5) (_x33 : p true 2 3) (_x29 : ¬ p true 1 3) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) (_x41 : p true 4 6) (_x42 : p true 5 6) : False := by
  have h0 : ¬ p true 1 2 := fun t => c745 h _x31 t _x33 _x37 _x41 _x42
  have h1 : ¬ p true 1 6 := fun t => c851 h t _x31 _x35 _x33 _x37 _x41
  exact c1930 h _x25 _x26 _x27 _x30 _x29 h0 h1 _x35 _x37 _x41 _x42
theorem c2127 (_x33 : p true 2 3) (_x29 : ¬ p true 1 3) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) (_x38 : p true 3 5) (_x39 : p true 3 6) (_x40 : p true 4 5) (_x41 : p true 4 6) (_x42 : p true 5 6) : False := by
  have h0 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h1 : ¬ p true 2 6 := fun t => c2098 h t _x37 _x42 _x41 _x38 _x39 _x40
  have h2 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h1)
  have h3 : p true 1 5 := Classical.byContradiction (fun t => c2111 h t _x33 _x29 _x30 _x37 _x38 _x39 _x40 _x41 _x42)
  have h4 : ¬ p true 1 2 := fun t => c745 h h3 t _x33 _x37 _x41 _x42
  have h5 : p true 0 2 := Classical.byContradiction (fun t => c2125 h t _x33 _x29 _x30 _x37 _x38 _x39 _x40 _x41 _x42)
  have h6 : ¬ p true 0 4 := fun t => c633 h t h5 _x33 _x39 _x42 _x40
  have h7 : ¬ p true 0 1 := fun t => c297 h h5 t h3 _x42 _x39 _x33
  have h8 : ¬ p true 0 6 := fun t => c623 h t h5 _x33 _x37 _x40 _x42
  have h9 : ¬ p true 0 5 := fun t => c631 h t h5 _x33 _x39 _x41 _x40
  have h10 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h6)
  have h11 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h9)
  have h12 : ¬ p true 2 5 := fun t => c2126 h t h9 h8 h6 h3 _x33 _x29 _x30 _x37 _x41 _x42
  have h13 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h12)
  have h14 : p true 2 4 := Classical.byContradiction (fun t => c943 h h7 h6 h9 h8 h4 t h12 h1)
  have h15 : ¬ p false 1 6 := fun t => c472 h h11 h10 h0 t h2 h13
  have h16 : ¬ p true 1 6 := fun t => c859 h t h3 _x40 h14 _x33 _x39
  exact c11 h h15 h16
theorem c2128 (_x34 : p true 2 4) (_x25 : p true 0 4) (_x27 : ¬ p true 0 6) (_x23 : p true 0 2) (_x33 : ¬ p true 2 3) (_x8 : p false 1 3) (_x36 : ¬ p true 2 6) (_x37 : p true 3 4) (_x39 : p true 3 6) (_x40 : p true 4 5) (_x41 : p true 4 6) (_x42 : p true 5 6) : False := by
  have h0 : ¬ p true 2 5 := fun t => c655 h _x25 _x23 t _x42 _x39 _x37
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h2 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h3 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h4 : ¬ p true 0 5 := fun t => c637 h t _x23 _x34 _x37 _x39 _x42
  have h5 : ¬ p true 0 3 := fun t => c641 h t _x23 _x34 _x40 _x42 _x39
  have h6 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h4)
  have h7 : ¬ p false 1 5 := fun t => c372 h h1 h6 t _x8 h2 h3
  have h8 : p true 1 5 := Classical.byContradiction (fun t => c10 h h7 t)
  have h9 : ¬ p true 0 1 := fun t => c417 h _x23 t h8 _x42 _x41 _x34
  have h10 : ¬ p true 1 2 := fun t => c437 h _x25 _x23 t h8 _x42 _x41
  exact c949 h h9 h5 h4 _x27 h10 _x33 h0 _x36
theorem c2129 (_x31 : p true 1 5) (_x24 : p true 0 3) (_x34 : ¬ p true 2 4) (_x35 : ¬ p true 2 5) (_x25 : p true 0 4) (_x33 : ¬ p true 2 3) (_x29 : ¬ p true 1 3) (_x30 : ¬ p true 1 4) (_x36 : ¬ p true 2 6) (_x37 : p true 3 4) (_x39 : p true 3 6) (_x40 : p true 4 5) (_x42 : p true 5 6) : False := by
  have h0 : ¬ p true 0 1 := fun t => c535 h _x25 t _x31 _x42 _x39 _x37
  have h1 : ¬ p true 1 6 := fun t => c581 h _x25 _x24 _x39 t _x31 _x40
  exact c1202 h h0 _x29 _x30 h1 _x33 _x34 _x35 _x36
theorem c2130 (_x27 : ¬ p true 0 6) (_x23 : p true 0 2) (_x29 : ¬ p true 1 3) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) (_x38 : p true 3 5) (_x39 : p true 3 6) (_x40 : p true 4 5) (_x41 : p true 4 6) (_x42 : p true 5 6) : False := by
  have h0 : ¬ p true 2 3 := fun t => c2127 h t _x29 _x30 _x37 _x38 _x39 _x40 _x41 _x42
  have h1 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h0)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h4 : ¬ p true 2 6 := fun t => c2098 h t _x37 _x42 _x41 _x38 _x39 _x40
  have h5 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h4)
  have h6 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h7 : ¬ p false 0 4 := fun t => c252 h h6 t h3 h2 h1 h5
  have h8 : p true 0 4 := Classical.byContradiction (fun t => c4 h h7 t)
  have h9 : ¬ p true 2 5 := fun t => c655 h h8 _x23 t _x42 _x39 _x37
  have h10 : ¬ p true 2 4 := fun t => c2128 h t h8 _x27 _x23 h0 h2 h4 _x37 _x39 _x40 _x41 _x42
  have h11 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h10)
  have h12 : ¬ p false 0 3 := fun t => c230 h h6 t h2 h3 h11 h5
  have h13 : p true 0 3 := Classical.byContradiction (fun t => c3 h h12 t)
  have h14 : ¬ p true 1 5 := fun t => c2129 h t h13 h10 h9 h8 h0 _x29 _x30 h4 _x37 _x39 _x40 _x42
  have h15 : p true 0 1 := Classical.byContradiction (fun t => c1207 h t _x29 _x30 h14 h0 h10 h9 h4)
  have h16 : p true 1 6 := Classical.byContradiction (fun t => c1187 h _x29 _x30 h14 t h0 h10 h9 h4)
  exact c541 h h8 h15 h16 _x39 _x38 _x40
theorem c2131 (_x31 : ¬ p true 1 5) (_x25 : p true 0 4) (_x34 : ¬ p true 2 4) (_x35 : ¬ p true 2 5) (_x33 : ¬ p true 2 3) (_x29 : ¬ p true 1 3) (_x30 : ¬ p true 1 4) (_x36 : ¬ p true 2 6) (_x38 : p true 3 5) (_x39 : p true 3 6) (_x40 : p true 4 5) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1207 h t _x29 _x30 _x31 _x33 _x34 _x35 _x36)
  have h1 : p true 1 6 := Classical.byContradiction (fun t => c1187 h _x29 _x30 _x31 t _x33 _x34 _x35 _x36)
  exact c541 h _x25 h0 h1 _x39 _x38 _x40
theorem c2132 (_x25 : p true 0 4) (_x34 : ¬ p true 2 4) (_x35 : ¬ p true 2 5) (_x27 : p true 0 6) (_x33 : ¬ p true 2 3) (_x29 : ¬ p true 1 3) (_x30 : ¬ p true 1 4) (_x36 : ¬ p true 2 6) (_x37 : p true 3 4) (_x38 : p true 3 5) (_x39 : p true 3 6) (_x40 : p true 4 5) (_x42 : p true 5 6) : False := by
  have h0 : p true 1 5 := Classical.byContradiction (fun t => c2131 h t _x25 _x34 _x35 _x33 _x29 _x30 _x36 _x38 _x39 _x40)
  have h1 : ¬ p true 0 1 := fun t => c535 h _x25 t h0 _x42 _x39 _x37
  have h2 : ¬ p true 1 6 := fun t => c599 h _x27 _x25 _x37 _x38 h0 t
  exact c1202 h h1 _x29 _x30 h2 _x33 _x34 _x35 _x36
theorem c2133 (_x31 : p true 1 5) (_x4 : p false 0 4) (_x34 : ¬ p true 2 4) (_x27 : p true 0 6) (_x23 : p true 0 2) (_x33 : ¬ p true 2 3) (_x29 : ¬ p true 1 3) (_x30 : ¬ p true 1 4) (_x36 : ¬ p true 2 6) (_x37 : p true 3 4) (_x39 : p true 3 6) (_x40 : p true 4 5) (_x41 : p true 4 6) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h1 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h2 : ¬ p true 2 5 := fun t => c651 h _x27 _x23 t _x40 _x37 _x39
  have h3 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h2)
  have h4 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h5 : ¬ p false 0 5 := fun t => c132 h t _x4 h4 h0 h1 h3
  have h6 : p true 0 5 := Classical.byContradiction (fun t => c5 h h5 t)
  have h7 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h8 : ¬ p false 0 6 := fun t => c252 h t _x4 h4 h0 h1 h7
  have h9 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h10 : ¬ p true 1 2 := fun t => c435 h _x27 _x23 t _x31 _x40 _x41
  have h11 : ¬ p true 0 1 := fun t => c531 h _x27 t _x31 _x40 _x37 _x39
  have h12 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h10)
  have h13 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h11)
  have h14 : p true 1 6 := Classical.byContradiction (fun t => c1202 h h11 _x29 _x30 t _x33 _x34 h2 _x36)
  have h15 : ¬ p false 0 3 := fun t => c1972 h h13 h8 h9 _x4 t h1 h4 h0 h12
  have h16 : ¬ p true 0 3 := fun t => c569 h h6 t _x37 _x41 h14 _x31
  exact c3 h h15 h16
theorem c2134 (_x23 : p true 0 2) (_x29 : ¬ p true 1 3) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) (_x38 : p true 3 5) (_x39 : p true 3 6) (_x40 : p true 4 5) (_x41 : p true 4 6) (_x42 : p true 5 6) : False := by
  have h0 : ¬ p true 2 3 := fun t => c2127 h t _x29 _x30 _x37 _x38 _x39 _x40 _x41 _x42
  have h1 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h0)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h4 : ¬ p true 2 6 := fun t => c2098 h t _x37 _x42 _x41 _x38 _x39 _x40
  have h5 : p true 0 6 := Classical.byContradiction (fun t => c2130 h t _x23 _x29 _x30 _x37 _x38 _x39 _x40 _x41 _x42)
  have h6 : ¬ p true 2 5 := fun t => c651 h h5 _x23 t _x40 _x37 _x39
  have h7 : ¬ p true 2 4 := fun t => c635 h h5 _x23 t _x37 _x38 _x42
  have h8 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h6)
  have h9 : ¬ p true 0 4 := fun t => c2132 h t h7 h6 h5 h0 _x29 _x30 h4 _x37 _x38 _x39 _x40 _x42
  have h10 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h9)
  have h11 : ¬ p false 0 5 := fun t => c132 h t h10 h3 h2 h1 h8
  have h12 : p true 0 5 := Classical.byContradiction (fun t => c5 h h11 t)
  have h13 : ¬ p true 1 5 := fun t => c2133 h t h10 h7 h5 _x23 h0 _x29 _x30 h4 _x37 _x39 _x40 _x41
  have h14 : p true 0 1 := Classical.byContradiction (fun t => c1207 h t _x29 _x30 h13 h0 h7 h6 h4)
  have h15 : p true 1 6 := Classical.byContradiction (fun t => c1187 h _x29 _x30 h13 t h0 h7 h6 h4)
  exact c543 h h12 h14 h15 _x41 _x37 _x38
theorem c2135 (_x31 : ¬ p true 1 5) (_x4 : p false 0 4) (_x34 : ¬ p true 2 4) (_x23 : ¬ p true 0 2) (_x33 : ¬ p true 2 3) (_x29 : ¬ p true 1 3) (_x30 : ¬ p true 1 4) (_x36 : ¬ p true 2 6) (_x37 : p true 3 4) (_x38 : p true 3 5) (_x41 : p true 4 6) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h1 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h4 : p true 1 6 := Classical.byContradiction (fun t => c1190 h _x29 _x30 _x31 t _x23 _x33 _x34 _x36)
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c1210 h t _x29 _x30 _x31 _x23 _x33 _x34 _x36)
  have h6 : ¬ p false 0 5 := fun t => c136 h t _x4 h0 h1 h2 h3
  have h7 : ¬ p true 0 5 := fun t => c543 h t h5 h4 _x41 _x37 _x38
  exact c5 h h6 h7
theorem c2136 (_x4 : p false 0 4) (_x34 : ¬ p true 2 4) (_x27 : p true 0 6) (_x23 : ¬ p true 0 2) (_x33 : ¬ p true 2 3) (_x29 : ¬ p true 1 3) (_x30 : ¬ p true 1 4) (_x36 : ¬ p true 2 6) (_x37 : p true 3 4) (_x38 : p true 3 5) (_x39 : p true 3 6) (_x40 : p true 4 5) (_x41 : p true 4 6) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h1 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h2 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h5 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h6 : ¬ p false 0 6 := fun t => c252 h t _x4 h4 h3 h2 h5
  have h7 : ¬ p false 3 6 := fun t => c222 h _x4 h1 h5 t h3 h4
  have h8 : p true 1 5 := Classical.byContradiction (fun t => c2135 h t _x4 _x34 _x23 _x33 _x29 _x30 _x36 _x37 _x38 _x41)
  have h9 : ¬ p true 0 1 := fun t => c531 h _x27 t h8 _x40 _x37 _x39
  have h10 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h9)
  have h11 : p true 1 6 := Classical.byContradiction (fun t => c1205 h h9 _x29 _x30 t _x23 _x33 _x34 _x36)
  have h12 : ¬ p false 4 6 := fun t => c156 h _x4 h10 h3 h2 h5 t
  have h13 : ¬ p true 0 3 := fun t => c567 h _x27 t _x37 _x40 h8 h11
  have h14 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h13)
  have h15 : ¬ p false 1 2 := fun t => c1972 h h10 h6 h0 _x4 h14 h2 h4 h3 t
  have h16 : ¬ p false 1 6 := fun t => c232 h _x4 h14 h3 t h5 h0
  have h17 : ¬ p false 1 5 := fun t => c1978 h t h7 h4 h12 _x4 h1 h14 h3 h2 h0
  have h18 : p true 1 2 := Classical.byContradiction (fun t => c7 h h15 t)
  have h19 : ¬ p true 2 5 := fun t => c767 h h11 h18 t _x38 _x37 _x41
  have h20 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h19)
  have h21 : ¬ p false 0 5 := fun t => c132 h t _x4 h4 h3 h2 h20
  have h22 : ¬ p false 3 5 := fun t => c102 h _x4 h1 h20 t h3 h4
  have h23 : ¬ p false 4 5 := fun t => c36 h _x4 h10 h3 h2 h20 t
  exact c1874 h h21 h17 h22 h23 h6 h16 h7 h12
theorem c2137 (_x31 : p true 1 5) (_x25 : p true 0 4) (_x34 : ¬ p true 2 4) (_x27 : p true 0 6) (_x23 : ¬ p true 0 2) (_x33 : ¬ p true 2 3) (_x29 : ¬ p true 1 3) (_x30 : ¬ p true 1 4) (_x36 : ¬ p true 2 6) (_x37 : p true 3 4) (_x38 : p true 3 5) (_x39 : p true 3 6) (_x42 : p true 5 6) : False := by
  have h0 : ¬ p true 0 1 := fun t => c535 h _x25 t _x31 _x42 _x39 _x37
  have h1 : ¬ p true 1 6 := fun t => c599 h _x27 _x25 _x37 _x38 _x31 t
  exact c1205 h h0 _x29 _x30 h1 _x23 _x33 _x34 _x36
theorem c2138 (_x25 : p true 0 4) (_x34 : ¬ p true 2 4) (_x42 : p true 5 6) (_x27 : p true 0 6) (_x23 : ¬ p true 0 2) (_x33 : ¬ p true 2 3) (_x29 : ¬ p true 1 3) (_x30 : ¬ p true 1 4) (_x36 : ¬ p true 2 6) (_x37 : p true 3 4) (_x38 : p true 3 5) (_x39 : p true 3 6) : False := by
  have h0 : ¬ p true 1 5 := fun t => c2137 h t _x25 _x34 _x27 _x23 _x33 _x29 _x30 _x36 _x37 _x38 _x39 _x42
  have h1 : p true 1 6 := Classical.byContradiction (fun t => c1190 h _x29 _x30 h0 t _x23 _x33 _x34 _x36)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1210 h t _x29 _x30 h0 _x23 _x33 _x34 _x36)
  exact c547 h _x25 h2 h1 _x42 _x38 _x37
theorem c2139 (_x34 : ¬ p true 2 4) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) (_x38 : p true 3 5) (_x39 : p true 3 6) (_x40 : p true 4 5) (_x41 : p true 4 6) (_x42 : p true 5 6) : False := by
  have h0 : ¬ p true 0 2 := fun t => c2134 h t _x29 _x30 _x37 _x38 _x39 _x40 _x41 _x42
  have h1 : ¬ p true 2 3 := fun t => c2127 h t _x29 _x30 _x37 _x38 _x39 _x40 _x41 _x42
  have h2 : ¬ p true 2 6 := fun t => c2098 h t _x37 _x42 _x41 _x38 _x39 _x40
  have h3 : ¬ p false 0 4 := fun t => c2136 h t _x34 _x27 h0 h1 _x29 _x30 h2 _x37 _x38 _x39 _x40 _x41
  have h4 : p true 0 4 := Classical.byContradiction (fun t => c4 h h3 t)
  exact c2138 h h4 _x34 _x42 _x27 h0 h1 _x29 _x30 h2 _x37 _x38 _x39
theorem c2140 (_x31 : ¬ p true 1 5) (_x35 : ¬ p true 2 5) (_x25 : p true 0 4) (_x23 : ¬ p true 0 2) (_x33 : ¬ p true 2 3) (_x29 : ¬ p true 1 3) (_x30 : ¬ p true 1 4) (_x36 : ¬ p true 2 6) (_x37 : p true 3 4) (_x38 : p true 3 5) (_x42 : p true 5 6) : False := by
  have h0 : p true 1 6 := Classical.byContradiction (fun t => c1189 h _x29 _x30 _x31 t _x23 _x33 _x35 _x36)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1209 h t _x29 _x30 _x31 _x23 _x33 _x35 _x36)
  exact c547 h _x25 h1 h0 _x42 _x38 _x37
theorem c2141 (_x25 : p true 0 4) (_x34 : p true 2 4) (_x27 : p true 0 6) (_x23 : ¬ p true 0 2) (_x33 : ¬ p true 2 3) (_x29 : ¬ p true 1 3) (_x30 : ¬ p true 1 4) (_x36 : ¬ p true 2 6) (_x37 : p true 3 4) (_x38 : p true 3 5) (_x39 : p true 3 6) (_x42 : p true 5 6) : False := by
  have h0 : ¬ p true 2 5 := fun t => c711 h _x27 _x25 _x34 t _x38 _x39
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c2140 h t h0 _x25 _x23 _x33 _x29 _x30 _x36 _x37 _x38 _x42)
  have h2 : ¬ p true 0 1 := fun t => c535 h _x25 t h1 _x42 _x39 _x37
  have h3 : ¬ p true 1 6 := fun t => c599 h _x27 _x25 _x37 _x38 h1 t
  exact c1204 h h2 _x29 _x30 h3 _x23 _x33 h0 _x36
theorem c2142 (_x32 : ¬ p true 1 6) (_x22 : ¬ p true 0 1) (_x4 : p false 0 4) (_x34 : p true 2 4) (_x27 : p true 0 6) (_x23 : ¬ p true 0 2) (_x33 : ¬ p true 2 3) (_x29 : ¬ p true 1 3) (_x30 : ¬ p true 1 4) (_x36 : ¬ p true 2 6) (_x37 : p true 3 4) (_x42 : p true 5 6) : False := by
  have h0 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h1 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h2 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h3 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h4 : p true 2 5 := Classical.byContradiction (fun t => c1204 h _x22 _x29 _x30 _x32 _x23 _x33 t _x36)
  have h5 : ¬ p false 0 3 := fun t => c240 h _x4 t h0 h2 h3 h1
  have h6 : ¬ p true 0 3 := fun t => c683 h _x27 t _x37 _x34 h4 _x42
  exact c3 h h5 h6
theorem c2143 (_x31 : p true 1 5) (_x4 : p false 0 4) (_x34 : p true 2 4) (_x27 : p true 0 6) (_x23 : ¬ p true 0 2) (_x33 : ¬ p true 2 3) (_x29 : ¬ p true 1 3) (_x30 : ¬ p true 1 4) (_x36 : ¬ p true 2 6) (_x37 : p true 3 4) (_x39 : p true 3 6) (_x40 : p true 4 5) (_x42 : p true 5 6) : False := by
  have h0 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h1 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h2 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : ¬ p false 3 6 := fun t => c222 h _x4 h1 h0 t h3 h2
  have h5 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h6 : ¬ p false 0 6 := fun t => c252 h t _x4 h2 h3 h5 h0
  have h7 : ¬ p true 0 1 := fun t => c531 h _x27 t _x31 _x40 _x37 _x39
  have h8 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h7)
  have h9 : ¬ p false 4 6 := fun t => c156 h _x4 h8 h3 h5 h0 t
  have h10 : p true 1 6 := Classical.byContradiction (fun t => c2142 h t h7 _x4 _x34 _x27 _x23 _x33 _x29 _x30 _x36 _x37 _x42)
  have h11 : ¬ p true 2 5 := fun t => c853 h h10 _x31 t _x34 _x37 _x39
  have h12 : ¬ p true 0 3 := fun t => c567 h _x27 t _x37 _x40 _x31 h10
  have h13 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h11)
  have h14 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h12)
  have h15 : ¬ p false 0 5 := fun t => c132 h t _x4 h2 h3 h5 h13
  have h16 : ¬ p false 3 5 := fun t => c102 h _x4 h1 h13 t h3 h2
  have h17 : ¬ p false 4 5 := fun t => c36 h _x4 h8 h3 h5 h13 t
  have h18 : ¬ p false 1 6 := fun t => c240 h _x4 h14 h5 h0 t h2
  have h19 : ¬ p false 1 5 := fun t => c120 h _x4 h14 h5 h13 t h2
  exact c1874 h h15 h19 h16 h17 h6 h18 h4 h9
theorem c2144 (_x22 : ¬ p true 0 1) (_x31 : ¬ p true 1 5) (_x34 : p true 2 4) (_x27 : p true 0 6) (_x23 : ¬ p true 0 2) (_x33 : ¬ p true 2 3) (_x29 : ¬ p true 1 3) (_x30 : ¬ p true 1 4) (_x36 : ¬ p true 2 6) (_x37 : p true 3 4) (_x38 : p true 3 5) (_x39 : p true 3 6) (_x42 : p true 5 6) : False := by
  have h0 : ¬ p true 0 4 := fun t => c2141 h t _x34 _x27 _x23 _x33 _x29 _x30 _x36 _x37 _x38 _x39 _x42
  have h1 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h0)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c1209 h _x22 _x29 _x30 _x31 _x23 _x33 t _x36)
  have h3 : p true 1 6 := Classical.byContradiction (fun t => c2142 h t _x22 h1 _x34 _x27 _x23 _x33 _x29 _x30 _x36 _x37 _x42)
  have h4 : ¬ p true 0 3 := fun t => c683 h _x27 t _x37 _x34 h2 _x42
  have h5 : ¬ p true 0 5 := fun t => c733 h _x27 t h2 _x34 _x37 _x39
  have h6 : ¬ p true 1 2 := fun t => c755 h h3 t _x34 _x37 _x38 _x42
  exact c911 h _x23 h4 h0 h5 h6 _x29 _x30 _x31
theorem c2145 (_x32 : p true 1 6) (_x28 : ¬ p true 1 2) (_x22 : p true 0 1) (_x31 : ¬ p true 1 5) (_x25 : ¬ p true 0 4) (_x23 : ¬ p true 0 2) (_x29 : ¬ p true 1 3) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) (_x38 : p true 3 5) (_x40 : p true 4 5) (_x41 : p true 4 6) : False := by
  have h0 : ¬ p true 0 5 := fun t => c543 h t _x22 _x32 _x41 _x37 _x38
  have h1 : ¬ p true 0 3 := fun t => c545 h t _x22 _x32 _x41 _x40 _x38
  exact c911 h _x23 h1 _x25 h0 _x28 _x29 _x30 _x31
theorem c2146 (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) (_x38 : p true 3 5) (_x39 : p true 3 6) (_x40 : p true 4 5) (_x41 : p true 4 6) (_x42 : p true 5 6) : False := by
  have h0 : ¬ p true 0 2 := fun t => c2134 h t _x29 _x30 _x37 _x38 _x39 _x40 _x41 _x42
  have h1 : ¬ p true 2 3 := fun t => c2127 h t _x29 _x30 _x37 _x38 _x39 _x40 _x41 _x42
  have h2 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h1)
  have h3 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h4 : ¬ p true 2 6 := fun t => c2098 h t _x37 _x42 _x41 _x38 _x39 _x40
  have h5 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h4)
  have h6 : p true 2 4 := Classical.byContradiction (fun t => c2139 h t _x27 _x29 _x30 _x37 _x38 _x39 _x40 _x41 _x42)
  have h7 : ¬ p true 0 4 := fun t => c2141 h t h6 _x27 h0 h1 _x29 _x30 h4 _x37 _x38 _x39 _x42
  have h8 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h7)
  have h9 : ¬ p true 1 5 := fun t => c2143 h t h8 h6 _x27 h0 h1 _x29 _x30 h4 _x37 _x39 _x40 _x42
  have h10 : p true 0 1 := Classical.byContradiction (fun t => c2144 h t h9 h6 _x27 h0 h1 _x29 _x30 h4 _x37 _x38 _x39 _x42)
  have h11 : ¬ p true 1 2 := fun t => c383 h _x27 h10 t h6 _x40 _x42
  have h12 : ¬ p true 1 6 := fun t => c2145 h t h11 h10 h9 h7 h0 _x29 _x30 _x37 _x38 _x40 _x41
  have h13 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h12)
  have h14 : p true 2 5 := Classical.byContradiction (fun t => c1189 h _x29 _x30 h9 h12 h0 h1 t h4)
  have h15 : ¬ p false 0 3 := fun t => c240 h h8 t h2 h5 h13 h3
  have h16 : ¬ p true 0 3 := fun t => c683 h _x27 t _x37 h6 h14 _x42
  exact c3 h h15 h16
theorem c2147 (_x11 : p false 1 6) (_x14 : ¬ p false 2 5) (_x13 : ¬ p false 2 4) (_x21 : ¬ p false 5 6) (_x5 : ¬ p false 0 5) (_x10 : p false 1 5) (_x20 : ¬ p false 4 6) (_x4 : ¬ p false 0 4) (_x6 : p false 0 6) (_x2 : p false 0 2) (_x12 : p false 2 3) (_x9 : p false 1 4) : False := by
  have h0 : ¬ p false 3 4 := fun t => c206 h _x6 _x2 _x12 t _x9 _x11
  have h1 : ¬ p false 3 5 := fun t => c326 h _x6 _x2 _x12 t _x10 _x11
  exact c1768 h _x4 _x13 h0 _x20 _x5 _x14 h1 _x21
theorem c2148 (_x31 : ¬ p true 1 5) (_x34 : p true 2 4) (_x6 : p false 0 6) (_x23 : ¬ p true 0 2) (_x33 : ¬ p true 2 3) (_x29 : ¬ p true 1 3) (_x30 : ¬ p true 1 4) (_x36 : ¬ p true 2 6) (_x37 : p true 3 4) (_x38 : p true 3 5) (_x39 : p true 3 6) (_x42 : p true 5 6) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h2 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h3 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h4 : ¬ p false 0 4 := fun t => c252 h _x6 t h2 h0 h3 h1
  have h5 : p true 0 4 := Classical.byContradiction (fun t => c4 h h4 t)
  have h6 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h7 : ¬ p false 4 6 := fun t => c202 h _x6 h6 h3 h0 h2 t
  have h8 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h9 : p true 2 5 := Classical.byContradiction (fun t => c2140 h _x31 t h5 _x23 _x33 _x29 _x30 _x36 _x37 _x38 _x42)
  have h10 : ¬ p false 0 5 := fun t => c372 h _x6 t h8 h0 h3 h1
  have h11 : ¬ p false 5 6 := fun t => c322 h _x6 h6 h3 h0 h8 t
  have h12 : ¬ p true 0 3 := fun t => c705 h h5 t _x39 _x42 h9 _x34
  have h13 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h12)
  have h14 : ¬ p false 2 4 := fun t => c230 h _x6 h13 h0 h2 t h1
  have h15 : ¬ p false 2 5 := fun t => c350 h _x6 h13 h0 h8 t h1
  have h16 : ¬ p false 1 6 := fun t => c2147 h t h15 h14 h11 h10 h8 h7 h4 _x6 h6 h3 h2
  have h17 : p true 1 6 := Classical.byContradiction (fun t => c11 h h16 t)
  have h18 : ¬ p true 0 1 := fun t => c547 h h5 t h17 _x42 _x38 _x37
  have h19 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h18)
  have h20 : ¬ p false 3 4 := fun t => c170 h _x6 h19 h2 t h3 h1
  have h21 : ¬ p false 3 5 := fun t => c290 h _x6 h19 h8 t h3 h1
  exact c1768 h h4 h14 h20 h7 h10 h15 h21 h11
theorem c2149 (_x32 : p true 1 6) (_x28 : ¬ p true 1 2) (_x22 : ¬ p true 0 1) (_x31 : p true 1 5) (_x34 : p true 2 4) (_x25 : p true 0 4) (_x27 : ¬ p true 0 6) (_x33 : ¬ p true 2 3) (_x36 : ¬ p true 2 6) (_x37 : p true 3 4) (_x38 : p true 3 5) (_x39 : p true 3 6) (_x41 : p true 4 6) : False := by
  have h0 : ¬ p true 2 5 := fun t => c853 h _x32 _x31 t _x34 _x37 _x39
  have h1 : ¬ p true 0 5 := fun t => c601 h t _x25 _x37 _x39 _x32 _x31
  have h2 : ¬ p true 0 3 := fun t => c573 h _x25 t _x38 _x31 _x32 _x41
  exact c949 h _x22 h2 h1 _x27 _x28 _x33 h0 _x36
theorem c2150 (_x10 : p false 1 5) (_x5 : ¬ p false 0 5) (_x3 : p false 0 3) (_x11 : p false 1 6) (_x6 : p false 0 6) (_x2 : p false 0 2) (_x12 : p false 2 3) (_x8 : p false 1 3) (_x9 : p false 1 4) (_x15 : p false 2 6) : False := by
  have h0 : ¬ p false 2 4 := fun t => c230 h _x6 _x3 _x8 _x9 t _x15
  have h1 : ¬ p false 4 6 := fun t => c202 h _x6 _x2 _x12 _x8 _x9 t
  have h2 : ¬ p false 0 4 := fun t => c252 h _x6 t _x9 _x8 _x12 _x15
  have h3 : ¬ p false 5 6 := fun t => c322 h _x6 _x2 _x12 _x8 _x10 t
  have h4 : ¬ p false 2 5 := fun t => c350 h _x6 _x3 _x8 _x10 t _x15
  exact c2147 h _x11 h4 h0 h3 _x5 _x10 h1 h2 _x6 _x2 _x12 _x9
theorem c2151 (_x14 : ¬ p false 2 5) (_x10 : ¬ p false 1 5) (_x5 : ¬ p false 0 5) (_x13 : ¬ p false 2 4) (_x16 : ¬ p false 3 4) (_x7 : p false 1 2) (_x20 : ¬ p false 4 6) (_x4 : ¬ p false 0 4) (_x6 : p false 0 6) (_x2 : p false 0 2) (_x8 : p false 1 3) : False := by
  have h0 : p false 5 6 := Classical.byContradiction (fun t => c1770 h _x4 _x13 _x16 _x20 _x5 _x10 _x14 t)
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c1771 h _x4 _x13 _x16 _x20 _x5 _x10 _x14 t)
  exact c310 h _x6 _x2 _x7 _x8 h1 h0
theorem c2152 (_x5 : ¬ p false 0 5) (_x3 : p false 0 3) (_x11 : p false 1 6) (_x7 : p false 1 2) (_x1 : p false 0 1) (_x6 : p false 0 6) (_x2 : p false 0 2) (_x12 : p false 2 3) (_x8 : p false 1 3) (_x9 : p false 1 4) (_x15 : p false 2 6) : False := by
  have h0 : ¬ p false 2 4 := fun t => c230 h _x6 _x3 _x8 _x9 t _x15
  have h1 : ¬ p false 3 4 := fun t => c170 h _x6 _x1 _x9 t _x12 _x15
  have h2 : ¬ p false 4 6 := fun t => c202 h _x6 _x2 _x12 _x8 _x9 t
  have h3 : ¬ p false 0 4 := fun t => c252 h _x6 t _x9 _x8 _x12 _x15
  have h4 : ¬ p false 1 5 := fun t => c2150 h t _x5 _x3 _x11 _x6 _x2 _x12 _x8 _x9 _x15
  have h5 : p false 2 5 := Classical.byContradiction (fun t => c2151 h t h4 _x5 h0 h1 _x7 h2 h3 _x6 _x2 _x8)
  have h6 : ¬ p false 3 5 := fun t => c334 h _x6 _x2 h5 t _x8 _x11
  have h7 : ¬ p false 5 6 := fun t => c274 h _x6 _x1 _x8 _x12 h5 t
  exact c1769 h h3 h0 h1 h2 _x5 h4 h6 h7
theorem c2153 (_x34 : p true 2 4) (_x27 : ¬ p true 0 6) (_x23 : ¬ p true 0 2) (_x33 : ¬ p true 2 3) (_x29 : ¬ p true 1 3) (_x30 : ¬ p true 1 4) (_x36 : ¬ p true 2 6) (_x37 : p true 3 4) (_x38 : p true 3 5) (_x39 : p true 3 6) (_x41 : p true 4 6) (_x42 : p true 5 6) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h2 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h3 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h5 : ¬ p false 0 4 := fun t => c252 h h4 t h2 h0 h3 h1
  have h6 : p true 0 4 := Classical.byContradiction (fun t => c4 h h5 t)
  have h7 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h8 : ¬ p false 4 6 := fun t => c202 h h4 h7 h3 h0 h2 t
  have h9 : p true 1 5 := Classical.byContradiction (fun t => c2148 h t _x34 h4 _x23 _x33 _x29 _x30 _x36 _x37 _x38 _x39 _x42)
  have h10 : ¬ p true 0 1 := fun t => c535 h h6 t h9 _x42 _x39 _x37
  have h11 : ¬ p true 1 2 := fun t => c757 h h9 t _x34 _x37 _x39 _x42
  have h12 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h10)
  have h13 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h11)
  have h14 : ¬ p false 3 4 := fun t => c170 h h4 h12 h2 t h3 h1
  have h15 : ¬ p true 1 6 := fun t => c2149 h t h11 h10 h9 _x34 h6 _x27 _x33 _x36 _x37 _x38 _x39 _x41
  have h16 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h15)
  have h17 : p true 2 5 := Classical.byContradiction (fun t => c1204 h h10 _x29 _x30 h15 _x23 _x33 t _x36)
  have h18 : ¬ p true 0 3 := fun t => c705 h h6 t _x39 _x42 h17 _x34
  have h19 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h18)
  have h20 : ¬ p false 2 4 := fun t => c230 h h4 h19 h0 h2 t h1
  have h21 : p false 0 5 := Classical.byContradiction (fun t => c2152 h t h19 h16 h13 h12 h4 h7 h3 h0 h2 h1)
  have h22 : ¬ p false 1 5 := fun t => c372 h h4 h21 t h0 h3 h1
  have h23 : ¬ p false 2 5 := fun t => c376 h h4 h21 t h3 h0 h16
  have h24 : ¬ p false 5 6 := fun t => c324 h h21 h7 h3 h0 h16 t
  have h25 : ¬ p false 3 5 := fun t => c378 h h4 h21 t h0 h13 h1
  exact c1767 h h5 h20 h14 h8 h22 h23 h25 h24
theorem c2154 (_x31 : p true 1 5) (_x24 : p true 0 3) (_x34 : ¬ p true 2 4) (_x25 : p true 0 4) (_x23 : ¬ p true 0 2) (_x33 : ¬ p true 2 3) (_x29 : ¬ p true 1 3) (_x30 : ¬ p true 1 4) (_x36 : ¬ p true 2 6) (_x37 : p true 3 4) (_x39 : p true 3 6) (_x40 : p true 4 5) (_x42 : p true 5 6) : False := by
  have h0 : ¬ p true 0 1 := fun t => c535 h _x25 t _x31 _x42 _x39 _x37
  have h1 : ¬ p true 1 6 := fun t => c581 h _x25 _x24 _x39 t _x31 _x40
  exact c1205 h h0 _x29 _x30 h1 _x23 _x33 _x34 _x36
theorem c2155 (_x29 : ¬ p true 1 3) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) (_x38 : p true 3 5) (_x39 : p true 3 6) (_x40 : p true 4 5) (_x41 : p true 4 6) (_x42 : p true 5 6) : False := by
  have h0 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h1 : ¬ p true 2 6 := fun t => c2098 h t _x37 _x42 _x41 _x38 _x39 _x40
  have h2 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h1)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : ¬ p true 2 3 := fun t => c2127 h t _x29 _x30 _x37 _x38 _x39 _x40 _x41 _x42
  have h5 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h4)
  have h6 : ¬ p true 0 2 := fun t => c2134 h t _x29 _x30 _x37 _x38 _x39 _x40 _x41 _x42
  have h7 : ¬ p true 0 6 := fun t => c2146 h t _x29 _x30 _x37 _x38 _x39 _x40 _x41 _x42
  have h8 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h7)
  have h9 : ¬ p false 0 4 := fun t => c252 h h8 t h0 h3 h5 h2
  have h10 : p true 0 4 := Classical.byContradiction (fun t => c4 h h9 t)
  have h11 : ¬ p true 2 4 := fun t => c2153 h t h7 h6 h4 _x29 _x30 h1 _x37 _x38 _x39 _x41 _x42
  have h12 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h11)
  have h13 : ¬ p false 0 3 := fun t => c230 h h8 t h3 h0 h12 h2
  have h14 : p true 0 3 := Classical.byContradiction (fun t => c3 h h13 t)
  have h15 : ¬ p true 1 5 := fun t => c2154 h t h14 h11 h10 h6 h4 _x29 _x30 h1 _x37 _x39 _x40 _x42
  have h16 : p true 1 6 := Classical.byContradiction (fun t => c1190 h _x29 _x30 h15 t h6 h4 h11 h1)
  have h17 : p true 0 1 := Classical.byContradiction (fun t => c1210 h t _x29 _x30 h15 h6 h4 h11 h1)
  exact c547 h h10 h17 h16 _x42 _x38 _x37
theorem c2156 (_x33 : ¬ p true 2 3) (_x32 : ¬ p true 1 6) (_x31 : ¬ p true 1 5) (_x24 : p true 0 3) (_x22 : ¬ p true 0 1) (_x25 : p true 0 4) (_x23 : ¬ p true 0 2) (_x30 : ¬ p true 1 4) (_x36 : ¬ p true 2 6) (_x39 : p true 3 6) (_x42 : p true 5 6) : False := by
  have h0 : p true 2 4 := Classical.byContradiction (fun t => c1195 h _x22 _x30 _x31 _x32 _x23 _x33 t _x36)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c1194 h _x22 _x30 _x31 _x32 _x23 _x33 t _x36)
  exact c705 h _x25 _x24 _x39 _x42 h1 h0
theorem c2157 (_x12 : p false 2 3) (_x13 : ¬ p false 2 4) (_x5 : p false 0 5) (_x20 : ¬ p false 4 6) (_x19 : ¬ p false 4 5) (_x14 : p false 2 5) (_x11 : p false 1 6) (_x10 : p false 1 5) (_x3 : ¬ p false 0 3) (_x1 : p false 0 1) (_x4 : ¬ p false 0 4) (_x6 : p false 0 6) (_x2 : p false 0 2) : False := by
  have h0 : ¬ p false 3 5 := fun t => c326 h _x6 _x2 _x12 t _x10 _x11
  have h1 : ¬ p false 1 3 := fun t => c376 h _x6 _x5 _x14 _x12 t _x11
  have h2 : ¬ p false 3 6 := fun t => c286 h _x6 _x1 _x10 _x14 _x12 t
  exact c1623 h _x3 h1 h0 h2 _x4 _x13 _x19 _x20
theorem c2158 (_x8 : ¬ p false 1 3) (_x12 : ¬ p false 2 3) (_x13 : ¬ p false 2 4) (_x7 : p false 1 2) (_x20 : ¬ p false 4 6) (_x19 : ¬ p false 4 5) (_x10 : p false 1 5) (_x3 : ¬ p false 0 3) (_x4 : ¬ p false 0 4) (_x6 : p false 0 6) (_x2 : p false 0 2) : False := by
  have h0 : p false 3 6 := Classical.byContradiction (fun t => c1628 h _x3 _x8 _x12 t _x4 _x13 _x19 _x20)
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c1633 h _x3 _x8 _x12 t _x4 _x13 _x19 _x20)
  exact c314 h _x6 _x2 _x7 _x10 h1 h0
theorem c2159 (_x3 : ¬ p false 0 3) (_x4 : ¬ p false 0 4) (_x6 : p false 0 6) (_x23 : ¬ p true 0 2) (_x29 : p true 1 3) (_x30 : ¬ p true 1 4) (_x36 : ¬ p true 2 6) (_x38 : p true 3 5) (_x39 : p true 3 6) (_x40 : p true 4 5) (_x41 : p true 4 6) (_x42 : p true 5 6) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h1 : ¬ p true 0 1 := fun t => c509 h h0 t _x29 _x38 _x42 _x41
  have h2 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h1)
  have h3 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h4 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h5 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h6 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h7 : ¬ p true 1 5 := fun t => c557 h h0 h6 _x29 t _x42 _x41
  have h8 : ¬ p true 1 6 := fun t => c561 h h0 h6 _x29 t _x42 _x40
  have h9 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h7)
  have h10 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h8)
  have h11 : p true 2 3 := Classical.byContradiction (fun t => c2156 h t h8 h7 h6 h1 h0 _x23 _x30 _x36 _x39 _x42)
  have h12 : ¬ p true 2 5 := fun t => c677 h h0 h6 h11 t _x42 _x41
  have h13 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h12)
  have h14 : p true 2 4 := Classical.byContradiction (fun t => c1193 h h1 _x30 h7 h8 _x23 t h12 _x36)
  have h15 : ¬ p false 4 5 := fun t => c398 h _x6 h2 h4 t h13 h5
  have h16 : ¬ p false 4 6 := fun t => c450 h _x6 h3 h13 h9 h4 t
  have h17 : ¬ p true 0 5 := fun t => c709 h t h0 h14 h11 _x39 _x42
  have h18 : ¬ p true 1 2 := fun t => c765 h _x29 t h14 _x41 _x42 _x38
  have h19 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h17)
  have h20 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h18)
  have h21 : ¬ p false 2 4 := fun t => c492 h _x6 h19 h9 h4 t h5
  have h22 : ¬ p false 2 3 := fun t => c2157 h t h21 h19 h16 h15 h13 h10 h9 _x3 h2 _x4 _x6 h3
  have h23 : p false 1 3 := Classical.byContradiction (fun t => c2158 h t h22 h21 h20 h16 h15 h9 _x3 _x4 _x6 h3)
  have h24 : ¬ p false 3 5 := fun t => c334 h _x6 h3 h13 t h23 h10
  have h25 : ¬ p false 3 6 := fun t => c330 h _x6 h3 h13 h9 h23 t
  exact c1618 h _x3 h22 h24 h25 _x4 h21 h15 h16
theorem c2160 (_x8 : p false 1 3) (_x33 : p true 2 3) (_x31 : ¬ p true 1 5) (_x3 : p false 0 3) (_x25 : p true 0 4) (_x27 : ¬ p true 0 6) (_x23 : ¬ p true 0 2) (_x29 : p true 1 3) (_x30 : ¬ p true 1 4) (_x15 : p false 2 6) (_x38 : p true 3 5) (_x39 : p true 3 6) (_x40 : p true 4 5) (_x41 : p true 4 6) (_x42 : p true 5 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h2 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h3 : ¬ p false 2 4 := fun t => c230 h h1 _x3 _x8 h2 t _x15
  have h4 : ¬ p false 2 5 := fun t => c350 h h1 _x3 _x8 h0 t _x15
  have h5 : p true 2 4 := Classical.byContradiction (fun t => c13 h h3 t)
  have h6 : p true 2 5 := Classical.byContradiction (fun t => c14 h h4 t)
  have h7 : ¬ p true 1 6 := fun t => c791 h t _x29 _x33 h5 _x40 _x42
  have h8 : ¬ p true 0 5 := fun t => c709 h t _x25 h5 _x33 _x39 _x42
  have h9 : ¬ p true 1 2 := fun t => c765 h _x29 t h5 _x41 _x42 _x38
  have h10 : ¬ p true 0 3 := fun t => c677 h _x25 t _x33 h6 _x42 _x41
  exact c898 h _x23 h10 h8 _x27 h9 _x30 _x31 h7
theorem c2161 (_x13 : ¬ p false 2 4) (_x8 : ¬ p false 1 3) (_x12 : ¬ p false 2 3) (_x10 : p false 1 5) (_x3 : p false 0 3) (_x4 : ¬ p false 0 4) (_x6 : p false 0 6) (_x2 : p false 0 2) (_x29 : p true 1 3) (_x9 : p false 1 4) (_x15 : p false 2 6) (_x38 : p true 3 5) (_x39 : p true 3 6) (_x40 : p true 4 5) (_x41 : p true 4 6) (_x42 : p true 5 6) : False := by
  have h0 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h3 : ¬ p true 1 6 := fun t => c791 h t _x29 h0 h2 _x40 _x42
  have h4 : ¬ p true 0 5 := fun t => c709 h t h1 h2 h0 _x39 _x42
  have h5 : ¬ p true 1 2 := fun t => c765 h _x29 t h2 _x41 _x42 _x38
  have h6 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h3)
  have h7 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h4)
  have h8 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h5)
  have h9 : ¬ p false 3 5 := fun t => c340 h _x3 _x2 _x15 h6 _x10 t
  have h10 : ¬ p false 4 6 := fun t => c462 h h7 _x2 _x15 t _x9 _x10
  have h11 : ¬ p false 4 5 := fun t => c498 h _x6 h7 t _x9 h8 _x15
  have h12 : ¬ p false 3 6 := fun t => c368 h h7 _x3 t _x15 h8 _x10
  exact c1613 h _x8 _x12 h9 h12 _x4 _x13 h11 h10
theorem c2162 (_x12 : ¬ p false 2 3) (_x31 : ¬ p true 1 5) (_x4 : ¬ p false 0 4) (_x27 : ¬ p true 0 6) (_x23 : ¬ p true 0 2) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) (_x38 : p true 3 5) (_x39 : p true 3 6) (_x40 : p true 4 5) (_x41 : p true 4 6) (_x42 : p true 5 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h1 : ¬ p true 2 6 := fun t => c2098 h t _x37 _x42 _x41 _x38 _x39 _x40
  have h2 : p true 1 3 := Classical.byContradiction (fun t => c2155 h t _x30 _x37 _x38 _x39 _x40 _x41 _x42)
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h4 : p false 0 3 := Classical.byContradiction (fun t => c2159 h t _x4 h3 _x23 h2 _x30 h1 _x38 _x39 _x40 _x41 _x42)
  have h5 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h6 : ¬ p true 0 1 := fun t => c509 h h5 t h2 _x38 _x42 _x41
  have h7 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h8 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h9 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h1)
  have h10 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h11 : ¬ p false 1 3 := fun t => c2160 h t h10 _x31 h4 h5 _x27 _x23 h2 _x30 h9 _x38 _x39 _x40 _x41 _x42
  have h12 : p false 2 4 := Classical.byContradiction (fun t => c2161 h t h11 _x12 h0 h4 _x4 h3 h7 h2 h8 h9 _x38 _x39 _x40 _x41 _x42)
  have h13 : ¬ p false 0 5 := fun t => c492 h h3 t h0 h8 h12 h9
  have h14 : p true 0 5 := Classical.byContradiction (fun t => c5 h h13 t)
  have h15 : ¬ p true 2 4 := fun t => c709 h h14 h5 t h10 _x39 _x42
  have h16 : ¬ p true 2 5 := fun t => c729 h h14 h5 _x41 _x39 h10 t
  have h17 : ¬ p true 1 6 := fun t => c597 h h14 h5 _x37 h2 t _x42
  exact c1193 h h6 _x30 _x31 h17 _x23 h15 h16 h1
theorem c2163 (_x13 : p false 2 4) (_x12 : p false 2 3) (_x10 : p false 1 5) (_x3 : p false 0 3) (_x25 : p true 0 4) (_x6 : p false 0 6) (_x29 : p true 1 3) (_x9 : p false 1 4) (_x15 : p false 2 6) (_x38 : p true 3 5) (_x41 : p true 4 6) : False := by
  have h0 : ¬ p false 1 6 := fun t => c238 h _x6 _x3 _x12 _x13 _x9 t
  have h1 : ¬ p false 0 5 := fun t => c492 h _x6 t _x10 _x9 _x13 _x15
  have h2 : p true 1 6 := Classical.byContradiction (fun t => c11 h h0 t)
  have h3 : p true 0 5 := Classical.byContradiction (fun t => c5 h h1 t)
  exact c607 h h3 _x25 _x41 h2 _x29 _x38
theorem c2164 (_x32 : p true 1 6) (_x34 : p true 2 4) (_x25 : p true 0 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) (_x36 : ¬ p true 2 6) (_x37 : p true 3 4) (_x38 : p true 3 5) (_x40 : p true 4 5) (_x41 : p true 4 6) (_x42 : p true 5 6) : False := by
  have h0 : ¬ p true 1 2 := fun t => c765 h _x29 t _x34 _x41 _x42 _x38
  have h1 : ¬ p true 0 1 := fun t => c509 h _x25 t _x29 _x38 _x42 _x41
  have h2 : ¬ p true 0 5 := fun t => c607 h t _x25 _x41 _x32 _x29 _x38
  have h3 : ¬ p true 0 3 := fun t => c561 h _x25 t _x29 _x32 _x42 _x40
  have h4 : ¬ p true 2 5 := fun t => c803 h _x32 _x29 _x37 _x34 t _x42
  have h5 : ¬ p true 2 3 := fun t => c791 h _x32 _x29 t _x34 _x40 _x42
  exact c949 h h1 h3 h2 _x27 h0 h5 h4 _x36
theorem c2165 (_x31 : ¬ p true 1 5) (_x4 : ¬ p false 0 4) (_x27 : ¬ p true 0 6) (_x23 : ¬ p true 0 2) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) (_x38 : p true 3 5) (_x39 : p true 3 6) (_x40 : p true 4 5) (_x41 : p true 4 6) (_x42 : p true 5 6) : False := by
  have h0 : ¬ p true 2 6 := fun t => c2098 h t _x37 _x42 _x41 _x38 _x39 _x40
  have h1 : p true 1 3 := Classical.byContradiction (fun t => c2155 h t _x30 _x37 _x38 _x39 _x40 _x41 _x42)
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h3 : p false 0 3 := Classical.byContradiction (fun t => c2159 h t _x4 h2 _x23 h1 _x30 h0 _x38 _x39 _x40 _x41 _x42)
  have h4 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h5 : ¬ p true 0 1 := fun t => c509 h h4 t h1 _x38 _x42 _x41
  have h6 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h5)
  have h7 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h8 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h9 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h0)
  have h10 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h11 : p false 2 3 := Classical.byContradiction (fun t => c2162 h t _x31 _x4 _x27 _x23 _x30 _x37 _x38 _x39 _x40 _x41 _x42)
  have h12 : ¬ p false 4 6 := fun t => c174 h h3 h6 h8 t h9 h11
  have h13 : ¬ p false 5 6 := fun t => c294 h h3 h6 h10 t h9 h11
  have h14 : ¬ p false 2 4 := fun t => c2163 h t h11 h10 h3 h4 h2 h1 h8 h9 _x38 _x41
  have h15 : p true 2 4 := Classical.byContradiction (fun t => c13 h h14 t)
  have h16 : ¬ p true 1 6 := fun t => c2164 h t h15 h4 _x27 h1 h0 _x37 _x38 _x40 _x41 _x42
  have h17 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h16)
  have h18 : ¬ p false 0 5 := fun t => c360 h t h3 h11 h9 h17 h10
  have h19 : ¬ p false 2 5 := fun t => c358 h h2 h3 h11 t h10 h17
  exact c2147 h h17 h19 h14 h13 h18 h10 h12 _x4 h2 h7 h11 h8
theorem c2166 (_x34 : p true 2 4) (_x26 : ¬ p true 0 5) (_x24 : ¬ p true 0 3) (_x31 : p true 1 5) (_x22 : ¬ p true 0 1) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) (_x36 : ¬ p true 2 6) (_x38 : p true 3 5) (_x39 : p true 3 6) (_x41 : p true 4 6) (_x42 : p true 5 6) : False := by
  have h0 : ¬ p true 2 5 := fun t => c823 h _x31 _x29 _x39 _x41 _x34 t
  have h1 : ¬ p true 1 2 := fun t => c765 h _x29 t _x34 _x41 _x42 _x38
  have h2 : ¬ p true 2 3 := fun t => c793 h _x31 _x29 t _x34 _x41 _x42
  exact c949 h _x22 _x24 _x26 _x27 h1 h2 h0 _x36
theorem c2167 (_x33 : ¬ p true 2 3) (_x34 : ¬ p true 2 4) (_x26 : ¬ p true 0 5) (_x24 : ¬ p true 0 3) (_x22 : ¬ p true 0 1) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) (_x36 : ¬ p true 2 6) (_x39 : p true 3 6) (_x40 : p true 4 5) (_x41 : p true 4 6) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c950 h _x22 _x24 _x26 _x27 t _x33 _x34 _x36)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c947 h _x22 _x24 _x26 _x27 _x33 _x34 t _x36)
  exact c773 h _x29 h0 h1 _x40 _x41 _x39
theorem c2168 (_x4 : ¬ p false 0 4) (_x27 : ¬ p true 0 6) (_x23 : ¬ p true 0 2) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) (_x38 : p true 3 5) (_x39 : p true 3 6) (_x40 : p true 4 5) (_x41 : p true 4 6) (_x42 : p true 5 6) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h1 : p true 1 3 := Classical.byContradiction (fun t => c2155 h t _x30 _x37 _x38 _x39 _x40 _x41 _x42)
  have h2 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h3 : ¬ p true 2 6 := fun t => c2098 h t _x37 _x42 _x41 _x38 _x39 _x40
  have h4 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h3)
  have h5 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h6 : ¬ p true 0 1 := fun t => c509 h h5 t h1 _x38 _x42 _x41
  have h7 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h6)
  have h8 : p false 0 3 := Classical.byContradiction (fun t => c2159 h t _x4 h0 _x23 h1 _x30 h3 _x38 _x39 _x40 _x41 _x42)
  have h9 : p true 1 5 := Classical.byContradiction (fun t => c2165 h t _x4 _x27 _x23 _x30 _x37 _x38 _x39 _x40 _x41 _x42)
  have h10 : ¬ p true 0 3 := fun t => c557 h h5 t h1 h9 _x42 _x41
  have h11 : ¬ p true 0 5 := fun t => c609 h t h5 _x41 _x39 h1 h9
  have h12 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h11)
  have h13 : ¬ p true 2 4 := fun t => c2166 h t h11 h10 h9 h6 _x27 h1 h3 _x38 _x39 _x41 _x42
  have h14 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h13)
  have h15 : ¬ p false 1 3 := fun t => c230 h h0 h8 t h2 h14 h4
  have h16 : ¬ p false 1 5 := fun t => c492 h h0 h12 t h2 h14 h4
  have h17 : ¬ p false 3 6 := fun t => c168 h h8 h7 h2 h14 h4 t
  have h18 : ¬ p false 5 6 := fun t => c396 h h12 h7 h2 h14 h4 t
  have h19 : p true 2 3 := Classical.byContradiction (fun t => c2167 h t h13 h11 h10 h6 _x27 h1 h3 _x39 _x40 _x41)
  have h20 : ¬ p true 1 2 := fun t => c745 h h9 t h19 _x37 _x41 _x42
  have h21 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h20)
  have h22 : p true 2 5 := Classical.byContradiction (fun t => c948 h h6 h10 h11 _x27 h20 h13 t h3)
  have h23 : ¬ p false 3 4 := fun t => c242 h h0 h8 t h2 h21 h4
  have h24 : ¬ p false 4 5 := fun t => c498 h h0 h12 t h2 h21 h4
  have h25 : ¬ p true 1 6 := fun t => c851 h t h9 h22 h19 _x37 _x41
  have h26 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h25)
  have h27 : ¬ p false 2 3 := fun t => c238 h h0 h8 t h14 h2 h26
  have h28 : ¬ p false 2 5 := fun t => c496 h h0 h12 t h14 h2 h26
  exact c1662 h h15 h27 h23 h17 h16 h28 h24 h18
theorem c2169 (_x31 : p true 1 5) (_x34 : ¬ p true 2 4) (_x22 : ¬ p true 0 1) (_x25 : p true 0 4) (_x4 : p false 0 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) (_x9 : p false 1 4) (_x36 : ¬ p true 2 6) (_x37 : p true 3 4) (_x39 : p true 3 6) (_x40 : p true 4 5) (_x41 : p true 4 6) (_x42 : p true 5 6) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h1 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h3 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h4 : ¬ p true 0 3 := fun t => c557 h _x25 t _x29 _x31 _x42 _x41
  have h5 : ¬ p true 0 5 := fun t => c609 h t _x25 _x41 _x39 _x29 _x31
  have h6 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h4)
  have h7 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h5)
  have h8 : p true 2 3 := Classical.byContradiction (fun t => c2167 h t _x34 h5 h4 _x22 _x27 _x29 _x36 _x39 _x40 _x41)
  have h9 : ¬ p false 1 3 := fun t => c230 h h2 h6 t _x9 h0 h3
  have h10 : ¬ p false 3 6 := fun t => c168 h h6 h1 _x9 h0 h3 t
  have h11 : ¬ p false 1 5 := fun t => c492 h h2 h7 t _x9 h0 h3
  have h12 : ¬ p false 5 6 := fun t => c396 h h7 h1 _x9 h0 h3 t
  have h13 : ¬ p true 1 2 := fun t => c745 h _x31 t h8 _x37 _x41 _x42
  have h14 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h13)
  have h15 : p true 2 5 := Classical.byContradiction (fun t => c948 h _x22 h4 h5 _x27 h13 _x34 t _x36)
  have h16 : ¬ p false 3 4 := fun t => c242 h h2 h6 t _x9 h14 h3
  have h17 : ¬ p false 4 5 := fun t => c498 h h2 h7 t _x9 h14 h3
  have h18 : ¬ p true 1 6 := fun t => c851 h t _x31 h15 h8 _x37 _x41
  have h19 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h18)
  have h20 : ¬ p false 2 3 := fun t => c240 h _x4 h6 t h3 h19 _x9
  have h21 : ¬ p false 2 5 := fun t => c496 h h2 h7 t h0 _x9 h19
  exact c1662 h h9 h20 h16 h10 h11 h21 h17 h12
theorem c2170 (_x34 : ¬ p true 2 4) (_x22 : ¬ p true 0 1) (_x25 : p true 0 4) (_x4 : p false 0 4) (_x27 : ¬ p true 0 6) (_x23 : ¬ p true 0 2) (_x29 : p true 1 3) (_x30 : ¬ p true 1 4) (_x36 : ¬ p true 2 6) (_x37 : p true 3 4) (_x39 : p true 3 6) (_x40 : p true 4 5) (_x41 : p true 4 6) (_x42 : p true 5 6) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h1 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h2 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h4 : ¬ p true 1 5 := fun t => c2169 h t _x34 _x22 _x25 _x4 _x27 _x29 h1 _x36 _x37 _x39 _x40 _x41 _x42
  have h5 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h4)
  have h6 : ¬ p false 2 5 := fun t => c470 h h0 _x4 h1 h5 t h2
  have h7 : ¬ p false 0 5 := fun t => c492 h h0 t h5 h1 h3 h2
  have h8 : p true 2 5 := Classical.byContradiction (fun t => c14 h h6 t)
  have h9 : p true 0 5 := Classical.byContradiction (fun t => c5 h h7 t)
  have h10 : ¬ p true 2 3 := fun t => c729 h h9 _x25 _x41 _x39 t h8
  have h11 : ¬ p true 1 6 := fun t => c597 h h9 _x25 _x37 _x29 t _x42
  exact c1195 h _x22 _x30 h4 h11 _x23 h10 _x34 _x36
theorem c2171 (_x31 : ¬ p true 1 5) (_x32 : ¬ p true 1 6) (_x28 : ¬ p true 1 2) (_x34 : p true 2 4) (_x25 : p true 0 4) (_x4 : p false 0 4) (_x27 : ¬ p true 0 6) (_x23 : ¬ p true 0 2) (_x30 : ¬ p true 1 4) (_x15 : p false 2 6) (_x39 : p true 3 6) (_x42 : p true 5 6) : False := by
  have h0 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h2 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h3 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h4 : ¬ p false 2 5 := fun t => c470 h h1 _x4 h2 h3 t _x15
  have h5 : p true 2 5 := Classical.byContradiction (fun t => c14 h h4 t)
  have h6 : ¬ p true 0 3 := fun t => c705 h _x25 t _x39 _x42 h5 _x34
  have h7 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h6)
  have h8 : p true 0 5 := Classical.byContradiction (fun t => c898 h _x23 h6 t _x27 _x28 _x30 _x31 _x32)
  have h9 : ¬ p false 2 3 := fun t => c240 h _x4 h7 t _x15 h0 h2
  have h10 : ¬ p true 2 3 := fun t => c709 h h8 _x25 _x34 t _x39 _x42
  exact c12 h h9 h10
theorem c2172 (_x25 : p true 0 4) (_x27 : ¬ p true 0 6) (_x23 : ¬ p true 0 2) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) (_x38 : p true 3 5) (_x39 : p true 3 6) (_x40 : p true 4 5) (_x41 : p true 4 6) (_x42 : p true 5 6) : False := by
  have h0 : p false 0 4 := Classical.byContradiction (fun t => c2168 h t _x27 _x23 _x30 _x37 _x38 _x39 _x40 _x41 _x42)
  have h1 : p true 1 3 := Classical.byContradiction (fun t => c2155 h t _x30 _x37 _x38 _x39 _x40 _x41 _x42)
  have h2 : ¬ p true 2 6 := fun t => c2098 h t _x37 _x42 _x41 _x38 _x39 _x40
  have h3 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h2)
  have h4 : ¬ p true 0 1 := fun t => c509 h _x25 t h1 _x38 _x42 _x41
  have h5 : p true 2 4 := Classical.byContradiction (fun t => c2170 h t h4 _x25 h0 _x27 _x23 h1 _x30 h2 _x37 _x39 _x40 _x41 _x42)
  have h6 : ¬ p true 1 2 := fun t => c765 h h1 t h5 _x41 _x42 _x38
  have h7 : ¬ p true 1 6 := fun t => c2164 h t h5 _x25 _x27 h1 h2 _x37 _x38 _x40 _x41 _x42
  have h8 : p true 1 5 := Classical.byContradiction (fun t => c2171 h t h7 h6 h5 _x25 h0 _x27 _x23 _x30 h3 _x39 _x42)
  have h9 : ¬ p true 0 3 := fun t => c557 h _x25 t h1 h8 _x42 _x41
  have h10 : ¬ p true 0 5 := fun t => c609 h t _x25 _x41 _x39 h1 h8
  exact c2166 h h5 h10 h9 h8 h4 _x27 h1 h2 _x38 _x39 _x41 _x42
theorem c2173 (_x26 : ¬ p true 0 5) (_x33 : ¬ p true 2 3) (_x35 : ¬ p true 2 5) (_x31 : p true 1 5) (_x28 : ¬ p true 1 2) (_x25 : ¬ p true 0 4) (_x27 : ¬ p true 0 6) (_x36 : ¬ p true 2 6) (_x37 : p true 3 4) (_x41 : p true 4 6) (_x42 : p true 5 6) : False := by
  have h0 : p true 0 3 := Classical.byContradiction (fun t => c939 h t _x25 _x26 _x27 _x28 _x33 _x35 _x36)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c944 h t _x25 _x26 _x27 _x28 _x33 _x35 _x36)
  exact c537 h h0 h1 _x31 _x42 _x41 _x37
theorem c2174 (_x31 : p true 1 5) (_x28 : ¬ p true 1 2) (_x34 : p true 2 4) (_x25 : ¬ p true 0 4) (_x4 : p false 0 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) (_x9 : p false 1 4) (_x36 : ¬ p true 2 6) (_x37 : p true 3 4) (_x39 : p true 3 6) (_x40 : p true 4 5) (_x41 : p true 4 6) (_x42 : p true 5 6) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c7 h t _x28)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h2 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h3 : ¬ p true 2 5 := fun t => c823 h _x31 _x29 _x39 _x41 _x34 t
  have h4 : ¬ p true 2 3 := fun t => c793 h _x31 _x29 t _x34 _x41 _x42
  have h5 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h3)
  have h6 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h4)
  have h7 : ¬ p false 1 5 := fun t => c470 h h1 _x4 _x9 t h5 h2
  have h8 : ¬ p false 5 6 := fun t => c466 h h1 _x4 _x9 h0 h5 t
  have h9 : ¬ p false 1 3 := fun t => c252 h h1 _x4 _x9 t h6 h2
  have h10 : ¬ p false 3 6 := fun t => c250 h h1 _x4 _x9 h0 h6 t
  have h11 : p true 0 5 := Classical.byContradiction (fun t => c2173 h t h4 h3 _x31 _x28 _x25 _x27 _x36 _x37 _x41 _x42)
  have h12 : ¬ p true 0 1 := fun t => c505 h h11 t _x29 _x37 _x41 _x42
  have h13 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h12)
  have h14 : p true 0 3 := Classical.byContradiction (fun t => c954 h h12 t _x25 _x27 _x28 h4 h3 _x36)
  have h15 : ¬ p false 4 5 := fun t => c398 h h1 h13 _x9 t h5 h2
  have h16 : ¬ p false 3 4 := fun t => c170 h h1 h13 _x9 t h6 h2
  have h17 : ¬ p true 1 6 := fun t => c559 h h11 h14 _x29 t _x41 _x40
  have h18 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h17)
  have h19 : ¬ p false 0 5 := fun t => c472 h t _x4 _x9 h18 h2 h5
  have h20 : ¬ p false 0 3 := fun t => c240 h _x4 t h6 h2 h18 _x9
  exact c1674 h h20 h9 h16 h10 h19 h7 h15 h8
theorem c2175 (_x34 : p true 2 4) (_x27 : ¬ p true 0 6) (_x23 : ¬ p true 0 2) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) (_x38 : p true 3 5) (_x39 : p true 3 6) (_x40 : p true 4 5) (_x41 : p true 4 6) (_x42 : p true 5 6) : False := by
  have h0 : ¬ p true 0 4 := fun t => c2172 h t _x27 _x23 _x30 _x37 _x38 _x39 _x40 _x41 _x42
  have h1 : p false 0 4 := Classical.byContradiction (fun t => c2168 h t _x27 _x23 _x30 _x37 _x38 _x39 _x40 _x41 _x42)
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h3 : p true 1 3 := Classical.byContradiction (fun t => c2155 h t _x30 _x37 _x38 _x39 _x40 _x41 _x42)
  have h4 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h5 : ¬ p true 2 6 := fun t => c2098 h t _x37 _x42 _x41 _x38 _x39 _x40
  have h6 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h5)
  have h7 : ¬ p true 1 2 := fun t => c765 h h3 t _x34 _x41 _x42 _x38
  have h8 : ¬ p true 1 5 := fun t => c2174 h t h7 _x34 h0 h1 _x27 h3 h4 h5 _x37 _x39 _x40 _x41 _x42
  have h9 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h8)
  have h10 : ¬ p false 2 5 := fun t => c470 h h2 h1 h4 h9 t h6
  have h11 : p true 2 5 := Classical.byContradiction (fun t => c14 h h10 t)
  have h12 : ¬ p true 1 6 := fun t => c803 h t h3 _x37 _x34 h11 _x42
  have h13 : p true 0 5 := Classical.byContradiction (fun t => c893 h _x23 h0 t _x27 h7 _x30 h8 h12)
  have h14 : p true 0 3 := Classical.byContradiction (fun t => c903 h _x23 t h0 _x27 h7 _x30 h8 h12)
  exact c703 h h13 h14 _x39 _x41 _x34 h11
theorem c2176 (_x12 : p false 2 3) (_x3 : ¬ p false 0 3) (_x11 : p false 1 6) (_x19 : ¬ p false 4 5) (_x7 : p false 1 2) (_x5 : ¬ p false 0 5) (_x14 : ¬ p false 2 5) (_x21 : ¬ p false 5 6) (_x4 : p false 0 4) (_x6 : p false 0 6) (_x2 : p false 0 2) (_x9 : p false 1 4) (_x15 : p false 2 6) : False := by
  have h0 : ¬ p false 1 3 := fun t => c252 h _x6 _x4 _x9 t _x12 _x15
  have h1 : ¬ p false 3 6 := fun t => c250 h _x6 _x4 _x9 _x7 _x12 t
  have h2 : ¬ p false 3 4 := fun t => c206 h _x6 _x2 _x12 t _x9 _x11
  exact c1673 h _x3 h0 h2 h1 _x5 _x14 _x19 _x21
theorem c2177 (_x8 : ¬ p false 1 3) (_x12 : ¬ p false 2 3) (_x3 : ¬ p false 0 3) (_x19 : ¬ p false 4 5) (_x7 : p false 1 2) (_x5 : ¬ p false 0 5) (_x14 : ¬ p false 2 5) (_x21 : ¬ p false 5 6) (_x6 : p false 0 6) (_x2 : p false 0 2) (_x9 : p false 1 4) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c1683 h _x3 _x8 _x12 t _x5 _x14 _x19 _x21)
  have h1 : p false 3 6 := Classical.byContradiction (fun t => c1678 h _x3 _x8 _x12 t _x5 _x14 _x19 _x21)
  exact c194 h _x6 _x2 _x7 _x9 h0 h1
theorem c2178 (_x3 : ¬ p false 0 3) (_x11 : p false 1 6) (_x19 : ¬ p false 4 5) (_x1 : p false 0 1) (_x7 : p false 1 2) (_x5 : ¬ p false 0 5) (_x14 : ¬ p false 2 5) (_x21 : ¬ p false 5 6) (_x13 : p false 2 4) (_x4 : p false 0 4) (_x6 : p false 0 6) (_x2 : p false 0 2) (_x9 : p false 1 4) (_x15 : p false 2 6) : False := by
  have h0 : ¬ p false 2 3 := fun t => c2176 h t _x3 _x11 _x19 _x7 _x5 _x14 _x21 _x4 _x6 _x2 _x9 _x15
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c2177 h t h0 _x3 _x19 _x7 _x5 _x14 _x21 _x6 _x2 _x9)
  have h2 : ¬ p false 3 6 := fun t => c254 h _x6 _x4 _x13 _x7 h1 t
  have h3 : ¬ p false 3 4 := fun t => c158 h _x6 _x1 h1 t _x13 _x15
  exact c1668 h _x3 h0 h3 h2 _x5 _x14 _x19 _x21
theorem c2179 (_x11 : p false 1 6) (_x19 : ¬ p false 4 5) (_x15 : p false 2 6) (_x1 : p false 0 1) (_x7 : p false 1 2) (_x5 : ¬ p false 0 5) (_x14 : ¬ p false 2 5) (_x21 : ¬ p false 5 6) (_x13 : p false 2 4) (_x4 : p false 0 4) (_x6 : p false 0 6) (_x2 : p false 0 2) (_x9 : p false 1 4) : False := by
  have h0 : p false 0 3 := Classical.byContradiction (fun t => c2178 h t _x11 _x19 _x1 _x7 _x5 _x14 _x21 _x13 _x4 _x6 _x2 _x9 _x15)
  have h1 : ¬ p false 3 4 := fun t => c242 h _x6 h0 t _x9 _x7 _x15
  have h2 : ¬ p false 3 6 := fun t => c248 h _x4 h0 t _x15 _x7 _x9
  have h3 : ¬ p false 2 3 := fun t => c240 h _x4 h0 t _x15 _x11 _x9
  have h4 : ¬ p false 1 3 := fun t => c230 h _x6 h0 t _x9 _x13 _x15
  exact c1663 h h4 h3 h1 h2 _x5 _x14 _x19 _x21
theorem c2180 (_x10 : p false 1 5) (_x34 : ¬ p true 2 4) (_x25 : ¬ p true 0 4) (_x4 : p false 0 4) (_x27 : ¬ p true 0 6) (_x2 : p false 0 2) (_x29 : p true 1 3) (_x9 : p false 1 4) (_x36 : ¬ p true 2 6) (_x37 : p true 3 4) (_x40 : p true 4 5) (_x41 : p true 4 6) (_x42 : p true 5 6) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h2 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h3 : ¬ p false 5 6 := fun t => c464 h _x4 _x2 h2 t _x10 _x9
  have h4 : ¬ p false 2 5 := fun t => c470 h h1 _x4 _x9 _x10 t h2
  have h5 : ¬ p false 0 5 := fun t => c492 h h1 t _x10 _x9 h0 h2
  have h6 : p true 2 5 := Classical.byContradiction (fun t => c14 h h4 t)
  have h7 : p true 0 5 := Classical.byContradiction (fun t => c5 h h5 t)
  have h8 : ¬ p true 1 2 := fun t => c777 h _x29 t h6 _x42 _x41 _x37
  have h9 : ¬ p true 0 1 := fun t => c505 h h7 t _x29 _x37 _x41 _x42
  have h10 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h8)
  have h11 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h9)
  have h12 : ¬ p false 4 5 := fun t => c482 h h1 _x4 t _x10 h10 h2
  have h13 : ¬ p false 1 6 := fun t => c2179 h t h12 h2 h11 h10 h5 h4 h3 h0 _x4 h1 _x2 _x9
  have h14 : p true 1 6 := Classical.byContradiction (fun t => c11 h h13 t)
  have h15 : ¬ p true 0 3 := fun t => c559 h h7 t _x29 h14 _x41 _x40
  have h16 : ¬ p true 2 3 := fun t => c795 h h14 _x29 t h6 _x40 _x41
  exact c955 h h9 h15 _x25 _x27 h8 h16 _x34 _x36
theorem c2181 (_x26 : p true 0 5) (_x33 : ¬ p true 2 3) (_x32 : p true 1 6) (_x28 : ¬ p true 1 2) (_x34 : ¬ p true 2 4) (_x25 : ¬ p true 0 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) (_x36 : ¬ p true 2 6) (_x37 : p true 3 4) (_x40 : p true 4 5) (_x41 : p true 4 6) (_x42 : p true 5 6) : False := by
  have h0 : ¬ p true 0 1 := fun t => c505 h _x26 t _x29 _x37 _x41 _x42
  have h1 : ¬ p true 0 3 := fun t => c559 h _x26 t _x29 _x32 _x41 _x40
  exact c955 h h0 h1 _x25 _x27 _x28 _x33 _x34 _x36
theorem c2182 (_x32 : p true 1 6) (_x35 : p true 2 5) (_x28 : ¬ p true 1 2) (_x31 : p true 1 5) (_x34 : ¬ p true 2 4) (_x25 : ¬ p true 0 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) (_x36 : ¬ p true 2 6) (_x37 : p true 3 4) (_x40 : p true 4 5) (_x41 : p true 4 6) (_x42 : p true 5 6) : False := by
  have h0 : ¬ p true 2 3 := fun t => c851 h _x32 _x31 _x35 t _x37 _x41
  have h1 : ¬ p true 0 5 := fun t => c2181 h t h0 _x32 _x28 _x34 _x25 _x27 _x29 _x36 _x37 _x40 _x41 _x42
  have h2 : p true 0 3 := Classical.byContradiction (fun t => c940 h t _x25 h1 _x27 _x28 h0 _x34 _x36)
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c945 h t _x25 h1 _x27 _x28 h0 _x34 _x36)
  exact c537 h h2 h3 _x31 _x42 _x41 _x37
theorem c2183 (_x22 : p true 0 1) (_x11 : p false 1 6) (_x14 : ¬ p false 2 5) (_x7 : p false 1 2) (_x10 : ¬ p false 1 5) (_x13 : p false 2 4) (_x4 : p false 0 4) (_x6 : p false 0 6) (_x2 : p false 0 2) (_x29 : p true 1 3) (_x9 : p false 1 4) (_x15 : p false 2 6) (_x39 : p true 3 6) (_x40 : p true 4 5) (_x41 : p true 4 6) : False := by
  have h0 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h1 : ¬ p true 0 5 := fun t => c511 h t _x22 _x29 _x39 _x41 _x40
  have h2 : ¬ p true 0 3 := fun t => c533 h t _x22 h0 _x40 _x41 _x39
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h1)
  have h4 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h2)
  have h5 : ¬ p false 5 6 := fun t => c444 h h3 _x2 _x13 _x9 _x11 t
  have h6 : ¬ p false 4 5 := fun t => c498 h _x6 h3 t _x9 _x7 _x15
  have h7 : ¬ p false 3 4 := fun t => c242 h _x6 h4 t _x9 _x7 _x15
  have h8 : ¬ p false 3 6 := fun t => c248 h _x4 h4 t _x15 _x7 _x9
  have h9 : ¬ p false 2 3 := fun t => c240 h _x4 h4 t _x15 _x11 _x9
  have h10 : ¬ p false 1 3 := fun t => c230 h _x6 h4 t _x9 _x13 _x15
  exact c1662 h h10 h9 h7 h8 _x10 _x14 h6 h5
theorem c2184 (_x3 : p false 0 3) (_x19 : ¬ p false 4 5) (_x21 : ¬ p false 5 6) (_x11 : p false 1 6) (_x14 : ¬ p false 2 5) (_x7 : p false 1 2) (_x10 : ¬ p false 1 5) (_x13 : p false 2 4) (_x4 : p false 0 4) (_x6 : p false 0 6) (_x9 : p false 1 4) (_x15 : p false 2 6) : False := by
  have h0 : ¬ p false 3 4 := fun t => c242 h _x6 _x3 t _x9 _x7 _x15
  have h1 : ¬ p false 3 6 := fun t => c248 h _x4 _x3 t _x15 _x7 _x9
  have h2 : ¬ p false 2 3 := fun t => c240 h _x4 _x3 t _x15 _x11 _x9
  have h3 : ¬ p false 1 3 := fun t => c230 h _x6 _x3 t _x9 _x13 _x15
  exact c1662 h h3 h2 h0 h1 _x10 _x14 _x19 _x21
theorem c2185 (_x8 : ¬ p false 1 3) (_x12 : ¬ p false 2 3) (_x3 : ¬ p false 0 3) (_x19 : ¬ p false 4 5) (_x21 : ¬ p false 5 6) (_x11 : p false 1 6) (_x14 : ¬ p false 2 5) (_x7 : p false 1 2) (_x10 : ¬ p false 1 5) (_x4 : p false 0 4) (_x2 : p false 0 2) : False := by
  have h0 : p false 3 6 := Classical.byContradiction (fun t => c1677 h _x3 _x8 _x12 t _x10 _x14 _x19 _x21)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c1682 h _x3 _x8 _x12 t _x10 _x14 _x19 _x21)
  exact c198 h _x4 _x2 _x7 _x11 h0 h1
theorem c2186 (_x12 : ¬ p false 2 3) (_x5 : p false 0 5) (_x1 : p false 0 1) (_x11 : p false 1 6) (_x14 : ¬ p false 2 5) (_x7 : p false 1 2) (_x10 : ¬ p false 1 5) (_x13 : p false 2 4) (_x4 : p false 0 4) (_x6 : p false 0 6) (_x2 : p false 0 2) (_x9 : p false 1 4) (_x15 : p false 2 6) : False := by
  have h0 : ¬ p false 5 6 := fun t => c444 h _x5 _x2 _x13 _x9 _x11 t
  have h1 : ¬ p false 4 5 := fun t => c498 h _x6 _x5 t _x9 _x7 _x15
  have h2 : ¬ p false 0 3 := fun t => c2184 h t h1 h0 _x11 _x14 _x7 _x10 _x13 _x4 _x6 _x9 _x15
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c2185 h t _x12 h2 h1 h0 _x11 _x14 _x7 _x10 _x4 _x2)
  have h4 : ¬ p false 3 6 := fun t => c254 h _x6 _x4 _x13 _x7 h3 t
  have h5 : ¬ p false 3 4 := fun t => c158 h _x6 _x1 h3 t _x13 _x15
  exact c2115 h _x12 _x4 _x15 h5 _x1 _x11 h4 h2 _x13 _x6 _x2 _x7 _x9
theorem c2187 (_x5 : p false 0 5) (_x1 : p false 0 1) (_x11 : p false 1 6) (_x14 : ¬ p false 2 5) (_x7 : p false 1 2) (_x10 : ¬ p false 1 5) (_x13 : p false 2 4) (_x4 : p false 0 4) (_x6 : p false 0 6) (_x2 : p false 0 2) (_x9 : p false 1 4) (_x15 : p false 2 6) : False := by
  have h0 : ¬ p false 5 6 := fun t => c444 h _x5 _x2 _x13 _x9 _x11 t
  have h1 : ¬ p false 4 5 := fun t => c498 h _x6 _x5 t _x9 _x7 _x15
  have h2 : ¬ p false 0 3 := fun t => c2184 h t h1 h0 _x11 _x14 _x7 _x10 _x13 _x4 _x6 _x9 _x15
  have h3 : p false 2 3 := Classical.byContradiction (fun t => c2186 h t _x5 _x1 _x11 _x14 _x7 _x10 _x13 _x4 _x6 _x2 _x9 _x15)
  have h4 : ¬ p false 1 3 := fun t => c252 h _x6 _x4 _x9 t h3 _x15
  have h5 : ¬ p false 3 6 := fun t => c250 h _x6 _x4 _x9 _x7 h3 t
  have h6 : ¬ p false 3 4 := fun t => c206 h _x6 _x2 h3 t _x9 _x11
  exact c1672 h h2 h4 h6 h5 _x10 _x14 h1 h0
theorem c2188 (_x12 : p false 2 3) (_x3 : ¬ p false 0 3) (_x21 : ¬ p false 5 6) (_x5 : ¬ p false 0 5) (_x11 : p false 1 6) (_x14 : ¬ p false 2 5) (_x7 : p false 1 2) (_x10 : ¬ p false 1 5) (_x4 : p false 0 4) (_x6 : p false 0 6) (_x2 : p false 0 2) (_x9 : p false 1 4) (_x15 : p false 2 6) : False := by
  have h0 : ¬ p false 1 3 := fun t => c252 h _x6 _x4 _x9 t _x12 _x15
  have h1 : ¬ p false 3 6 := fun t => c250 h _x6 _x4 _x9 _x7 _x12 t
  have h2 : ¬ p false 3 4 := fun t => c206 h _x6 _x2 _x12 t _x9 _x11
  exact c1675 h _x3 h0 h2 h1 _x5 _x10 _x14 _x21
theorem c2189 (_x8 : ¬ p false 1 3) (_x12 : ¬ p false 2 3) (_x3 : ¬ p false 0 3) (_x21 : ¬ p false 5 6) (_x5 : ¬ p false 0 5) (_x14 : ¬ p false 2 5) (_x7 : p false 1 2) (_x10 : ¬ p false 1 5) (_x6 : p false 0 6) (_x2 : p false 0 2) (_x9 : p false 1 4) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c1685 h _x3 _x8 _x12 t _x5 _x10 _x14 _x21)
  have h1 : p false 3 6 := Classical.byContradiction (fun t => c1680 h _x3 _x8 _x12 t _x5 _x10 _x14 _x21)
  exact c194 h _x6 _x2 _x7 _x9 h0 h1
theorem c2190 (_x3 : ¬ p false 0 3) (_x21 : ¬ p false 5 6) (_x1 : p false 0 1) (_x11 : p false 1 6) (_x14 : ¬ p false 2 5) (_x7 : p false 1 2) (_x10 : ¬ p false 1 5) (_x13 : p false 2 4) (_x4 : p false 0 4) (_x6 : p false 0 6) (_x2 : p false 0 2) (_x9 : p false 1 4) (_x15 : p false 2 6) : False := by
  have h0 : ¬ p false 0 5 := fun t => c2187 h t _x1 _x11 _x14 _x7 _x10 _x13 _x4 _x6 _x2 _x9 _x15
  have h1 : ¬ p false 2 3 := fun t => c2188 h t _x3 _x21 h0 _x11 _x14 _x7 _x10 _x4 _x6 _x2 _x9 _x15
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c2189 h t h1 _x3 _x21 h0 _x14 _x7 _x10 _x6 _x2 _x9)
  have h3 : ¬ p false 3 6 := fun t => c254 h _x6 _x4 _x13 _x7 h2 t
  have h4 : ¬ p false 3 4 := fun t => c158 h _x6 _x1 h2 t _x13 _x15
  exact c1670 h _x3 h1 h4 h3 h0 _x10 _x14 _x21
theorem c2191 (_x21 : ¬ p false 5 6) (_x1 : p false 0 1) (_x11 : p false 1 6) (_x14 : ¬ p false 2 5) (_x7 : p false 1 2) (_x10 : ¬ p false 1 5) (_x13 : p false 2 4) (_x4 : p false 0 4) (_x6 : p false 0 6) (_x2 : p false 0 2) (_x9 : p false 1 4) (_x15 : p false 2 6) : False := by
  have h0 : ¬ p false 0 5 := fun t => c2187 h t _x1 _x11 _x14 _x7 _x10 _x13 _x4 _x6 _x2 _x9 _x15
  have h1 : p false 0 3 := Classical.byContradiction (fun t => c2190 h t _x21 _x1 _x11 _x14 _x7 _x10 _x13 _x4 _x6 _x2 _x9 _x15)
  have h2 : ¬ p false 3 4 := fun t => c242 h _x6 h1 t _x9 _x7 _x15
  have h3 : ¬ p false 3 6 := fun t => c248 h _x4 h1 t _x15 _x7 _x9
  have h4 : ¬ p false 2 3 := fun t => c240 h _x4 h1 t _x15 _x11 _x9
  have h5 : ¬ p false 1 3 := fun t => c230 h _x6 h1 t _x9 _x13 _x15
  exact c1665 h h5 h4 h2 h3 h0 _x10 _x14 _x21
theorem c2192 (_x3 : p false 0 3) (_x19 : ¬ p false 4 5) (_x5 : ¬ p false 0 5) (_x11 : p false 1 6) (_x14 : ¬ p false 2 5) (_x7 : p false 1 2) (_x10 : ¬ p false 1 5) (_x13 : p false 2 4) (_x4 : p false 0 4) (_x6 : p false 0 6) (_x9 : p false 1 4) (_x15 : p false 2 6) : False := by
  have h0 : ¬ p false 3 4 := fun t => c242 h _x6 _x3 t _x9 _x7 _x15
  have h1 : ¬ p false 3 6 := fun t => c248 h _x4 _x3 t _x15 _x7 _x9
  have h2 : ¬ p false 2 3 := fun t => c240 h _x4 _x3 t _x15 _x11 _x9
  have h3 : ¬ p false 1 3 := fun t => c230 h _x6 _x3 t _x9 _x13 _x15
  exact c1666 h h3 h2 h0 h1 _x5 _x10 _x14 _x19
theorem c2193 (_x8 : ¬ p false 1 3) (_x12 : ¬ p false 2 3) (_x3 : ¬ p false 0 3) (_x19 : ¬ p false 4 5) (_x5 : ¬ p false 0 5) (_x14 : ¬ p false 2 5) (_x7 : p false 1 2) (_x10 : ¬ p false 1 5) (_x6 : p false 0 6) (_x2 : p false 0 2) (_x9 : p false 1 4) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c1686 h _x3 _x8 _x12 t _x5 _x10 _x14 _x19)
  have h1 : p false 3 6 := Classical.byContradiction (fun t => c1681 h _x3 _x8 _x12 t _x5 _x10 _x14 _x19)
  exact c194 h _x6 _x2 _x7 _x9 h0 h1
theorem c2194 (_x12 : ¬ p false 2 3) (_x1 : p false 0 1) (_x11 : p false 1 6) (_x14 : ¬ p false 2 5) (_x7 : p false 1 2) (_x10 : ¬ p false 1 5) (_x13 : p false 2 4) (_x4 : p false 0 4) (_x6 : p false 0 6) (_x2 : p false 0 2) (_x9 : p false 1 4) (_x15 : p false 2 6) : False := by
  have h0 : ¬ p false 0 5 := fun t => c2187 h t _x1 _x11 _x14 _x7 _x10 _x13 _x4 _x6 _x2 _x9 _x15
  have h1 : p false 5 6 := Classical.byContradiction (fun t => c2191 h t _x1 _x11 _x14 _x7 _x10 _x13 _x4 _x6 _x2 _x9 _x15)
  have h2 : ¬ p false 4 5 := fun t => c430 h _x6 _x2 _x7 _x9 t h1
  have h3 : ¬ p false 0 3 := fun t => c2192 h t h2 h0 _x11 _x14 _x7 _x10 _x13 _x4 _x6 _x9 _x15
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c2193 h t _x12 h3 h2 h0 _x14 _x7 _x10 _x6 _x2 _x9)
  have h5 : ¬ p false 3 6 := fun t => c254 h _x6 _x4 _x13 _x7 h4 t
  have h6 : ¬ p false 3 4 := fun t => c158 h _x6 _x1 h4 t _x13 _x15
  exact c2115 h _x12 _x4 _x15 h6 _x1 _x11 h5 h3 _x13 _x6 _x2 _x7 _x9
theorem c2195 (_x1 : p false 0 1) (_x11 : p false 1 6) (_x15 : p false 2 6) (_x14 : ¬ p false 2 5) (_x7 : p false 1 2) (_x10 : ¬ p false 1 5) (_x13 : p false 2 4) (_x4 : p false 0 4) (_x6 : p false 0 6) (_x2 : p false 0 2) (_x9 : p false 1 4) : False := by
  have h0 : ¬ p false 0 5 := fun t => c2187 h t _x1 _x11 _x14 _x7 _x10 _x13 _x4 _x6 _x2 _x9 _x15
  have h1 : p false 5 6 := Classical.byContradiction (fun t => c2191 h t _x1 _x11 _x14 _x7 _x10 _x13 _x4 _x6 _x2 _x9 _x15)
  have h2 : ¬ p false 4 5 := fun t => c430 h _x6 _x2 _x7 _x9 t h1
  have h3 : ¬ p false 0 3 := fun t => c2192 h t h2 h0 _x11 _x14 _x7 _x10 _x13 _x4 _x6 _x9 _x15
  have h4 : p false 2 3 := Classical.byContradiction (fun t => c2194 h t _x1 _x11 _x14 _x7 _x10 _x13 _x4 _x6 _x2 _x9 _x15)
  have h5 : ¬ p false 1 3 := fun t => c252 h _x6 _x4 _x9 t h4 _x15
  have h6 : ¬ p false 3 6 := fun t => c250 h _x6 _x4 _x9 _x7 h4 t
  have h7 : ¬ p false 3 4 := fun t => c206 h _x6 _x2 h4 t _x9 _x11
  exact c1676 h h3 h5 h7 h6 h0 _x10 _x14 h2
theorem c2196 (_x11 : p false 1 6) (_x14 : ¬ p false 2 5) (_x41 : p true 4 6) (_x7 : p false 1 2) (_x10 : ¬ p false 1 5) (_x13 : p false 2 4) (_x4 : p false 0 4) (_x6 : p false 0 6) (_x2 : p false 0 2) (_x29 : p true 1 3) (_x9 : p false 1 4) (_x15 : p false 2 6) (_x39 : p true 3 6) (_x40 : p true 4 5) : False := by
  have h0 : ¬ p true 0 1 := fun t => c2183 h t _x11 _x14 _x7 _x10 _x13 _x4 _x6 _x2 _x29 _x9 _x15 _x39 _x40 _x41
  have h1 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h0)
  exact c2195 h h1 _x11 _x15 _x14 _x7 _x10 _x13 _x4 _x6 _x2 _x9
theorem c2197 (_x14 : ¬ p false 2 5) (_x28 : ¬ p true 1 2) (_x34 : ¬ p true 2 4) (_x25 : ¬ p true 0 4) (_x4 : p false 0 4) (_x27 : ¬ p true 0 6) (_x2 : p false 0 2) (_x29 : p true 1 3) (_x9 : p false 1 4) (_x36 : ¬ p true 2 6) (_x37 : p true 3 4) (_x39 : p true 3 6) (_x40 : p true 4 5) (_x41 : p true 4 6) (_x42 : p true 5 6) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c7 h t _x28)
  have h1 : ¬ p false 1 5 := fun t => c2180 h t _x34 _x25 _x4 _x27 _x2 _x29 _x9 _x36 _x37 _x40 _x41 _x42
  have h2 : p true 1 5 := Classical.byContradiction (fun t => c10 h h1 t)
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h5 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h6 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h7 : ¬ p true 1 6 := fun t => c2182 h t h6 _x28 h2 _x34 _x25 _x27 _x29 _x36 _x37 _x40 _x41 _x42
  have h8 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h7)
  exact c2196 h h8 _x14 _x41 h0 h1 h3 _x4 h4 _x2 _x29 _x9 h5 _x39 _x40
theorem c2198 (_x8 : ¬ p false 1 3) (_x3 : ¬ p false 0 3) (_x12 : ¬ p false 2 3) (_x19 : ¬ p false 4 5) (_x5 : ¬ p false 0 5) (_x21 : ¬ p false 5 6) (_x7 : p false 1 2) (_x10 : ¬ p false 1 5) (_x6 : p false 0 6) (_x2 : p false 0 2) (_x9 : p false 1 4) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c1684 h _x3 _x8 _x12 t _x5 _x10 _x19 _x21)
  have h1 : p false 3 6 := Classical.byContradiction (fun t => c1679 h _x3 _x8 _x12 t _x5 _x10 _x19 _x21)
  exact c194 h _x6 _x2 _x7 _x9 h0 h1
theorem c2199 (_x3 : ¬ p false 0 3) (_x1 : p false 0 1) (_x12 : ¬ p false 2 3) (_x19 : ¬ p false 4 5) (_x5 : ¬ p false 0 5) (_x11 : p false 1 6) (_x21 : ¬ p false 5 6) (_x7 : p false 1 2) (_x10 : ¬ p false 1 5) (_x13 : p false 2 4) (_x4 : p false 0 4) (_x6 : p false 0 6) (_x2 : p false 0 2) (_x9 : p false 1 4) (_x15 : p false 2 6) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c2198 h t _x3 _x12 _x19 _x5 _x21 _x7 _x10 _x6 _x2 _x9)
  have h1 : ¬ p false 3 6 := fun t => c254 h _x6 _x4 _x13 _x7 h0 t
  have h2 : ¬ p false 3 4 := fun t => c158 h _x6 _x1 h0 t _x13 _x15
  exact c2115 h _x12 _x4 _x15 h2 _x1 _x11 h1 _x3 _x13 _x6 _x2 _x7 _x9
theorem c2200 (_x1 : p false 0 1) (_x12 : ¬ p false 2 3) (_x15 : p false 2 6) (_x19 : ¬ p false 4 5) (_x5 : ¬ p false 0 5) (_x11 : p false 1 6) (_x21 : ¬ p false 5 6) (_x7 : p false 1 2) (_x10 : ¬ p false 1 5) (_x13 : p false 2 4) (_x4 : p false 0 4) (_x6 : p false 0 6) (_x2 : p false 0 2) (_x9 : p false 1 4) : False := by
  have h0 : p false 0 3 := Classical.byContradiction (fun t => c2199 h t _x1 _x12 _x19 _x5 _x11 _x21 _x7 _x10 _x13 _x4 _x6 _x2 _x9 _x15)
  have h1 : ¬ p false 3 4 := fun t => c242 h _x6 h0 t _x9 _x7 _x15
  have h2 : ¬ p false 3 6 := fun t => c248 h _x4 h0 t _x15 _x7 _x9
  have h3 : ¬ p false 1 3 := fun t => c230 h _x6 h0 t _x9 _x13 _x15
  exact c1664 h h3 _x12 h1 h2 _x5 _x10 _x19 _x21
theorem c2201 (_x11 : p false 1 6) (_x14 : p false 2 5) (_x7 : p false 1 2) (_x10 : ¬ p false 1 5) (_x13 : p false 2 4) (_x4 : p false 0 4) (_x6 : p false 0 6) (_x2 : p false 0 2) (_x29 : p true 1 3) (_x9 : p false 1 4) (_x15 : p false 2 6) (_x37 : p true 3 4) (_x41 : p true 4 6) (_x42 : p true 5 6) : False := by
  have h0 : ¬ p false 5 6 := fun t => c466 h _x6 _x4 _x9 _x7 _x14 t
  have h1 : ¬ p false 0 5 := fun t => c472 h t _x4 _x9 _x11 _x15 _x14
  have h2 : ¬ p false 4 5 := fun t => c454 h _x6 _x2 _x14 t _x9 _x11
  have h3 : ¬ p false 2 3 := fun t => c2042 h _x6 t _x13 _x2 _x11 _x9 _x4 _x14
  have h4 : p true 0 5 := Classical.byContradiction (fun t => c5 h h1 t)
  have h5 : ¬ p true 0 1 := fun t => c505 h h4 t _x29 _x37 _x41 _x42
  have h6 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h5)
  exact c2200 h h6 h3 _x15 h2 h1 _x11 h0 _x7 _x10 _x13 _x4 _x6 _x2 _x9
theorem c2202 (_x26 : p true 0 5) (_x35 : ¬ p true 2 5) (_x32 : p true 1 6) (_x28 : ¬ p true 1 2) (_x34 : ¬ p true 2 4) (_x25 : ¬ p true 0 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) (_x36 : ¬ p true 2 6) (_x37 : p true 3 4) (_x40 : p true 4 5) (_x41 : p true 4 6) (_x42 : p true 5 6) : False := by
  have h0 : ¬ p true 0 1 := fun t => c505 h _x26 t _x29 _x37 _x41 _x42
  have h1 : ¬ p true 0 3 := fun t => c559 h _x26 t _x29 _x32 _x41 _x40
  exact c953 h h0 h1 _x25 _x27 _x28 _x34 _x35 _x36
theorem c2203 (_x32 : p true 1 6) (_x28 : ¬ p true 1 2) (_x42 : p true 5 6) (_x31 : p true 1 5) (_x34 : ¬ p true 2 4) (_x25 : ¬ p true 0 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) (_x36 : ¬ p true 2 6) (_x37 : p true 3 4) (_x40 : p true 4 5) (_x41 : p true 4 6) : False := by
  have h0 : ¬ p true 2 5 := fun t => c2182 h _x32 t _x28 _x31 _x34 _x25 _x27 _x29 _x36 _x37 _x40 _x41 _x42
  have h1 : ¬ p true 0 5 := fun t => c2202 h t h0 _x32 _x28 _x34 _x25 _x27 _x29 _x36 _x37 _x40 _x41 _x42
  have h2 : p true 0 3 := Classical.byContradiction (fun t => c938 h t _x25 h1 _x27 _x28 _x34 h0 _x36)
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c943 h t _x25 h1 _x27 _x28 _x34 h0 _x36)
  exact c537 h h2 h3 _x31 _x42 _x41 _x37
theorem c2204 (_x28 : ¬ p true 1 2) (_x34 : ¬ p true 2 4) (_x25 : ¬ p true 0 4) (_x4 : p false 0 4) (_x27 : ¬ p true 0 6) (_x2 : p false 0 2) (_x29 : p true 1 3) (_x9 : p false 1 4) (_x36 : ¬ p true 2 6) (_x37 : p true 3 4) (_x39 : p true 3 6) (_x40 : p true 4 5) (_x41 : p true 4 6) (_x42 : p true 5 6) : False := by
  have h0 : ¬ p false 1 5 := fun t => c2180 h t _x34 _x25 _x4 _x27 _x2 _x29 _x9 _x36 _x37 _x40 _x41 _x42
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c10 h h0 t)
  have h2 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h4 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h5 : p false 1 2 := Classical.byContradiction (fun t => c7 h t _x28)
  have h6 : p false 2 5 := Classical.byContradiction (fun t => c2197 h t _x28 _x34 _x25 _x4 _x27 _x2 _x29 _x9 _x36 _x37 _x39 _x40 _x41 _x42)
  have h7 : ¬ p false 1 6 := fun t => c2201 h t h6 h5 h0 h2 _x4 h3 _x2 _x29 _x9 h4 _x37 _x41 _x42
  have h8 : p true 1 6 := Classical.byContradiction (fun t => c11 h h7 t)
  exact c2203 h h8 _x28 _x42 h1 _x34 _x25 _x27 _x29 _x36 _x37 _x40 _x41
theorem c2205 (_x22 : p true 0 1) (_x33 : ¬ p true 2 3) (_x35 : ¬ p true 2 5) (_x31 : p true 1 5) (_x34 : ¬ p true 2 4) (_x25 : ¬ p true 0 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) (_x36 : ¬ p true 2 6) (_x39 : p true 3 6) (_x40 : p true 4 5) (_x41 : p true 4 6) : False := by
  have h0 : ¬ p true 0 5 := fun t => c511 h t _x22 _x29 _x39 _x41 _x40
  have h1 : ¬ p true 0 3 := fun t => c533 h t _x22 _x31 _x40 _x41 _x39
  exact c937 h h1 _x25 h0 _x27 _x33 _x34 _x35 _x36
theorem c2206 (_x27 : ¬ p true 0 6) (_x23 : ¬ p true 0 2) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) (_x38 : p true 3 5) (_x39 : p true 3 6) (_x40 : p true 4 5) (_x41 : p true 4 6) (_x42 : p true 5 6) : False := by
  have h0 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h1 : p true 1 3 := Classical.byContradiction (fun t => c2155 h t _x30 _x37 _x38 _x39 _x40 _x41 _x42)
  have h2 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h3 : ¬ p true 2 6 := fun t => c2098 h t _x37 _x42 _x41 _x38 _x39 _x40
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h5 : p false 0 4 := Classical.byContradiction (fun t => c2168 h t _x27 _x23 _x30 _x37 _x38 _x39 _x40 _x41 _x42)
  have h6 : ¬ p true 0 4 := fun t => c2172 h t _x27 _x23 _x30 _x37 _x38 _x39 _x40 _x41 _x42
  have h7 : ¬ p true 2 4 := fun t => c2175 h t _x27 _x23 _x30 _x37 _x38 _x39 _x40 _x41 _x42
  have h8 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h7)
  have h9 : ¬ p false 1 5 := fun t => c2180 h t h7 h6 h5 _x27 h0 h1 h2 h3 _x37 _x40 _x41 _x42
  have h10 : p true 1 5 := Classical.byContradiction (fun t => c10 h h9 t)
  have h11 : p true 1 2 := Classical.byContradiction (fun t => c2204 h t h7 h6 h5 _x27 h0 h1 h2 h3 _x37 _x39 _x40 _x41 _x42)
  have h12 : ¬ p true 2 5 := fun t => c773 h h1 h11 t _x40 _x41 _x39
  have h13 : ¬ p true 2 3 := fun t => c751 h h10 h11 t _x39 _x41 _x40
  have h14 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h12)
  have h15 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h13)
  have h16 : ¬ p false 1 6 := fun t => c2042 h h4 h15 h8 h0 t h2 h5 h14
  have h17 : p true 1 6 := Classical.byContradiction (fun t => c11 h h16 t)
  have h18 : ¬ p true 0 1 := fun t => c2205 h t h13 h12 h10 h7 h6 _x27 h1 h3 _x39 _x40 _x41
  have h19 : p true 0 5 := Classical.byContradiction (fun t => c942 h h18 h6 t _x27 h13 h7 h12 h3)
  have h20 : p true 0 3 := Classical.byContradiction (fun t => c952 h h18 t h6 _x27 h13 h7 h12 h3)
  exact c559 h h19 h20 h1 h17 _x41 _x40
theorem c2207 (_x31 : p true 1 5) (_x25 : ¬ p true 0 4) (_x34 : ¬ p true 2 4) (_x28 : p true 1 2) (_x22 : ¬ p true 0 1) (_x27 : p true 0 6) (_x29 : p true 1 3) (_x36 : ¬ p true 2 6) (_x37 : p true 3 4) (_x39 : p true 3 6) (_x40 : p true 4 5) (_x41 : p true 4 6) : False := by
  have h0 : ¬ p true 2 5 := fun t => c773 h _x29 _x28 t _x40 _x41 _x39
  have h1 : ¬ p true 0 5 := fun t => c611 h _x27 t _x31 _x29 _x37 _x41
  have h2 : ¬ p true 0 3 := fun t => c555 h _x27 t _x29 _x31 _x40 _x41
  have h3 : ¬ p true 2 3 := fun t => c751 h _x31 _x28 t _x39 _x41 _x40
  exact c957 h _x22 h2 _x25 h1 h3 _x34 h0 _x36
theorem c2208 (_x25 : ¬ p true 0 4) (_x28 : p true 1 2) (_x27 : p true 0 6) (_x23 : ¬ p true 0 2) (_x29 : p true 1 3) (_x30 : ¬ p true 1 4) (_x36 : ¬ p true 2 6) (_x37 : p true 3 4) (_x39 : p true 3 6) (_x40 : p true 4 5) (_x41 : p true 4 6) (_x42 : p true 5 6) : False := by
  have h0 : ¬ p true 2 4 := fun t => c761 h _x29 _x28 t _x40 _x42 _x39
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h0)
  have h2 : ¬ p true 2 5 := fun t => c773 h _x29 _x28 t _x40 _x41 _x39
  have h3 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h2)
  have h4 : ¬ p true 0 1 := fun t => c503 h _x27 t _x29 _x37 _x40 _x42
  have h5 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h4)
  have h6 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h7 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h8 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h9 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h10 : ¬ p true 1 5 := fun t => c2207 h t _x25 h0 _x28 h4 _x27 _x29 _x36 _x37 _x39 _x40 _x41
  have h11 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h10)
  have h12 : p true 1 6 := Classical.byContradiction (fun t => c1193 h h4 _x30 h10 t _x23 h0 h2 _x36)
  have h13 : ¬ p false 5 6 := fun t => c464 h h9 h6 h8 t h11 h7
  have h14 : ¬ p false 0 6 := fun t => c470 h t h9 h7 h11 h3 h8
  have h15 : ¬ p false 4 6 := fun t => c408 h h9 h5 h11 h3 h8 t
  have h16 : ¬ p true 0 5 := fun t => c621 h _x27 t _x40 _x37 _x29 h12
  have h17 : ¬ p true 2 3 := fun t => c743 h h12 _x28 t _x37 _x40 _x42
  have h18 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h16)
  have h19 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h17)
  have h20 : ¬ p false 1 3 := fun t => c136 h h18 h9 h1 h19 t h11
  have h21 : ¬ p false 1 6 := fun t => c480 h h18 h9 h1 h8 t h11
  have h22 : ¬ p false 3 4 := fun t => c86 h h18 h6 h19 t h7 h11
  have h23 : ¬ p false 3 5 := fun t => c46 h h18 h5 h7 h1 h19 t
  have h24 : ¬ p false 0 3 := fun t => c120 h h9 t h19 h3 h11 h7
  exact c1724 h h24 h20 h22 h23 h14 h21 h15 h13
theorem c2209 (_x28 : p true 1 2) (_x23 : ¬ p true 0 2) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) (_x38 : p true 3 5) (_x39 : p true 3 6) (_x40 : p true 4 5) (_x41 : p true 4 6) (_x42 : p true 5 6) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c2155 h t _x30 _x37 _x38 _x39 _x40 _x41 _x42)
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c2206 h t _x23 _x30 _x37 _x38 _x39 _x40 _x41 _x42)
  have h2 : ¬ p true 0 1 := fun t => c503 h h1 t h0 _x37 _x40 _x42
  have h3 : ¬ p true 2 6 := fun t => c2098 h t _x37 _x42 _x41 _x38 _x39 _x40
  have h4 : ¬ p true 2 5 := fun t => c773 h h0 _x28 t _x40 _x41 _x39
  have h5 : ¬ p true 2 4 := fun t => c761 h h0 _x28 t _x40 _x42 _x39
  have h6 : p true 0 4 := Classical.byContradiction (fun t => c2208 h t _x28 h1 _x23 h0 _x30 h3 _x37 _x39 _x40 _x41 _x42)
  have h7 : ¬ p true 1 6 := fun t => c605 h h1 h6 _x40 _x38 h0 t
  have h8 : ¬ p true 1 5 := fun t => c603 h h1 h6 _x40 t h0 _x39
  exact c1193 h h2 _x30 h8 h7 _x23 h5 h4 h3
theorem c2210 (_x25 : p true 0 4) (_x34 : ¬ p true 2 4) (_x27 : p true 0 6) (_x23 : ¬ p true 0 2) (_x29 : p true 1 3) (_x30 : ¬ p true 1 4) (_x36 : ¬ p true 2 6) (_x37 : p true 3 4) (_x38 : p true 3 5) (_x39 : p true 3 6) (_x40 : p true 4 5) (_x42 : p true 5 6) : False := by
  have h0 : ¬ p true 0 1 := fun t => c503 h _x27 t _x29 _x37 _x40 _x42
  have h1 : ¬ p true 1 6 := fun t => c605 h _x27 _x25 _x40 _x38 _x29 t
  have h2 : ¬ p true 1 5 := fun t => c603 h _x27 _x25 _x40 t _x29 _x39
  have h3 : p true 2 3 := Classical.byContradiction (fun t => c1195 h h0 _x30 h2 h1 _x23 t _x34 _x36)
  have h4 : p true 2 5 := Classical.byContradiction (fun t => c1193 h h0 _x30 h2 h1 _x23 _x34 t _x36)
  exact c715 h _x27 _x25 _x37 h3 h4 _x42
theorem c2211 (_x32 : ¬ p true 1 6) (_x35 : p true 2 5) (_x31 : ¬ p true 1 5) (_x4 : p false 0 4) (_x34 : ¬ p true 2 4) (_x22 : ¬ p true 0 1) (_x27 : p true 0 6) (_x23 : ¬ p true 0 2) (_x30 : ¬ p true 1 4) (_x36 : ¬ p true 2 6) (_x37 : p true 3 4) (_x41 : p true 4 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h2 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h3 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h4 : p true 2 3 := Classical.byContradiction (fun t => c1195 h _x22 _x30 _x31 _x32 _x23 t _x34 _x36)
  have h5 : ¬ p false 0 5 := fun t => c480 h t _x4 h1 h2 h3 h0
  have h6 : ¬ p true 0 5 := fun t => c731 h _x27 t _x35 h4 _x37 _x41
  exact c5 h h5 h6
theorem c2212 (_x35 : p true 2 5) (_x31 : ¬ p true 1 5) (_x4 : p false 0 4) (_x34 : ¬ p true 2 4) (_x22 : ¬ p true 0 1) (_x27 : p true 0 6) (_x23 : ¬ p true 0 2) (_x29 : p true 1 3) (_x30 : ¬ p true 1 4) (_x36 : ¬ p true 2 6) (_x37 : p true 3 4) (_x40 : p true 4 5) (_x41 : p true 4 6) : False := by
  have h0 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h3 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h4 : ¬ p false 5 6 := fun t => c464 h _x4 h2 h1 t h3 h0
  have h5 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h6 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h7 : p true 1 6 := Classical.byContradiction (fun t => c2211 h t _x35 _x31 _x4 _x34 _x22 _x27 _x23 _x30 _x36 _x37 _x41)
  have h8 : ¬ p true 0 5 := fun t => c621 h _x27 t _x40 _x37 _x29 h7
  have h9 : ¬ p true 2 3 := fun t => c795 h h7 _x29 t _x35 _x40 _x41
  have h10 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h8)
  have h11 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h9)
  have h12 : ¬ p false 1 3 := fun t => c136 h h10 _x4 h5 h11 t h3
  have h13 : ¬ p false 0 6 := fun t => c492 h t h10 h3 h0 h5 h1
  have h14 : ¬ p false 1 6 := fun t => c480 h h10 _x4 h5 h1 t h3
  have h15 : ¬ p false 4 6 := fun t => c462 h h10 h2 h1 t h0 h3
  have h16 : ¬ p false 3 4 := fun t => c86 h h10 h2 h11 t h0 h3
  have h17 : ¬ p false 3 5 := fun t => c46 h h10 h6 h0 h5 h11 t
  have h18 : ¬ p false 0 3 := fun t => c118 h h10 t h11 h5 h0 h3
  exact c1724 h h18 h12 h16 h17 h13 h14 h15 h4
theorem c2213 (_x31 : ¬ p true 1 5) (_x4 : p false 0 4) (_x34 : ¬ p true 2 4) (_x7 : p false 1 2) (_x22 : ¬ p true 0 1) (_x27 : p true 0 6) (_x23 : ¬ p true 0 2) (_x29 : p true 1 3) (_x30 : ¬ p true 1 4) (_x36 : ¬ p true 2 6) (_x37 : p true 3 4) (_x40 : p true 4 5) (_x41 : p true 4 6) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h1 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h3 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h4 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h5 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h6 : ¬ p false 5 6 := fun t => c464 h _x4 h2 h4 t h5 h3
  have h7 : ¬ p true 2 5 := fun t => c2212 h t _x31 _x4 _x34 _x22 _x27 _x23 _x29 _x30 _x36 _x37 _x40 _x41
  have h8 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h7)
  have h9 : p true 1 6 := Classical.byContradiction (fun t => c1193 h _x22 _x30 _x31 t _x23 _x34 h7 _x36)
  have h10 : ¬ p false 0 6 := fun t => c470 h t _x4 h3 h5 h8 h4
  have h11 : ¬ p false 4 6 := fun t => c408 h _x4 h1 h5 h8 h4 t
  have h12 : ¬ p true 0 5 := fun t => c621 h _x27 t _x40 _x37 _x29 h9
  have h13 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h12)
  have h14 : ¬ p false 1 6 := fun t => c480 h h13 _x4 h0 h4 t h5
  have h15 : ¬ p false 2 3 := fun t => c2057 h t h10 h14 h5 h1 h13 h3 _x7 _x4 h8
  exact c2066 h h11 h6 h8 _x4 h15 h10 h14 h13 h2 h0 h3 _x7
theorem c2214 (_x34 : ¬ p true 2 4) (_x23 : ¬ p true 0 2) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) (_x38 : p true 3 5) (_x39 : p true 3 6) (_x40 : p true 4 5) (_x41 : p true 4 6) (_x42 : p true 5 6) : False := by
  have h0 : ¬ p true 1 2 := fun t => c2209 h t _x23 _x30 _x37 _x38 _x39 _x40 _x41 _x42
  have h1 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h0)
  have h2 : p true 1 3 := Classical.byContradiction (fun t => c2155 h t _x30 _x37 _x38 _x39 _x40 _x41 _x42)
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c2206 h t _x23 _x30 _x37 _x38 _x39 _x40 _x41 _x42)
  have h4 : ¬ p true 0 1 := fun t => c503 h h3 t h2 _x37 _x40 _x42
  have h5 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h6 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h7 : ¬ p true 2 6 := fun t => c2098 h t _x37 _x42 _x41 _x38 _x39 _x40
  have h8 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h7)
  have h9 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h10 : ¬ p true 0 4 := fun t => c2210 h t _x34 h3 _x23 h2 _x30 h7 _x37 _x38 _x39 _x40 _x42
  have h11 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h10)
  have h12 : p true 1 5 := Classical.byContradiction (fun t => c2213 h t h11 _x34 h1 h4 h3 _x23 h2 _x30 h7 _x37 _x40 _x41)
  have h13 : ¬ p true 0 5 := fun t => c611 h h3 t h12 h2 _x37 _x41
  have h14 : ¬ p true 0 3 := fun t => c555 h h3 t h2 h12 _x40 _x41
  have h15 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h13)
  have h16 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h14)
  have h17 : p true 2 3 := Classical.byContradiction (fun t => c960 h h4 h14 h10 h13 h0 t _x34 h7)
  have h18 : ¬ p false 5 6 := fun t => c468 h h15 h11 h6 h1 h8 t
  have h19 : ¬ p false 3 6 := fun t => c248 h h11 h16 t h8 h1 h6
  have h20 : ¬ p true 1 6 := fun t => c2119 h t h10 _x34 h4 h3 h13 h0 h12 h17 h7 _x37 _x40 _x41
  have h21 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h20)
  have h22 : ¬ p false 1 5 := fun t => c480 h h15 h11 h9 h8 h21 t
  have h23 : ¬ p false 2 5 := fun t => c472 h h15 h11 h6 h21 h8 t
  have h24 : ¬ p false 4 5 := fun t => c458 h h15 h5 h8 h21 h6 t
  have h25 : ¬ p false 2 3 := fun t => c240 h h11 h16 t h8 h21 h6
  have h26 : ¬ p false 3 4 := fun t => c220 h h16 h5 h8 h21 h6 t
  have h27 : ¬ p false 1 3 := fun t => c232 h h11 h16 t h21 h8 h9
  exact c1662 h h27 h25 h26 h19 h22 h23 h24 h18
end A5.SevenCert
