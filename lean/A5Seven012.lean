import A5Seven011
namespace A5.SevenCert
variable {p : Coloring} (h : Bad p)
include h
theorem c2555 (_x33 : ¬ p true 2 3) (_x37 : ¬ p true 3 4) (_x24 : ¬ p true 0 3) (_x36 : ¬ p true 2 6) (_x32 : ¬ p true 1 6) (_x22 : p true 0 1) (_x40 : p true 4 5) (_x34 : p true 2 4) (_x42 : ¬ p true 5 6) (_x27 : ¬ p true 0 6) (_x23 : p true 0 2) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c1760 h _x24 t _x33 _x37 _x27 _x32 _x36 _x42)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c1745 h _x24 _x33 _x37 t _x27 _x32 _x36 _x42)
  exact c45 h _x23 _x22 h0 h1 _x40 _x34
theorem c2590 (_x32 : p true 1 6) (_x34 : ¬ p true 2 4) (_x30 : ¬ p true 1 4) (_x38 : p true 3 5) (_x31 : p true 1 5) (_x24 : p true 0 3) (_x40 : ¬ p true 4 5) (_x35 : p true 2 5) (_x22 : p true 0 1) (_x37 : ¬ p true 3 4) (_x39 : ¬ p true 3 6) (_x33 : p true 2 3) : False := by
  have h0 : ¬ p true 5 6 := fun t => c307 h _x24 _x22 _x32 t _x35 _x33
  have h1 : ¬ p true 2 6 := fun t => c301 h _x24 _x22 _x32 t _x35 _x38
  have h2 : ¬ p true 0 6 := fun t => c359 h t _x24 _x33 _x35 _x31 _x32
  exact c1838 h _x30 _x34 _x37 _x40 h2 h1 _x39 h0
theorem c2656 (_x29 : ¬ p true 1 3) (_x28 : ¬ p true 1 2) (_x32 : ¬ p true 1 6) (_x40 : ¬ p true 4 5) (_x26 : ¬ p true 0 5) (_x35 : ¬ p true 2 5) (_x42 : ¬ p true 5 6) (_x36 : p true 2 6) (_x39 : p true 3 6) (_x34 : p true 2 4) (_x24 : p true 0 3) : False := by
  have h0 : p true 1 4 := Classical.byContradiction (fun t => c1339 h _x28 _x29 t _x32 _x26 _x35 _x40 _x42)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1354 h t _x28 _x29 _x32 _x26 _x35 _x40 _x42)
  exact c169 h _x24 h1 h0 _x34 _x36 _x39
theorem c2657 (_x28 : ¬ p true 1 2) (_x32 : ¬ p true 1 6) (_x40 : ¬ p true 4 5) (_x23 : p true 0 2) (_x26 : ¬ p true 0 5) (_x35 : ¬ p true 2 5) (_x42 : ¬ p true 5 6) (_x36 : p true 2 6) (_x39 : p true 3 6) (_x25 : p true 0 4) (_x34 : p true 2 4) (_x24 : p true 0 3) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c2656 h t _x28 _x32 _x40 _x26 _x35 _x42 _x36 _x39 _x34 _x24)
  have h1 : ¬ p true 0 1 := fun t => c163 h _x25 t h0 _x39 _x36 _x34
  have h2 : ¬ p true 1 4 := fun t => c223 h _x25 _x23 _x36 _x39 h0 t
  exact c1349 h h1 _x28 h2 _x32 _x26 _x35 _x40 _x42
theorem c2661 (_x15 : ¬ p false 2 6) (_x9 : p false 1 4) (_x21 : p false 5 6) (_x16 : ¬ p false 3 4) (_x14 : ¬ p false 2 5) (_x18 : ¬ p false 3 6) (_x17 : ¬ p false 3 5) (_x6 : p false 0 6) (_x19 : p false 4 5) (_x13 : ¬ p false 2 4) (_x3 : ¬ p false 0 3) : False := by
  have h0 : p false 0 2 := Classical.byContradiction (fun t => c1418 h t _x13 _x14 _x15 _x3 _x16 _x17 _x18)
  have h1 : p false 1 2 := Classical.byContradiction (fun t => c1413 h t _x13 _x14 _x15 _x3 _x16 _x17 _x18)
  exact c430 h _x6 h0 h1 _x9 _x19 _x21
theorem c2663 (_x31 : ¬ p true 1 5) (_x30 : ¬ p true 1 4) (_x36 : ¬ p true 2 6) (_x41 : ¬ p true 4 6) (_x28 : ¬ p true 1 2) (_x27 : ¬ p true 0 6) (_x42 : ¬ p true 5 6) (_x35 : p true 2 5) (_x38 : p true 3 5) (_x25 : p true 0 4) (_x34 : p true 2 4) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c1389 h _x28 t _x30 _x31 _x27 _x36 _x41 _x42)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1399 h t _x28 _x30 _x31 _x27 _x36 _x41 _x42)
  exact c43 h _x25 h1 h0 _x38 _x35 _x34
theorem c2697 (_x37 : p true 3 4) (_x36 : ¬ p true 2 6) (_x33 : ¬ p true 2 3) (_x28 : p true 1 2) (_x27 : ¬ p true 0 6) (_x38 : p true 3 5) (_x24 : ¬ p true 0 3) (_x26 : p true 0 5) (_x42 : p true 5 6) (_x32 : p true 1 6) (_x29 : p true 1 3) (_x41 : p true 4 6) : False := by
  have h0 : ¬ p true 2 4 := fun t => c765 h _x29 _x28 t _x41 _x42 _x38
  have h1 : ¬ p true 0 4 := fun t => c607 h _x26 t _x41 _x32 _x29 _x38
  have h2 : ¬ p true 2 5 := fun t => c777 h _x29 _x28 t _x42 _x41 _x37
  have h3 : ¬ p true 0 1 := fun t => c543 h _x26 t _x32 _x41 _x37 _x38
  exact c952 h h3 _x24 h1 _x27 _x33 h0 h2 _x36
theorem c2724 (_x42 : p true 5 6) (_x41 : ¬ p true 4 6) (_x37 : p true 3 4) (_x28 : p true 1 2) (_x32 : ¬ p true 1 6) (_x24 : ¬ p true 0 3) (_x25 : ¬ p true 0 4) (_x30 : p true 1 4) (_x23 : ¬ p true 0 2) (_x33 : p true 2 3) (_x22 : ¬ p true 0 1) (_x29 : p true 1 3) (_x40 : p true 4 5) : False := by
  have h0 : ¬ p true 2 6 := fun t => c789 h _x29 _x28 t _x42 _x40 _x37
  have h1 : ¬ p true 3 6 := fun t => c753 h _x30 _x28 _x33 t _x42 _x40
  exact c1161 h _x22 _x23 _x24 _x25 _x32 h0 h1 _x41
theorem c2764 (_x42 : p true 5 6) (_x37 : p true 3 4) (_x23 : ¬ p true 0 2) (_x28 : ¬ p true 1 2) (_x35 : ¬ p true 2 5) (_x30 : p true 1 4) (_x34 : ¬ p true 2 4) (_x22 : p true 0 1) (_x40 : p true 4 5) (_x29 : p true 1 3) (_x24 : p true 0 3) (_x26 : p true 0 5) : False := by
  have h0 : ¬ p true 3 6 := fun t => c521 h _x24 _x22 _x30 _x40 _x42 t
  have h1 : ¬ p true 4 6 := fun t => c553 h _x26 _x24 _x29 _x30 t _x42
  have h2 : ¬ p true 0 6 := fun t => c551 h t _x24 _x29 _x30 _x40 _x42
  have h3 : ¬ p true 1 6 := fun t => c549 h _x24 _x22 t _x42 _x40 _x37
  exact c1601 h _x23 _x28 _x34 _x35 h2 h3 h0 h1
theorem c2765 (_x27 : ¬ p true 0 6) (_x25 : p true 0 4) (_x41 : ¬ p true 4 6) (_x42 : ¬ p true 5 6) (_x37 : p true 3 4) (_x31 : p true 1 5) (_x23 : ¬ p true 0 2) (_x28 : ¬ p true 1 2) (_x35 : ¬ p true 2 5) (_x34 : ¬ p true 2 4) (_x26 : p true 0 5) : False := by
  have h0 : p true 1 6 := Classical.byContradiction (fun t => c1599 h _x23 _x28 _x34 _x35 _x27 t _x41 _x42)
  have h1 : p true 3 6 := Classical.byContradiction (fun t => c1598 h _x23 _x28 _x34 _x35 _x27 t _x41 _x42)
  exact c601 h _x26 _x25 _x37 h1 h0 _x31
theorem c2823 (_x14 : p false 2 5) (_x3 : ¬ p false 0 3) (_x20 : p false 4 6) (_x6 : ¬ p false 0 6) (_x4 : ¬ p false 0 4) (_x2 : ¬ p false 0 2) (_x11 : p false 1 6) (_x18 : p false 3 6) (_x16 : p false 3 4) (_x12 : p false 2 3) (_x8 : p false 1 3) (_x13 : p false 2 4) : False := by
  have h0 : ¬ p false 1 5 := fun t => c852 h _x11 t _x14 _x13 _x16 _x18
  have h1 : ¬ p false 5 6 := fun t => c802 h _x11 _x8 _x16 _x13 _x14 t
  have h2 : ¬ p false 4 5 := fun t => c794 h _x11 _x8 _x12 _x14 t _x20
  have h3 : ¬ p false 3 5 := fun t => c810 h _x11 _x8 t _x14 _x13 _x20
  exact c1063 h _x2 _x3 _x4 _x6 h0 h3 h2 h1
theorem c2865 (_x17 : ¬ p false 3 5) (_x19 : p false 4 5) (_x18 : ¬ p false 3 6) (_x16 : ¬ p false 3 4) (_x8 : ¬ p false 1 3) (_x5 : ¬ p false 0 5) (_x20 : p false 4 6) (_x6 : ¬ p false 0 6) (_x14 : p false 2 5) (_x4 : ¬ p false 0 4) (_x11 : p false 1 6) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c968 h t _x4 _x5 _x6 _x8 _x16 _x17 _x18)
  have h1 : p false 0 2 := Classical.byContradiction (fun t => c963 h t _x4 _x5 _x6 _x8 _x16 _x17 _x18)
  exact c424 h h1 h0 _x11 _x20 _x19 _x14
theorem c2930 (_x12 : p false 2 3) (_x11 : p false 1 6) (_x10 : p false 1 5) (_x9 : p false 1 4) (_x8 : p false 1 3) (_x7 : p false 1 2) (_x6 : p false 0 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) : False := by
  have h0 : ¬ p false 2 5 := fun t => c120 h _x4 _x3 _x12 t _x10 _x9
  have h1 : ¬ p false 4 6 := fun t => c236 h _x4 _x3 _x12 _x7 _x11 t
  have h2 : ¬ p false 3 4 := fun t => c260 h _x6 _x4 t _x12 _x7 _x11
  have h3 : ¬ p false 5 6 := fun t => c324 h _x5 _x2 _x12 _x8 _x11 t
  have h4 : ¬ p false 3 6 := fun t => c328 h _x5 _x2 _x12 t _x11 _x10
  have h5 : ¬ p false 4 5 := fun t => c116 h _x4 _x3 _x12 _x7 _x10 t
  have h6 : ¬ p false 3 5 := fun t => c130 h _x5 _x4 _x9 _x7 _x12 t
  have h7 : p true 2 5 := Classical.byContradiction (fun t => c14 h h0 t)
  have h8 : p true 4 6 := Classical.byContradiction (fun t => c20 h h1 t)
  have h9 : p true 3 4 := Classical.byContradiction (fun t => c16 h h2 t)
  have h10 : p true 5 6 := Classical.byContradiction (fun t => c21 h h3 t)
  have h11 : p true 3 6 := Classical.byContradiction (fun t => c18 h h4 t)
  have h12 : p true 4 5 := Classical.byContradiction (fun t => c19 h h5 t)
  have h13 : p true 3 5 := Classical.byContradiction (fun t => c17 h h6 t)
  exact c2329 h h7 h9 h13 h11 h12 h8 h10
theorem c2932 (_x30 : ¬ p true 1 4) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) (_x26 : ¬ p true 0 5) (_x25 : ¬ p true 0 4) (_x24 : ¬ p true 0 3) (_x23 : ¬ p true 0 2) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x41 : p true 4 6) (_x40 : p true 4 5) (_x39 : p true 3 6) (_x38 : p true 3 5) (_x37 : p true 3 4) (_x33 : p true 2 3) : False := by
  have h0 : p true 1 5 := Classical.byContradiction (fun t => c2028 h _x29 _x27 _x33 _x26 _x24 _x30 t _x23 _x38 _x40 _x41)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c2088 h _x24 _x26 _x33 _x27 _x30 t _x29 _x25 _x36 _x37 _x40)
  exact c763 h h0 h1 _x34 _x41 _x39 _x38
theorem c2933 (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) (_x26 : ¬ p true 0 5) (_x25 : ¬ p true 0 4) (_x24 : ¬ p true 0 3) (_x23 : ¬ p true 0 2) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x41 : p true 4 6) (_x40 : p true 4 5) (_x39 : p true 3 6) (_x38 : p true 3 5) (_x37 : p true 3 4) (_x35 : p true 2 5) (_x33 : p true 2 3) : False := by
  have h0 : p true 1 4 := Classical.byContradiction (fun t => c2932 h t _x29 _x27 _x26 _x25 _x24 _x23 _x34 _x36 _x41 _x40 _x39 _x38 _x37 _x33)
  have h1 : ¬ p true 1 6 := fun t => c839 h t h0 _x37 _x38 _x35 _x36
  have h2 : ¬ p true 1 2 := fun t => c769 h h0 t _x35 _x38 _x39 _x41
  have h3 : ¬ p true 1 5 := fun t => c841 h t h0 _x37 _x39 _x36 _x35
  exact c899 h _x23 _x24 _x26 _x27 h2 _x29 h3 h1
theorem c2934 (_x29 : p true 1 3) (_x26 : ¬ p true 0 5) (_x25 : ¬ p true 0 4) (_x24 : ¬ p true 0 3) (_x23 : ¬ p true 0 2) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x41 : p true 4 6) (_x40 : p true 4 5) (_x39 : p true 3 6) (_x38 : p true 3 5) (_x35 : p true 2 5) (_x33 : p true 2 3) : False := by
  have h0 : ¬ p true 1 6 := fun t => c795 h t _x29 _x33 _x35 _x40 _x41
  have h1 : ¬ p true 1 5 := fun t => c823 h t _x29 _x39 _x41 _x34 _x35
  have h2 : ¬ p true 1 2 := fun t => c773 h _x29 t _x35 _x40 _x41 _x39
  have h3 : ¬ p true 1 4 := fun t => c813 h t _x29 _x38 _x35 _x36 _x41
  exact c908 h _x23 _x24 _x25 _x26 h2 h3 h1 h0
theorem c2939 (_x29 : ¬ p true 1 3) (_x26 : ¬ p true 0 5) (_x33 : p true 2 3) (_x25 : ¬ p true 0 4) (_x24 : ¬ p true 0 3) (_x23 : ¬ p true 0 2) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x41 : p true 4 6) (_x40 : p true 4 5) (_x39 : p true 3 6) (_x38 : p true 3 5) (_x37 : p true 3 4) (_x35 : p true 2 5) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c2933 h _x29 t _x26 _x25 _x24 _x23 _x34 _x36 _x41 _x40 _x39 _x38 _x37 _x35 _x33)
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c2377 h _x34 _x29 _x25 _x24 _x33 t h0 _x38 _x39 _x40 _x41)
  have h2 : ¬ p true 1 6 := fun t => c839 h t h1 _x37 _x38 _x35 _x36
  have h3 : ¬ p true 1 2 := fun t => c769 h h1 t _x35 _x38 _x39 _x41
  have h4 : ¬ p true 1 5 := fun t => c841 h t h1 _x37 _x39 _x36 _x35
  exact c909 h _x23 _x24 _x25 _x26 h3 _x29 h4 h2
theorem c2940 (_x26 : ¬ p true 0 5) (_x25 : ¬ p true 0 4) (_x24 : ¬ p true 0 3) (_x23 : ¬ p true 0 2) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x41 : p true 4 6) (_x40 : p true 4 5) (_x39 : p true 3 6) (_x38 : p true 3 5) (_x37 : p true 3 4) (_x35 : p true 2 5) (_x33 : p true 2 3) : False := by
  have h0 : ¬ p true 1 3 := fun t => c2934 h t _x26 _x25 _x24 _x23 _x34 _x36 _x41 _x40 _x39 _x38 _x35 _x33
  exact c2939 h h0 _x26 _x33 _x25 _x24 _x23 _x34 _x36 _x41 _x40 _x39 _x38 _x37 _x35
theorem c2941 (_x30 : ¬ p true 1 4) (_x29 : ¬ p true 1 3) (_x26 : p true 0 5) (_x25 : ¬ p true 0 4) (_x24 : ¬ p true 0 3) (_x23 : ¬ p true 0 2) (_x36 : p true 2 6) (_x41 : p true 4 6) (_x40 : p true 4 5) (_x39 : p true 3 6) (_x38 : p true 3 5) (_x37 : p true 3 4) (_x35 : p true 2 5) (_x33 : p true 2 3) : False := by
  have h0 : ¬ p true 0 6 := fun t => c731 h t _x26 _x35 _x33 _x37 _x41
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c2087 h _x26 _x33 h0 _x30 t _x29 _x25 _x36 _x37 _x38 _x40 _x41)
  have h2 : ¬ p true 1 6 := fun t => c767 h t h1 _x35 _x38 _x37 _x41
  have h3 : ¬ p true 1 5 := fun t => c779 h t h1 _x36 _x39 _x37 _x40
  exact c902 h _x23 _x24 _x25 h0 _x29 _x30 h3 h2
theorem c2942 (_x29 : ¬ p true 1 3) (_x26 : p true 0 5) (_x33 : p true 2 3) (_x25 : ¬ p true 0 4) (_x24 : ¬ p true 0 3) (_x23 : ¬ p true 0 2) (_x36 : p true 2 6) (_x41 : p true 4 6) (_x40 : p true 4 5) (_x39 : p true 3 6) (_x38 : p true 3 5) (_x37 : p true 3 4) (_x35 : p true 2 5) : False := by
  have h0 : p true 1 4 := Classical.byContradiction (fun t => c2941 h t _x29 _x26 _x25 _x24 _x23 _x36 _x41 _x40 _x39 _x38 _x37 _x35 _x33)
  have h1 : ¬ p true 1 6 := fun t => c839 h t h0 _x37 _x38 _x35 _x36
  have h2 : ¬ p true 1 2 := fun t => c769 h h0 t _x35 _x38 _x39 _x41
  have h3 : ¬ p true 1 5 := fun t => c841 h t h0 _x37 _x39 _x36 _x35
  exact c1990 h _x23 _x29 h2 h3 _x25 _x24 _x33 h1 _x35 _x37 _x41
theorem c2943 (_x25 : ¬ p true 0 4) (_x24 : ¬ p true 0 3) (_x33 : p true 2 3) (_x23 : ¬ p true 0 2) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x41 : p true 4 6) (_x40 : p true 4 5) (_x39 : p true 3 6) (_x38 : p true 3 5) (_x37 : p true 3 4) (_x35 : p true 2 5) : False := by
  have h0 : p true 0 5 := Classical.byContradiction (fun t => c2940 h t _x25 _x24 _x23 _x34 _x36 _x41 _x40 _x39 _x38 _x37 _x35 _x33)
  have h1 : ¬ p true 0 6 := fun t => c731 h t h0 _x35 _x33 _x37 _x41
  have h2 : p true 1 3 := Classical.byContradiction (fun t => c2942 h t h0 _x33 _x25 _x24 _x23 _x36 _x41 _x40 _x39 _x38 _x37 _x35)
  have h3 : ¬ p true 1 6 := fun t => c795 h t h2 _x33 _x35 _x40 _x41
  have h4 : ¬ p true 1 5 := fun t => c823 h t h2 _x39 _x41 _x34 _x35
  have h5 : ¬ p true 1 2 := fun t => c773 h h2 t _x35 _x40 _x41 _x39
  have h6 : ¬ p true 1 4 := fun t => c813 h t h2 _x38 _x35 _x36 _x41
  exact c903 h _x23 _x24 _x25 h1 h5 h6 h4 h3
theorem c2944 (_x30 : ¬ p true 1 4) (_x29 : ¬ p true 1 3) (_x26 : ¬ p true 0 5) (_x27 : ¬ p true 0 6) (_x24 : ¬ p true 0 3) (_x23 : ¬ p true 0 2) (_x34 : p true 2 4) (_x41 : p true 4 6) (_x40 : p true 4 5) (_x39 : p true 3 6) (_x38 : p true 3 5) (_x37 : p true 3 4) (_x35 : p true 2 5) (_x33 : p true 2 3) : False := by
  have h0 : p true 1 5 := Classical.byContradiction (fun t => c2028 h _x29 _x27 _x33 _x26 _x24 _x30 t _x23 _x38 _x40 _x41)
  have h1 : ¬ p true 1 6 := fun t => c851 h t h0 _x35 _x33 _x37 _x41
  have h2 : ¬ p true 1 2 := fun t => c763 h h0 t _x34 _x41 _x39 _x38
  exact c900 h _x23 _x24 _x26 _x27 h2 _x29 _x30 h1
theorem c2945 (_x29 : ¬ p true 1 3) (_x24 : ¬ p true 0 3) (_x23 : ¬ p true 0 2) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x41 : p true 4 6) (_x40 : p true 4 5) (_x39 : p true 3 6) (_x38 : p true 3 5) (_x37 : p true 3 4) (_x35 : p true 2 5) (_x33 : p true 2 3) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c2943 h t _x24 _x33 _x23 _x34 _x36 _x41 _x40 _x39 _x38 _x37 _x35)
  have h1 : ¬ p true 0 5 := fun t => c729 h t h0 _x41 _x39 _x33 _x35
  have h2 : ¬ p true 0 6 := fun t => c725 h t h0 _x40 _x38 _x33 _x36
  have h3 : p true 1 4 := Classical.byContradiction (fun t => c2944 h t _x29 h1 h2 _x24 _x23 _x34 _x41 _x40 _x39 _x38 _x37 _x35 _x33)
  have h4 : ¬ p true 1 6 := fun t => c839 h t h3 _x37 _x38 _x35 _x36
  have h5 : ¬ p true 1 2 := fun t => c769 h h3 t _x35 _x38 _x39 _x41
  have h6 : ¬ p true 1 5 := fun t => c841 h t h3 _x37 _x39 _x36 _x35
  exact c899 h _x23 _x24 h1 h2 h5 _x29 h6 h4
theorem c2946 (_x24 : ¬ p true 0 3) (_x23 : ¬ p true 0 2) (_x33 : p true 2 3) (_x35 : p true 2 5) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x41 : p true 4 6) (_x40 : p true 4 5) (_x39 : p true 3 6) (_x38 : p true 3 5) (_x37 : p true 3 4) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c2943 h t _x24 _x33 _x23 _x34 _x36 _x41 _x40 _x39 _x38 _x37 _x35)
  have h1 : ¬ p true 0 6 := fun t => c725 h t h0 _x40 _x38 _x33 _x36
  have h2 : ¬ p true 0 5 := fun t => c729 h t h0 _x41 _x39 _x33 _x35
  have h3 : p true 1 3 := Classical.byContradiction (fun t => c2945 h t _x24 _x23 _x34 _x36 _x41 _x40 _x39 _x38 _x37 _x35 _x33)
  have h4 : ¬ p true 1 6 := fun t => c795 h t h3 _x33 _x35 _x40 _x41
  have h5 : ¬ p true 1 5 := fun t => c823 h t h3 _x39 _x41 _x34 _x35
  have h6 : ¬ p true 1 2 := fun t => c773 h h3 t _x35 _x40 _x41 _x39
  have h7 : ¬ p true 1 4 := fun t => c813 h t h3 _x38 _x35 _x36 _x41
  exact c898 h _x23 _x24 h2 h1 h6 h7 h5 h4
theorem c2947 (_x28 : p true 1 2) (_x30 : ¬ p true 1 4) (_x29 : ¬ p true 1 3) (_x26 : ¬ p true 0 5) (_x27 : ¬ p true 0 6) (_x25 : ¬ p true 0 4) (_x23 : ¬ p true 0 2) (_x36 : p true 2 6) (_x41 : p true 4 6) (_x40 : p true 4 5) (_x39 : p true 3 6) (_x38 : p true 3 5) (_x37 : p true 3 4) (_x35 : p true 2 5) : False := by
  have h0 : ¬ p true 1 6 := fun t => c767 h t _x28 _x35 _x38 _x37 _x41
  have h1 : ¬ p true 1 5 := fun t => c779 h t _x28 _x36 _x39 _x37 _x40
  exact c892 h _x23 _x25 _x26 _x27 _x29 _x30 h1 h0
theorem c2948 (_x30 : ¬ p true 1 4) (_x29 : ¬ p true 1 3) (_x26 : ¬ p true 0 5) (_x27 : ¬ p true 0 6) (_x25 : ¬ p true 0 4) (_x23 : ¬ p true 0 2) (_x36 : p true 2 6) (_x41 : p true 4 6) (_x40 : p true 4 5) (_x39 : p true 3 6) (_x38 : p true 3 5) (_x37 : p true 3 4) (_x35 : p true 2 5) (_x33 : p true 2 3) : False := by
  have h0 : ¬ p true 1 2 := fun t => c2947 h t _x30 _x29 _x26 _x27 _x25 _x23 _x36 _x41 _x40 _x39 _x38 _x37 _x35
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c896 h _x23 _x25 _x26 _x27 h0 _x29 _x30 t)
  have h2 : p true 1 6 := Classical.byContradiction (fun t => c895 h _x23 _x25 _x26 _x27 h0 _x29 _x30 t)
  exact c851 h h2 h1 _x35 _x33 _x37 _x41
theorem c2949 (_x29 : ¬ p true 1 3) (_x26 : ¬ p true 0 5) (_x33 : p true 2 3) (_x27 : ¬ p true 0 6) (_x25 : ¬ p true 0 4) (_x23 : ¬ p true 0 2) (_x36 : p true 2 6) (_x41 : p true 4 6) (_x40 : p true 4 5) (_x39 : p true 3 6) (_x38 : p true 3 5) (_x37 : p true 3 4) (_x35 : p true 2 5) : False := by
  have h0 : p true 1 4 := Classical.byContradiction (fun t => c2948 h t _x29 _x26 _x27 _x25 _x23 _x36 _x41 _x40 _x39 _x38 _x37 _x35 _x33)
  have h1 : ¬ p true 1 6 := fun t => c839 h t h0 _x37 _x38 _x35 _x36
  have h2 : ¬ p true 1 2 := fun t => c769 h h0 t _x35 _x38 _x39 _x41
  have h3 : ¬ p true 1 5 := fun t => c841 h t h0 _x37 _x39 _x36 _x35
  exact c894 h _x23 _x25 _x26 _x27 h2 _x29 h3 h1
theorem c2950 (_x23 : ¬ p true 0 2) (_x34 : p true 2 4) (_x33 : p true 2 3) (_x35 : p true 2 5) (_x37 : p true 3 4) (_x36 : p true 2 6) (_x41 : p true 4 6) (_x40 : p true 4 5) (_x39 : p true 3 6) (_x38 : p true 3 5) : False := by
  have h0 : p true 0 3 := Classical.byContradiction (fun t => c2946 h t _x23 _x33 _x35 _x34 _x36 _x41 _x40 _x39 _x38 _x37)
  have h1 : ¬ p true 0 4 := fun t => c701 h t h0 _x39 _x36 _x35 _x40
  have h2 : ¬ p true 0 6 := fun t => c675 h t h0 _x33 _x35 _x40 _x41
  have h3 : ¬ p true 0 5 := fun t => c703 h t h0 _x39 _x41 _x34 _x35
  have h4 : p true 1 3 := Classical.byContradiction (fun t => c2949 h t h3 _x33 h2 h1 _x23 _x36 _x41 _x40 _x39 _x38 _x37 _x35)
  have h5 : ¬ p true 1 6 := fun t => c795 h t h4 _x33 _x35 _x40 _x41
  have h6 : ¬ p true 1 5 := fun t => c823 h t h4 _x39 _x41 _x34 _x35
  have h7 : ¬ p true 1 2 := fun t => c773 h h4 t _x35 _x40 _x41 _x39
  have h8 : ¬ p true 1 4 := fun t => c813 h t h4 _x38 _x35 _x36 _x41
  exact c893 h _x23 h1 h3 h2 h7 h8 h6 h5
theorem c2951 (_x30 : ¬ p true 1 4) (_x29 : ¬ p true 1 3) (_x25 : ¬ p true 0 4) (_x24 : ¬ p true 0 3) (_x26 : ¬ p true 0 5) (_x27 : ¬ p true 0 6) (_x36 : p true 2 6) (_x41 : p true 4 6) (_x40 : p true 4 5) (_x39 : p true 3 6) (_x38 : p true 3 5) (_x37 : p true 3 4) (_x35 : p true 2 5) (_x33 : p true 2 3) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c2088 h _x24 _x26 _x33 _x27 _x30 t _x29 _x25 _x36 _x37 _x40)
  have h1 : ¬ p true 1 6 := fun t => c767 h t h0 _x35 _x38 _x37 _x41
  have h2 : ¬ p true 1 5 := fun t => c779 h t h0 _x36 _x39 _x37 _x40
  exact c887 h _x24 _x25 _x26 _x27 _x29 _x30 h2 h1
theorem c2952 (_x29 : ¬ p true 1 3) (_x25 : ¬ p true 0 4) (_x33 : p true 2 3) (_x24 : ¬ p true 0 3) (_x26 : ¬ p true 0 5) (_x27 : ¬ p true 0 6) (_x36 : p true 2 6) (_x41 : p true 4 6) (_x40 : p true 4 5) (_x39 : p true 3 6) (_x38 : p true 3 5) (_x37 : p true 3 4) (_x35 : p true 2 5) : False := by
  have h0 : p true 1 4 := Classical.byContradiction (fun t => c2951 h t _x29 _x25 _x24 _x26 _x27 _x36 _x41 _x40 _x39 _x38 _x37 _x35 _x33)
  have h1 : ¬ p true 1 6 := fun t => c839 h t h0 _x37 _x38 _x35 _x36
  have h2 : ¬ p true 1 2 := fun t => c769 h h0 t _x35 _x38 _x39 _x41
  have h3 : ¬ p true 1 5 := fun t => c841 h t h0 _x37 _x39 _x36 _x35
  exact c889 h _x24 _x25 _x26 _x27 h2 _x29 h3 h1
theorem c2953 (_x34 : p true 2 4) (_x36 : p true 2 6) (_x33 : p true 2 3) (_x35 : p true 2 5) (_x37 : p true 3 4) (_x38 : p true 3 5) (_x41 : p true 4 6) (_x40 : p true 4 5) (_x39 : p true 3 6) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c2950 h t _x34 _x33 _x35 _x37 _x36 _x41 _x40 _x39 _x38)
  have h1 : ¬ p true 0 6 := fun t => c651 h t h0 _x35 _x40 _x37 _x39
  have h2 : ¬ p true 0 5 := fun t => c631 h t h0 _x33 _x39 _x41 _x40
  have h3 : ¬ p true 0 3 := fun t => c653 h t h0 _x35 _x40 _x41 _x39
  have h4 : ¬ p true 0 4 := fun t => c649 h t h0 _x35 _x38 _x39 _x41
  have h5 : p true 1 3 := Classical.byContradiction (fun t => c2952 h t h4 _x33 h3 h2 h1 _x36 _x41 _x40 _x39 _x38 _x37 _x35)
  have h6 : ¬ p true 1 6 := fun t => c795 h t h5 _x33 _x35 _x40 _x41
  have h7 : ¬ p true 1 5 := fun t => c823 h t h5 _x39 _x41 _x34 _x35
  have h8 : ¬ p true 1 2 := fun t => c773 h h5 t _x35 _x40 _x41 _x39
  have h9 : ¬ p true 1 4 := fun t => c813 h t h5 _x38 _x35 _x36 _x41
  exact c888 h h3 h4 h2 h1 h8 h9 h7 h6
theorem c2954 (_x41 : p true 4 6) (_x40 : p true 4 5) (_x39 : p true 3 6) (_x38 : p true 3 5) (_x37 : p true 3 4) (_x35 : p true 2 5) (_x33 : p true 2 3) (_x10 : p false 1 5) (_x9 : p false 1 4) (_x8 : p false 1 3) (_x6 : p false 0 6) (_x3 : p false 0 3) (_x2 : p false 0 2) : False := by
  have h0 : ¬ p true 5 6 := fun t => c2329 h _x35 _x37 _x38 _x39 _x40 _x41 t
  have h1 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h0)
  have h2 : ¬ p false 2 6 := fun t => c344 h _x3 _x2 t h1 _x10 _x8
  have h3 : ¬ p false 2 4 := fun t => c442 h _x6 _x2 t _x9 _x10 h1
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c15 h h2 t)
  have h5 : p true 2 4 := Classical.byContradiction (fun t => c13 h h3 t)
  exact c2953 h h5 h4 _x33 _x35 _x37 _x38 _x41 _x40 _x39
theorem c2955 (_x28 : p true 1 2) (_x30 : ¬ p true 1 4) (_x29 : ¬ p true 1 3) (_x26 : ¬ p true 0 5) (_x27 : ¬ p true 0 6) (_x25 : ¬ p true 0 4) (_x23 : ¬ p true 0 2) (_x34 : p true 2 4) (_x42 : p true 5 6) (_x40 : p true 4 5) (_x39 : p true 3 6) (_x37 : p true 3 4) (_x35 : p true 2 5) : False := by
  have h0 : ¬ p true 1 5 := fun t => c757 h t _x28 _x34 _x37 _x39 _x42
  have h1 : ¬ p true 1 6 := fun t => c771 h t _x28 _x35 _x40 _x37 _x39
  exact c892 h _x23 _x25 _x26 _x27 _x29 _x30 h0 h1
theorem c2956 (_x30 : ¬ p true 1 4) (_x29 : ¬ p true 1 3) (_x24 : p true 0 3) (_x23 : ¬ p true 0 2) (_x34 : p true 2 4) (_x42 : p true 5 6) (_x36 : p true 2 6) (_x40 : p true 4 5) (_x39 : p true 3 6) (_x37 : p true 3 4) (_x35 : p true 2 5) (_x33 : p true 2 3) : False := by
  have h0 : ¬ p true 0 5 := fun t => c699 h t _x24 _x39 _x36 _x34 _x40
  have h1 : ¬ p true 0 6 := fun t => c687 h t _x24 _x37 _x40 _x35 _x36
  have h2 : ¬ p true 0 4 := fun t => c701 h t _x24 _x39 _x36 _x35 _x40
  have h3 : ¬ p true 1 2 := fun t => c2955 h t _x30 _x29 h0 h1 h2 _x23 _x34 _x42 _x40 _x39 _x37 _x35
  have h4 : p true 1 5 := Classical.byContradiction (fun t => c896 h _x23 h2 h0 h1 h3 _x29 _x30 t)
  have h5 : p true 1 6 := Classical.byContradiction (fun t => c895 h _x23 h2 h0 h1 h3 _x29 _x30 t)
  exact c861 h h5 h4 _x40 _x37 _x33 _x36
theorem c2957 (_x29 : ¬ p true 1 3) (_x24 : p true 0 3) (_x23 : ¬ p true 0 2) (_x34 : p true 2 4) (_x42 : p true 5 6) (_x36 : p true 2 6) (_x40 : p true 4 5) (_x39 : p true 3 6) (_x38 : p true 3 5) (_x37 : p true 3 4) (_x35 : p true 2 5) (_x33 : p true 2 3) : False := by
  have h0 : ¬ p true 0 5 := fun t => c699 h t _x24 _x39 _x36 _x34 _x40
  have h1 : ¬ p true 0 6 := fun t => c687 h t _x24 _x37 _x40 _x35 _x36
  have h2 : ¬ p true 0 4 := fun t => c701 h t _x24 _x39 _x36 _x35 _x40
  have h3 : p true 1 4 := Classical.byContradiction (fun t => c2956 h t _x29 _x24 _x23 _x34 _x42 _x36 _x40 _x39 _x37 _x35 _x33)
  have h4 : ¬ p true 1 6 := fun t => c839 h t h3 _x37 _x38 _x35 _x36
  have h5 : ¬ p true 1 5 := fun t => c837 h t h3 _x37 _x33 _x36 _x42
  have h6 : ¬ p true 1 2 := fun t => c781 h h3 t _x36 _x39 _x38 _x40
  exact c894 h _x23 h2 h0 h1 h6 _x29 h5 h4
theorem c2958 (_x24 : p true 0 3) (_x23 : ¬ p true 0 2) (_x34 : p true 2 4) (_x42 : p true 5 6) (_x36 : p true 2 6) (_x40 : p true 4 5) (_x39 : p true 3 6) (_x38 : p true 3 5) (_x37 : p true 3 4) (_x35 : p true 2 5) (_x33 : p true 2 3) : False := by
  have h0 : ¬ p true 0 4 := fun t => c701 h t _x24 _x39 _x36 _x35 _x40
  have h1 : ¬ p true 0 6 := fun t => c687 h t _x24 _x37 _x40 _x35 _x36
  have h2 : ¬ p true 0 5 := fun t => c699 h t _x24 _x39 _x36 _x34 _x40
  have h3 : p true 1 3 := Classical.byContradiction (fun t => c2957 h t _x24 _x23 _x34 _x42 _x36 _x40 _x39 _x38 _x37 _x35 _x33)
  have h4 : ¬ p true 1 6 := fun t => c803 h t h3 _x37 _x34 _x35 _x42
  have h5 : ¬ p true 1 4 := fun t => c821 h t h3 _x39 _x36 _x35 _x40
  have h6 : ¬ p true 1 2 := fun t => c789 h h3 t _x36 _x42 _x40 _x37
  have h7 : ¬ p true 1 5 := fun t => c819 h t h3 _x39 _x36 _x34 _x40
  exact c893 h _x23 h0 h2 h1 h6 h5 h7 h4
theorem c2960 (_x28 : p true 1 2) (_x30 : ¬ p true 1 4) (_x25 : ¬ p true 0 4) (_x29 : ¬ p true 1 3) (_x26 : ¬ p true 0 5) (_x24 : ¬ p true 0 3) (_x23 : ¬ p true 0 2) (_x34 : p true 2 4) (_x42 : p true 5 6) (_x40 : p true 4 5) (_x39 : p true 3 6) (_x37 : p true 3 4) (_x35 : p true 2 5) : False := by
  have h0 : ¬ p true 1 5 := fun t => c757 h t _x28 _x34 _x37 _x39 _x42
  have h1 : ¬ p true 1 6 := fun t => c771 h t _x28 _x35 _x40 _x37 _x39
  exact c907 h _x23 _x24 _x25 _x26 _x29 _x30 h0 h1
theorem c2961 (_x30 : ¬ p true 1 4) (_x25 : ¬ p true 0 4) (_x29 : ¬ p true 1 3) (_x26 : ¬ p true 0 5) (_x24 : ¬ p true 0 3) (_x23 : ¬ p true 0 2) (_x34 : p true 2 4) (_x42 : p true 5 6) (_x36 : p true 2 6) (_x40 : p true 4 5) (_x39 : p true 3 6) (_x37 : p true 3 4) (_x35 : p true 2 5) (_x33 : p true 2 3) : False := by
  have h0 : ¬ p true 1 2 := fun t => c2960 h t _x30 _x25 _x29 _x26 _x24 _x23 _x34 _x42 _x40 _x39 _x37 _x35
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c911 h _x23 _x24 _x25 _x26 h0 _x29 _x30 t)
  have h2 : p true 1 6 := Classical.byContradiction (fun t => c910 h _x23 _x24 _x25 _x26 h0 _x29 _x30 t)
  exact c861 h h2 h1 _x40 _x37 _x33 _x36
theorem c2962 (_x25 : ¬ p true 0 4) (_x29 : ¬ p true 1 3) (_x26 : ¬ p true 0 5) (_x23 : ¬ p true 0 2) (_x34 : p true 2 4) (_x42 : p true 5 6) (_x36 : p true 2 6) (_x40 : p true 4 5) (_x39 : p true 3 6) (_x38 : p true 3 5) (_x37 : p true 3 4) (_x35 : p true 2 5) (_x33 : p true 2 3) : False := by
  have h0 : ¬ p true 0 3 := fun t => c2958 h t _x23 _x34 _x42 _x36 _x40 _x39 _x38 _x37 _x35 _x33
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c2961 h t _x25 _x29 _x26 h0 _x23 _x34 _x42 _x36 _x40 _x39 _x37 _x35 _x33)
  have h2 : ¬ p true 1 6 := fun t => c839 h t h1 _x37 _x38 _x35 _x36
  have h3 : ¬ p true 1 5 := fun t => c837 h t h1 _x37 _x33 _x36 _x42
  have h4 : ¬ p true 1 2 := fun t => c781 h h1 t _x36 _x39 _x38 _x40
  exact c909 h _x23 h0 _x25 _x26 h4 _x29 h3 h2
theorem c2963 (_x28 : p true 1 2) (_x30 : ¬ p true 1 4) (_x27 : ¬ p true 0 6) (_x29 : ¬ p true 1 3) (_x26 : ¬ p true 0 5) (_x24 : ¬ p true 0 3) (_x23 : ¬ p true 0 2) (_x34 : p true 2 4) (_x42 : p true 5 6) (_x40 : p true 4 5) (_x39 : p true 3 6) (_x37 : p true 3 4) (_x35 : p true 2 5) : False := by
  have h0 : ¬ p true 1 5 := fun t => c757 h t _x28 _x34 _x37 _x39 _x42
  have h1 : ¬ p true 1 6 := fun t => c771 h t _x28 _x35 _x40 _x37 _x39
  exact c897 h _x23 _x24 _x26 _x27 _x29 _x30 h0 h1
theorem c2964 (_x30 : ¬ p true 1 4) (_x27 : ¬ p true 0 6) (_x29 : ¬ p true 1 3) (_x26 : ¬ p true 0 5) (_x24 : ¬ p true 0 3) (_x23 : ¬ p true 0 2) (_x34 : p true 2 4) (_x42 : p true 5 6) (_x36 : p true 2 6) (_x40 : p true 4 5) (_x39 : p true 3 6) (_x37 : p true 3 4) (_x35 : p true 2 5) (_x33 : p true 2 3) : False := by
  have h0 : ¬ p true 1 2 := fun t => c2963 h t _x30 _x27 _x29 _x26 _x24 _x23 _x34 _x42 _x40 _x39 _x37 _x35
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c901 h _x23 _x24 _x26 _x27 h0 _x29 _x30 t)
  have h2 : p true 1 6 := Classical.byContradiction (fun t => c900 h _x23 _x24 _x26 _x27 h0 _x29 _x30 t)
  exact c861 h h2 h1 _x40 _x37 _x33 _x36
theorem c2965 (_x29 : ¬ p true 1 3) (_x26 : ¬ p true 0 5) (_x23 : ¬ p true 0 2) (_x34 : p true 2 4) (_x42 : p true 5 6) (_x36 : p true 2 6) (_x40 : p true 4 5) (_x39 : p true 3 6) (_x38 : p true 3 5) (_x37 : p true 3 4) (_x35 : p true 2 5) (_x33 : p true 2 3) : False := by
  have h0 : ¬ p true 0 3 := fun t => c2958 h t _x23 _x34 _x42 _x36 _x40 _x39 _x38 _x37 _x35 _x33
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c2962 h t _x29 _x26 _x23 _x34 _x42 _x36 _x40 _x39 _x38 _x37 _x35 _x33)
  have h2 : ¬ p true 0 6 := fun t => c707 h t h1 _x34 _x33 _x38 _x42
  have h3 : p true 1 4 := Classical.byContradiction (fun t => c2964 h t h2 _x29 _x26 h0 _x23 _x34 _x42 _x36 _x40 _x39 _x37 _x35 _x33)
  have h4 : ¬ p true 1 6 := fun t => c839 h t h3 _x37 _x38 _x35 _x36
  have h5 : ¬ p true 1 5 := fun t => c837 h t h3 _x37 _x33 _x36 _x42
  have h6 : ¬ p true 1 2 := fun t => c781 h h3 t _x36 _x39 _x38 _x40
  exact c899 h _x23 h0 _x26 h2 h6 _x29 h5 h4
theorem c2966 (_x26 : ¬ p true 0 5) (_x23 : ¬ p true 0 2) (_x34 : p true 2 4) (_x42 : p true 5 6) (_x36 : p true 2 6) (_x40 : p true 4 5) (_x39 : p true 3 6) (_x38 : p true 3 5) (_x37 : p true 3 4) (_x35 : p true 2 5) (_x33 : p true 2 3) : False := by
  have h0 : ¬ p true 0 3 := fun t => c2958 h t _x23 _x34 _x42 _x36 _x40 _x39 _x38 _x37 _x35 _x33
  have h1 : p true 1 3 := Classical.byContradiction (fun t => c2965 h t _x26 _x23 _x34 _x42 _x36 _x40 _x39 _x38 _x37 _x35 _x33)
  have h2 : ¬ p true 1 6 := fun t => c803 h t h1 _x37 _x34 _x35 _x42
  have h3 : ¬ p true 1 4 := fun t => c821 h t h1 _x39 _x36 _x35 _x40
  have h4 : ¬ p true 1 2 := fun t => c789 h h1 t _x36 _x42 _x40 _x37
  have h5 : ¬ p true 1 5 := fun t => c819 h t h1 _x39 _x36 _x34 _x40
  have h6 : p true 0 6 := Classical.byContradiction (fun t => c898 h _x23 h0 _x26 t h4 h3 h5 h2)
  have h7 : p true 0 4 := Classical.byContradiction (fun t => c908 h _x23 h0 t _x26 h4 h3 h5 h2)
  exact c711 h h6 h7 _x34 _x35 _x38 _x39
theorem c2967 (_x28 : p true 1 2) (_x30 : ¬ p true 1 4) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) (_x25 : ¬ p true 0 4) (_x24 : ¬ p true 0 3) (_x23 : ¬ p true 0 2) (_x34 : p true 2 4) (_x42 : p true 5 6) (_x40 : p true 4 5) (_x39 : p true 3 6) (_x37 : p true 3 4) (_x35 : p true 2 5) : False := by
  have h0 : ¬ p true 1 5 := fun t => c757 h t _x28 _x34 _x37 _x39 _x42
  have h1 : ¬ p true 1 6 := fun t => c771 h t _x28 _x35 _x40 _x37 _x39
  exact c902 h _x23 _x24 _x25 _x27 _x29 _x30 h0 h1
theorem c2968 (_x30 : ¬ p true 1 4) (_x29 : ¬ p true 1 3) (_x35 : p true 2 5) (_x27 : ¬ p true 0 6) (_x25 : ¬ p true 0 4) (_x24 : ¬ p true 0 3) (_x23 : ¬ p true 0 2) (_x34 : p true 2 4) (_x42 : p true 5 6) (_x40 : p true 4 5) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 2 := fun t => c2967 h t _x30 _x29 _x27 _x25 _x24 _x23 _x34 _x42 _x40 _x39 _x37 _x35
  have h1 : p true 1 6 := Classical.byContradiction (fun t => c905 h _x23 _x24 _x25 _x27 h0 _x29 _x30 t)
  have h2 : p true 1 5 := Classical.byContradiction (fun t => c906 h _x23 _x24 _x25 _x27 h0 _x29 _x30 t)
  exact c853 h h1 h2 _x35 _x34 _x37 _x39
theorem c2969 (_x29 : ¬ p true 1 3) (_x23 : ¬ p true 0 2) (_x34 : p true 2 4) (_x42 : p true 5 6) (_x36 : p true 2 6) (_x40 : p true 4 5) (_x39 : p true 3 6) (_x38 : p true 3 5) (_x37 : p true 3 4) (_x35 : p true 2 5) (_x33 : p true 2 3) : False := by
  have h0 : p true 0 5 := Classical.byContradiction (fun t => c2966 h t _x23 _x34 _x42 _x36 _x40 _x39 _x38 _x37 _x35 _x33)
  have h1 : ¬ p true 0 6 := fun t => c741 h t h0 _x40 _x37 _x33 _x36
  have h2 : ¬ p true 0 4 := fun t => c721 h h0 t _x37 _x39 _x36 _x35
  have h3 : ¬ p true 0 3 := fun t => c2958 h t _x23 _x34 _x42 _x36 _x40 _x39 _x38 _x37 _x35 _x33
  have h4 : p true 1 4 := Classical.byContradiction (fun t => c2968 h t _x29 _x35 h1 h2 h3 _x23 _x34 _x42 _x40 _x39 _x37)
  have h5 : ¬ p true 1 6 := fun t => c839 h t h4 _x37 _x38 _x35 _x36
  have h6 : ¬ p true 1 5 := fun t => c837 h t h4 _x37 _x33 _x36 _x42
  have h7 : ¬ p true 1 2 := fun t => c781 h h4 t _x36 _x39 _x38 _x40
  exact c904 h _x23 h3 h2 h1 h7 _x29 h6 h5
theorem c2970 (_x23 : ¬ p true 0 2) (_x34 : p true 2 4) (_x33 : p true 2 3) (_x42 : p true 5 6) (_x36 : p true 2 6) (_x40 : p true 4 5) (_x39 : p true 3 6) (_x38 : p true 3 5) (_x37 : p true 3 4) (_x35 : p true 2 5) : False := by
  have h0 : ¬ p true 0 3 := fun t => c2958 h t _x23 _x34 _x42 _x36 _x40 _x39 _x38 _x37 _x35 _x33
  have h1 : p true 0 5 := Classical.byContradiction (fun t => c2966 h t _x23 _x34 _x42 _x36 _x40 _x39 _x38 _x37 _x35 _x33)
  have h2 : ¬ p true 0 4 := fun t => c721 h h1 t _x37 _x39 _x36 _x35
  have h3 : ¬ p true 0 6 := fun t => c741 h t h1 _x40 _x37 _x33 _x36
  have h4 : p true 1 3 := Classical.byContradiction (fun t => c2969 h t _x23 _x34 _x42 _x36 _x40 _x39 _x38 _x37 _x35 _x33)
  have h5 : ¬ p true 1 6 := fun t => c803 h t h4 _x37 _x34 _x35 _x42
  have h6 : ¬ p true 1 4 := fun t => c821 h t h4 _x39 _x36 _x35 _x40
  have h7 : ¬ p true 1 2 := fun t => c789 h h4 t _x36 _x42 _x40 _x37
  have h8 : ¬ p true 1 5 := fun t => c819 h t h4 _x39 _x36 _x34 _x40
  exact c903 h _x23 h0 h2 h3 h7 h6 h8 h5
theorem c2971 (_x30 : ¬ p true 1 4) (_x29 : ¬ p true 1 3) (_x24 : ¬ p true 0 3) (_x26 : ¬ p true 0 5) (_x25 : ¬ p true 0 4) (_x27 : ¬ p true 0 6) (_x34 : p true 2 4) (_x42 : p true 5 6) (_x36 : p true 2 6) (_x40 : p true 4 5) (_x39 : p true 3 6) (_x37 : p true 3 4) (_x35 : p true 2 5) (_x33 : p true 2 3) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c2088 h _x24 _x26 _x33 _x27 _x30 t _x29 _x25 _x36 _x37 _x40)
  have h1 : ¬ p true 1 5 := fun t => c757 h t h0 _x34 _x37 _x39 _x42
  have h2 : ¬ p true 1 6 := fun t => c771 h t h0 _x35 _x40 _x37 _x39
  exact c887 h _x24 _x25 _x26 _x27 _x29 _x30 h1 h2
theorem c2972 (_x29 : ¬ p true 1 3) (_x34 : p true 2 4) (_x42 : p true 5 6) (_x36 : p true 2 6) (_x40 : p true 4 5) (_x39 : p true 3 6) (_x38 : p true 3 5) (_x37 : p true 3 4) (_x35 : p true 2 5) (_x33 : p true 2 3) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c2970 h t _x34 _x33 _x42 _x36 _x40 _x39 _x38 _x37 _x35)
  have h1 : ¬ p true 0 3 := fun t => c669 h t h0 _x36 _x42 _x40 _x37
  have h2 : ¬ p true 0 5 := fun t => c659 h t h0 _x36 _x39 _x37 _x40
  have h3 : ¬ p true 0 4 := fun t => c655 h t h0 _x35 _x42 _x39 _x37
  have h4 : ¬ p true 0 6 := fun t => c651 h t h0 _x35 _x40 _x37 _x39
  have h5 : p true 1 4 := Classical.byContradiction (fun t => c2971 h t _x29 h1 h2 h3 h4 _x34 _x42 _x36 _x40 _x39 _x37 _x35 _x33)
  have h6 : ¬ p true 1 6 := fun t => c839 h t h5 _x37 _x38 _x35 _x36
  have h7 : ¬ p true 1 5 := fun t => c837 h t h5 _x37 _x33 _x36 _x42
  have h8 : ¬ p true 1 2 := fun t => c781 h h5 t _x36 _x39 _x38 _x40
  exact c889 h h1 h3 h2 h4 h8 _x29 h7 h6
theorem c2973 (_x34 : p true 2 4) (_x42 : p true 5 6) (_x33 : p true 2 3) (_x35 : p true 2 5) (_x36 : p true 2 6) (_x40 : p true 4 5) (_x39 : p true 3 6) (_x38 : p true 3 5) (_x37 : p true 3 4) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c2970 h t _x34 _x33 _x42 _x36 _x40 _x39 _x38 _x37 _x35)
  have h1 : ¬ p true 0 6 := fun t => c651 h t h0 _x35 _x40 _x37 _x39
  have h2 : ¬ p true 0 4 := fun t => c655 h t h0 _x35 _x42 _x39 _x37
  have h3 : ¬ p true 0 5 := fun t => c659 h t h0 _x36 _x39 _x37 _x40
  have h4 : ¬ p true 0 3 := fun t => c669 h t h0 _x36 _x42 _x40 _x37
  have h5 : p true 1 3 := Classical.byContradiction (fun t => c2972 h t _x34 _x42 _x36 _x40 _x39 _x38 _x37 _x35 _x33)
  have h6 : ¬ p true 1 6 := fun t => c803 h t h5 _x37 _x34 _x35 _x42
  have h7 : ¬ p true 1 4 := fun t => c821 h t h5 _x39 _x36 _x35 _x40
  have h8 : ¬ p true 1 2 := fun t => c789 h h5 t _x36 _x42 _x40 _x37
  have h9 : ¬ p true 1 5 := fun t => c819 h t h5 _x39 _x36 _x34 _x40
  exact c888 h h4 h2 h3 h1 h8 h7 h9 h6
theorem c2974 (_x40 : p true 4 5) (_x39 : p true 3 6) (_x38 : p true 3 5) (_x37 : p true 3 4) (_x35 : p true 2 5) (_x33 : p true 2 3) (_x10 : p false 1 5) (_x9 : p false 1 4) (_x8 : p false 1 3) (_x7 : p false 1 2) (_x6 : p false 0 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) : False := by
  have h0 : ¬ p true 4 6 := fun t => c2954 h t _x40 _x39 _x38 _x37 _x35 _x33 _x10 _x9 _x8 _x6 _x3 _x2
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h0)
  have h2 : ¬ p false 2 6 := fun t => c228 h _x4 _x3 _x8 _x7 t h1
  have h3 : ¬ p false 5 6 := fun t => c432 h _x5 _x2 _x7 _x9 h1 t
  have h4 : ¬ p false 2 4 := fun t => c226 h _x6 _x3 _x8 _x7 t h1
  have h5 : p true 2 6 := Classical.byContradiction (fun t => c15 h h2 t)
  have h6 : p true 5 6 := Classical.byContradiction (fun t => c21 h h3 t)
  have h7 : p true 2 4 := Classical.byContradiction (fun t => c13 h h4 t)
  exact c2973 h h7 h6 _x33 _x35 h5 _x40 _x39 _x38 _x37
theorem c2975 (_x30 : ¬ p true 1 4) (_x29 : ¬ p true 1 3) (_x26 : ¬ p true 0 5) (_x23 : ¬ p true 0 2) (_x27 : ¬ p true 0 6) (_x25 : ¬ p true 0 4) (_x42 : p true 5 6) (_x34 : p true 2 4) (_x41 : p true 4 6) (_x38 : p true 3 5) (_x37 : p true 3 4) (_x35 : p true 2 5) (_x33 : p true 2 3) : False := by
  have h0 : ¬ p true 1 5 := fun t => c2126 h _x35 _x26 _x27 _x25 t _x33 _x29 _x30 _x37 _x41 _x42
  have h1 : p true 1 6 := Classical.byContradiction (fun t => c892 h _x23 _x25 _x26 _x27 _x29 _x30 h0 t)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c896 h _x23 _x25 _x26 _x27 t _x29 _x30 h0)
  exact c755 h h1 h2 _x34 _x37 _x38 _x42
theorem c2976 (_x29 : ¬ p true 1 3) (_x24 : p true 0 3) (_x42 : p true 5 6) (_x34 : p true 2 4) (_x41 : p true 4 6) (_x36 : p true 2 6) (_x39 : p true 3 6) (_x38 : p true 3 5) (_x37 : p true 3 4) (_x35 : p true 2 5) (_x33 : p true 2 3) : False := by
  have h0 : ¬ p true 0 5 := fun t => c703 h t _x24 _x39 _x41 _x34 _x35
  have h1 : ¬ p true 0 2 := fun t => c657 h _x24 t _x35 _x42 _x41 _x37
  have h2 : ¬ p true 0 6 := fun t => c691 h t _x24 _x38 _x35 _x34 _x41
  have h3 : ¬ p true 0 4 := fun t => c677 h t _x24 _x33 _x35 _x42 _x41
  have h4 : p true 1 4 := Classical.byContradiction (fun t => c2975 h t _x29 h0 h1 h2 h3 _x42 _x34 _x41 _x38 _x37 _x35 _x33)
  have h5 : ¬ p true 1 6 := fun t => c839 h t h4 _x37 _x38 _x35 _x36
  exact c2260 h _x33 h5 _x35 _x29 _x34 h2 h4 _x37 _x39 _x41 _x42
theorem c2977 (_x24 : p true 0 3) (_x42 : p true 5 6) (_x34 : p true 2 4) (_x41 : p true 4 6) (_x36 : p true 2 6) (_x39 : p true 3 6) (_x38 : p true 3 5) (_x37 : p true 3 4) (_x35 : p true 2 5) (_x33 : p true 2 3) : False := by
  have h0 : ¬ p true 0 4 := fun t => c677 h t _x24 _x33 _x35 _x42 _x41
  have h1 : ¬ p true 0 6 := fun t => c691 h t _x24 _x38 _x35 _x34 _x41
  have h2 : ¬ p true 0 2 := fun t => c657 h _x24 t _x35 _x42 _x41 _x37
  have h3 : ¬ p true 0 5 := fun t => c703 h t _x24 _x39 _x41 _x34 _x35
  have h4 : p true 1 3 := Classical.byContradiction (fun t => c2976 h t _x24 _x42 _x34 _x41 _x36 _x39 _x38 _x37 _x35 _x33)
  have h5 : ¬ p true 1 6 := fun t => c803 h t h4 _x37 _x34 _x35 _x42
  have h6 : ¬ p true 1 5 := fun t => c793 h t h4 _x33 _x34 _x41 _x42
  have h7 : ¬ p true 1 4 := fun t => c813 h t h4 _x38 _x35 _x36 _x41
  have h8 : ¬ p true 1 2 := fun t => c765 h h4 t _x34 _x41 _x42 _x38
  exact c893 h h2 h0 h3 h1 h8 h7 h6 h5
theorem c2978 (_x23 : ¬ p true 0 2) (_x32 : ¬ p true 1 6) (_x30 : ¬ p true 1 4) (_x25 : ¬ p true 0 4) (_x29 : ¬ p true 1 3) (_x24 : ¬ p true 0 3) (_x42 : p true 5 6) (_x34 : p true 2 4) (_x41 : p true 4 6) (_x39 : p true 3 6) (_x37 : p true 3 4) (_x35 : p true 2 5) (_x33 : p true 2 3) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c1985 h _x23 _x30 _x29 t _x25 _x24 _x33 _x32 _x35 _x37 _x41)
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c1988 h _x29 _x23 _x30 t _x25 _x24 _x33 _x32 _x35 _x37 _x41)
  exact c757 h h1 h0 _x34 _x37 _x39 _x42
theorem c2979 (_x32 : ¬ p true 1 6) (_x26 : ¬ p true 0 5) (_x30 : ¬ p true 1 4) (_x25 : ¬ p true 0 4) (_x29 : ¬ p true 1 3) (_x24 : ¬ p true 0 3) (_x42 : p true 5 6) (_x34 : p true 2 4) (_x41 : p true 4 6) (_x39 : p true 3 6) (_x38 : p true 3 5) (_x37 : p true 3 4) (_x35 : p true 2 5) (_x33 : p true 2 3) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c2978 h t _x32 _x30 _x25 _x29 _x24 _x42 _x34 _x41 _x39 _x37 _x35 _x33)
  have h1 : ¬ p true 0 6 := fun t => c647 h t h0 _x35 _x38 _x37 _x41
  have h2 : ¬ p true 1 5 := fun t => c2126 h _x35 _x26 h1 _x25 t _x33 _x29 _x30 _x37 _x41 _x42
  exact c1918 h _x25 _x26 h1 _x29 _x30 h2 _x32 _x35 _x37 _x41 _x42
theorem c2980 (_x26 : ¬ p true 0 5) (_x30 : ¬ p true 1 4) (_x33 : p true 2 3) (_x25 : ¬ p true 0 4) (_x29 : ¬ p true 1 3) (_x24 : ¬ p true 0 3) (_x42 : p true 5 6) (_x34 : p true 2 4) (_x41 : p true 4 6) (_x39 : p true 3 6) (_x38 : p true 3 5) (_x37 : p true 3 4) (_x35 : p true 2 5) : False := by
  have h0 : p true 1 6 := Classical.byContradiction (fun t => c2979 h t _x26 _x30 _x25 _x29 _x24 _x42 _x34 _x41 _x39 _x38 _x37 _x35 _x33)
  have h1 : ¬ p true 1 5 := fun t => c853 h h0 t _x35 _x34 _x37 _x39
  have h2 : ¬ p true 1 2 := fun t => c755 h h0 t _x34 _x37 _x38 _x42
  have h3 : p true 0 2 := Classical.byContradiction (fun t => c911 h t _x24 _x25 _x26 h2 _x29 _x30 h1)
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c891 h _x24 _x25 _x26 t h2 _x29 _x30 h1)
  exact c647 h h4 h3 _x35 _x38 _x37 _x41
theorem c2981 (_x30 : ¬ p true 1 4) (_x25 : ¬ p true 0 4) (_x33 : p true 2 3) (_x35 : p true 2 5) (_x29 : ¬ p true 1 3) (_x24 : ¬ p true 0 3) (_x42 : p true 5 6) (_x34 : p true 2 4) (_x41 : p true 4 6) (_x39 : p true 3 6) (_x38 : p true 3 5) (_x37 : p true 3 4) : False := by
  have h0 : p true 0 5 := Classical.byContradiction (fun t => c2980 h t _x30 _x33 _x25 _x29 _x24 _x42 _x34 _x41 _x39 _x38 _x37 _x35)
  have h1 : ¬ p true 0 6 := fun t => c731 h t h0 _x35 _x33 _x37 _x41
  have h2 : ¬ p true 0 2 := fun t => c643 h h0 t _x34 _x41 _x39 _x38
  have h3 : p true 1 6 := Classical.byContradiction (fun t => c2978 h h2 t _x30 _x25 _x29 _x24 _x42 _x34 _x41 _x39 _x37 _x35 _x33)
  have h4 : ¬ p true 1 5 := fun t => c853 h h3 t _x35 _x34 _x37 _x39
  have h5 : ¬ p true 1 2 := fun t => c755 h h3 t _x34 _x37 _x38 _x42
  exact c906 h h2 _x24 _x25 h1 h5 _x29 _x30 h4
theorem c2982 (_x25 : ¬ p true 0 4) (_x29 : ¬ p true 1 3) (_x42 : p true 5 6) (_x34 : p true 2 4) (_x41 : p true 4 6) (_x36 : p true 2 6) (_x39 : p true 3 6) (_x38 : p true 3 5) (_x37 : p true 3 4) (_x35 : p true 2 5) (_x33 : p true 2 3) : False := by
  have h0 : ¬ p true 0 3 := fun t => c2977 h t _x42 _x34 _x41 _x36 _x39 _x38 _x37 _x35 _x33
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c2981 h t _x25 _x33 _x35 _x29 h0 _x42 _x34 _x41 _x39 _x38 _x37)
  have h2 : ¬ p true 1 6 := fun t => c839 h t h1 _x37 _x38 _x35 _x36
  have h3 : ¬ p true 1 2 := fun t => c769 h h1 t _x35 _x38 _x39 _x41
  have h4 : ¬ p true 1 5 := fun t => c837 h t h1 _x37 _x33 _x36 _x42
  have h5 : p true 0 6 := Classical.byContradiction (fun t => c2260 h _x33 h2 _x35 _x29 _x34 t h1 _x37 _x39 _x41 _x42)
  have h6 : p true 0 2 := Classical.byContradiction (fun t => c1990 h t _x29 h3 h4 _x25 h0 _x33 h2 _x35 _x37 _x41)
  exact c635 h h5 h6 _x34 _x37 _x38 _x42
theorem c2983 (_x32 : ¬ p true 1 6) (_x30 : ¬ p true 1 4) (_x23 : ¬ p true 0 2) (_x27 : ¬ p true 0 6) (_x26 : ¬ p true 0 5) (_x29 : ¬ p true 1 3) (_x24 : ¬ p true 0 3) (_x42 : p true 5 6) (_x34 : p true 2 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p true 1 5 := Classical.byContradiction (fun t => c897 h _x23 _x24 _x26 _x27 _x29 _x30 t _x32)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c900 h _x23 _x24 _x26 _x27 t _x29 _x30 _x32)
  exact c757 h h0 h1 _x34 _x37 _x39 _x42
theorem c2984 (_x30 : ¬ p true 1 4) (_x23 : ¬ p true 0 2) (_x27 : ¬ p true 0 6) (_x26 : ¬ p true 0 5) (_x29 : ¬ p true 1 3) (_x24 : ¬ p true 0 3) (_x42 : p true 5 6) (_x34 : p true 2 4) (_x39 : p true 3 6) (_x38 : p true 3 5) (_x37 : p true 3 4) (_x35 : p true 2 5) : False := by
  have h0 : p true 1 6 := Classical.byContradiction (fun t => c2983 h t _x30 _x23 _x27 _x26 _x29 _x24 _x42 _x34 _x39 _x37)
  have h1 : ¬ p true 1 5 := fun t => c853 h h0 t _x35 _x34 _x37 _x39
  have h2 : ¬ p true 1 2 := fun t => c755 h h0 t _x34 _x37 _x38 _x42
  exact c901 h _x23 _x24 _x26 _x27 h2 _x29 _x30 h1
theorem c2985 (_x29 : ¬ p true 1 3) (_x42 : p true 5 6) (_x34 : p true 2 4) (_x41 : p true 4 6) (_x36 : p true 2 6) (_x39 : p true 3 6) (_x38 : p true 3 5) (_x37 : p true 3 4) (_x35 : p true 2 5) (_x33 : p true 2 3) : False := by
  have h0 : ¬ p true 0 3 := fun t => c2977 h t _x42 _x34 _x41 _x36 _x39 _x38 _x37 _x35 _x33
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c2982 h t _x29 _x42 _x34 _x41 _x36 _x39 _x38 _x37 _x35 _x33)
  have h2 : ¬ p true 0 5 := fun t => c709 h t h1 _x34 _x33 _x39 _x42
  have h3 : ¬ p true 0 6 := fun t => c707 h t h1 _x34 _x33 _x38 _x42
  have h4 : ¬ p true 0 2 := fun t => c667 h h1 t _x36 _x42 _x38 _x37
  have h5 : p true 1 4 := Classical.byContradiction (fun t => c2984 h t h4 h3 h2 _x29 h0 _x42 _x34 _x39 _x38 _x37 _x35)
  have h6 : ¬ p true 1 6 := fun t => c839 h t h5 _x37 _x38 _x35 _x36
  exact c2260 h _x33 h6 _x35 _x29 _x34 h3 h5 _x37 _x39 _x41 _x42
theorem c2986 (_x23 : ¬ p true 0 2) (_x25 : ¬ p true 0 4) (_x28 : ¬ p true 1 2) (_x30 : ¬ p true 1 4) (_x31 : ¬ p true 1 5) (_x32 : ¬ p true 1 6) (_x24 : ¬ p true 0 3) (_x34 : p true 2 4) (_x39 : p true 3 6) (_x37 : p true 3 4) (_x35 : p true 2 5) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c903 h _x23 _x24 _x25 t _x28 _x30 _x31 _x32)
  have h1 : p true 0 5 := Classical.byContradiction (fun t => c908 h _x23 _x24 _x25 t _x28 _x30 _x31 _x32)
  exact c733 h h0 h1 _x35 _x34 _x37 _x39
theorem c2987 (_x25 : ¬ p true 0 4) (_x28 : ¬ p true 1 2) (_x30 : ¬ p true 1 4) (_x31 : ¬ p true 1 5) (_x32 : ¬ p true 1 6) (_x24 : ¬ p true 0 3) (_x42 : p true 5 6) (_x34 : p true 2 4) (_x41 : p true 4 6) (_x39 : p true 3 6) (_x38 : p true 3 5) (_x37 : p true 3 4) (_x35 : p true 2 5) (_x33 : p true 2 3) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c2986 h t _x25 _x28 _x30 _x31 _x32 _x24 _x34 _x39 _x37 _x35)
  have h1 : ¬ p true 0 5 := fun t => c625 h t h0 _x33 _x37 _x41 _x42
  have h2 : ¬ p true 0 6 := fun t => c647 h t h0 _x35 _x38 _x37 _x41
  exact c888 h _x24 _x25 h1 h2 _x28 _x30 _x31 _x32
theorem c2988 (_x42 : p true 5 6) (_x34 : p true 2 4) (_x33 : p true 2 3) (_x41 : p true 4 6) (_x36 : p true 2 6) (_x39 : p true 3 6) (_x38 : p true 3 5) (_x37 : p true 3 4) (_x35 : p true 2 5) : False := by
  have h0 : ¬ p true 0 3 := fun t => c2977 h t _x42 _x34 _x41 _x36 _x39 _x38 _x37 _x35 _x33
  have h1 : p true 1 3 := Classical.byContradiction (fun t => c2985 h t _x42 _x34 _x41 _x36 _x39 _x38 _x37 _x35 _x33)
  have h2 : ¬ p true 1 6 := fun t => c803 h t h1 _x37 _x34 _x35 _x42
  have h3 : ¬ p true 1 5 := fun t => c793 h t h1 _x33 _x34 _x41 _x42
  have h4 : ¬ p true 1 4 := fun t => c813 h t h1 _x38 _x35 _x36 _x41
  have h5 : ¬ p true 1 2 := fun t => c765 h h1 t _x34 _x41 _x42 _x38
  have h6 : p true 0 4 := Classical.byContradiction (fun t => c2987 h t h5 h4 h3 h2 h0 _x42 _x34 _x41 _x39 _x38 _x37 _x35 _x33)
  have h7 : ¬ p true 0 5 := fun t => c709 h t h6 _x34 _x33 _x39 _x42
  have h8 : ¬ p true 0 6 := fun t => c707 h t h6 _x34 _x33 _x38 _x42
  have h9 : ¬ p true 0 2 := fun t => c667 h h6 t _x36 _x42 _x38 _x37
  exact c898 h h9 h0 h7 h8 h5 h4 h3 h2
theorem c2989 (_x39 : p true 3 6) (_x38 : p true 3 5) (_x37 : p true 3 4) (_x35 : p true 2 5) (_x11 : p false 1 6) (_x10 : p false 1 5) (_x9 : p false 1 4) (_x8 : p false 1 3) (_x7 : p false 1 2) (_x6 : p false 0 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) : False := by
  have h0 : ¬ p false 2 3 := fun t => c2930 h t _x11 _x10 _x9 _x8 _x7 _x6 _x5 _x4 _x3 _x2
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c12 h h0 t)
  have h2 : ¬ p true 4 5 := fun t => c2974 h t _x39 _x38 _x37 _x35 h1 _x10 _x9 _x8 _x7 _x6 _x5 _x4 _x3 _x2
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h2)
  have h4 : ¬ p false 2 6 := fun t => c460 h _x4 _x2 t _x11 _x10 h3
  have h5 : ¬ p false 4 6 := fun t => c434 h _x6 _x2 _x7 _x10 h3 t
  have h6 : ¬ p false 2 4 := fun t => c446 h _x6 _x2 t h3 _x10 _x11
  have h7 : ¬ p false 5 6 := fun t => c430 h _x6 _x2 _x7 _x9 h3 t
  have h8 : p true 2 6 := Classical.byContradiction (fun t => c15 h h4 t)
  have h9 : p true 4 6 := Classical.byContradiction (fun t => c20 h h5 t)
  have h10 : p true 2 4 := Classical.byContradiction (fun t => c13 h h6 t)
  have h11 : p true 5 6 := Classical.byContradiction (fun t => c21 h h7 t)
  exact c2988 h h11 h10 h1 h9 h8 _x39 _x38 _x37 _x35
theorem c2990 (_x29 : ¬ p true 1 3) (_x26 : ¬ p true 0 5) (_x23 : ¬ p true 0 2) (_x25 : ¬ p true 0 4) (_x27 : ¬ p true 0 6) (_x42 : p true 5 6) (_x41 : p true 4 6) (_x36 : p true 2 6) (_x34 : p true 2 4) (_x38 : p true 3 5) (_x37 : p true 3 4) (_x35 : p true 2 5) (_x33 : p true 2 3) : False := by
  have h0 : p true 1 4 := Classical.byContradiction (fun t => c2975 h t _x29 _x26 _x23 _x27 _x25 _x42 _x34 _x41 _x38 _x37 _x35 _x33)
  have h1 : ¬ p true 1 6 := fun t => c839 h t h0 _x37 _x38 _x35 _x36
  have h2 : ¬ p true 1 5 := fun t => c837 h t h0 _x37 _x33 _x36 _x42
  have h3 : ¬ p true 1 2 := fun t => c787 h h0 t _x36 _x42 _x38 _x37
  exact c1926 h _x25 _x26 _x27 _x29 h3 h2 h1 _x35 _x37 _x41 _x42
theorem c2991 (_x26 : ¬ p true 0 5) (_x23 : ¬ p true 0 2) (_x33 : p true 2 3) (_x25 : ¬ p true 0 4) (_x27 : ¬ p true 0 6) (_x42 : p true 5 6) (_x41 : p true 4 6) (_x36 : p true 2 6) (_x34 : p true 2 4) (_x38 : p true 3 5) (_x37 : p true 3 4) (_x35 : p true 2 5) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c2990 h t _x26 _x23 _x25 _x27 _x42 _x41 _x36 _x34 _x38 _x37 _x35 _x33)
  have h1 : ¬ p true 1 6 := fun t => c803 h t h0 _x37 _x34 _x35 _x42
  have h2 : ¬ p true 1 5 := fun t => c793 h t h0 _x33 _x34 _x41 _x42
  have h3 : ¬ p true 1 4 := fun t => c813 h t h0 _x38 _x35 _x36 _x41
  have h4 : ¬ p true 1 2 := fun t => c765 h h0 t _x34 _x41 _x42 _x38
  exact c893 h _x23 _x25 _x26 _x27 h4 h3 h2 h1
theorem c2992 (_x24 : p true 0 3) (_x42 : p true 5 6) (_x41 : p true 4 6) (_x36 : p true 2 6) (_x40 : p true 4 5) (_x34 : p true 2 4) (_x38 : p true 3 5) (_x37 : p true 3 4) (_x35 : p true 2 5) (_x33 : p true 2 3) : False := by
  have h0 : ¬ p true 0 6 := fun t => c675 h t _x24 _x33 _x35 _x40 _x41
  have h1 : ¬ p true 0 4 := fun t => c677 h t _x24 _x33 _x35 _x42 _x41
  have h2 : ¬ p true 0 2 := fun t => c657 h _x24 t _x35 _x42 _x41 _x37
  have h3 : ¬ p true 0 5 := fun t => c689 h t _x24 _x37 _x41 _x36 _x35
  exact c2991 h h3 h2 _x33 h1 h0 _x42 _x41 _x36 _x34 _x38 _x37 _x35
theorem c2993 (_x28 : p true 1 2) (_x30 : ¬ p true 1 4) (_x29 : ¬ p true 1 3) (_x23 : ¬ p true 0 2) (_x25 : ¬ p true 0 4) (_x24 : ¬ p true 0 3) (_x42 : p true 5 6) (_x41 : p true 4 6) (_x38 : p true 3 5) (_x37 : p true 3 4) (_x35 : p true 2 5) (_x33 : p true 2 3) : False := by
  have h0 : ¬ p true 1 6 := fun t => c767 h t _x28 _x35 _x38 _x37 _x41
  have h1 : ¬ p true 1 5 := fun t => c745 h t _x28 _x33 _x37 _x41 _x42
  exact c1988 h _x29 _x23 _x30 h1 _x25 _x24 _x33 h0 _x35 _x37 _x41
theorem c2994 (_x30 : ¬ p true 1 4) (_x29 : ¬ p true 1 3) (_x23 : ¬ p true 0 2) (_x25 : ¬ p true 0 4) (_x24 : ¬ p true 0 3) (_x42 : p true 5 6) (_x41 : p true 4 6) (_x34 : p true 2 4) (_x38 : p true 3 5) (_x37 : p true 3 4) (_x35 : p true 2 5) (_x33 : p true 2 3) : False := by
  have h0 : ¬ p true 1 2 := fun t => c2993 h t _x30 _x29 _x23 _x25 _x24 _x42 _x41 _x38 _x37 _x35 _x33
  have h1 : p true 1 6 := Classical.byContradiction (fun t => c1985 h _x23 _x30 _x29 h0 _x25 _x24 _x33 t _x35 _x37 _x41)
  have h2 : ¬ p true 1 5 := fun t => c855 h h1 t _x38 _x33 _x34 _x41
  have h3 : p true 0 5 := Classical.byContradiction (fun t => c911 h _x23 _x24 _x25 t h0 _x29 _x30 h2)
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c906 h _x23 _x24 _x25 t h0 _x29 _x30 h2)
  exact c731 h h4 h3 _x35 _x33 _x37 _x41
theorem c2995 (_x29 : ¬ p true 1 3) (_x23 : ¬ p true 0 2) (_x25 : ¬ p true 0 4) (_x24 : ¬ p true 0 3) (_x42 : p true 5 6) (_x41 : p true 4 6) (_x36 : p true 2 6) (_x34 : p true 2 4) (_x38 : p true 3 5) (_x37 : p true 3 4) (_x35 : p true 2 5) (_x33 : p true 2 3) : False := by
  have h0 : p true 1 4 := Classical.byContradiction (fun t => c2994 h t _x29 _x23 _x25 _x24 _x42 _x41 _x34 _x38 _x37 _x35 _x33)
  have h1 : ¬ p true 1 6 := fun t => c839 h t h0 _x37 _x38 _x35 _x36
  have h2 : ¬ p true 1 5 := fun t => c837 h t h0 _x37 _x33 _x36 _x42
  have h3 : ¬ p true 1 2 := fun t => c787 h h0 t _x36 _x42 _x38 _x37
  exact c1990 h _x23 _x29 h3 h2 _x25 _x24 _x33 h1 _x35 _x37 _x41
theorem c2996 (_x23 : ¬ p true 0 2) (_x25 : ¬ p true 0 4) (_x42 : p true 5 6) (_x41 : p true 4 6) (_x36 : p true 2 6) (_x40 : p true 4 5) (_x34 : p true 2 4) (_x38 : p true 3 5) (_x37 : p true 3 4) (_x35 : p true 2 5) (_x33 : p true 2 3) : False := by
  have h0 : ¬ p true 0 3 := fun t => c2992 h t _x42 _x41 _x36 _x40 _x34 _x38 _x37 _x35 _x33
  have h1 : p true 1 3 := Classical.byContradiction (fun t => c2995 h t _x23 _x25 h0 _x42 _x41 _x36 _x34 _x38 _x37 _x35 _x33)
  have h2 : ¬ p true 1 6 := fun t => c803 h t h1 _x37 _x34 _x35 _x42
  have h3 : ¬ p true 1 5 := fun t => c793 h t h1 _x33 _x34 _x41 _x42
  have h4 : ¬ p true 1 4 := fun t => c813 h t h1 _x38 _x35 _x36 _x41
  have h5 : ¬ p true 1 2 := fun t => c765 h h1 t _x34 _x41 _x42 _x38
  have h6 : p true 0 6 := Classical.byContradiction (fun t => c903 h _x23 h0 _x25 t h5 h4 h3 h2)
  have h7 : p true 0 5 := Classical.byContradiction (fun t => c908 h _x23 h0 _x25 t h5 h4 h3 h2)
  exact c741 h h6 h7 _x40 _x37 _x33 _x36
theorem c2997 (_x30 : ¬ p true 1 4) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) (_x26 : ¬ p true 0 5) (_x25 : ¬ p true 0 4) (_x24 : ¬ p true 0 3) (_x42 : p true 5 6) (_x41 : p true 4 6) (_x36 : p true 2 6) (_x40 : p true 4 5) (_x38 : p true 3 5) (_x37 : p true 3 4) (_x35 : p true 2 5) (_x33 : p true 2 3) : False := by
  have h0 : ¬ p true 1 5 := fun t => c2126 h _x35 _x26 _x27 _x25 t _x33 _x29 _x30 _x37 _x41 _x42
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c2088 h _x24 _x26 _x33 _x27 _x30 t _x29 _x25 _x36 _x37 _x40)
  have h2 : p true 1 6 := Classical.byContradiction (fun t => c1918 h _x25 _x26 _x27 _x29 _x30 h0 t _x35 _x37 _x41 _x42)
  exact c767 h h2 h1 _x35 _x38 _x37 _x41
theorem c2998 (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) (_x33 : p true 2 3) (_x26 : ¬ p true 0 5) (_x25 : ¬ p true 0 4) (_x24 : ¬ p true 0 3) (_x42 : p true 5 6) (_x41 : p true 4 6) (_x36 : p true 2 6) (_x40 : p true 4 5) (_x38 : p true 3 5) (_x37 : p true 3 4) (_x35 : p true 2 5) : False := by
  have h0 : p true 1 4 := Classical.byContradiction (fun t => c2997 h t _x29 _x27 _x26 _x25 _x24 _x42 _x41 _x36 _x40 _x38 _x37 _x35 _x33)
  have h1 : ¬ p true 1 6 := fun t => c839 h t h0 _x37 _x38 _x35 _x36
  have h2 : ¬ p true 1 5 := fun t => c837 h t h0 _x37 _x33 _x36 _x42
  have h3 : ¬ p true 1 2 := fun t => c787 h h0 t _x36 _x42 _x38 _x37
  exact c1926 h _x25 _x26 _x27 _x29 h3 h2 h1 _x35 _x37 _x41 _x42
theorem c2999 (_x25 : ¬ p true 0 4) (_x42 : p true 5 6) (_x41 : p true 4 6) (_x36 : p true 2 6) (_x40 : p true 4 5) (_x34 : p true 2 4) (_x38 : p true 3 5) (_x37 : p true 3 4) (_x35 : p true 2 5) (_x33 : p true 2 3) : False := by
  have h0 : ¬ p true 0 3 := fun t => c2992 h t _x42 _x41 _x36 _x40 _x34 _x38 _x37 _x35 _x33
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c2996 h t _x25 _x42 _x41 _x36 _x40 _x34 _x38 _x37 _x35 _x33)
  have h2 : ¬ p true 0 5 := fun t => c625 h t h1 _x33 _x37 _x41 _x42
  have h3 : ¬ p true 0 6 := fun t => c623 h t h1 _x33 _x37 _x40 _x42
  have h4 : p true 1 3 := Classical.byContradiction (fun t => c2998 h t h3 _x33 h2 _x25 h0 _x42 _x41 _x36 _x40 _x38 _x37 _x35)
  have h5 : ¬ p true 1 6 := fun t => c803 h t h4 _x37 _x34 _x35 _x42
  have h6 : ¬ p true 1 5 := fun t => c793 h t h4 _x33 _x34 _x41 _x42
  have h7 : ¬ p true 1 4 := fun t => c813 h t h4 _x38 _x35 _x36 _x41
  have h8 : ¬ p true 1 2 := fun t => c765 h h4 t _x34 _x41 _x42 _x38
  exact c888 h h0 _x25 h2 h3 h8 h7 h6 h5
theorem c3000 (_x30 : ¬ p true 1 4) (_x29 : ¬ p true 1 3) (_x23 : ¬ p true 0 2) (_x26 : ¬ p true 0 5) (_x27 : ¬ p true 0 6) (_x24 : ¬ p true 0 3) (_x42 : p true 5 6) (_x41 : p true 4 6) (_x40 : p true 4 5) (_x38 : p true 3 5) (_x37 : p true 3 4) (_x35 : p true 2 5) (_x33 : p true 2 3) : False := by
  have h0 : p true 1 5 := Classical.byContradiction (fun t => c2028 h _x29 _x27 _x33 _x26 _x24 _x30 t _x23 _x38 _x40 _x41)
  have h1 : ¬ p true 1 6 := fun t => c851 h t h0 _x35 _x33 _x37 _x41
  have h2 : ¬ p true 1 2 := fun t => c745 h h0 t _x33 _x37 _x41 _x42
  exact c900 h _x23 _x24 _x26 _x27 h2 _x29 _x30 h1
theorem c3001 (_x29 : ¬ p true 1 3) (_x23 : ¬ p true 0 2) (_x26 : ¬ p true 0 5) (_x27 : ¬ p true 0 6) (_x24 : ¬ p true 0 3) (_x42 : p true 5 6) (_x41 : p true 4 6) (_x36 : p true 2 6) (_x40 : p true 4 5) (_x38 : p true 3 5) (_x37 : p true 3 4) (_x35 : p true 2 5) (_x33 : p true 2 3) : False := by
  have h0 : p true 1 4 := Classical.byContradiction (fun t => c3000 h t _x29 _x23 _x26 _x27 _x24 _x42 _x41 _x40 _x38 _x37 _x35 _x33)
  have h1 : ¬ p true 1 6 := fun t => c839 h t h0 _x37 _x38 _x35 _x36
  have h2 : ¬ p true 1 5 := fun t => c837 h t h0 _x37 _x33 _x36 _x42
  have h3 : ¬ p true 1 2 := fun t => c787 h h0 t _x36 _x42 _x38 _x37
  exact c899 h _x23 _x24 _x26 _x27 h3 _x29 h2 h1
theorem c3002 (_x42 : p true 5 6) (_x41 : p true 4 6) (_x33 : p true 2 3) (_x36 : p true 2 6) (_x40 : p true 4 5) (_x34 : p true 2 4) (_x38 : p true 3 5) (_x37 : p true 3 4) (_x35 : p true 2 5) : False := by
  have h0 : ¬ p true 0 3 := fun t => c2992 h t _x42 _x41 _x36 _x40 _x34 _x38 _x37 _x35 _x33
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c2999 h t _x42 _x41 _x36 _x40 _x34 _x38 _x37 _x35 _x33)
  have h2 : ¬ p true 0 6 := fun t => c707 h t h1 _x34 _x33 _x38 _x42
  have h3 : ¬ p true 0 5 := fun t => c717 h t h1 _x37 _x33 _x36 _x42
  have h4 : ¬ p true 0 2 := fun t => c667 h h1 t _x36 _x42 _x38 _x37
  have h5 : p true 1 3 := Classical.byContradiction (fun t => c3001 h t h4 h3 h2 h0 _x42 _x41 _x36 _x40 _x38 _x37 _x35 _x33)
  have h6 : ¬ p true 1 6 := fun t => c803 h t h5 _x37 _x34 _x35 _x42
  have h7 : ¬ p true 1 5 := fun t => c793 h t h5 _x33 _x34 _x41 _x42
  have h8 : ¬ p true 1 4 := fun t => c813 h t h5 _x38 _x35 _x36 _x41
  have h9 : ¬ p true 1 2 := fun t => c765 h h5 t _x34 _x41 _x42 _x38
  exact c898 h h4 h0 h3 h2 h9 h8 h7 h6
theorem c3003 (_x38 : p true 3 5) (_x37 : p true 3 4) (_x35 : p true 2 5) (_x11 : p false 1 6) (_x10 : p false 1 5) (_x9 : p false 1 4) (_x8 : p false 1 3) (_x7 : p false 1 2) (_x6 : p false 0 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) : False := by
  have h0 : ¬ p false 2 3 := fun t => c2930 h t _x11 _x10 _x9 _x8 _x7 _x6 _x5 _x4 _x3 _x2
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c12 h h0 t)
  have h2 : ¬ p true 3 6 := fun t => c2989 h t _x38 _x37 _x35 _x11 _x10 _x9 _x8 _x7 _x6 _x5 _x4 _x3 _x2
  have h3 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h2)
  have h4 : ¬ p false 2 4 := fun t => c212 h _x3 _x2 t _x9 _x11 h3
  have h5 : ¬ p false 4 5 := fun t => c602 h _x6 _x4 t _x10 _x8 h3
  have h6 : ¬ p false 2 6 := fun t => c222 h _x4 _x2 t h3 _x8 _x9
  have h7 : ¬ p false 4 6 := fun t => c196 h _x3 _x2 _x7 _x9 t h3
  have h8 : ¬ p false 5 6 := fun t => c316 h _x3 _x2 _x7 _x10 t h3
  have h9 : p true 2 4 := Classical.byContradiction (fun t => c13 h h4 t)
  have h10 : p true 4 5 := Classical.byContradiction (fun t => c19 h h5 t)
  have h11 : p true 2 6 := Classical.byContradiction (fun t => c15 h h6 t)
  have h12 : p true 4 6 := Classical.byContradiction (fun t => c20 h h7 t)
  have h13 : p true 5 6 := Classical.byContradiction (fun t => c21 h h8 t)
  exact c3002 h h13 h12 h1 h11 h10 h9 _x38 _x37 _x35
theorem c3004 (_x29 : ¬ p true 1 3) (_x24 : p true 0 3) (_x23 : ¬ p true 0 2) (_x39 : p true 3 6) (_x42 : p true 5 6) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x41 : p true 4 6) (_x40 : p true 4 5) (_x37 : p true 3 4) (_x35 : p true 2 5) (_x33 : p true 2 3) : False := by
  have h0 : ¬ p true 0 6 := fun t => c675 h t _x24 _x33 _x35 _x40 _x41
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c2956 h t _x29 _x24 _x23 _x34 _x42 _x36 _x40 _x39 _x37 _x35 _x33)
  have h2 : ¬ p true 1 6 := fun t => c843 h t h1 _x40 _x35 _x33 _x39
  exact c2260 h _x33 h2 _x35 _x29 _x34 h0 h1 _x37 _x39 _x41 _x42
theorem c3005 (_x24 : p true 0 3) (_x23 : ¬ p true 0 2) (_x25 : ¬ p true 0 4) (_x39 : p true 3 6) (_x42 : p true 5 6) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x41 : p true 4 6) (_x40 : p true 4 5) (_x37 : p true 3 4) (_x35 : p true 2 5) (_x33 : p true 2 3) : False := by
  have h0 : ¬ p true 0 6 := fun t => c675 h t _x24 _x33 _x35 _x40 _x41
  have h1 : ¬ p true 0 5 := fun t => c703 h t _x24 _x39 _x41 _x34 _x35
  have h2 : p true 1 3 := Classical.byContradiction (fun t => c3004 h t _x24 _x23 _x39 _x42 _x34 _x36 _x41 _x40 _x37 _x35 _x33)
  have h3 : ¬ p true 1 6 := fun t => c803 h t h2 _x37 _x34 _x35 _x42
  have h4 : ¬ p true 1 5 := fun t => c793 h t h2 _x33 _x34 _x41 _x42
  have h5 : ¬ p true 1 2 := fun t => c773 h h2 t _x35 _x40 _x41 _x39
  have h6 : ¬ p true 1 4 := fun t => c821 h t h2 _x39 _x36 _x35 _x40
  exact c893 h _x23 _x25 h1 h0 h5 h6 h4 h3
theorem c3006 (_x30 : ¬ p true 1 4) (_x29 : ¬ p true 1 3) (_x23 : ¬ p true 0 2) (_x25 : ¬ p true 0 4) (_x39 : p true 3 6) (_x42 : p true 5 6) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x41 : p true 4 6) (_x40 : p true 4 5) (_x37 : p true 3 4) (_x35 : p true 2 5) (_x33 : p true 2 3) : False := by
  have h0 : ¬ p true 0 3 := fun t => c3005 h t _x23 _x25 _x39 _x42 _x34 _x36 _x41 _x40 _x37 _x35 _x33
  have h1 : p true 0 5 := Classical.byContradiction (fun t => c2961 h _x30 _x25 _x29 t h0 _x23 _x34 _x42 _x36 _x40 _x39 _x37 _x35 _x33)
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c2968 h _x30 _x29 _x35 t _x25 h0 _x23 _x34 _x42 _x40 _x39 _x37)
  exact c731 h h2 h1 _x35 _x33 _x37 _x41
theorem c3007 (_x29 : ¬ p true 1 3) (_x23 : ¬ p true 0 2) (_x25 : ¬ p true 0 4) (_x39 : p true 3 6) (_x42 : p true 5 6) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x41 : p true 4 6) (_x40 : p true 4 5) (_x37 : p true 3 4) (_x35 : p true 2 5) (_x33 : p true 2 3) : False := by
  have h0 : ¬ p true 0 3 := fun t => c3005 h t _x23 _x25 _x39 _x42 _x34 _x36 _x41 _x40 _x37 _x35 _x33
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c3006 h t _x29 _x23 _x25 _x39 _x42 _x34 _x36 _x41 _x40 _x37 _x35 _x33)
  have h2 : ¬ p true 1 5 := fun t => c837 h t h1 _x37 _x33 _x36 _x42
  have h3 : ¬ p true 1 2 := fun t => c775 h h1 t _x35 _x42 _x39 _x37
  have h4 : ¬ p true 1 6 := fun t => c843 h t h1 _x40 _x35 _x33 _x39
  exact c1990 h _x23 _x29 h3 h2 _x25 h0 _x33 h4 _x35 _x37 _x41
theorem c3008 (_x23 : ¬ p true 0 2) (_x25 : ¬ p true 0 4) (_x33 : p true 2 3) (_x39 : p true 3 6) (_x42 : p true 5 6) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x41 : p true 4 6) (_x40 : p true 4 5) (_x37 : p true 3 4) (_x35 : p true 2 5) : False := by
  have h0 : ¬ p true 0 3 := fun t => c3005 h t _x23 _x25 _x39 _x42 _x34 _x36 _x41 _x40 _x37 _x35 _x33
  have h1 : p true 1 3 := Classical.byContradiction (fun t => c3007 h t _x23 _x25 _x39 _x42 _x34 _x36 _x41 _x40 _x37 _x35 _x33)
  have h2 : ¬ p true 1 6 := fun t => c803 h t h1 _x37 _x34 _x35 _x42
  have h3 : ¬ p true 1 5 := fun t => c793 h t h1 _x33 _x34 _x41 _x42
  have h4 : ¬ p true 1 2 := fun t => c773 h h1 t _x35 _x40 _x41 _x39
  have h5 : ¬ p true 1 4 := fun t => c821 h t h1 _x39 _x36 _x35 _x40
  exact c2986 h _x23 _x25 h4 h5 h3 h2 h0 _x34 _x39 _x37 _x35
theorem c3009 (_x29 : ¬ p true 1 3) (_x25 : ¬ p true 0 4) (_x39 : p true 3 6) (_x42 : p true 5 6) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x41 : p true 4 6) (_x40 : p true 4 5) (_x37 : p true 3 4) (_x35 : p true 2 5) (_x33 : p true 2 3) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c3008 h t _x25 _x33 _x39 _x42 _x34 _x36 _x41 _x40 _x37 _x35)
  have h1 : ¬ p true 0 3 := fun t => c669 h t h0 _x36 _x42 _x40 _x37
  have h2 : ¬ p true 0 5 := fun t => c631 h t h0 _x33 _x39 _x41 _x40
  have h3 : ¬ p true 0 6 := fun t => c651 h t h0 _x35 _x40 _x37 _x39
  have h4 : p true 1 4 := Classical.byContradiction (fun t => c2971 h t _x29 h1 h2 _x25 h3 _x34 _x42 _x36 _x40 _x39 _x37 _x35 _x33)
  have h5 : ¬ p true 1 6 := fun t => c843 h t h4 _x40 _x35 _x33 _x39
  exact c2260 h _x33 h5 _x35 _x29 _x34 h3 h4 _x37 _x39 _x41 _x42
theorem c3010 (_x25 : ¬ p true 0 4) (_x39 : p true 3 6) (_x33 : p true 2 3) (_x35 : p true 2 5) (_x42 : p true 5 6) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x41 : p true 4 6) (_x40 : p true 4 5) (_x37 : p true 3 4) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c3008 h t _x25 _x33 _x39 _x42 _x34 _x36 _x41 _x40 _x37 _x35)
  have h1 : ¬ p true 0 6 := fun t => c651 h t h0 _x35 _x40 _x37 _x39
  have h2 : ¬ p true 0 5 := fun t => c631 h t h0 _x33 _x39 _x41 _x40
  have h3 : ¬ p true 0 3 := fun t => c669 h t h0 _x36 _x42 _x40 _x37
  have h4 : p true 1 3 := Classical.byContradiction (fun t => c3009 h t _x25 _x39 _x42 _x34 _x36 _x41 _x40 _x37 _x35 _x33)
  have h5 : ¬ p true 1 6 := fun t => c803 h t h4 _x37 _x34 _x35 _x42
  have h6 : ¬ p true 1 5 := fun t => c793 h t h4 _x33 _x34 _x41 _x42
  have h7 : ¬ p true 1 2 := fun t => c773 h h4 t _x35 _x40 _x41 _x39
  have h8 : ¬ p true 1 4 := fun t => c821 h t h4 _x39 _x36 _x35 _x40
  exact c888 h h3 _x25 h2 h1 h7 h8 h6 h5
theorem c3011 (_x29 : ¬ p true 1 3) (_x39 : p true 3 6) (_x42 : p true 5 6) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x41 : p true 4 6) (_x40 : p true 4 5) (_x37 : p true 3 4) (_x35 : p true 2 5) (_x33 : p true 2 3) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c3010 h t _x39 _x33 _x35 _x42 _x34 _x36 _x41 _x40 _x37)
  have h1 : ¬ p true 0 6 := fun t => c715 h t h0 _x37 _x33 _x35 _x42
  have h2 : ¬ p true 0 3 := fun t => c681 h h0 t _x33 _x36 _x42 _x40
  have h3 : ¬ p true 0 2 := fun t => c633 h h0 t _x33 _x39 _x42 _x40
  have h4 : ¬ p true 0 5 := fun t => c709 h t h0 _x34 _x33 _x39 _x42
  have h5 : p true 1 4 := Classical.byContradiction (fun t => c2964 h t h1 _x29 h4 h2 h3 _x34 _x42 _x36 _x40 _x39 _x37 _x35 _x33)
  have h6 : ¬ p true 1 6 := fun t => c843 h t h5 _x40 _x35 _x33 _x39
  exact c2260 h _x33 h6 _x35 _x29 _x34 h1 h5 _x37 _x39 _x41 _x42
theorem c3012 (_x39 : p true 3 6) (_x37 : p true 3 4) (_x33 : p true 2 3) (_x35 : p true 2 5) (_x42 : p true 5 6) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x41 : p true 4 6) (_x40 : p true 4 5) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c3010 h t _x39 _x33 _x35 _x42 _x34 _x36 _x41 _x40 _x37)
  have h1 : ¬ p true 0 5 := fun t => c709 h t h0 _x34 _x33 _x39 _x42
  have h2 : ¬ p true 0 2 := fun t => c633 h h0 t _x33 _x39 _x42 _x40
  have h3 : ¬ p true 0 3 := fun t => c681 h h0 t _x33 _x36 _x42 _x40
  have h4 : ¬ p true 0 6 := fun t => c715 h t h0 _x37 _x33 _x35 _x42
  have h5 : p true 1 3 := Classical.byContradiction (fun t => c3011 h t _x39 _x42 _x34 _x36 _x41 _x40 _x37 _x35 _x33)
  have h6 : ¬ p true 1 6 := fun t => c803 h t h5 _x37 _x34 _x35 _x42
  have h7 : ¬ p true 1 5 := fun t => c793 h t h5 _x33 _x34 _x41 _x42
  have h8 : ¬ p true 1 2 := fun t => c773 h h5 t _x35 _x40 _x41 _x39
  have h9 : ¬ p true 1 4 := fun t => c821 h t h5 _x39 _x36 _x35 _x40
  exact c898 h h2 h3 h1 h4 h8 h9 h7 h6
theorem c3013 (_x37 : p true 3 4) (_x35 : p true 2 5) (_x11 : p false 1 6) (_x10 : p false 1 5) (_x9 : p false 1 4) (_x8 : p false 1 3) (_x7 : p false 1 2) (_x6 : p false 0 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) : False := by
  have h0 : ¬ p false 2 3 := fun t => c2930 h t _x11 _x10 _x9 _x8 _x7 _x6 _x5 _x4 _x3 _x2
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c12 h h0 t)
  have h2 : ¬ p true 3 5 := fun t => c3003 h t _x37 _x35 _x11 _x10 _x9 _x8 _x7 _x6 _x5 _x4 _x3 _x2
  have h3 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h2)
  have h4 : ¬ p false 4 5 := fun t => c72 h _x4 _x2 _x7 _x8 h3 t
  have h5 : ¬ p false 4 6 := fun t => c614 h _x6 _x5 h3 _x8 _x9 t
  have h6 : ¬ p false 2 6 := fun t => c378 h _x6 _x5 h3 _x8 _x7 t
  have h7 : ¬ p false 2 4 := fun t => c134 h _x5 _x4 t _x7 _x8 h3
  have h8 : ¬ p false 5 6 := fun t => c586 h _x6 _x4 _x9 _x8 h3 t
  have h9 : ¬ p false 3 6 := fun t => c592 h _x5 _x4 _x9 _x11 t h3
  have h10 : p true 4 5 := Classical.byContradiction (fun t => c19 h h4 t)
  have h11 : p true 4 6 := Classical.byContradiction (fun t => c20 h h5 t)
  have h12 : p true 2 6 := Classical.byContradiction (fun t => c15 h h6 t)
  have h13 : p true 2 4 := Classical.byContradiction (fun t => c13 h h7 t)
  have h14 : p true 5 6 := Classical.byContradiction (fun t => c21 h h8 t)
  have h15 : p true 3 6 := Classical.byContradiction (fun t => c18 h h9 t)
  exact c3012 h h15 _x37 h1 _x35 h14 h13 h12 h11 h10
theorem c3014 (_x32 : ¬ p true 1 6) (_x30 : ¬ p true 1 4) (_x29 : ¬ p true 1 3) (_x26 : ¬ p true 0 5) (_x23 : ¬ p true 0 2) (_x27 : ¬ p true 0 6) (_x25 : ¬ p true 0 4) (_x38 : p true 3 5) (_x34 : p true 2 4) (_x39 : p true 3 6) (_x41 : p true 4 6) : False := by
  have h0 : p true 1 5 := Classical.byContradiction (fun t => c892 h _x23 _x25 _x26 _x27 _x29 _x30 t _x32)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c895 h _x23 _x25 _x26 _x27 t _x29 _x30 _x32)
  exact c763 h h0 h1 _x34 _x41 _x39 _x38
theorem c3015 (_x30 : ¬ p true 1 4) (_x29 : ¬ p true 1 3) (_x26 : ¬ p true 0 5) (_x23 : ¬ p true 0 2) (_x27 : ¬ p true 0 6) (_x25 : ¬ p true 0 4) (_x38 : p true 3 5) (_x34 : p true 2 4) (_x39 : p true 3 6) (_x41 : p true 4 6) (_x40 : p true 4 5) (_x33 : p true 2 3) : False := by
  have h0 : p true 1 6 := Classical.byContradiction (fun t => c3014 h t _x30 _x29 _x26 _x23 _x27 _x25 _x38 _x34 _x39 _x41)
  have h1 : ¬ p true 1 5 := fun t => c859 h h0 t _x40 _x34 _x33 _x39
  have h2 : ¬ p true 1 2 := fun t => c747 h h0 t _x33 _x38 _x40 _x41
  exact c896 h _x23 _x25 _x26 _x27 h2 _x29 _x30 h1
theorem c3016 (_x29 : ¬ p true 1 3) (_x26 : ¬ p true 0 5) (_x23 : ¬ p true 0 2) (_x27 : ¬ p true 0 6) (_x25 : ¬ p true 0 4) (_x38 : p true 3 5) (_x34 : p true 2 4) (_x39 : p true 3 6) (_x41 : p true 4 6) (_x40 : p true 4 5) (_x35 : p true 2 5) (_x33 : p true 2 3) : False := by
  have h0 : p true 1 4 := Classical.byContradiction (fun t => c3015 h t _x29 _x26 _x23 _x27 _x25 _x38 _x34 _x39 _x41 _x40 _x33)
  have h1 : ¬ p true 1 2 := fun t => c769 h h0 t _x35 _x38 _x39 _x41
  have h2 : ¬ p true 1 5 := fun t => c849 h t h0 _x41 _x39 _x33 _x35
  have h3 : ¬ p true 1 6 := fun t => c843 h t h0 _x40 _x35 _x33 _x39
  exact c894 h _x23 _x25 _x26 _x27 h1 _x29 h2 h3
theorem c3017 (_x24 : p true 0 3) (_x38 : p true 3 5) (_x42 : p true 5 6) (_x34 : p true 2 4) (_x39 : p true 3 6) (_x36 : p true 2 6) (_x41 : p true 4 6) (_x40 : p true 4 5) (_x35 : p true 2 5) (_x33 : p true 2 3) : False := by
  have h0 : ¬ p true 0 4 := fun t => c701 h t _x24 _x39 _x36 _x35 _x40
  have h1 : ¬ p true 0 6 := fun t => c675 h t _x24 _x33 _x35 _x40 _x41
  have h2 : ¬ p true 0 2 := fun t => c653 h _x24 t _x35 _x40 _x41 _x39
  have h3 : ¬ p true 0 5 := fun t => c703 h t _x24 _x39 _x41 _x34 _x35
  have h4 : p true 1 3 := Classical.byContradiction (fun t => c3016 h t h3 h2 h1 h0 _x38 _x34 _x39 _x41 _x40 _x35 _x33)
  have h5 : ¬ p true 1 5 := fun t => c793 h t h4 _x33 _x34 _x41 _x42
  have h6 : ¬ p true 1 6 := fun t => c795 h t h4 _x33 _x35 _x40 _x41
  have h7 : ¬ p true 1 2 := fun t => c773 h h4 t _x35 _x40 _x41 _x39
  have h8 : ¬ p true 1 4 := fun t => c813 h t h4 _x38 _x35 _x36 _x41
  exact c893 h h2 h0 h3 h1 h7 h8 h5 h6
theorem c3018 (_x25 : ¬ p true 0 4) (_x32 : ¬ p true 1 6) (_x23 : ¬ p true 0 2) (_x27 : ¬ p true 0 6) (_x30 : ¬ p true 1 4) (_x29 : ¬ p true 1 3) (_x24 : ¬ p true 0 3) (_x38 : p true 3 5) (_x34 : p true 2 4) (_x39 : p true 3 6) (_x41 : p true 4 6) : False := by
  have h0 : p true 1 5 := Classical.byContradiction (fun t => c902 h _x23 _x24 _x25 _x27 _x29 _x30 t _x32)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c905 h _x23 _x24 _x25 _x27 t _x29 _x30 _x32)
  exact c763 h h0 h1 _x34 _x41 _x39 _x38
theorem c3019 (_x32 : ¬ p true 1 6) (_x23 : ¬ p true 0 2) (_x27 : ¬ p true 0 6) (_x30 : ¬ p true 1 4) (_x29 : ¬ p true 1 3) (_x24 : ¬ p true 0 3) (_x38 : p true 3 5) (_x42 : p true 5 6) (_x34 : p true 2 4) (_x39 : p true 3 6) (_x41 : p true 4 6) (_x40 : p true 4 5) (_x33 : p true 2 3) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c3018 h t _x32 _x23 _x27 _x30 _x29 _x24 _x38 _x34 _x39 _x41)
  have h1 : ¬ p true 0 5 := fun t => c709 h t h0 _x34 _x33 _x39 _x42
  have h2 : p true 1 5 := Classical.byContradiction (fun t => c2028 h _x29 _x27 _x33 h1 _x24 _x30 t _x23 _x38 _x40 _x41)
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c900 h _x23 _x24 h1 _x27 t _x29 _x30 _x32)
  exact c763 h h2 h3 _x34 _x41 _x39 _x38
theorem c3020 (_x23 : ¬ p true 0 2) (_x27 : ¬ p true 0 6) (_x30 : ¬ p true 1 4) (_x29 : ¬ p true 1 3) (_x24 : ¬ p true 0 3) (_x38 : p true 3 5) (_x42 : p true 5 6) (_x34 : p true 2 4) (_x39 : p true 3 6) (_x41 : p true 4 6) (_x40 : p true 4 5) (_x35 : p true 2 5) (_x33 : p true 2 3) : False := by
  have h0 : p true 1 6 := Classical.byContradiction (fun t => c3019 h t _x23 _x27 _x30 _x29 _x24 _x38 _x42 _x34 _x39 _x41 _x40 _x33)
  have h1 : ¬ p true 1 5 := fun t => c859 h h0 t _x40 _x34 _x33 _x39
  have h2 : ¬ p true 1 2 := fun t => c747 h h0 t _x33 _x38 _x40 _x41
  have h3 : p true 0 5 := Classical.byContradiction (fun t => c2028 h _x29 _x27 _x33 t _x24 _x30 h1 _x23 _x38 _x40 _x41)
  have h4 : p true 0 4 := Classical.byContradiction (fun t => c906 h _x23 _x24 t _x27 h2 _x29 _x30 h1)
  exact c729 h h3 h4 _x41 _x39 _x33 _x35
theorem c3021 (_x32 : ¬ p true 1 6) (_x25 : ¬ p true 0 4) (_x26 : ¬ p true 0 5) (_x27 : ¬ p true 0 6) (_x30 : ¬ p true 1 4) (_x29 : ¬ p true 1 3) (_x24 : ¬ p true 0 3) (_x39 : p true 3 6) (_x41 : p true 4 6) (_x40 : p true 4 5) (_x33 : p true 2 3) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c890 h _x24 _x25 _x26 _x27 t _x29 _x30 _x32)
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c887 h _x24 _x25 _x26 _x27 _x29 _x30 t _x32)
  exact c751 h h1 h0 _x33 _x39 _x41 _x40
theorem c3022 (_x27 : ¬ p true 0 6) (_x30 : ¬ p true 1 4) (_x33 : p true 2 3) (_x29 : ¬ p true 1 3) (_x24 : ¬ p true 0 3) (_x38 : p true 3 5) (_x42 : p true 5 6) (_x34 : p true 2 4) (_x39 : p true 3 6) (_x41 : p true 4 6) (_x40 : p true 4 5) (_x35 : p true 2 5) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c3020 h t _x27 _x30 _x29 _x24 _x38 _x42 _x34 _x39 _x41 _x40 _x35 _x33)
  have h1 : ¬ p true 0 5 := fun t => c631 h t h0 _x33 _x39 _x41 _x40
  have h2 : ¬ p true 0 4 := fun t => c629 h t h0 _x33 _x38 _x42 _x41
  have h3 : p true 1 6 := Classical.byContradiction (fun t => c3021 h t h2 h1 _x27 _x30 _x29 _x24 _x39 _x41 _x40 _x33)
  have h4 : ¬ p true 1 5 := fun t => c859 h h3 t _x40 _x34 _x33 _x39
  have h5 : ¬ p true 1 2 := fun t => c747 h h3 t _x33 _x38 _x40 _x41
  exact c891 h _x24 h2 h1 _x27 h5 _x29 _x30 h4
theorem c3023 (_x30 : ¬ p true 1 4) (_x29 : ¬ p true 1 3) (_x24 : ¬ p true 0 3) (_x38 : p true 3 5) (_x42 : p true 5 6) (_x34 : p true 2 4) (_x39 : p true 3 6) (_x41 : p true 4 6) (_x40 : p true 4 5) (_x16 : p false 3 4) (_x35 : p true 2 5) (_x33 : p true 2 3) (_x4 : p false 0 4) : False := by
  have h0 : ¬ p true 0 6 := fun t => c2393 h _x33 _x35 _x4 _x30 t _x16 _x38 _x39 _x40 _x41
  exact c3022 h h0 _x30 _x33 _x29 _x24 _x38 _x42 _x34 _x39 _x41 _x40 _x35
theorem c3024 (_x23 : ¬ p true 0 2) (_x32 : ¬ p true 1 6) (_x31 : ¬ p true 1 5) (_x27 : ¬ p true 0 6) (_x28 : ¬ p true 1 2) (_x29 : ¬ p true 1 3) (_x24 : ¬ p true 0 3) (_x39 : p true 3 6) (_x41 : p true 4 6) (_x35 : p true 2 5) (_x33 : p true 2 3) : False := by
  have h0 : p true 0 5 := Classical.byContradiction (fun t => c899 h _x23 _x24 t _x27 _x28 _x29 _x31 _x32)
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c904 h _x23 _x24 t _x27 _x28 _x29 _x31 _x32)
  exact c729 h h0 h1 _x41 _x39 _x33 _x35
theorem c3025 (_x29 : ¬ p true 1 3) (_x24 : ¬ p true 0 3) (_x4 : p false 0 4) (_x38 : p true 3 5) (_x42 : p true 5 6) (_x34 : p true 2 4) (_x39 : p true 3 6) (_x41 : p true 4 6) (_x40 : p true 4 5) (_x16 : p false 3 4) (_x35 : p true 2 5) (_x33 : p true 2 3) : False := by
  have h0 : p true 1 4 := Classical.byContradiction (fun t => c3023 h t _x29 _x24 _x38 _x42 _x34 _x39 _x41 _x40 _x16 _x35 _x33 _x4)
  have h1 : ¬ p true 1 2 := fun t => c769 h h0 t _x35 _x38 _x39 _x41
  have h2 : ¬ p true 0 6 := fun t => c2371 h h0 t _x38 _x39 _x40 _x41 _x42
  have h3 : ¬ p true 1 5 := fun t => c849 h t h0 _x41 _x39 _x33 _x35
  have h4 : ¬ p true 1 6 := fun t => c843 h t h0 _x40 _x35 _x33 _x39
  have h5 : p true 0 2 := Classical.byContradiction (fun t => c3024 h t h4 h3 h2 h1 _x29 _x24 _x39 _x41 _x35 _x33)
  have h6 : ¬ p true 0 5 := fun t => c631 h t h5 _x33 _x39 _x41 _x40
  have h7 : ¬ p true 0 4 := fun t => c629 h t h5 _x33 _x38 _x42 _x41
  exact c889 h _x24 h7 h6 h2 h1 _x29 h3 h4
theorem c3026 (_x23 : ¬ p true 0 2) (_x27 : ¬ p true 0 6) (_x30 : ¬ p true 1 4) (_x28 : ¬ p true 1 2) (_x32 : ¬ p true 1 6) (_x31 : ¬ p true 1 5) (_x24 : ¬ p true 0 3) (_x42 : p true 5 6) (_x34 : p true 2 4) (_x39 : p true 3 6) (_x33 : p true 2 3) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c903 h _x23 _x24 t _x27 _x28 _x30 _x31 _x32)
  have h1 : p true 0 5 := Classical.byContradiction (fun t => c898 h _x23 _x24 t _x27 _x28 _x30 _x31 _x32)
  exact c709 h h1 h0 _x34 _x33 _x39 _x42
theorem c3027 (_x35 : p true 2 5) (_x11 : p false 1 6) (_x10 : p false 1 5) (_x9 : p false 1 4) (_x8 : p false 1 3) (_x7 : p false 1 2) (_x6 : p false 0 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) : False := by
  have h0 : ¬ p false 2 3 := fun t => c2930 h t _x11 _x10 _x9 _x8 _x7 _x6 _x5 _x4 _x3 _x2
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c12 h h0 t)
  have h2 : ¬ p true 3 4 := fun t => c3013 h t _x35 _x11 _x10 _x9 _x8 _x7 _x6 _x5 _x4 _x3 _x2
  have h3 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h2)
  have h4 : ¬ p false 4 5 := fun t => c620 h _x6 _x5 t h3 _x8 _x11
  have h5 : ¬ p false 4 6 := fun t => c610 h _x6 _x5 _x10 _x8 h3 t
  have h6 : ¬ p false 2 6 := fun t => c218 h _x4 _x2 t _x11 _x8 h3
  have h7 : ¬ p false 3 6 := fun t => c198 h _x4 _x2 _x7 _x11 t h3
  have h8 : ¬ p false 2 4 := fun t => c244 h _x6 _x3 h3 t _x7 _x11
  have h9 : ¬ p false 5 6 := fun t => c596 h _x5 _x4 h3 _x8 _x11 t
  have h10 : ¬ p false 3 5 := fun t => c616 h _x6 _x5 t h3 _x9 _x11
  have h11 : p true 4 5 := Classical.byContradiction (fun t => c19 h h4 t)
  have h12 : p true 4 6 := Classical.byContradiction (fun t => c20 h h5 t)
  have h13 : p true 2 6 := Classical.byContradiction (fun t => c15 h h6 t)
  have h14 : p true 3 6 := Classical.byContradiction (fun t => c18 h h7 t)
  have h15 : p true 2 4 := Classical.byContradiction (fun t => c13 h h8 t)
  have h16 : p true 5 6 := Classical.byContradiction (fun t => c21 h h9 t)
  have h17 : p true 3 5 := Classical.byContradiction (fun t => c17 h h10 t)
  have h18 : ¬ p true 0 3 := fun t => c3017 h t h17 h16 h15 h14 h13 h12 h11 _x35 h1
  have h19 : p true 1 3 := Classical.byContradiction (fun t => c3025 h t h18 _x4 h17 h16 h15 h14 h12 h11 h3 _x35 h1)
  have h20 : ¬ p true 1 5 := fun t => c793 h t h19 h1 h15 h12 h16
  have h21 : ¬ p true 1 6 := fun t => c795 h t h19 h1 _x35 h11 h12
  have h22 : ¬ p true 1 2 := fun t => c773 h h19 t _x35 h11 h12 h14
  have h23 : ¬ p true 1 4 := fun t => c813 h t h19 h17 _x35 h13 h12
  have h24 : ¬ p true 0 6 := fun t => c2393 h h1 _x35 _x4 h23 t h3 h17 h14 h11 h12
  have h25 : p true 0 2 := Classical.byContradiction (fun t => c3026 h t h24 h23 h22 h21 h20 h18 h16 h15 h14 h1)
  have h26 : ¬ p true 0 5 := fun t => c631 h t h25 h1 h14 h12 h11
  have h27 : ¬ p true 0 4 := fun t => c629 h t h25 h1 h17 h16 h12
  exact c888 h h18 h27 h26 h24 h22 h23 h20 h21
theorem c3028 (_x11 : p false 1 6) (_x10 : p false 1 5) (_x2 : p false 0 2) (_x9 : p false 1 4) (_x8 : p false 1 3) (_x7 : p false 1 2) (_x6 : p false 0 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) : False := by
  have h0 : ¬ p true 2 5 := fun t => c3027 h t _x11 _x10 _x9 _x8 _x7 _x6 _x5 _x4 _x3 _x2
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h0)
  have h2 : ¬ p false 3 6 := fun t => c332 h _x3 _x2 h1 _x10 _x11 t
  have h3 : ¬ p false 3 4 := fun t => c122 h _x5 _x3 t _x9 _x7 h1
  have h4 : ¬ p false 4 6 := fun t => c486 h _x5 _x4 t _x11 _x7 h1
  have h5 : ¬ p false 4 5 := fun t => c108 h _x4 _x3 _x8 _x7 h1 t
  have h6 : ¬ p false 3 5 := fun t => c334 h _x6 _x2 h1 t _x8 _x11
  have h7 : ¬ p false 5 6 := fun t => c346 h _x6 _x3 _x8 _x7 h1 t
  have h8 : p true 3 6 := Classical.byContradiction (fun t => c18 h h2 t)
  have h9 : p true 3 4 := Classical.byContradiction (fun t => c16 h h3 t)
  have h10 : p true 4 6 := Classical.byContradiction (fun t => c20 h h4 t)
  have h11 : p true 4 5 := Classical.byContradiction (fun t => c19 h h5 t)
  have h12 : p true 3 5 := Classical.byContradiction (fun t => c17 h h6 t)
  have h13 : p true 5 6 := Classical.byContradiction (fun t => c21 h h7 t)
  exact c2332 h h9 h12 h13 h10 h11 h8
theorem c3029 (_x40 : p true 4 5) (_x36 : p true 2 6) (_x33 : p true 2 3) (_x34 : p true 2 4) (_x39 : p true 3 6) (_x41 : p true 4 6) (_x37 : p true 3 4) (_x35 : p true 2 5) (_x10 : p false 1 5) (_x9 : p false 1 4) (_x8 : p false 1 3) (_x6 : p false 0 6) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) : False := by
  have h0 : ¬ p true 3 5 := fun t => c2954 h _x41 _x40 _x39 t _x37 _x35 _x33 _x10 _x9 _x8 _x6 _x3 _x2
  have h1 : ¬ p true 5 6 := fun t => c3012 h _x39 _x37 _x33 _x35 t _x34 _x36 _x41 _x40
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h0)
  have h3 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h1)
  exact c586 h _x6 _x4 _x9 _x8 h2 h3
theorem c3030 (_x36 : p true 2 6) (_x33 : p true 2 3) (_x34 : p true 2 4) (_x39 : p true 3 6) (_x41 : p true 4 6) (_x37 : p true 3 4) (_x35 : p true 2 5) (_x10 : p false 1 5) (_x9 : p false 1 4) (_x8 : p false 1 3) (_x7 : p false 1 2) (_x6 : p false 0 6) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) : False := by
  have h0 : ¬ p true 4 5 := fun t => c3029 h t _x36 _x33 _x34 _x39 _x41 _x37 _x35 _x10 _x9 _x8 _x6 _x4 _x3 _x2
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h0)
  have h2 : ¬ p false 3 5 := fun t => c76 h _x3 _x2 _x7 _x9 h1 t
  have h3 : ¬ p false 5 6 := fun t => c430 h _x6 _x2 _x7 _x9 h1 t
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c17 h h2 t)
  have h5 : p true 5 6 := Classical.byContradiction (fun t => c21 h h3 t)
  exact c2988 h h5 _x34 _x33 _x41 _x36 _x39 h4 _x37 _x35
theorem c3031 (_x15 : p false 2 6) (_x39 : p true 3 6) (_x41 : p true 4 6) (_x37 : p true 3 4) (_x35 : p true 2 5) (_x9 : p false 1 4) (_x8 : p false 1 3) (_x7 : p false 1 2) (_x6 : p false 0 6) (_x5 : p false 0 5) (_x4 : p false 0 4) : False := by
  have h0 : ¬ p false 5 6 := fun t => c468 h _x5 _x4 _x9 _x7 _x15 t
  have h1 : ¬ p false 4 5 := fun t => c498 h _x6 _x5 t _x9 _x7 _x15
  have h2 : ¬ p false 3 5 := fun t => c378 h _x6 _x5 t _x8 _x7 _x15
  have h3 : p true 5 6 := Classical.byContradiction (fun t => c21 h h0 t)
  have h4 : p true 4 5 := Classical.byContradiction (fun t => c19 h h1 t)
  have h5 : p true 3 5 := Classical.byContradiction (fun t => c17 h h2 t)
  exact c2329 h _x35 _x37 h5 _x39 h4 _x41 h3
theorem c3032 (_x33 : ¬ p true 2 3) (_x36 : p true 2 6) (_x39 : p true 3 6) (_x41 : p true 4 6) (_x37 : p true 3 4) (_x10 : p false 1 5) (_x9 : p false 1 4) (_x7 : p false 1 2) (_x6 : p false 0 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) : False := by
  have h0 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h1 : ¬ p false 4 5 := fun t => c116 h _x4 _x3 h0 _x7 _x10 t
  have h2 : ¬ p false 5 6 := fun t => c354 h _x6 _x3 h0 _x7 _x10 t
  have h3 : ¬ p false 3 5 := fun t => c130 h _x5 _x4 _x9 _x7 h0 t
  have h4 : p true 4 5 := Classical.byContradiction (fun t => c19 h h1 t)
  have h5 : p true 5 6 := Classical.byContradiction (fun t => c21 h h2 t)
  have h6 : p true 3 5 := Classical.byContradiction (fun t => c17 h h3 t)
  exact c2095 h _x33 _x36 _x37 h6 _x39 h4 _x41 h5
theorem c3033 (_x39 : p true 3 6) (_x41 : p true 4 6) (_x37 : p true 3 4) (_x35 : p true 2 5) (_x10 : p false 1 5) (_x9 : p false 1 4) (_x8 : p false 1 3) (_x7 : p false 1 2) (_x6 : p false 0 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) : False := by
  have h0 : ¬ p false 2 6 := fun t => c3031 h t _x39 _x41 _x37 _x35 _x9 _x8 _x7 _x6 _x5 _x4
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c15 h h0 t)
  have h2 : p true 2 3 := Classical.byContradiction (fun t => c3032 h t h1 _x39 _x41 _x37 _x10 _x9 _x7 _x6 _x5 _x4 _x3)
  have h3 : ¬ p true 2 4 := fun t => c3030 h h1 h2 t _x39 _x41 _x37 _x35 _x10 _x9 _x8 _x7 _x6 _x4 _x3 _x2
  have h4 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h3)
  have h5 : ¬ p false 3 5 := fun t => c92 h _x3 _x2 h4 _x9 _x10 t
  have h6 : ¬ p false 4 5 := fun t => c106 h _x5 _x3 _x8 _x7 h4 t
  have h7 : ¬ p false 5 6 := fun t => c442 h _x6 _x2 h4 _x9 _x10 t
  have h8 : p true 3 5 := Classical.byContradiction (fun t => c17 h h5 t)
  have h9 : p true 4 5 := Classical.byContradiction (fun t => c19 h h6 t)
  have h10 : p true 5 6 := Classical.byContradiction (fun t => c21 h h7 t)
  exact c2329 h _x35 _x37 h8 _x39 h9 _x41 h10
theorem c3034 (_x41 : p true 4 6) (_x37 : p true 3 4) (_x2 : p false 0 2) (_x35 : p true 2 5) (_x10 : p false 1 5) (_x9 : p false 1 4) (_x8 : p false 1 3) (_x7 : p false 1 2) (_x6 : p false 0 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) : False := by
  have h0 : ¬ p true 3 6 := fun t => c3033 h t _x41 _x37 _x35 _x10 _x9 _x8 _x7 _x6 _x5 _x4 _x3 _x2
  have h1 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h0)
  have h2 : ¬ p false 2 4 := fun t => c210 h _x6 _x2 t _x9 _x8 h1
  have h3 : ¬ p false 3 5 := fun t => c590 h _x6 _x4 _x9 _x10 t h1
  have h4 : ¬ p false 2 3 := fun t => c250 h _x6 _x4 _x9 _x7 t h1
  have h5 : ¬ p false 4 5 := fun t => c602 h _x6 _x4 t _x10 _x8 h1
  have h6 : ¬ p false 2 6 := fun t => c222 h _x4 _x2 t h1 _x8 _x9
  have h7 : ¬ p false 5 6 := fun t => c316 h _x3 _x2 _x7 _x10 t h1
  have h8 : p true 2 4 := Classical.byContradiction (fun t => c13 h h2 t)
  have h9 : p true 3 5 := Classical.byContradiction (fun t => c17 h h3 t)
  have h10 : p true 2 3 := Classical.byContradiction (fun t => c12 h h4 t)
  have h11 : p true 4 5 := Classical.byContradiction (fun t => c19 h h5 t)
  have h12 : p true 2 6 := Classical.byContradiction (fun t => c15 h h6 t)
  have h13 : p true 5 6 := Classical.byContradiction (fun t => c21 h h7 t)
  exact c3002 h h13 _x41 h10 h12 h11 h8 h9 _x37 _x35
theorem c3035 (_x37 : p true 3 4) (_x35 : p true 2 5) (_x2 : p false 0 2) (_x3 : p false 0 3) (_x10 : p false 1 5) (_x9 : p false 1 4) (_x8 : p false 1 3) (_x7 : p false 1 2) (_x6 : p false 0 6) (_x5 : p false 0 5) (_x4 : p false 0 4) : False := by
  have h0 : ¬ p true 4 6 := fun t => c3034 h t _x37 _x2 _x35 _x10 _x9 _x8 _x7 _x6 _x5 _x4 _x3
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h0)
  have h2 : ¬ p false 2 3 := fun t => c202 h _x6 _x2 t _x8 _x9 h1
  have h3 : ¬ p false 2 6 := fun t => c228 h _x4 _x3 _x8 _x7 t h1
  have h4 : ¬ p false 5 6 := fun t => c432 h _x5 _x2 _x7 _x9 h1 t
  have h5 : ¬ p false 3 6 := fun t => c582 h _x5 _x3 t h1 _x9 _x10
  have h6 : ¬ p false 4 5 := fun t => c554 h _x6 _x3 _x8 _x10 t h1
  have h7 : ¬ p false 2 4 := fun t => c226 h _x6 _x3 _x8 _x7 t h1
  have h8 : ¬ p false 3 5 := fun t => c614 h _x6 _x5 t _x8 _x9 h1
  have h9 : p true 2 3 := Classical.byContradiction (fun t => c12 h h2 t)
  have h10 : p true 2 6 := Classical.byContradiction (fun t => c15 h h3 t)
  have h11 : p true 5 6 := Classical.byContradiction (fun t => c21 h h4 t)
  have h12 : p true 3 6 := Classical.byContradiction (fun t => c18 h h5 t)
  have h13 : p true 4 5 := Classical.byContradiction (fun t => c19 h h6 t)
  have h14 : p true 2 4 := Classical.byContradiction (fun t => c13 h h7 t)
  have h15 : p true 3 5 := Classical.byContradiction (fun t => c17 h h8 t)
  exact c2973 h h14 h11 h9 _x35 h10 h13 h12 h15 _x37
theorem c3036 (_x35 : p true 2 5) (_x10 : p false 1 5) (_x9 : p false 1 4) (_x8 : p false 1 3) (_x7 : p false 1 2) (_x6 : p false 0 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) : False := by
  have h0 : ¬ p false 1 6 := fun t => c3028 h t _x10 _x2 _x9 _x8 _x7 _x6 _x5 _x4 _x3
  have h1 : p true 1 6 := Classical.byContradiction (fun t => c11 h h0 t)
  have h2 : ¬ p true 3 4 := fun t => c3035 h t _x35 _x2 _x3 _x10 _x9 _x8 _x7 _x6 _x5 _x4
  have h3 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h2)
  have h4 : ¬ p false 4 6 := fun t => c610 h _x6 _x5 _x10 _x8 h3 t
  have h5 : ¬ p false 4 5 := fun t => c80 h _x3 _x2 _x7 _x10 t h3
  have h6 : ¬ p false 2 6 := fun t => c242 h _x6 _x3 h3 _x9 _x7 t
  have h7 : ¬ p false 2 4 := fun t => c94 h _x5 _x2 t h3 _x8 _x10
  have h8 : ¬ p false 2 3 := fun t => c140 h _x5 _x4 h3 t _x7 _x10
  have h9 : ¬ p false 3 6 := fun t => c194 h _x6 _x2 _x7 _x9 h3 t
  have h10 : ¬ p false 3 5 := fun t => c74 h _x5 _x2 _x7 _x9 h3 t
  have h11 : ¬ p false 5 6 := fun t => c562 h _x6 _x3 h3 _x9 _x10 t
  have h12 : p true 4 6 := Classical.byContradiction (fun t => c20 h h4 t)
  have h13 : p true 4 5 := Classical.byContradiction (fun t => c19 h h5 t)
  have h14 : p true 2 6 := Classical.byContradiction (fun t => c15 h h6 t)
  have h15 : p true 2 4 := Classical.byContradiction (fun t => c13 h h7 t)
  have h16 : p true 2 3 := Classical.byContradiction (fun t => c12 h h8 t)
  have h17 : p true 3 6 := Classical.byContradiction (fun t => c18 h h9 t)
  have h18 : p true 3 5 := Classical.byContradiction (fun t => c17 h h10 t)
  have h19 : p true 5 6 := Classical.byContradiction (fun t => c21 h h11 t)
  have h20 : ¬ p true 1 3 := fun t => c795 h h1 t h16 _x35 h13 h12
  have h21 : ¬ p true 0 3 := fun t => c3017 h t h18 h19 h15 h17 h14 h12 h13 _x35 h16
  exact c3025 h h20 h21 _x4 h18 h19 h15 h17 h12 h13 h3 _x35 h16
theorem c3037 (_x10 : p false 1 5) (_x9 : p false 1 4) (_x2 : p false 0 2) (_x8 : p false 1 3) (_x7 : p false 1 2) (_x6 : p false 0 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) : False := by
  have h0 : ¬ p true 2 5 := fun t => c3036 h t _x10 _x9 _x8 _x7 _x6 _x5 _x4 _x3 _x2
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h0)
  have h2 : ¬ p false 3 4 := fun t => c122 h _x5 _x3 t _x9 _x7 h1
  have h3 : ¬ p false 3 6 := fun t => c330 h _x6 _x2 h1 _x10 _x8 t
  have h4 : ¬ p false 4 5 := fun t => c108 h _x4 _x3 _x8 _x7 h1 t
  have h5 : ¬ p false 5 6 := fun t => c346 h _x6 _x3 _x8 _x7 h1 t
  have h6 : ¬ p false 3 5 := fun t => c128 h _x4 _x3 t h1 _x7 _x9
  have h7 : ¬ p false 4 6 := fun t => c494 h _x6 _x5 h1 _x7 _x9 t
  have h8 : p true 3 4 := Classical.byContradiction (fun t => c16 h h2 t)
  have h9 : p true 3 6 := Classical.byContradiction (fun t => c18 h h3 t)
  have h10 : p true 4 5 := Classical.byContradiction (fun t => c19 h h4 t)
  have h11 : p true 5 6 := Classical.byContradiction (fun t => c21 h h5 t)
  have h12 : p true 3 5 := Classical.byContradiction (fun t => c17 h h6 t)
  have h13 : p true 4 6 := Classical.byContradiction (fun t => c20 h h7 t)
  exact c2332 h h8 h12 h11 h13 h10 h9
theorem c3038 (_x21 : p false 5 6) (_x40 : p true 4 5) (_x18 : ¬ p false 3 6) (_x41 : p true 4 6) (_x35 : p true 2 5) (_x9 : p false 1 4) (_x8 : p false 1 3) (_x7 : p false 1 2) (_x6 : p false 0 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) : False := by
  have h0 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h1 : ¬ p false 1 5 := fun t => c3037 h t _x9 _x2 _x8 _x7 _x6 _x5 _x4 _x3
  have h2 : ¬ p false 4 5 := fun t => c430 h _x6 _x2 _x7 _x9 t _x21
  have h3 : ¬ p false 3 5 := fun t => c310 h _x6 _x2 _x7 _x8 t _x21
  have h4 : ¬ p false 2 5 := fun t => c466 h _x6 _x4 _x9 _x7 t _x21
  have h5 : ¬ p false 4 6 := fun t => c552 h _x5 _x3 _x8 _x9 t _x21
  have h6 : ¬ p false 2 6 := fun t => c348 h _x5 _x3 _x8 _x7 t _x21
  have h7 : p true 3 5 := Classical.byContradiction (fun t => c17 h h3 t)
  have h8 : p false 1 6 := Classical.byContradiction (fun t => c1862 h h1 h4 h3 h2 t h6 _x18 h5)
  have h9 : p true 2 6 := Classical.byContradiction (fun t => c15 h h6 t)
  have h10 : ¬ p false 2 4 := fun t => c444 h _x5 _x2 t _x9 h8 _x21
  have h11 : ¬ p false 2 3 := fun t => c356 h _x5 _x3 t _x7 h8 _x21
  have h12 : ¬ p false 3 4 := fun t => c596 h _x5 _x4 t _x8 h8 _x21
  have h13 : p true 2 4 := Classical.byContradiction (fun t => c13 h h10 t)
  have h14 : p true 2 3 := Classical.byContradiction (fun t => c12 h h11 t)
  have h15 : p true 3 4 := Classical.byContradiction (fun t => c16 h h12 t)
  exact c2953 h h13 h9 h14 _x35 h15 h7 _x41 _x40 h0
theorem c3039 (_x37 : p true 3 4) (_x42 : p true 5 6) (_x40 : p true 4 5) (_x39 : p true 3 6) (_x41 : p true 4 6) (_x35 : p true 2 5) (_x9 : p false 1 4) (_x8 : p false 1 3) (_x7 : p false 1 2) (_x6 : p false 0 6) (_x5 : p false 0 5) (_x4 : p false 0 4) : False := by
  have h0 : ¬ p false 2 6 := fun t => c3031 h t _x39 _x41 _x37 _x35 _x9 _x8 _x7 _x6 _x5 _x4
  have h1 : ¬ p true 3 5 := fun t => c2332 h _x37 t _x42 _x41 _x40 _x39
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c15 h h0 t)
  have h3 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h1)
  have h4 : ¬ p false 2 4 := fun t => c134 h _x5 _x4 t _x7 _x8 h3
  have h5 : ¬ p false 2 3 := fun t => c130 h _x5 _x4 _x9 _x7 t h3
  have h6 : p true 2 4 := Classical.byContradiction (fun t => c13 h h4 t)
  have h7 : p true 2 3 := Classical.byContradiction (fun t => c12 h h5 t)
  exact c3012 h _x39 _x37 h7 _x35 _x42 h6 h2 _x41 _x40
theorem c3040 (_x40 : p true 4 5) (_x18 : ¬ p false 3 6) (_x41 : p true 4 6) (_x35 : p true 2 5) (_x9 : p false 1 4) (_x8 : p false 1 3) (_x7 : p false 1 2) (_x6 : p false 0 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) : False := by
  have h0 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h1 : ¬ p false 1 5 := fun t => c3037 h t _x9 _x2 _x8 _x7 _x6 _x5 _x4 _x3
  have h2 : p true 1 5 := Classical.byContradiction (fun t => c10 h h1 t)
  have h3 : ¬ p false 5 6 := fun t => c3038 h t _x40 _x18 _x41 _x35 _x9 _x8 _x7 _x6 _x5 _x4 _x3 _x2
  have h4 : p true 5 6 := Classical.byContradiction (fun t => c21 h h3 t)
  have h5 : ¬ p true 3 4 := fun t => c3039 h t h4 _x40 h0 _x41 _x35 _x9 _x8 _x7 _x6 _x5 _x4
  have h6 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h5)
  have h7 : ¬ p false 4 6 := fun t => c190 h _x6 _x2 _x7 _x8 h6 t
  have h8 : ¬ p false 2 6 := fun t => c242 h _x6 _x3 h6 _x9 _x7 t
  have h9 : ¬ p false 4 5 := fun t => c70 h _x5 _x2 _x7 _x8 h6 t
  have h10 : ¬ p false 2 5 := fun t => c138 h _x5 _x4 h6 _x8 _x7 t
  have h11 : ¬ p false 3 5 := fun t => c74 h _x5 _x2 _x7 _x9 h6 t
  have h12 : p false 1 6 := Classical.byContradiction (fun t => c1862 h h1 h10 h11 h9 t h8 _x18 h7)
  have h13 : p true 2 6 := Classical.byContradiction (fun t => c15 h h8 t)
  have h14 : p true 3 5 := Classical.byContradiction (fun t => c17 h h11 t)
  have h15 : ¬ p false 2 3 := fun t => c206 h _x6 _x2 t h6 _x9 h12
  have h16 : ¬ p false 2 4 := fun t => c244 h _x6 _x3 h6 t _x7 h12
  have h17 : p true 2 3 := Classical.byContradiction (fun t => c12 h h15 t)
  have h18 : p true 2 4 := Classical.byContradiction (fun t => c13 h h16 t)
  have h19 : ¬ p true 0 3 := fun t => c3017 h t h14 h4 h18 h0 h13 _x41 _x40 _x35 h17
  have h20 : ¬ p true 1 3 := fun t => c799 h h2 t h17 h13 _x41 _x40
  exact c3025 h h20 h19 _x4 h14 h4 h18 h0 _x41 _x40 h6 _x35 h17
theorem c3041 (_x18 : ¬ p false 3 6) (_x41 : p true 4 6) (_x35 : p true 2 5) (_x9 : p false 1 4) (_x8 : p false 1 3) (_x7 : p false 1 2) (_x6 : p false 0 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) : False := by
  have h0 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h1 : ¬ p true 4 5 := fun t => c3040 h t _x18 _x41 _x35 _x9 _x8 _x7 _x6 _x5 _x4 _x3 _x2
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h1)
  have h3 : ¬ p false 3 5 := fun t => c76 h _x3 _x2 _x7 _x9 h2 t
  have h4 : ¬ p false 5 6 := fun t => c430 h _x6 _x2 _x7 _x9 h2 t
  have h5 : ¬ p false 2 3 := fun t => c82 h _x5 _x2 t _x8 _x9 h2
  have h6 : ¬ p false 2 4 := fun t => c106 h _x5 _x3 _x8 _x7 t h2
  have h7 : ¬ p false 3 4 := fun t => c70 h _x5 _x2 _x7 _x8 t h2
  have h8 : ¬ p false 2 6 := fun t => c498 h _x6 _x5 h2 _x9 _x7 t
  have h9 : p true 3 5 := Classical.byContradiction (fun t => c17 h h3 t)
  have h10 : p true 5 6 := Classical.byContradiction (fun t => c21 h h4 t)
  have h11 : p true 2 3 := Classical.byContradiction (fun t => c12 h h5 t)
  have h12 : p true 2 4 := Classical.byContradiction (fun t => c13 h h6 t)
  have h13 : p true 3 4 := Classical.byContradiction (fun t => c16 h h7 t)
  have h14 : p true 2 6 := Classical.byContradiction (fun t => c15 h h8 t)
  exact c2988 h h10 h12 h11 _x41 h14 h0 h9 h13 _x35
theorem c3042 (_x41 : p true 4 6) (_x35 : p true 2 5) (_x9 : p false 1 4) (_x8 : p false 1 3) (_x7 : p false 1 2) (_x6 : p false 0 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) : False := by
  have h0 : ¬ p false 1 5 := fun t => c3037 h t _x9 _x2 _x8 _x7 _x6 _x5 _x4 _x3
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c10 h h0 t)
  have h2 : p false 3 6 := Classical.byContradiction (fun t => c3041 h t _x41 _x35 _x9 _x8 _x7 _x6 _x5 _x4 _x3 _x2)
  have h3 : ¬ p false 2 4 := fun t => c210 h _x6 _x2 t _x9 _x8 h2
  have h4 : ¬ p false 2 3 := fun t => c250 h _x6 _x4 _x9 _x7 t h2
  have h5 : ¬ p false 4 5 := fun t => c618 h _x6 _x5 t _x9 _x8 h2
  have h6 : ¬ p false 2 6 := fun t => c222 h _x4 _x2 t h2 _x8 _x9
  have h7 : ¬ p false 3 4 := fun t => c194 h _x6 _x2 _x7 _x9 t h2
  have h8 : ¬ p false 5 6 := fun t => c312 h _x5 _x2 _x7 _x8 h2 t
  have h9 : p true 2 4 := Classical.byContradiction (fun t => c13 h h3 t)
  have h10 : p true 2 3 := Classical.byContradiction (fun t => c12 h h4 t)
  have h11 : p true 4 5 := Classical.byContradiction (fun t => c19 h h5 t)
  have h12 : p true 2 6 := Classical.byContradiction (fun t => c15 h h6 t)
  have h13 : p true 3 4 := Classical.byContradiction (fun t => c16 h h7 t)
  have h14 : p true 5 6 := Classical.byContradiction (fun t => c21 h h8 t)
  have h15 : ¬ p true 1 6 := fun t => c851 h t h1 _x35 h10 h13 _x41
  have h16 : ¬ p true 3 5 := fun t => c3002 h h14 _x41 h10 h12 h11 h9 t h13 _x35
  have h17 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h15)
  have h18 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h16)
  exact c318 h _x5 _x2 _x7 h17 h2 h18
theorem c3043 (_x35 : p true 2 5) (_x9 : p false 1 4) (_x8 : p false 1 3) (_x7 : p false 1 2) (_x6 : p false 0 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) : False := by
  have h0 : ¬ p false 1 5 := fun t => c3037 h t _x9 _x2 _x8 _x7 _x6 _x5 _x4 _x3
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c10 h h0 t)
  have h2 : ¬ p true 4 6 := fun t => c3042 h t _x35 _x9 _x8 _x7 _x6 _x5 _x4 _x3 _x2
  have h3 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h2)
  have h4 : ¬ p false 2 3 := fun t => c202 h _x6 _x2 t _x8 _x9 h3
  have h5 : ¬ p false 2 6 := fun t => c228 h _x4 _x3 _x8 _x7 t h3
  have h6 : ¬ p false 5 6 := fun t => c432 h _x5 _x2 _x7 _x9 h3 t
  have h7 : ¬ p false 2 4 := fun t => c226 h _x6 _x3 _x8 _x7 t h3
  have h8 : ¬ p false 3 6 := fun t => c192 h _x4 _x2 _x7 _x8 t h3
  have h9 : ¬ p false 3 4 := fun t => c190 h _x6 _x2 _x7 _x8 t h3
  have h10 : ¬ p false 3 5 := fun t => c614 h _x6 _x5 t _x8 _x9 h3
  have h11 : p true 2 3 := Classical.byContradiction (fun t => c12 h h4 t)
  have h12 : p true 2 6 := Classical.byContradiction (fun t => c15 h h5 t)
  have h13 : p true 5 6 := Classical.byContradiction (fun t => c21 h h6 t)
  have h14 : p true 2 4 := Classical.byContradiction (fun t => c13 h h7 t)
  have h15 : p true 3 6 := Classical.byContradiction (fun t => c18 h h8 t)
  have h16 : p true 3 4 := Classical.byContradiction (fun t => c16 h h9 t)
  have h17 : p true 3 5 := Classical.byContradiction (fun t => c17 h h10 t)
  have h18 : ¬ p true 1 6 := fun t => c853 h t h1 _x35 h14 h16 h15
  have h19 : ¬ p true 4 5 := fun t => c2973 h h14 h13 h11 _x35 h12 t h15 h17 h16
  have h20 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h18)
  have h21 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h19)
  exact c438 h _x5 _x2 _x7 h20 h3 h21
theorem c3044 (_x9 : p false 1 4) (_x8 : p false 1 3) (_x2 : p false 0 2) (_x7 : p false 1 2) (_x6 : p false 0 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) : False := by
  have h0 : ¬ p true 2 5 := fun t => c3043 h t _x9 _x8 _x7 _x6 _x5 _x4 _x3 _x2
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h0)
  have h2 : ¬ p false 3 4 := fun t => c122 h _x5 _x3 t _x9 _x7 h1
  have h3 : ¬ p false 4 5 := fun t => c108 h _x4 _x3 _x8 _x7 h1 t
  have h4 : ¬ p false 5 6 := fun t => c346 h _x6 _x3 _x8 _x7 h1 t
  have h5 : ¬ p false 3 6 := fun t => c374 h _x6 _x5 h1 _x7 _x8 t
  have h6 : ¬ p false 3 5 := fun t => c128 h _x4 _x3 t h1 _x7 _x9
  have h7 : ¬ p false 4 6 := fun t => c494 h _x6 _x5 h1 _x7 _x9 t
  have h8 : p true 3 4 := Classical.byContradiction (fun t => c16 h h2 t)
  have h9 : p true 4 5 := Classical.byContradiction (fun t => c19 h h3 t)
  have h10 : p true 5 6 := Classical.byContradiction (fun t => c21 h h4 t)
  have h11 : p true 3 6 := Classical.byContradiction (fun t => c18 h h5 t)
  have h12 : p true 3 5 := Classical.byContradiction (fun t => c17 h h6 t)
  have h13 : p true 4 6 := Classical.byContradiction (fun t => c20 h h7 t)
  exact c2332 h h8 h12 h10 h13 h9 h11
theorem c3045 (_x37 : p true 3 4) (_x36 : p true 2 6) (_x38 : p true 3 5) (_x21 : p false 5 6) (_x40 : p true 4 5) (_x39 : p true 3 6) (_x41 : p true 4 6) (_x35 : p true 2 5) (_x30 : p true 1 4) (_x7 : p false 1 2) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) : False := by
  have h0 : ¬ p true 1 6 := fun t => c839 h t _x30 _x37 _x38 _x35 _x36
  have h1 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h0)
  have h2 : ¬ p false 2 4 := fun t => c476 h _x5 _x4 t _x7 h1 _x21
  have h3 : ¬ p false 2 3 := fun t => c356 h _x5 _x3 t _x7 h1 _x21
  have h4 : p true 2 4 := Classical.byContradiction (fun t => c13 h h2 t)
  have h5 : p true 2 3 := Classical.byContradiction (fun t => c12 h h3 t)
  exact c2953 h h4 _x36 h5 _x35 _x37 _x38 _x41 _x40 _x39
theorem c3046 (_x21 : p false 5 6) (_x40 : p true 4 5) (_x18 : ¬ p false 3 6) (_x41 : p true 4 6) (_x35 : p true 2 5) (_x8 : p false 1 3) (_x7 : p false 1 2) (_x6 : p false 0 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) : False := by
  have h0 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h1 : ¬ p false 1 4 := fun t => c3044 h t _x8 _x2 _x7 _x6 _x5 _x4 _x3
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c9 h h1 t)
  have h3 : ¬ p false 3 5 := fun t => c310 h _x6 _x2 _x7 _x8 t _x21
  have h4 : ¬ p false 2 5 := fun t => c346 h _x6 _x3 _x8 _x7 t _x21
  have h5 : ¬ p false 2 6 := fun t => c348 h _x5 _x3 _x8 _x7 t _x21
  have h6 : p true 3 5 := Classical.byContradiction (fun t => c17 h h3 t)
  have h7 : p true 2 6 := Classical.byContradiction (fun t => c15 h h5 t)
  have h8 : ¬ p true 3 4 := fun t => c3045 h t h7 h6 _x21 _x40 h0 _x41 _x35 h2 _x7 _x5 _x4 _x3
  have h9 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h8)
  have h10 : ¬ p false 4 6 := fun t => c190 h _x6 _x2 _x7 _x8 h9 t
  have h11 : ¬ p false 1 6 := fun t => c596 h _x5 _x4 h9 _x8 t _x21
  have h12 : ¬ p false 4 5 := fun t => c70 h _x5 _x2 _x7 _x8 h9 t
  have h13 : ¬ p false 1 5 := fun t => c594 h _x6 _x4 h9 _x8 t _x21
  exact c1862 h h13 h4 h3 h12 h11 h5 _x18 h10
theorem c3047 (_x16 : ¬ p false 3 4) (_x21 : ¬ p false 5 6) (_x40 : p true 4 5) (_x18 : ¬ p false 3 6) (_x41 : p true 4 6) (_x35 : p true 2 5) (_x9 : ¬ p false 1 4) (_x8 : p false 1 3) (_x7 : p false 1 2) (_x6 : p false 0 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x2 : p false 0 2) : False := by
  have h0 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h1 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h2 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h3 : ¬ p true 3 5 := fun t => c2329 h _x35 h2 t h1 _x40 _x41 h0
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h3)
  have h5 : ¬ p false 4 5 := fun t => c72 h _x4 _x2 _x7 _x8 h4 t
  have h6 : ¬ p false 2 6 := fun t => c378 h _x6 _x5 h4 _x8 _x7 t
  have h7 : ¬ p false 2 4 := fun t => c134 h _x5 _x4 t _x7 _x8 h4
  have h8 : p true 2 6 := Classical.byContradiction (fun t => c15 h h6 t)
  have h9 : p true 2 4 := Classical.byContradiction (fun t => c13 h h7 t)
  have h10 : p false 1 6 := Classical.byContradiction (fun t => c1812 h _x9 h7 _x16 h5 t h6 _x18 _x21)
  have h11 : ¬ p true 2 3 := fun t => c3012 h h1 h2 t _x35 h0 h9 h8 _x41 _x40
  have h12 : ¬ p false 2 3 := fun t => c380 h _x6 _x5 h4 t _x7 h10
  exact c12 h h12 h11
theorem c3048 (_x34 : p true 2 4) (_x38 : p true 3 5) (_x36 : p true 2 6) (_x16 : p false 3 4) (_x42 : p true 5 6) (_x40 : p true 4 5) (_x39 : p true 3 6) (_x41 : p true 4 6) (_x35 : p true 2 5) (_x30 : p true 1 4) (_x7 : p false 1 2) (_x6 : p false 0 6) (_x4 : p false 0 4) : False := by
  have h0 : ¬ p true 1 3 := fun t => c821 h _x30 t _x39 _x36 _x35 _x40
  have h1 : ¬ p true 1 6 := fun t => c831 h t _x30 _x34 _x35 _x38 _x39
  have h2 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h1)
  have h3 : ¬ p false 2 3 := fun t => c260 h _x6 _x4 _x16 t _x7 h2
  have h4 : p true 2 3 := Classical.byContradiction (fun t => c12 h h3 t)
  have h5 : ¬ p true 0 3 := fun t => c3017 h t _x38 _x42 _x34 _x39 _x36 _x41 _x40 _x35 h4
  exact c3025 h h0 h5 _x4 _x38 _x42 _x34 _x39 _x41 _x40 _x16 _x35 h4
theorem c3049 (_x13 : p false 2 4) (_x14 : ¬ p false 2 5) (_x19 : ¬ p false 4 5) (_x15 : ¬ p false 2 6) (_x20 : ¬ p false 4 6) (_x16 : p false 3 4) (_x18 : ¬ p false 3 6) (_x7 : p false 1 2) (_x6 : p false 0 6) (_x5 : p false 0 5) (_x3 : p false 0 3) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 1 5 := fun t => c124 h _x5 _x3 _x16 _x13 _x7 t
  have h1 : ¬ p false 1 6 := fun t => c244 h _x6 _x3 _x16 _x13 _x7 t
  exact c2382 h _x18 _x20 _x19 h0 _x1 _x7 h1 _x13 _x14 _x15 _x16
theorem c3051 (_x26 : ¬ p true 0 5) (_x25 : ¬ p true 0 4) (_x23 : ¬ p true 0 2) (_x37 : ¬ p true 3 4) (_x33 : ¬ p true 2 3) (_x31 : p true 1 5) (_x38 : ¬ p true 3 5) (_x34 : p true 2 4) (_x29 : ¬ p true 1 3) (_x36 : p true 2 6) (_x40 : p true 4 5) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1011 h t _x23 _x25 _x26 _x29 _x33 _x37 _x38)
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c991 h _x23 _x25 _x26 t _x29 _x33 _x37 _x38)
  exact c411 h h1 h0 _x31 _x40 _x34 _x36
theorem c3052 (_x25 : ¬ p true 0 4) (_x23 : ¬ p true 0 2) (_x32 : p true 1 6) (_x37 : ¬ p true 3 4) (_x33 : ¬ p true 2 3) (_x31 : p true 1 5) (_x38 : ¬ p true 3 5) (_x34 : p true 2 4) (_x29 : ¬ p true 1 3) (_x36 : p true 2 6) (_x40 : p true 4 5) (_x41 : p true 4 6) (_x35 : p true 2 5) (_x30 : p true 1 4) : False := by
  have h0 : p true 0 5 := Classical.byContradiction (fun t => c3051 h t _x25 _x23 _x37 _x33 _x31 _x38 _x34 _x29 _x36 _x40)
  have h1 : ¬ p true 0 1 := fun t => c403 h h0 t _x30 _x41 _x36 _x35
  have h2 : ¬ p true 0 6 := fun t => c497 h t h0 _x35 _x34 _x30 _x32
  exact c1006 h h1 _x23 _x25 h2 _x29 _x33 _x37 _x38
theorem c3053 (_x23 : ¬ p true 0 2) (_x32 : p true 1 6) (_x37 : ¬ p true 3 4) (_x33 : ¬ p true 2 3) (_x31 : p true 1 5) (_x38 : ¬ p true 3 5) (_x34 : p true 2 4) (_x29 : ¬ p true 1 3) (_x36 : p true 2 6) (_x42 : p true 5 6) (_x40 : p true 4 5) (_x41 : p true 4 6) (_x35 : p true 2 5) (_x30 : p true 1 4) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c3052 h t _x23 _x32 _x37 _x33 _x31 _x38 _x34 _x29 _x36 _x40 _x41 _x35 _x30)
  have h1 : ¬ p true 0 6 := fun t => c479 h t h0 _x34 _x35 _x31 _x32
  have h2 : ¬ p true 0 1 := fun t => c427 h h0 t _x32 _x42 _x35 _x34
  have h3 : ¬ p true 0 5 := fun t => c481 h t h0 _x34 _x36 _x32 _x31
  exact c1001 h h2 _x23 h3 h1 _x29 _x33 _x37 _x38
theorem c3054 (_x32 : p true 1 6) (_x37 : ¬ p true 3 4) (_x30 : p true 1 4) (_x33 : ¬ p true 2 3) (_x31 : p true 1 5) (_x38 : ¬ p true 3 5) (_x34 : p true 2 4) (_x29 : ¬ p true 1 3) (_x36 : p true 2 6) (_x42 : p true 5 6) (_x40 : p true 4 5) (_x41 : p true 4 6) (_x35 : p true 2 5) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c3053 h t _x32 _x37 _x33 _x31 _x38 _x34 _x29 _x36 _x42 _x40 _x41 _x35 _x30)
  have h1 : ¬ p true 0 6 := fun t => c451 h t h0 _x35 _x31 _x30 _x41
  have h2 : ¬ p true 0 5 := fun t => c459 h t h0 _x36 _x32 _x30 _x40
  have h3 : ¬ p true 0 4 := fun t => c457 h t h0 _x35 _x42 _x32 _x30
  have h4 : ¬ p true 0 1 := fun t => c401 h h0 t _x30 _x40 _x42 _x36
  exact c996 h h4 h3 h2 h1 _x29 _x33 _x37 _x38
theorem c3055 (_x40 : p true 4 5) (_x18 : ¬ p false 3 6) (_x41 : p true 4 6) (_x35 : p true 2 5) (_x8 : p false 1 3) (_x7 : p false 1 2) (_x6 : p false 0 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h1 : ¬ p false 1 4 := fun t => c3044 h t _x8 _x2 _x7 _x6 _x5 _x4 _x3
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c9 h h1 t)
  have h3 : ¬ p false 5 6 := fun t => c3046 h t _x40 _x18 _x41 _x35 _x8 _x7 _x6 _x5 _x4 _x3 _x2
  have h4 : p true 5 6 := Classical.byContradiction (fun t => c21 h h3 t)
  have h5 : p false 3 4 := Classical.byContradiction (fun t => c3047 h t h3 _x40 _x18 _x41 _x35 h1 _x8 _x7 _x6 _x5 _x4 _x2)
  have h6 : ¬ p false 4 6 := fun t => c190 h _x6 _x2 _x7 _x8 h5 t
  have h7 : ¬ p false 2 6 := fun t => c258 h _x6 _x4 h5 _x8 _x7 t
  have h8 : ¬ p false 4 5 := fun t => c70 h _x5 _x2 _x7 _x8 h5 t
  have h9 : ¬ p false 2 5 := fun t => c138 h _x5 _x4 h5 _x8 _x7 t
  have h10 : p true 2 6 := Classical.byContradiction (fun t => c15 h h7 t)
  have h11 : ¬ p true 1 3 := fun t => c821 h h2 t h0 h10 _x35 _x40
  have h12 : ¬ p false 2 4 := fun t => c3049 h t h9 h8 h7 h6 h5 _x18 _x7 _x6 _x5 _x3 _x1
  have h13 : p true 2 4 := Classical.byContradiction (fun t => c13 h h12 t)
  have h14 : ¬ p true 3 5 := fun t => c3048 h h13 t h10 h5 h4 _x40 h0 _x41 _x35 h2 _x7 _x6 _x4
  have h15 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h14)
  have h16 : ¬ p false 1 5 := fun t => c78 h _x4 _x2 _x7 t h15 h5
  have h17 : p true 1 5 := Classical.byContradiction (fun t => c10 h h16 t)
  have h18 : ¬ p true 2 3 := fun t => c849 h h17 h2 _x41 h0 t _x35
  have h19 : ¬ p true 3 4 := fun t => c841 h h17 h2 t h0 h10 _x35
  have h20 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h18)
  have h21 : ¬ p false 1 6 := fun t => c260 h _x6 _x4 h5 h20 _x7 t
  have h22 : p true 1 6 := Classical.byContradiction (fun t => c11 h h21 t)
  exact c3054 h h22 h19 h2 h18 h17 h14 h13 h11 h10 h4 _x40 _x41 _x35
theorem c3056 (_x18 : ¬ p false 3 6) (_x41 : p true 4 6) (_x35 : p true 2 5) (_x8 : p false 1 3) (_x7 : p false 1 2) (_x6 : p false 0 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 1 4 := fun t => c3044 h t _x8 _x2 _x7 _x6 _x5 _x4 _x3
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c9 h h0 t)
  have h2 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h3 : ¬ p true 4 5 := fun t => c3055 h t _x18 _x41 _x35 _x8 _x7 _x6 _x5 _x4 _x3 _x2 _x1
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h3)
  have h5 : ¬ p false 2 5 := fun t => c108 h _x4 _x3 _x8 _x7 t h4
  have h6 : ¬ p false 3 5 := fun t => c72 h _x4 _x2 _x7 _x8 t h4
  have h7 : ¬ p false 2 4 := fun t => c106 h _x5 _x3 _x8 _x7 t h4
  have h8 : ¬ p false 3 4 := fun t => c70 h _x5 _x2 _x7 _x8 t h4
  have h9 : p true 3 5 := Classical.byContradiction (fun t => c17 h h6 t)
  have h10 : p true 2 4 := Classical.byContradiction (fun t => c13 h h7 t)
  have h11 : p true 3 4 := Classical.byContradiction (fun t => c16 h h8 t)
  have h12 : ¬ p true 1 6 := fun t => c831 h t h1 h10 _x35 h9 h2
  have h13 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h12)
  have h14 : ¬ p false 5 6 := fun t => c560 h _x4 _x3 _x8 h13 t h4
  have h15 : ¬ p false 4 6 := fun t => c438 h _x5 _x2 _x7 h13 t h4
  have h16 : p true 5 6 := Classical.byContradiction (fun t => c21 h h14 t)
  have h17 : p false 1 5 := Classical.byContradiction (fun t => c1762 h h0 h7 h8 h15 t h5 h6 h14)
  have h18 : ¬ p false 2 3 := fun t => c84 h _x4 _x2 t _x8 h17 h4
  have h19 : ¬ p false 2 6 := fun t => c482 h _x6 _x4 h4 h17 _x7 t
  have h20 : p true 2 3 := Classical.byContradiction (fun t => c12 h h18 t)
  have h21 : p true 2 6 := Classical.byContradiction (fun t => c15 h h19 t)
  exact c2988 h h16 h10 h20 _x41 h21 h2 h9 h11 _x35
theorem c3057 (_x38 : p true 3 5) (_x16 : ¬ p false 3 4) (_x36 : p true 2 6) (_x40 : p true 4 5) (_x21 : ¬ p false 5 6) (_x14 : ¬ p false 2 5) (_x20 : ¬ p false 4 6) (_x13 : ¬ p false 2 4) (_x18 : p false 3 6) (_x41 : p true 4 6) (_x35 : p true 2 5) (_x9 : ¬ p false 1 4) (_x7 : p false 1 2) (_x5 : p false 0 5) (_x2 : p false 0 2) : False := by
  have h0 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h1 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h3 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h4 : ¬ p true 1 6 := fun t => c839 h t h3 h0 _x38 _x35 _x36
  have h5 : ¬ p true 2 3 := fun t => c3002 h h1 _x41 t _x36 _x40 h2 _x38 h0 _x35
  have h6 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h4)
  have h7 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h5)
  have h8 : ¬ p false 3 5 := fun t => c318 h _x5 _x2 _x7 h6 _x18 t
  have h9 : ¬ p false 1 5 := fun t => c328 h _x5 _x2 h7 _x18 h6 t
  exact c1762 h _x9 _x13 _x16 _x20 h9 _x14 h8 _x21
theorem c3058 (_x26 : ¬ p true 0 5) (_x25 : ¬ p true 0 4) (_x23 : ¬ p true 0 2) (_x39 : ¬ p true 3 6) (_x29 : ¬ p true 1 3) (_x33 : ¬ p true 2 3) (_x38 : ¬ p true 3 5) (_x36 : p true 2 6) (_x40 : p true 4 5) (_x35 : p true 2 5) (_x30 : p true 1 4) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c989 h _x23 _x25 _x26 t _x29 _x33 _x38 _x39)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1009 h t _x23 _x25 _x26 _x29 _x33 _x38 _x39)
  exact c399 h h0 h1 _x30 _x40 _x35 _x36
theorem c3059 (_x25 : ¬ p true 0 4) (_x23 : ¬ p true 0 2) (_x39 : ¬ p true 3 6) (_x29 : ¬ p true 1 3) (_x33 : ¬ p true 2 3) (_x32 : p true 1 6) (_x38 : ¬ p true 3 5) (_x36 : p true 2 6) (_x40 : p true 4 5) (_x34 : p true 2 4) (_x41 : p true 4 6) (_x35 : p true 2 5) (_x30 : p true 1 4) : False := by
  have h0 : p true 0 5 := Classical.byContradiction (fun t => c3058 h t _x25 _x23 _x39 _x29 _x33 _x38 _x36 _x40 _x35 _x30)
  have h1 : ¬ p true 0 1 := fun t => c403 h h0 t _x30 _x41 _x36 _x35
  have h2 : ¬ p true 0 6 := fun t => c497 h t h0 _x35 _x34 _x30 _x32
  exact c1004 h h1 _x23 _x25 h2 _x29 _x33 _x38 _x39
theorem c3060 (_x23 : ¬ p true 0 2) (_x39 : ¬ p true 3 6) (_x29 : ¬ p true 1 3) (_x33 : ¬ p true 2 3) (_x31 : p true 1 5) (_x32 : p true 1 6) (_x38 : ¬ p true 3 5) (_x36 : p true 2 6) (_x40 : p true 4 5) (_x42 : p true 5 6) (_x34 : p true 2 4) (_x41 : p true 4 6) (_x35 : p true 2 5) (_x30 : p true 1 4) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c3059 h t _x23 _x39 _x29 _x33 _x32 _x38 _x36 _x40 _x34 _x41 _x35 _x30)
  have h1 : ¬ p true 0 6 := fun t => c479 h t h0 _x34 _x35 _x31 _x32
  have h2 : ¬ p true 0 1 := fun t => c427 h h0 t _x32 _x42 _x35 _x34
  have h3 : ¬ p true 0 5 := fun t => c481 h t h0 _x34 _x36 _x32 _x31
  exact c999 h h2 _x23 h3 h1 _x29 _x33 _x38 _x39
theorem c3061 (_x39 : ¬ p true 3 6) (_x29 : ¬ p true 1 3) (_x30 : p true 1 4) (_x33 : ¬ p true 2 3) (_x31 : p true 1 5) (_x32 : p true 1 6) (_x38 : ¬ p true 3 5) (_x36 : p true 2 6) (_x40 : p true 4 5) (_x42 : p true 5 6) (_x34 : p true 2 4) (_x41 : p true 4 6) (_x35 : p true 2 5) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c3060 h t _x39 _x29 _x33 _x31 _x32 _x38 _x36 _x40 _x42 _x34 _x41 _x35 _x30)
  have h1 : ¬ p true 0 6 := fun t => c451 h t h0 _x35 _x31 _x30 _x41
  have h2 : ¬ p true 0 5 := fun t => c459 h t h0 _x36 _x32 _x30 _x40
  have h3 : ¬ p true 0 4 := fun t => c457 h t h0 _x35 _x42 _x32 _x30
  have h4 : ¬ p true 0 1 := fun t => c401 h h0 t _x30 _x40 _x42 _x36
  exact c994 h h4 h3 h2 h1 _x29 _x33 _x38 _x39
theorem c3062 (_x16 : ¬ p false 3 4) (_x36 : p true 2 6) (_x40 : p true 4 5) (_x21 : ¬ p false 5 6) (_x14 : ¬ p false 2 5) (_x20 : ¬ p false 4 6) (_x13 : ¬ p false 2 4) (_x18 : p false 3 6) (_x41 : p true 4 6) (_x35 : p true 2 5) (_x9 : ¬ p false 1 4) (_x7 : p false 1 2) (_x6 : p false 0 6) (_x5 : p false 0 5) (_x2 : p false 0 2) : False := by
  have h0 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h3 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h4 : ¬ p true 3 5 := fun t => c3057 h t _x16 _x36 _x40 _x21 _x14 _x20 _x13 _x18 _x41 _x35 _x9 _x7 _x5 _x2
  have h5 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h4)
  have h6 : ¬ p false 1 6 := fun t => c318 h _x5 _x2 _x7 t _x18 h5
  have h7 : ¬ p false 1 5 := fun t => c314 h _x6 _x2 _x7 t h5 _x18
  have h8 : p true 1 6 := Classical.byContradiction (fun t => c11 h h6 t)
  have h9 : p true 1 5 := Classical.byContradiction (fun t => c10 h h7 t)
  have h10 : ¬ p true 2 3 := fun t => c861 h h8 h9 _x40 h3 t _x36
  have h11 : ¬ p true 1 3 := fun t => c807 h h8 t h3 _x40 _x35 _x36
  have h12 : ¬ p true 3 6 := fun t => c841 h h9 h2 h3 t _x36 _x35
  exact c3061 h h12 h11 h2 h10 h9 h8 h4 _x36 _x40 h0 h1 _x41 _x35
theorem c3063 (_x26 : ¬ p true 0 5) (_x25 : ¬ p true 0 4) (_x23 : ¬ p true 0 2) (_x33 : ¬ p true 2 3) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x39 : ¬ p true 3 6) (_x36 : p true 2 6) (_x40 : p true 4 5) (_x35 : p true 2 5) (_x30 : p true 1 4) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c990 h _x23 _x25 _x26 t _x29 _x33 _x37 _x39)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1010 h t _x23 _x25 _x26 _x29 _x33 _x37 _x39)
  exact c399 h h0 h1 _x30 _x40 _x35 _x36
theorem c3064 (_x25 : ¬ p true 0 4) (_x23 : ¬ p true 0 2) (_x38 : p true 3 5) (_x32 : p true 1 6) (_x36 : p true 2 6) (_x40 : p true 4 5) (_x34 : p true 2 4) (_x41 : p true 4 6) (_x35 : p true 2 5) (_x30 : p true 1 4) : False := by
  have h0 : ¬ p true 2 3 := fun t => c845 h _x32 _x30 _x40 _x38 t _x36
  have h1 : ¬ p true 3 4 := fun t => c839 h _x32 _x30 t _x38 _x35 _x36
  have h2 : ¬ p true 1 3 := fun t => c813 h _x30 t _x38 _x35 _x36 _x41
  have h3 : ¬ p true 3 6 := fun t => c831 h _x32 _x30 _x34 _x35 _x38 t
  have h4 : p true 0 5 := Classical.byContradiction (fun t => c3063 h t _x25 _x23 h0 h1 h2 h3 _x36 _x40 _x35 _x30)
  have h5 : ¬ p true 0 1 := fun t => c403 h h4 t _x30 _x41 _x36 _x35
  have h6 : ¬ p true 0 6 := fun t => c497 h t h4 _x35 _x34 _x30 _x32
  exact c1005 h h5 _x23 _x25 h6 h2 h0 h1 h3
theorem c3065 (_x23 : ¬ p true 0 2) (_x31 : p true 1 5) (_x38 : p true 3 5) (_x32 : p true 1 6) (_x36 : p true 2 6) (_x40 : p true 4 5) (_x42 : p true 5 6) (_x34 : p true 2 4) (_x41 : p true 4 6) (_x35 : p true 2 5) (_x30 : p true 1 4) : False := by
  have h0 : ¬ p true 2 3 := fun t => c845 h _x32 _x30 _x40 _x38 t _x36
  have h1 : ¬ p true 3 4 := fun t => c839 h _x32 _x30 t _x38 _x35 _x36
  have h2 : ¬ p true 1 3 := fun t => c813 h _x30 t _x38 _x35 _x36 _x41
  have h3 : ¬ p true 3 6 := fun t => c831 h _x32 _x30 _x34 _x35 _x38 t
  have h4 : p true 0 4 := Classical.byContradiction (fun t => c3064 h t _x23 _x38 _x32 _x36 _x40 _x34 _x41 _x35 _x30)
  have h5 : ¬ p true 0 6 := fun t => c479 h t h4 _x34 _x35 _x31 _x32
  have h6 : ¬ p true 0 1 := fun t => c427 h h4 t _x32 _x42 _x35 _x34
  have h7 : ¬ p true 0 5 := fun t => c481 h t h4 _x34 _x36 _x32 _x31
  exact c1000 h h6 _x23 h7 h5 h2 h0 h1 h3
theorem c3066 (_x38 : p true 3 5) (_x32 : p true 1 6) (_x16 : p false 3 4) (_x36 : p true 2 6) (_x40 : p true 4 5) (_x42 : p true 5 6) (_x34 : p true 2 4) (_x41 : p true 4 6) (_x35 : p true 2 5) (_x30 : p true 1 4) (_x7 : p false 1 2) (_x5 : p false 0 5) (_x4 : p false 0 4) : False := by
  have h0 : ¬ p true 3 6 := fun t => c831 h _x32 _x30 _x34 _x35 _x38 t
  have h1 : ¬ p true 1 3 := fun t => c813 h _x30 t _x38 _x35 _x36 _x41
  have h2 : ¬ p true 3 4 := fun t => c839 h _x32 _x30 t _x38 _x35 _x36
  have h3 : ¬ p true 2 3 := fun t => c845 h _x32 _x30 _x40 _x38 t _x36
  have h4 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h3)
  have h5 : ¬ p false 1 5 := fun t => c140 h _x5 _x4 _x16 h4 _x7 t
  have h6 : p true 1 5 := Classical.byContradiction (fun t => c10 h h5 t)
  have h7 : p true 0 2 := Classical.byContradiction (fun t => c3065 h t h6 _x38 _x32 _x36 _x40 _x42 _x34 _x41 _x35 _x30)
  have h8 : ¬ p true 0 6 := fun t => c451 h t h7 _x35 h6 _x30 _x41
  have h9 : ¬ p true 0 5 := fun t => c459 h t h7 _x36 _x32 _x30 _x40
  have h10 : ¬ p true 0 4 := fun t => c457 h t h7 _x35 _x42 _x32 _x30
  have h11 : ¬ p true 0 1 := fun t => c401 h h7 t _x30 _x40 _x42 _x36
  exact c995 h h11 h10 h9 h8 h1 h3 h2 h0
theorem c3067 (_x39 : p true 3 6) (_x31 : p true 1 5) (_x38 : ¬ p true 3 5) (_x32 : p true 1 6) (_x36 : p true 2 6) (_x40 : p true 4 5) (_x42 : p true 5 6) (_x34 : p true 2 4) (_x41 : p true 4 6) (_x35 : p true 2 5) (_x30 : p true 1 4) : False := by
  have h0 : ¬ p true 1 3 := fun t => c825 h _x30 t _x39 _x42 _x35 _x34
  have h1 : ¬ p true 3 4 := fun t => c841 h _x31 _x30 t _x39 _x36 _x35
  have h2 : ¬ p true 2 3 := fun t => c859 h _x32 _x31 _x40 _x34 t _x39
  exact c3054 h _x32 h1 _x30 h2 _x31 _x38 _x34 h0 _x36 _x42 _x40 _x41 _x35
theorem c3068 (_x26 : ¬ p true 0 5) (_x25 : ¬ p true 0 4) (_x23 : ¬ p true 0 2) (_x29 : ¬ p true 1 3) (_x37 : ¬ p true 3 4) (_x39 : ¬ p true 3 6) (_x38 : ¬ p true 3 5) (_x36 : p true 2 6) (_x40 : p true 4 5) (_x35 : p true 2 5) (_x30 : p true 1 4) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c988 h _x23 _x25 _x26 t _x29 _x37 _x38 _x39)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1008 h t _x23 _x25 _x26 _x29 _x37 _x38 _x39)
  exact c399 h h0 h1 _x30 _x40 _x35 _x36
theorem c3069 (_x25 : ¬ p true 0 4) (_x23 : ¬ p true 0 2) (_x29 : ¬ p true 1 3) (_x37 : ¬ p true 3 4) (_x39 : ¬ p true 3 6) (_x38 : ¬ p true 3 5) (_x32 : p true 1 6) (_x36 : p true 2 6) (_x40 : p true 4 5) (_x34 : p true 2 4) (_x41 : p true 4 6) (_x35 : p true 2 5) (_x30 : p true 1 4) : False := by
  have h0 : p true 0 5 := Classical.byContradiction (fun t => c3068 h t _x25 _x23 _x29 _x37 _x39 _x38 _x36 _x40 _x35 _x30)
  have h1 : ¬ p true 0 1 := fun t => c403 h h0 t _x30 _x41 _x36 _x35
  have h2 : ¬ p true 0 6 := fun t => c497 h t h0 _x35 _x34 _x30 _x32
  exact c1003 h h1 _x23 _x25 h2 _x29 _x37 _x38 _x39
theorem c3070 (_x23 : ¬ p true 0 2) (_x33 : p true 2 3) (_x31 : p true 1 5) (_x38 : ¬ p true 3 5) (_x32 : p true 1 6) (_x36 : p true 2 6) (_x40 : p true 4 5) (_x42 : p true 5 6) (_x34 : p true 2 4) (_x41 : p true 4 6) (_x35 : p true 2 5) (_x30 : p true 1 4) : False := by
  have h0 : ¬ p true 1 3 := fun t => c799 h _x31 t _x33 _x36 _x41 _x40
  have h1 : ¬ p true 3 4 := fun t => c851 h _x32 _x31 _x35 _x33 t _x41
  have h2 : ¬ p true 3 6 := fun t => c3067 h t _x31 _x38 _x32 _x36 _x40 _x42 _x34 _x41 _x35 _x30
  have h3 : p true 0 4 := Classical.byContradiction (fun t => c3069 h t _x23 h0 h1 h2 _x38 _x32 _x36 _x40 _x34 _x41 _x35 _x30)
  have h4 : ¬ p true 0 6 := fun t => c479 h t h3 _x34 _x35 _x31 _x32
  have h5 : ¬ p true 0 1 := fun t => c427 h h3 t _x32 _x42 _x35 _x34
  have h6 : ¬ p true 0 5 := fun t => c481 h t h3 _x34 _x36 _x32 _x31
  exact c998 h h5 _x23 h6 h4 h0 h1 _x38 h2
theorem c3071 (_x33 : p true 2 3) (_x31 : p true 1 5) (_x38 : ¬ p true 3 5) (_x32 : p true 1 6) (_x36 : p true 2 6) (_x40 : p true 4 5) (_x42 : p true 5 6) (_x34 : p true 2 4) (_x41 : p true 4 6) (_x35 : p true 2 5) (_x30 : p true 1 4) : False := by
  have h0 : ¬ p true 3 6 := fun t => c3067 h t _x31 _x38 _x32 _x36 _x40 _x42 _x34 _x41 _x35 _x30
  have h1 : ¬ p true 3 4 := fun t => c851 h _x32 _x31 _x35 _x33 t _x41
  have h2 : ¬ p true 1 3 := fun t => c799 h _x31 t _x33 _x36 _x41 _x40
  have h3 : p true 0 2 := Classical.byContradiction (fun t => c3070 h t _x33 _x31 _x38 _x32 _x36 _x40 _x42 _x34 _x41 _x35 _x30)
  have h4 : ¬ p true 0 6 := fun t => c451 h t h3 _x35 _x31 _x30 _x41
  have h5 : ¬ p true 0 5 := fun t => c459 h t h3 _x36 _x32 _x30 _x40
  have h6 : ¬ p true 0 4 := fun t => c457 h t h3 _x35 _x42 _x32 _x30
  have h7 : ¬ p true 0 1 := fun t => c401 h h3 t _x30 _x40 _x42 _x36
  exact c993 h h7 h6 h5 h4 h2 h1 _x38 h0
theorem c3072 (_x26 : ¬ p true 0 5) (_x25 : ¬ p true 0 4) (_x23 : ¬ p true 0 2) (_x37 : ¬ p true 3 4) (_x33 : ¬ p true 2 3) (_x39 : ¬ p true 3 6) (_x31 : p true 1 5) (_x38 : ¬ p true 3 5) (_x36 : p true 2 6) (_x40 : p true 4 5) (_x34 : p true 2 4) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1007 h t _x23 _x25 _x26 _x33 _x37 _x38 _x39)
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c987 h _x23 _x25 _x26 t _x33 _x37 _x38 _x39)
  exact c411 h h1 h0 _x31 _x40 _x34 _x36
theorem c3073 (_x25 : ¬ p true 0 4) (_x23 : ¬ p true 0 2) (_x37 : ¬ p true 3 4) (_x33 : ¬ p true 2 3) (_x39 : ¬ p true 3 6) (_x31 : p true 1 5) (_x38 : ¬ p true 3 5) (_x32 : p true 1 6) (_x36 : p true 2 6) (_x40 : p true 4 5) (_x34 : p true 2 4) (_x41 : p true 4 6) (_x35 : p true 2 5) (_x30 : p true 1 4) : False := by
  have h0 : p true 0 5 := Classical.byContradiction (fun t => c3072 h t _x25 _x23 _x37 _x33 _x39 _x31 _x38 _x36 _x40 _x34)
  have h1 : ¬ p true 0 1 := fun t => c403 h h0 t _x30 _x41 _x36 _x35
  have h2 : ¬ p true 0 6 := fun t => c497 h t h0 _x35 _x34 _x30 _x32
  exact c1002 h h1 _x23 _x25 h2 _x33 _x37 _x38 _x39
theorem c3074 (_x23 : ¬ p true 0 2) (_x31 : p true 1 5) (_x38 : ¬ p true 3 5) (_x32 : p true 1 6) (_x36 : p true 2 6) (_x40 : p true 4 5) (_x42 : p true 5 6) (_x34 : p true 2 4) (_x41 : p true 4 6) (_x35 : p true 2 5) (_x30 : p true 1 4) : False := by
  have h0 : ¬ p true 3 6 := fun t => c3067 h t _x31 _x38 _x32 _x36 _x40 _x42 _x34 _x41 _x35 _x30
  have h1 : ¬ p true 2 3 := fun t => c3071 h t _x31 _x38 _x32 _x36 _x40 _x42 _x34 _x41 _x35 _x30
  have h2 : p true 1 3 := Classical.byContradiction (fun t => c3061 h h0 t _x30 h1 _x31 _x32 _x38 _x36 _x40 _x42 _x34 _x41 _x35)
  have h3 : ¬ p true 3 4 := fun t => c803 h _x32 h2 t _x34 _x35 _x42
  have h4 : p true 0 4 := Classical.byContradiction (fun t => c3073 h t _x23 h3 h1 h0 _x31 _x38 _x32 _x36 _x40 _x34 _x41 _x35 _x30)
  have h5 : ¬ p true 0 6 := fun t => c479 h t h4 _x34 _x35 _x31 _x32
  have h6 : ¬ p true 0 1 := fun t => c427 h h4 t _x32 _x42 _x35 _x34
  have h7 : ¬ p true 0 5 := fun t => c481 h t h4 _x34 _x36 _x32 _x31
  exact c997 h h6 _x23 h7 h5 h1 h3 _x38 h0
theorem c3075 (_x33 : ¬ p true 2 3) (_x31 : p true 1 5) (_x30 : p true 1 4) (_x35 : p true 2 5) (_x39 : ¬ p true 3 6) (_x32 : p true 1 6) (_x38 : ¬ p true 3 5) (_x36 : p true 2 6) (_x40 : p true 4 5) (_x42 : p true 5 6) (_x34 : p true 2 4) (_x41 : p true 4 6) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c3061 h _x39 t _x30 _x33 _x31 _x32 _x38 _x36 _x40 _x42 _x34 _x41 _x35)
  have h1 : ¬ p true 3 4 := fun t => c803 h _x32 h0 t _x34 _x35 _x42
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c3074 h t _x31 _x38 _x32 _x36 _x40 _x42 _x34 _x41 _x35 _x30)
  have h3 : ¬ p true 0 6 := fun t => c451 h t h2 _x35 _x31 _x30 _x41
  have h4 : ¬ p true 0 5 := fun t => c459 h t h2 _x36 _x32 _x30 _x40
  have h5 : ¬ p true 0 4 := fun t => c457 h t h2 _x35 _x42 _x32 _x30
  have h6 : ¬ p true 0 1 := fun t => c401 h h2 t _x30 _x40 _x42 _x36
  exact c992 h h6 h5 h4 h3 _x33 h1 _x38 _x39
theorem c3076 (_x31 : p true 1 5) (_x38 : ¬ p true 3 5) (_x30 : p true 1 4) (_x32 : p true 1 6) (_x36 : p true 2 6) (_x40 : p true 4 5) (_x42 : p true 5 6) (_x34 : p true 2 4) (_x41 : p true 4 6) (_x35 : p true 2 5) : False := by
  have h0 : ¬ p true 3 6 := fun t => c3067 h t _x31 _x38 _x32 _x36 _x40 _x42 _x34 _x41 _x35 _x30
  have h1 : ¬ p true 2 3 := fun t => c3071 h t _x31 _x38 _x32 _x36 _x40 _x42 _x34 _x41 _x35 _x30
  exact c3075 h h1 _x31 _x30 _x35 h0 _x32 _x38 _x36 _x40 _x42 _x34 _x41
theorem c3077 (_x36 : p true 2 6) (_x40 : p true 4 5) (_x21 : ¬ p false 5 6) (_x14 : ¬ p false 2 5) (_x20 : ¬ p false 4 6) (_x13 : ¬ p false 2 4) (_x18 : p false 3 6) (_x41 : p true 4 6) (_x35 : p true 2 5) (_x9 : ¬ p false 1 4) (_x7 : p false 1 2) (_x6 : p false 0 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x2 : p false 0 2) : False := by
  have h0 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h3 : p false 3 4 := Classical.byContradiction (fun t => c3062 h t _x36 _x40 _x21 _x14 _x20 _x13 _x18 _x41 _x35 _x9 _x7 _x6 _x5 _x2)
  have h4 : ¬ p false 1 6 := fun t => c198 h _x4 _x2 _x7 t _x18 h3
  have h5 : p true 1 6 := Classical.byContradiction (fun t => c11 h h4 t)
  have h6 : ¬ p true 3 5 := fun t => c3066 h t h5 h3 _x36 _x40 h0 h1 _x41 _x35 h2 _x7 _x5 _x4
  have h7 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h6)
  have h8 : ¬ p false 1 5 := fun t => c78 h _x4 _x2 _x7 t h7 h3
  have h9 : p true 1 5 := Classical.byContradiction (fun t => c10 h h8 t)
  exact c3076 h h9 h6 h2 h5 _x36 _x40 h0 h1 _x41 _x35
theorem c3078 (_x15 : p false 2 6) (_x21 : ¬ p false 5 6) (_x20 : ¬ p false 4 6) (_x18 : p false 3 6) (_x9 : ¬ p false 1 4) (_x8 : p false 1 3) (_x7 : p false 1 2) (_x6 : p false 0 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 2 5 := fun t => c374 h _x6 _x5 t _x7 _x8 _x18
  have h1 : ¬ p false 2 4 := fun t => c254 h _x6 _x4 t _x7 _x8 _x18
  have h2 : ¬ p false 1 5 := fun t => c368 h _x5 _x3 _x18 _x15 _x7 t
  have h3 : ¬ p false 3 5 := fun t => c270 h _x5 _x1 _x7 _x15 _x18 t
  have h4 : ¬ p false 3 4 := fun t => c258 h _x6 _x4 t _x8 _x7 _x15
  exact c1762 h _x9 h1 h4 _x20 h2 h0 h3 _x21
theorem c3079 (_x41 : p true 4 6) (_x35 : p true 2 5) (_x8 : p false 1 3) (_x7 : p false 1 2) (_x6 : p false 0 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 1 4 := fun t => c3044 h t _x8 _x2 _x7 _x6 _x5 _x4 _x3
  have h1 : p false 3 6 := Classical.byContradiction (fun t => c3056 h t _x41 _x35 _x8 _x7 _x6 _x5 _x4 _x3 _x2 _x1)
  have h2 : ¬ p false 2 4 := fun t => c254 h _x6 _x4 t _x7 _x8 h1
  have h3 : ¬ p false 4 6 := fun t => c192 h _x4 _x2 _x7 _x8 h1 t
  have h4 : ¬ p false 2 5 := fun t => c374 h _x6 _x5 t _x7 _x8 h1
  have h5 : ¬ p false 5 6 := fun t => c312 h _x5 _x2 _x7 _x8 h1 t
  have h6 : ¬ p false 2 6 := fun t => c3078 h t h5 h3 h1 h0 _x8 _x7 _x6 _x5 _x4 _x3 _x1
  have h7 : p true 2 6 := Classical.byContradiction (fun t => c15 h h6 t)
  have h8 : ¬ p true 4 5 := fun t => c3077 h h7 t h5 h4 h3 h2 h1 _x41 _x35 h0 _x7 _x6 _x5 _x4 _x2
  have h9 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h8)
  have h10 : ¬ p false 3 5 := fun t => c72 h _x4 _x2 _x7 _x8 t h9
  have h11 : ¬ p false 3 4 := fun t => c70 h _x5 _x2 _x7 _x8 t h9
  have h12 : ¬ p false 1 5 := fun t => c602 h _x6 _x4 h9 t _x8 h1
  exact c1762 h h0 h2 h11 h3 h12 h4 h10 h5
theorem c3080 (_x35 : p true 2 5) (_x8 : p false 1 3) (_x7 : p false 1 2) (_x6 : p false 0 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 1 4 := fun t => c3044 h t _x8 _x2 _x7 _x6 _x5 _x4 _x3
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c9 h h0 t)
  have h2 : ¬ p true 4 6 := fun t => c3079 h t _x35 _x8 _x7 _x6 _x5 _x4 _x3 _x2 _x1
  have h3 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h2)
  have h4 : ¬ p false 2 6 := fun t => c228 h _x4 _x3 _x8 _x7 t h3
  have h5 : ¬ p false 2 4 := fun t => c226 h _x6 _x3 _x8 _x7 t h3
  have h6 : ¬ p false 3 6 := fun t => c192 h _x4 _x2 _x7 _x8 t h3
  have h7 : ¬ p false 3 4 := fun t => c190 h _x6 _x2 _x7 _x8 t h3
  have h8 : p true 2 6 := Classical.byContradiction (fun t => c15 h h4 t)
  have h9 : p true 2 4 := Classical.byContradiction (fun t => c13 h h5 t)
  have h10 : p true 3 6 := Classical.byContradiction (fun t => c18 h h6 t)
  have h11 : p true 3 4 := Classical.byContradiction (fun t => c16 h h7 t)
  have h12 : ¬ p true 1 5 := fun t => c841 h t h1 h11 h10 h8 _x35
  have h13 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h12)
  have h14 : ¬ p false 5 6 := fun t => c556 h _x4 _x3 _x8 h13 t h3
  have h15 : ¬ p false 4 5 := fun t => c434 h _x6 _x2 _x7 h13 t h3
  have h16 : p true 5 6 := Classical.byContradiction (fun t => c21 h h14 t)
  have h17 : p false 1 6 := Classical.byContradiction (fun t => c1812 h h0 h5 h7 h15 t h4 h6 h14)
  have h18 : p true 4 5 := Classical.byContradiction (fun t => c19 h h15 t)
  have h19 : ¬ p true 1 3 := fun t => c825 h h1 t h10 h16 _x35 h9
  have h20 : ¬ p false 2 3 := fun t => c204 h _x4 _x2 t _x8 h17 h3
  have h21 : ¬ p false 3 5 := fun t => c606 h _x5 _x4 h3 h17 _x8 t
  have h22 : p true 2 3 := Classical.byContradiction (fun t => c12 h h20 t)
  have h23 : p true 3 5 := Classical.byContradiction (fun t => c17 h h21 t)
  exact c2972 h h19 h9 h16 h8 h18 h10 h23 h11 _x35 h22
theorem c3081 (_x17 : p false 3 5) (_x14 : p false 2 5) (_x9 : ¬ p false 1 4) (_x8 : p false 1 3) (_x7 : p false 1 2) (_x6 : p false 0 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) : False := by
  have h0 : ¬ p false 3 6 := fun t => c374 h _x6 _x5 _x14 _x7 _x8 t
  have h1 : ¬ p false 5 6 := fun t => c346 h _x6 _x3 _x8 _x7 _x14 t
  have h2 : ¬ p false 3 4 := fun t => c138 h _x5 _x4 t _x8 _x7 _x14
  have h3 : ¬ p false 4 5 := fun t => c108 h _x4 _x3 _x8 _x7 _x14 t
  have h4 : ¬ p false 2 6 := fun t => c378 h _x6 _x5 _x17 _x8 _x7 t
  have h5 : ¬ p false 2 4 := fun t => c134 h _x5 _x4 t _x7 _x8 _x17
  have h6 : ¬ p false 1 6 := fun t => c364 h _x6 _x3 _x17 _x14 _x7 t
  exact c1812 h _x9 h5 h2 h3 h6 h4 h0 h1
theorem c3082 (_x8 : p false 1 3) (_x7 : p false 1 2) (_x6 : p false 0 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 1 4 := fun t => c3044 h t _x8 _x2 _x7 _x6 _x5 _x4 _x3
  have h1 : ¬ p true 2 5 := fun t => c3080 h t _x8 _x7 _x6 _x5 _x4 _x3 _x2 _x1
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h1)
  have h3 : ¬ p false 4 5 := fun t => c108 h _x4 _x3 _x8 _x7 h2 t
  have h4 : ¬ p false 3 4 := fun t => c138 h _x5 _x4 t _x8 _x7 h2
  have h5 : ¬ p false 5 6 := fun t => c346 h _x6 _x3 _x8 _x7 h2 t
  have h6 : ¬ p false 3 6 := fun t => c374 h _x6 _x5 h2 _x7 _x8 t
  have h7 : p true 4 5 := Classical.byContradiction (fun t => c19 h h3 t)
  have h8 : p true 3 4 := Classical.byContradiction (fun t => c16 h h4 t)
  have h9 : p true 5 6 := Classical.byContradiction (fun t => c21 h h5 t)
  have h10 : p true 3 6 := Classical.byContradiction (fun t => c18 h h6 t)
  have h11 : ¬ p false 3 5 := fun t => c3081 h t h2 h0 _x8 _x7 _x6 _x5 _x4 _x3
  have h12 : p true 3 5 := Classical.byContradiction (fun t => c17 h h11 t)
  have h13 : ¬ p true 4 6 := fun t => c2332 h h8 h12 h9 t h7 h10
  have h14 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h13)
  have h15 : ¬ p false 2 6 := fun t => c228 h _x4 _x3 _x8 _x7 t h14
  have h16 : ¬ p false 2 4 := fun t => c226 h _x6 _x3 _x8 _x7 t h14
  have h17 : ¬ p false 1 6 := fun t => c486 h _x5 _x4 h14 t _x7 h2
  exact c1812 h h0 h16 h4 h3 h17 h15 h6 h5
theorem c3083 (_x37 : p true 3 4) (_x36 : p true 2 6) (_x38 : p true 3 5) (_x10 : p false 1 5) (_x34 : p true 2 4) (_x9 : p false 1 4) (_x39 : p true 3 6) (_x40 : p true 4 5) (_x41 : p true 4 6) (_x35 : p true 2 5) (_x7 : p false 1 2) (_x6 : p false 0 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) : False := by
  have h0 : p true 2 3 := Classical.byContradiction (fun t => c3032 h t _x36 _x39 _x41 _x37 _x10 _x9 _x7 _x6 _x5 _x4 _x3)
  exact c2953 h _x34 _x36 h0 _x35 _x37 _x38 _x41 _x40 _x39
theorem c3084 (_x36 : p true 2 6) (_x38 : p true 3 5) (_x34 : p true 2 4) (_x9 : p false 1 4) (_x39 : p true 3 6) (_x40 : p true 4 5) (_x41 : p true 4 6) (_x35 : p true 2 5) (_x29 : p true 1 3) (_x7 : p false 1 2) (_x6 : p false 0 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) : False := by
  have h0 : ¬ p true 1 6 := fun t => c811 h t _x29 _x38 _x35 _x34 _x41
  have h1 : ¬ p true 1 5 := fun t => c823 h t _x29 _x39 _x41 _x34 _x35
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h1)
  have h3 : ¬ p true 1 2 := fun t => c773 h _x29 t _x35 _x40 _x41 _x39
  have h4 : ¬ p true 1 4 := fun t => c821 h t _x29 _x39 _x36 _x35 _x40
  have h5 : ¬ p true 3 4 := fun t => c3083 h t _x36 _x38 h2 _x34 _x9 _x39 _x40 _x41 _x35 _x7 _x6 _x5 _x4 _x3
  have h6 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h5)
  have h7 : ¬ p false 5 6 := fun t => c562 h _x6 _x3 h6 _x9 h2 t
  have h8 : ¬ p false 2 3 := fun t => c140 h _x5 _x4 h6 t _x7 h2
  have h9 : p true 5 6 := Classical.byContradiction (fun t => c21 h h7 t)
  have h10 : p true 2 3 := Classical.byContradiction (fun t => c12 h h8 t)
  have h11 : ¬ p true 0 3 := fun t => c3017 h t _x38 h9 _x34 _x39 _x36 _x41 _x40 _x35 h10
  have h12 : ¬ p true 0 6 := fun t => c2393 h h10 _x35 _x4 h4 t h6 _x38 _x39 _x40 _x41
  have h13 : p true 0 2 := Classical.byContradiction (fun t => c3026 h t h12 h4 h3 h0 h1 h11 h9 _x34 _x39 h10)
  have h14 : ¬ p true 0 5 := fun t => c631 h t h13 h10 _x39 _x41 _x40
  have h15 : ¬ p true 0 4 := fun t => c629 h t h13 h10 _x38 h9 _x41
  exact c888 h h11 h15 h14 h12 h3 h4 h1 h0
theorem c3085 (_x38 : p true 3 5) (_x34 : p true 2 4) (_x9 : p false 1 4) (_x39 : p true 3 6) (_x40 : p true 4 5) (_x41 : p true 4 6) (_x35 : p true 2 5) (_x29 : p true 1 3) (_x7 : p false 1 2) (_x6 : p false 0 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) : False := by
  have h0 : ¬ p true 1 5 := fun t => c823 h t _x29 _x39 _x41 _x34 _x35
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h0)
  have h2 : ¬ p true 1 6 := fun t => c811 h t _x29 _x38 _x35 _x34 _x41
  have h3 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h2)
  have h4 : ¬ p true 2 6 := fun t => c3084 h t _x38 _x34 _x9 _x39 _x40 _x41 _x35 _x29 _x7 _x6 _x5 _x4 _x3
  have h5 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h4)
  have h6 : ¬ p false 2 3 := fun t => c360 h _x5 _x3 t h5 h3 h1
  have h7 : ¬ p false 5 6 := fun t => c468 h _x5 _x4 _x9 _x7 h5 t
  have h8 : ¬ p false 3 4 := fun t => c242 h _x6 _x3 t _x9 _x7 h5
  have h9 : p true 2 3 := Classical.byContradiction (fun t => c12 h h6 t)
  have h10 : p true 5 6 := Classical.byContradiction (fun t => c21 h h7 t)
  have h11 : p true 3 4 := Classical.byContradiction (fun t => c16 h h8 t)
  exact c2326 h h9 h11 _x38 _x39 _x40 _x41 h10
theorem c3086 (_x34 : p true 2 4) (_x9 : p false 1 4) (_x39 : p true 3 6) (_x40 : p true 4 5) (_x41 : p true 4 6) (_x35 : p true 2 5) (_x29 : p true 1 3) (_x7 : p false 1 2) (_x6 : p false 0 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) : False := by
  have h0 : ¬ p true 1 5 := fun t => c823 h t _x29 _x39 _x41 _x34 _x35
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h0)
  have h2 : ¬ p true 3 5 := fun t => c3085 h t _x34 _x9 _x39 _x40 _x41 _x35 _x29 _x7 _x6 _x5 _x4 _x3
  have h3 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h2)
  have h4 : ¬ p false 3 4 := fun t => c78 h _x4 _x2 _x7 h1 h3 t
  have h5 : ¬ p false 2 6 := fun t => c362 h _x6 _x3 h3 h1 _x7 t
  have h6 : ¬ p false 2 3 := fun t => c130 h _x5 _x4 _x9 _x7 t h3
  have h7 : p true 3 4 := Classical.byContradiction (fun t => c16 h h4 t)
  have h8 : p true 2 6 := Classical.byContradiction (fun t => c15 h h5 t)
  have h9 : p true 2 3 := Classical.byContradiction (fun t => c12 h h6 t)
  have h10 : ¬ p true 1 6 := fun t => c807 h t _x29 h7 _x40 _x35 h8
  have h11 : ¬ p true 5 6 := fun t => c3012 h _x39 h7 h9 _x35 t _x34 h8 _x41 _x40
  have h12 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h10)
  have h13 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h11)
  exact c576 h _x4 _x3 h3 h13 h12 _x9
theorem c3087 (_x37 : p true 3 4) (_x36 : p true 2 6) (_x38 : p true 3 5) (_x13 : p false 2 4) (_x9 : p false 1 4) (_x39 : p true 3 6) (_x40 : p true 4 5) (_x41 : p true 4 6) (_x35 : p true 2 5) (_x29 : p true 1 3) (_x5 : p false 0 5) (_x2 : p false 0 2) : False := by
  have h0 : ¬ p true 1 2 := fun t => c773 h _x29 t _x35 _x40 _x41 _x39
  have h1 : ¬ p true 1 6 := fun t => c807 h t _x29 _x37 _x40 _x35 _x36
  have h2 : ¬ p true 5 6 := fun t => c2093 h h0 _x36 _x37 _x38 _x39 _x40 _x41 t
  have h3 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h1)
  have h4 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h2)
  exact c444 h _x5 _x2 _x13 _x9 h3 h4
theorem c3088 (_x36 : p true 2 6) (_x38 : p true 3 5) (_x13 : p false 2 4) (_x9 : p false 1 4) (_x18 : ¬ p false 3 6) (_x40 : p true 4 5) (_x41 : p true 4 6) (_x35 : p true 2 5) (_x29 : p true 1 3) (_x7 : p false 1 2) (_x6 : p false 0 6) (_x5 : p false 0 5) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h1 : ¬ p true 3 4 := fun t => c3087 h t _x36 _x38 _x13 _x9 h0 _x40 _x41 _x35 _x29 _x5 _x2
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h1)
  have h3 : ¬ p false 2 6 := fun t => c242 h _x6 _x3 h2 _x9 _x7 t
  have h4 : ¬ p false 3 5 := fun t => c74 h _x5 _x2 _x7 _x9 h2 t
  have h5 : ¬ p false 2 5 := fun t => c122 h _x5 _x3 h2 _x9 _x7 t
  have h6 : ¬ p false 1 5 := fun t => c124 h _x5 _x3 h2 _x13 _x7 t
  have h7 : ¬ p false 1 6 := fun t => c244 h _x6 _x3 h2 _x13 _x7 t
  have h8 : p true 1 5 := Classical.byContradiction (fun t => c10 h h6 t)
  have h9 : ¬ p true 2 3 := fun t => c799 h h8 _x29 t _x36 _x41 _x40
  have h10 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h9)
  have h11 : ¬ p false 4 6 := fun t => c234 h _x6 _x3 h10 _x7 _x9 t
  have h12 : ¬ p false 4 5 := fun t => c22 h _x5 _x1 _x7 h10 h2 t
  exact c1862 h h6 h5 h4 h12 h7 h3 _x18 h11
theorem c3089 (_x38 : p true 3 5) (_x9 : p false 1 4) (_x18 : ¬ p false 3 6) (_x40 : p true 4 5) (_x41 : p true 4 6) (_x35 : p true 2 5) (_x7 : p false 1 2) (_x6 : p false 0 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 1 3 := fun t => c3082 h t _x7 _x6 _x5 _x4 _x3 _x2 _x1
  have h1 : p true 1 3 := Classical.byContradiction (fun t => c8 h h0 t)
  have h2 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h3 : ¬ p true 2 4 := fun t => c3086 h t _x9 h2 _x40 _x41 _x35 h1 _x7 _x6 _x5 _x4 _x3 _x2
  have h4 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h3)
  have h5 : ¬ p true 2 6 := fun t => c3088 h t _x38 h4 _x9 _x18 _x40 _x41 _x35 h1 _x7 _x6 _x5 _x3 _x2 _x1
  have h6 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h5)
  have h7 : ¬ p false 5 6 := fun t => c468 h _x5 _x4 _x9 _x7 h6 t
  have h8 : ¬ p false 3 4 := fun t => c242 h _x6 _x3 t _x9 _x7 h6
  have h9 : p true 5 6 := Classical.byContradiction (fun t => c21 h h7 t)
  have h10 : p true 3 4 := Classical.byContradiction (fun t => c16 h h8 t)
  exact c2329 h _x35 h10 _x38 h2 _x40 _x41 h9
theorem c3090 (_x9 : p false 1 4) (_x18 : ¬ p false 3 6) (_x40 : p true 4 5) (_x41 : p true 4 6) (_x35 : p true 2 5) (_x7 : p false 1 2) (_x6 : p false 0 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h1 : ¬ p false 1 3 := fun t => c3082 h t _x7 _x6 _x5 _x4 _x3 _x2 _x1
  have h2 : p true 1 3 := Classical.byContradiction (fun t => c8 h h1 t)
  have h3 : ¬ p true 2 4 := fun t => c3086 h t _x9 h0 _x40 _x41 _x35 h2 _x7 _x6 _x5 _x4 _x3 _x2
  have h4 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h3)
  have h5 : ¬ p true 3 5 := fun t => c3089 h t _x9 _x18 _x40 _x41 _x35 _x7 _x6 _x5 _x4 _x3 _x2 _x1
  have h6 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h5)
  have h7 : ¬ p false 3 4 := fun t => c26 h _x5 _x1 _x7 h4 t h6
  have h8 : ¬ p false 2 3 := fun t => c46 h _x5 _x1 _x9 h4 t h6
  have h9 : ¬ p false 2 5 := fun t => c128 h _x4 _x3 h6 t _x7 _x9
  have h10 : ¬ p false 1 5 := fun t => c126 h _x4 _x3 h6 t _x7 h4
  have h11 : ¬ p false 4 5 := fun t => c28 h _x3 _x1 _x7 h4 t h6
  have h12 : p true 3 4 := Classical.byContradiction (fun t => c16 h h7 t)
  have h13 : p true 2 3 := Classical.byContradiction (fun t => c12 h h8 t)
  have h14 : p false 5 6 := Classical.byContradiction (fun t => c1662 h h1 h8 h7 _x18 h10 h9 h11 t)
  have h15 : p true 1 5 := Classical.byContradiction (fun t => c10 h h10 t)
  have h16 : ¬ p true 1 6 := fun t => c851 h t h15 _x35 h13 h12 _x41
  have h17 : ¬ p false 1 6 := fun t => c320 h _x3 _x2 _x7 t h14 h6
  exact c11 h h17 h16
theorem c3091 (_x13 : ¬ p false 2 4) (_x15 : p false 2 6) (_x9 : ¬ p false 1 4) (_x18 : ¬ p false 3 6) (_x41 : p true 4 6) (_x35 : p true 2 5) (_x8 : ¬ p false 1 3) (_x7 : p false 1 2) (_x6 : p false 0 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x1 : p false 0 1) : False := by
  have h0 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h1 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h2 : p true 1 3 := Classical.byContradiction (fun t => c8 h _x8 t)
  have h3 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h4 : ¬ p true 1 5 := fun t => c823 h t h2 h1 _x41 h3 _x35
  have h5 : ¬ p true 5 6 := fun t => c825 h h0 h2 h1 t _x35 h3
  have h6 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h4)
  have h7 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h5)
  have h8 : ¬ p false 3 5 := fun t => c362 h _x6 _x3 t h6 _x7 _x15
  have h9 : ¬ p false 4 6 := fun t => c488 h _x5 _x4 t _x15 _x7 h6
  have h10 : ¬ p false 4 5 := fun t => c482 h _x6 _x4 t h6 _x7 _x15
  have h11 : ¬ p false 2 3 := fun t => c294 h _x3 _x1 h6 h7 _x15 t
  exact c1612 h _x8 h11 h8 _x18 _x9 _x13 h10 h9
theorem c3092 (_x27 : ¬ p true 0 6) (_x26 : ¬ p true 0 5) (_x25 : ¬ p true 0 4) (_x33 : ¬ p true 2 3) (_x34 : ¬ p true 2 4) (_x32 : p true 1 6) (_x38 : p true 3 5) (_x36 : ¬ p true 2 6) (_x28 : ¬ p true 1 2) (_x40 : p true 4 5) (_x41 : p true 4 6) : False := by
  have h0 : p true 0 3 := Classical.byContradiction (fun t => c940 h t _x25 _x26 _x27 _x28 _x33 _x34 _x36)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c945 h t _x25 _x26 _x27 _x28 _x33 _x34 _x36)
  exact c545 h h0 h1 _x32 _x41 _x40 _x38
theorem c3093 (_x26 : ¬ p true 0 5) (_x25 : ¬ p true 0 4) (_x33 : ¬ p true 2 3) (_x34 : ¬ p true 2 4) (_x32 : p true 1 6) (_x31 : p true 1 5) (_x38 : p true 3 5) (_x36 : ¬ p true 2 6) (_x28 : ¬ p true 1 2) (_x40 : p true 4 5) (_x41 : p true 4 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c3092 h t _x26 _x25 _x33 _x34 _x32 _x38 _x36 _x28 _x40 _x41)
  have h1 : ¬ p true 0 3 := fun t => c555 h h0 t _x29 _x31 _x40 _x41
  have h2 : ¬ p true 0 1 := fun t => c507 h h0 t _x29 _x38 _x40 _x41
  exact c960 h h2 h1 _x25 _x26 _x28 _x33 _x34 _x36
theorem c3094 (_x25 : ¬ p true 0 4) (_x33 : ¬ p true 2 3) (_x34 : ¬ p true 2 4) (_x32 : p true 1 6) (_x31 : p true 1 5) (_x38 : p true 3 5) (_x36 : ¬ p true 2 6) (_x30 : p true 1 4) (_x28 : ¬ p true 1 2) (_x39 : p true 3 6) (_x40 : p true 4 5) (_x41 : p true 4 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 5 := Classical.byContradiction (fun t => c3093 h t _x25 _x33 _x34 _x32 _x31 _x38 _x36 _x28 _x40 _x41 _x29)
  have h1 : ¬ p true 0 3 := fun t => c559 h h0 t _x29 _x32 _x41 _x40
  have h2 : ¬ p true 0 6 := fun t => c619 h t h0 _x40 _x30 _x29 _x39
  have h3 : ¬ p true 0 1 := fun t => c523 h h0 t _x30 _x41 _x39 _x38
  exact c955 h h3 h1 _x25 h2 _x28 _x33 _x34 _x36
theorem c3095 (_x33 : ¬ p true 2 3) (_x34 : ¬ p true 2 4) (_x29 : p true 1 3) (_x32 : p true 1 6) (_x31 : p true 1 5) (_x38 : p true 3 5) (_x36 : ¬ p true 2 6) (_x30 : p true 1 4) (_x28 : ¬ p true 1 2) (_x39 : p true 3 6) (_x40 : p true 4 5) (_x41 : p true 4 6) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c3094 h t _x33 _x34 _x32 _x31 _x38 _x36 _x30 _x28 _x39 _x40 _x41 _x29)
  have h1 : ¬ p true 0 6 := fun t => c603 h t h0 _x40 _x31 _x29 _x39
  have h2 : ¬ p true 0 1 := fun t => c541 h h0 t _x32 _x39 _x38 _x40
  have h3 : ¬ p true 0 5 := fun t => c607 h t h0 _x41 _x32 _x29 _x38
  have h4 : ¬ p true 0 3 := fun t => c573 h h0 t _x38 _x31 _x32 _x41
  exact c950 h h2 h4 h3 h1 _x28 _x33 _x34 _x36
theorem c3096 (_x37 : p true 3 4) (_x38 : p true 3 5) (_x13 : p false 2 4) (_x30 : p true 1 4) (_x39 : p true 3 6) (_x40 : p true 4 5) (_x41 : p true 4 6) (_x35 : p true 2 5) (_x29 : p true 1 3) (_x7 : p false 1 2) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p true 2 6 := fun t => c821 h _x30 _x29 _x39 t _x35 _x40
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h0)
  have h2 : ¬ p true 1 2 := fun t => c773 h _x29 t _x35 _x40 _x41 _x39
  have h3 : ¬ p true 5 6 := fun t => c2329 h _x35 _x37 _x38 _x39 _x40 _x41 t
  have h4 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h3)
  have h5 : ¬ p false 1 5 := fun t => c414 h _x4 _x1 t h4 h1 _x13
  have h6 : ¬ p false 1 6 := fun t => c476 h _x5 _x4 _x13 _x7 t h4
  have h7 : p true 1 5 := Classical.byContradiction (fun t => c10 h h5 t)
  have h8 : p true 1 6 := Classical.byContradiction (fun t => c11 h h6 t)
  have h9 : ¬ p true 2 4 := fun t => c853 h h8 h7 _x35 t _x37 _x39
  have h10 : ¬ p true 2 3 := fun t => c849 h h7 _x30 _x41 _x39 t _x35
  exact c3095 h h10 h9 _x29 h8 h7 _x38 h0 _x30 h2 _x39 _x40 _x41
theorem c3097 (_x38 : p true 3 5) (_x13 : p false 2 4) (_x30 : p true 1 4) (_x39 : p true 3 6) (_x40 : p true 4 5) (_x41 : p true 4 6) (_x35 : p true 2 5) (_x29 : p true 1 3) (_x7 : p false 1 2) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p true 2 6 := fun t => c821 h _x30 _x29 _x39 t _x35 _x40
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h0)
  have h2 : ¬ p true 1 2 := fun t => c773 h _x29 t _x35 _x40 _x41 _x39
  have h3 : ¬ p true 3 4 := fun t => c3096 h t _x38 _x13 _x30 _x39 _x40 _x41 _x35 _x29 _x7 _x5 _x4 _x1
  have h4 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h3)
  have h5 : ¬ p false 1 5 := fun t => c124 h _x5 _x3 h4 _x13 _x7 t
  have h6 : ¬ p false 5 6 := fun t => c684 h _x5 _x3 h4 _x13 h1 t
  have h7 : p true 1 5 := Classical.byContradiction (fun t => c10 h h5 t)
  have h8 : p true 5 6 := Classical.byContradiction (fun t => c21 h h6 t)
  have h9 : ¬ p true 2 4 := fun t => c823 h h7 _x29 _x39 _x41 t _x35
  have h10 : p true 0 6 := Classical.byContradiction (fun t => c2290 h _x29 h7 h2 h9 t _x30 h0 _x39 _x40 _x41 h8)
  exact c2371 h _x30 h10 _x38 _x39 _x40 _x41 h8
theorem c3098 (_x18 : ¬ p false 3 6) (_x40 : p true 4 5) (_x41 : p true 4 6) (_x35 : p true 2 5) (_x7 : p false 1 2) (_x6 : p false 0 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 1 3 := fun t => c3082 h t _x7 _x6 _x5 _x4 _x3 _x2 _x1
  have h1 : p true 1 3 := Classical.byContradiction (fun t => c8 h h0 t)
  have h2 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h3 : ¬ p true 1 2 := fun t => c773 h h1 t _x35 _x40 _x41 h2
  have h4 : ¬ p false 1 4 := fun t => c3090 h t _x18 _x40 _x41 _x35 _x7 _x6 _x5 _x4 _x3 _x2 _x1
  have h5 : p true 1 4 := Classical.byContradiction (fun t => c9 h h4 t)
  have h6 : ¬ p true 2 6 := fun t => c821 h h5 h1 h2 t _x35 _x40
  have h7 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h6)
  have h8 : p false 2 4 := Classical.byContradiction (fun t => c3091 h t h7 h4 _x18 _x41 _x35 h0 _x7 _x6 _x5 _x4 _x3 _x1)
  have h9 : ¬ p true 3 5 := fun t => c3097 h t h8 h5 h2 _x40 _x41 _x35 h1 _x7 _x5 _x4 _x3 _x1
  have h10 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h9)
  have h11 : ¬ p false 3 4 := fun t => c26 h _x5 _x1 _x7 h8 t h10
  have h12 : ¬ p false 1 5 := fun t => c126 h _x4 _x3 h10 t _x7 h8
  have h13 : ¬ p false 5 6 := fun t => c272 h _x3 _x1 _x7 h7 t h10
  have h14 : p true 3 4 := Classical.byContradiction (fun t => c16 h h11 t)
  have h15 : p true 1 5 := Classical.byContradiction (fun t => c10 h h12 t)
  have h16 : p true 5 6 := Classical.byContradiction (fun t => c21 h h13 t)
  have h17 : ¬ p true 2 4 := fun t => c823 h h15 h1 h2 _x41 t _x35
  have h18 : ¬ p true 2 3 := fun t => c849 h h15 h5 _x41 h2 t _x35
  have h19 : p true 0 6 := Classical.byContradiction (fun t => c2290 h h1 h15 h3 h17 t h5 h6 h2 _x40 _x41 h16)
  have h20 : ¬ p true 0 1 := fun t => c503 h h19 t h1 h14 _x40 h16
  have h21 : ¬ p true 0 4 := fun t => c595 h h19 t h14 h1 h15 h16
  have h22 : ¬ p true 0 5 := fun t => c611 h h19 t h15 h1 h14 _x41
  have h23 : ¬ p true 0 3 := fun t => c555 h h19 t h1 h15 _x40 _x41
  exact c960 h h20 h23 h21 h22 h3 h18 h17 h6
theorem c3099 (_x9 : p false 1 4) (_x18 : p false 3 6) (_x40 : p true 4 5) (_x41 : p true 4 6) (_x35 : p true 2 5) (_x29 : p true 1 3) (_x7 : p false 1 2) (_x6 : p false 0 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) : False := by
  have h0 : ¬ p false 2 3 := fun t => c250 h _x6 _x4 _x9 _x7 t _x18
  have h1 : ¬ p false 3 4 := fun t => c194 h _x6 _x2 _x7 _x9 t _x18
  have h2 : ¬ p false 2 6 := fun t => c248 h _x4 _x3 _x18 t _x7 _x9
  have h3 : p true 2 3 := Classical.byContradiction (fun t => c12 h h0 t)
  have h4 : p true 3 4 := Classical.byContradiction (fun t => c16 h h1 t)
  have h5 : p true 2 6 := Classical.byContradiction (fun t => c15 h h2 t)
  have h6 : ¬ p true 1 6 := fun t => c795 h t _x29 h3 _x35 _x40 _x41
  have h7 : ¬ p true 1 5 := fun t => c809 h t _x29 h4 _x41 h5 _x35
  have h8 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h6)
  have h9 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h7)
  have h10 : ¬ p false 2 4 := fun t => c212 h _x3 _x2 t _x9 h8 _x18
  have h11 : ¬ p false 3 5 := fun t => c318 h _x5 _x2 _x7 h8 _x18 t
  have h12 : ¬ p false 5 6 := fun t => c316 h _x3 _x2 _x7 h9 t _x18
  have h13 : p true 2 4 := Classical.byContradiction (fun t => c13 h h10 t)
  have h14 : p true 3 5 := Classical.byContradiction (fun t => c17 h h11 t)
  have h15 : p true 5 6 := Classical.byContradiction (fun t => c21 h h12 t)
  exact c3002 h h15 _x41 h3 h5 _x40 h13 h14 h4 _x35
theorem c3100 (_x22 : ¬ p true 0 1) (_x26 : ¬ p true 0 5) (_x25 : ¬ p true 0 4) (_x42 : ¬ p true 5 6) (_x39 : ¬ p true 3 6) (_x31 : p true 1 5) (_x32 : ¬ p true 1 6) (_x36 : ¬ p true 2 6) (_x34 : p true 2 4) (_x40 : p true 4 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c1150 h _x22 t _x25 _x26 _x32 _x36 _x39 _x42)
  have h1 : p true 0 3 := Classical.byContradiction (fun t => c1145 h _x22 t _x25 _x26 _x32 _x36 _x39 _x42)
  exact c97 h h1 h0 _x34 _x40 _x31 _x29
theorem c3101 (_x26 : ¬ p true 0 5) (_x25 : ¬ p true 0 4) (_x42 : ¬ p true 5 6) (_x33 : p true 2 3) (_x39 : ¬ p true 3 6) (_x31 : p true 1 5) (_x32 : ¬ p true 1 6) (_x36 : ¬ p true 2 6) (_x38 : p true 3 5) (_x34 : p true 2 4) (_x30 : p true 1 4) (_x40 : p true 4 5) (_x35 : p true 2 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c3100 h t _x26 _x25 _x42 _x39 _x31 _x32 _x36 _x34 _x40 _x29)
  have h1 : ¬ p true 0 3 := fun t => c55 h t h0 _x30 _x40 _x35 _x33
  have h2 : ¬ p true 0 2 := fun t => c57 h t h0 _x30 _x40 _x38 _x33
  exact c1140 h h2 h1 _x25 _x26 _x32 _x36 _x39 _x42
theorem c3102 (_x25 : ¬ p true 0 4) (_x42 : ¬ p true 5 6) (_x33 : p true 2 3) (_x39 : ¬ p true 3 6) (_x37 : p true 3 4) (_x31 : p true 1 5) (_x32 : ¬ p true 1 6) (_x36 : ¬ p true 2 6) (_x38 : p true 3 5) (_x34 : p true 2 4) (_x30 : p true 1 4) (_x40 : p true 4 5) (_x35 : p true 2 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 5 := Classical.byContradiction (fun t => c3101 h t _x25 _x42 _x33 _x39 _x31 _x32 _x36 _x38 _x34 _x30 _x40 _x35 _x29)
  have h1 : ¬ p true 0 3 := fun t => c111 h h0 t _x29 _x30 _x34 _x35
  have h2 : ¬ p true 0 1 := fun t => c51 h h0 t _x30 _x37 _x33 _x35
  have h3 : ¬ p true 0 2 := fun t => c83 h h0 t _x33 _x29 _x30 _x40
  exact c1160 h h2 h3 h1 _x25 _x32 _x36 _x39 _x42
theorem c3103 (_x42 : ¬ p true 5 6) (_x33 : p true 2 3) (_x29 : p true 1 3) (_x39 : ¬ p true 3 6) (_x37 : p true 3 4) (_x31 : p true 1 5) (_x32 : ¬ p true 1 6) (_x36 : ¬ p true 2 6) (_x38 : p true 3 5) (_x34 : p true 2 4) (_x30 : p true 1 4) (_x40 : p true 4 5) (_x35 : p true 2 5) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c3102 h t _x42 _x33 _x39 _x37 _x31 _x32 _x36 _x38 _x34 _x30 _x40 _x35 _x29)
  have h1 : ¬ p true 0 3 := fun t => c113 h h0 t _x29 _x31 _x35 _x34
  have h2 : ¬ p true 0 2 := fun t => c99 h h0 t _x35 _x31 _x29 _x37
  have h3 : ¬ p true 0 5 := fun t => c133 h t h0 _x30 _x29 _x33 _x35
  have h4 : ¬ p true 0 1 := fun t => c43 h h0 t _x29 _x38 _x35 _x34
  exact c1155 h h4 h2 h1 h3 _x32 _x36 _x39 _x42
theorem c3104 (_x33 : p true 2 3) (_x37 : p true 3 4) (_x31 : p true 1 5) (_x38 : p true 3 5) (_x34 : p true 2 4) (_x30 : p true 1 4) (_x40 : p true 4 5) (_x41 : p true 4 6) (_x35 : p true 2 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 3 6 := fun t => c823 h _x31 _x29 t _x41 _x34 _x35
  have h1 : ¬ p true 1 6 := fun t => c811 h t _x29 _x38 _x35 _x34 _x41
  have h2 : ¬ p true 2 6 := fun t => c813 h _x30 _x29 _x38 _x35 t _x41
  have h3 : ¬ p true 5 6 := fun t => c797 h _x30 _x29 _x33 _x35 t _x41
  exact c3103 h h3 _x33 _x29 h0 _x37 _x31 h1 h2 _x38 _x34 _x30 _x40 _x35
theorem c3105 (_x38 : p true 3 5) (_x13 : ¬ p false 2 4) (_x9 : ¬ p false 1 4) (_x18 : p false 3 6) (_x40 : p true 4 5) (_x41 : p true 4 6) (_x35 : p true 2 5) (_x29 : p true 1 3) (_x7 : p false 1 2) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x1 : p false 0 1) : False := by
  have h0 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h2 : ¬ p true 2 6 := fun t => c813 h h1 _x29 _x38 _x35 t _x41
  have h3 : ¬ p true 1 6 := fun t => c811 h t _x29 _x38 _x35 h0 _x41
  have h4 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h2)
  have h5 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h3)
  have h6 : ¬ p false 1 5 := fun t => c368 h _x5 _x3 _x18 h4 _x7 t
  have h7 : ¬ p false 3 5 := fun t => c270 h _x5 _x1 _x7 h4 _x18 t
  have h8 : ¬ p false 3 4 := fun t => c150 h _x4 _x1 _x7 h4 _x18 t
  have h9 : ¬ p false 2 5 := fun t => c366 h _x5 _x3 _x18 h5 _x7 t
  have h10 : p true 1 5 := Classical.byContradiction (fun t => c10 h h6 t)
  have h11 : p true 3 4 := Classical.byContradiction (fun t => c16 h h8 t)
  have h12 : ¬ p true 2 3 := fun t => c3104 h t h11 h10 _x38 h0 h1 _x40 _x41 _x35 _x29
  have h13 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h12)
  have h14 : ¬ p false 5 6 := fun t => c356 h _x5 _x3 h13 _x7 h5 t
  have h15 : ¬ p false 4 6 := fun t => c144 h _x4 _x1 _x7 h13 _x18 t
  exact c1762 h _x9 _x13 h8 h15 h6 h9 h7 h14
theorem c3106 (_x13 : ¬ p false 2 4) (_x40 : p true 4 5) (_x41 : p true 4 6) (_x35 : p true 2 5) (_x7 : p false 1 2) (_x6 : p false 0 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 1 3 := fun t => c3082 h t _x7 _x6 _x5 _x4 _x3 _x2 _x1
  have h1 : p true 1 3 := Classical.byContradiction (fun t => c8 h h0 t)
  have h2 : p false 3 6 := Classical.byContradiction (fun t => c3098 h t _x40 _x41 _x35 _x7 _x6 _x5 _x4 _x3 _x2 _x1)
  have h3 : ¬ p false 1 4 := fun t => c3099 h t h2 _x40 _x41 _x35 h1 _x7 _x6 _x5 _x4 _x3 _x2
  have h4 : ¬ p true 3 5 := fun t => c3105 h t _x13 h3 h2 _x40 _x41 _x35 h1 _x7 _x5 _x4 _x3 _x1
  have h5 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h4)
  have h6 : ¬ p false 2 5 := fun t => c266 h _x6 _x1 _x7 t h5 h2
  have h7 : ¬ p false 2 6 := fun t => c270 h _x5 _x1 _x7 t h2 h5
  have h8 : ¬ p false 1 6 := fun t => c318 h _x5 _x2 _x7 t h2 h5
  have h9 : ¬ p false 1 5 := fun t => c314 h _x6 _x2 _x7 t h5 h2
  have h10 : p true 2 6 := Classical.byContradiction (fun t => c15 h h7 t)
  have h11 : p false 2 3 := Classical.byContradiction (fun t => c1162 h h0 h3 h9 h8 t _x13 h6 h7)
  have h12 : ¬ p false 4 6 := fun t => c144 h _x4 _x1 _x7 h11 h2 t
  have h13 : ¬ p false 5 6 := fun t => c264 h _x5 _x1 _x7 h11 h2 t
  exact c3077 h h10 _x40 h13 h6 h12 _x13 h2 _x41 _x35 h3 _x7 _x6 _x5 _x4 _x2
theorem c3107 (_x25 : ¬ p true 0 4) (_x28 : ¬ p true 1 2) (_x34 : ¬ p true 2 4) (_x38 : p true 3 5) (_x42 : p true 5 6) (_x31 : p true 1 5) (_x36 : ¬ p true 2 6) (_x33 : ¬ p true 2 3) (_x37 : p true 3 4) (_x32 : p true 1 6) (_x40 : p true 4 5) (_x41 : p true 4 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c2203 h _x32 _x28 _x42 _x31 _x34 _x25 t _x29 _x36 _x37 _x40 _x41)
  have h1 : p true 0 5 := Classical.byContradiction (fun t => c3093 h t _x25 _x33 _x34 _x32 _x31 _x38 _x36 _x28 _x40 _x41 _x29)
  exact c611 h h0 h1 _x31 _x29 _x37 _x41
theorem c3108 (_x40 : p true 4 5) (_x41 : p true 4 6) (_x35 : p true 2 5) (_x7 : p false 1 2) (_x6 : p false 0 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 1 3 := fun t => c3082 h t _x7 _x6 _x5 _x4 _x3 _x2 _x1
  have h1 : p true 1 3 := Classical.byContradiction (fun t => c8 h h0 t)
  have h2 : p false 3 6 := Classical.byContradiction (fun t => c3098 h t _x40 _x41 _x35 _x7 _x6 _x5 _x4 _x3 _x2 _x1)
  have h3 : ¬ p false 1 4 := fun t => c3099 h t h2 _x40 _x41 _x35 h1 _x7 _x6 _x5 _x4 _x3 _x2
  have h4 : p true 1 4 := Classical.byContradiction (fun t => c9 h h3 t)
  have h5 : p false 2 4 := Classical.byContradiction (fun t => c3106 h t _x40 _x41 _x35 _x7 _x6 _x5 _x4 _x3 _x2 _x1)
  have h6 : ¬ p false 1 6 := fun t => c246 h _x4 _x3 h2 t _x7 h5
  have h7 : ¬ p false 3 4 := fun t => c146 h _x6 _x1 _x7 h5 t h2
  have h8 : p true 1 6 := Classical.byContradiction (fun t => c11 h h6 t)
  have h9 : p true 3 4 := Classical.byContradiction (fun t => c16 h h7 t)
  have h10 : ¬ p true 2 3 := fun t => c795 h h8 h1 t _x35 _x40 _x41
  have h11 : ¬ p true 2 6 := fun t => c807 h h8 h1 h9 _x40 _x35 t
  have h12 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h10)
  have h13 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h11)
  have h14 : ¬ p false 1 5 := fun t => c370 h _x6 _x5 t _x7 h12 h2
  have h15 : ¬ p false 5 6 := fun t => c264 h _x5 _x1 _x7 h12 h2 t
  have h16 : ¬ p false 3 5 := fun t => c712 h _x5 _x4 h5 h13 h2 t
  have h17 : p true 1 5 := Classical.byContradiction (fun t => c10 h h14 t)
  have h18 : p true 5 6 := Classical.byContradiction (fun t => c21 h h15 t)
  have h19 : p true 3 5 := Classical.byContradiction (fun t => c17 h h16 t)
  have h20 : ¬ p true 2 4 := fun t => c803 h h8 h1 h9 t _x35 h18
  have h21 : ¬ p true 1 2 := fun t => c777 h h1 t _x35 h18 _x41 h9
  have h22 : p true 0 4 := Classical.byContradiction (fun t => c3107 h t h21 h20 h19 h18 h17 h11 h10 h9 h8 _x40 _x41 h1)
  have h23 : ¬ p true 0 1 := fun t => c547 h h22 t h8 h18 h19 h9
  have h24 : ¬ p true 0 6 := fun t => c587 h t h22 h4 h1 h19 h18
  have h25 : ¬ p true 0 5 := fun t => c597 h t h22 h9 h1 h8 h18
  have h26 : ¬ p true 0 3 := fun t => c561 h h22 t h1 h8 h18 _x40
  exact c950 h h23 h26 h25 h24 h21 h10 h20 h11
theorem c3109 (_x38 : p true 3 5) (_x37 : p true 3 4) (_x33 : p true 2 3) (_x36 : p true 2 6) (_x34 : p true 2 4) (_x39 : p true 3 6) (_x19 : p false 4 5) (_x41 : p true 4 6) (_x35 : p true 2 5) (_x29 : p true 1 3) (_x7 : p false 1 2) (_x6 : p false 0 6) (_x2 : p false 0 2) : False := by
  have h0 : ¬ p true 1 4 := fun t => c813 h t _x29 _x38 _x35 _x36 _x41
  have h1 : ¬ p true 5 6 := fun t => c2988 h t _x34 _x33 _x41 _x36 _x39 _x38 _x37 _x35
  have h2 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h0)
  have h3 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h1)
  exact c430 h _x6 _x2 _x7 h2 _x19 h3
theorem c3110 (_x27 : ¬ p true 0 6) (_x22 : ¬ p true 0 1) (_x25 : ¬ p true 0 4) (_x32 : p true 1 6) (_x42 : ¬ p true 5 6) (_x38 : ¬ p true 3 5) (_x31 : ¬ p true 1 5) (_x34 : p true 2 4) (_x40 : ¬ p true 4 5) (_x41 : p true 4 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 3 := Classical.byContradiction (fun t => c1093 h _x22 t _x25 _x27 _x31 _x38 _x40 _x42)
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c1098 h _x22 t _x25 _x27 _x31 _x38 _x40 _x42)
  exact c217 h h0 h1 _x34 _x41 _x32 _x29
theorem c3111 (_x22 : ¬ p true 0 1) (_x25 : ¬ p true 0 4) (_x32 : p true 1 6) (_x42 : ¬ p true 5 6) (_x30 : p true 1 4) (_x38 : ¬ p true 3 5) (_x37 : p true 3 4) (_x36 : p true 2 6) (_x31 : ¬ p true 1 5) (_x34 : p true 2 4) (_x40 : ¬ p true 4 5) (_x41 : p true 4 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c3110 h t _x22 _x25 _x32 _x42 _x38 _x31 _x34 _x40 _x41 _x29)
  have h1 : ¬ p true 0 2 := fun t => c215 h h0 t _x34 _x37 _x29 _x32
  have h2 : ¬ p true 0 3 := fun t => c231 h h0 t _x29 _x30 _x34 _x36
  exact c1108 h _x22 h1 h2 _x25 _x31 _x38 _x40 _x42
theorem c3112 (_x25 : ¬ p true 0 4) (_x32 : p true 1 6) (_x42 : ¬ p true 5 6) (_x30 : p true 1 4) (_x38 : ¬ p true 3 5) (_x37 : p true 3 4) (_x33 : p true 2 3) (_x36 : p true 2 6) (_x31 : ¬ p true 1 5) (_x34 : p true 2 4) (_x39 : p true 3 6) (_x40 : ¬ p true 4 5) (_x41 : p true 4 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c3111 h t _x25 _x32 _x42 _x30 _x38 _x37 _x36 _x31 _x34 _x40 _x41 _x29)
  have h1 : ¬ p true 0 3 := fun t => c175 h t h0 _x30 _x41 _x36 _x33
  have h2 : ¬ p true 0 6 := fun t => c167 h t h0 _x30 _x34 _x33 _x39
  have h3 : ¬ p true 0 2 := fun t => c177 h t h0 _x30 _x41 _x39 _x33
  exact c1088 h h3 h1 _x25 h2 _x31 _x38 _x40 _x42
theorem c3113 (_x32 : p true 1 6) (_x42 : ¬ p true 5 6) (_x29 : p true 1 3) (_x30 : p true 1 4) (_x38 : ¬ p true 3 5) (_x37 : p true 3 4) (_x33 : p true 2 3) (_x36 : p true 2 6) (_x31 : ¬ p true 1 5) (_x34 : p true 2 4) (_x39 : p true 3 6) (_x40 : ¬ p true 4 5) (_x41 : p true 4 6) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c3112 h t _x32 _x42 _x30 _x38 _x37 _x33 _x36 _x31 _x34 _x39 _x40 _x41 _x29)
  have h1 : ¬ p true 0 2 := fun t => c219 h h0 t _x36 _x32 _x29 _x37
  have h2 : ¬ p true 0 1 := fun t => c179 h h0 t _x32 _x36 _x33 _x37
  have h3 : ¬ p true 0 3 := fun t => c241 h h0 t _x33 _x36 _x32 _x30
  have h4 : ¬ p true 0 6 := fun t => c257 h t h0 _x34 _x33 _x29 _x32
  exact c1103 h h2 h1 h3 h4 _x31 _x38 _x40 _x42
theorem c3114 (_x34 : p true 2 4) (_x39 : p true 3 6) (_x40 : ¬ p true 4 5) (_x41 : p true 4 6) (_x35 : p true 2 5) (_x29 : p true 1 3) (_x7 : p false 1 2) (_x6 : p false 0 6) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h1 : ¬ p true 1 5 := fun t => c823 h t _x29 _x39 _x41 _x34 _x35
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h1)
  have h3 : ¬ p false 2 6 := fun t => c482 h _x6 _x4 h0 h2 _x7 t
  have h4 : ¬ p false 2 3 := fun t => c116 h _x4 _x3 t _x7 h2 h0
  have h5 : ¬ p false 3 4 := fun t => c80 h _x3 _x2 _x7 h2 h0 t
  have h6 : p true 2 6 := Classical.byContradiction (fun t => c15 h h3 t)
  have h7 : p true 2 3 := Classical.byContradiction (fun t => c12 h h4 t)
  have h8 : p true 3 4 := Classical.byContradiction (fun t => c16 h h5 t)
  have h9 : ¬ p true 3 5 := fun t => c3109 h t h8 h7 h6 _x34 _x39 h0 _x41 _x35 _x29 _x7 _x6 _x2
  have h10 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h9)
  have h11 : ¬ p false 1 4 := fun t => c76 h _x3 _x2 _x7 t h0 h10
  have h12 : p true 1 4 := Classical.byContradiction (fun t => c9 h h11 t)
  have h13 : ¬ p true 5 6 := fun t => c825 h h12 _x29 _x39 t _x35 _x34
  have h14 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h13)
  have h15 : ¬ p false 1 6 := fun t => c440 h _x4 _x2 _x7 t h14 h0
  have h16 : p true 1 6 := Classical.byContradiction (fun t => c11 h h15 t)
  exact c3113 h h16 h13 _x29 h12 h9 h8 h7 h6 h1 _x34 _x39 _x40 _x41
theorem c3115 (_x10 : p false 1 5) (_x15 : ¬ p false 2 6) (_x12 : ¬ p false 2 3) (_x17 : ¬ p false 3 5) (_x21 : ¬ p false 5 6) (_x11 : ¬ p false 1 6) (_x13 : p false 2 4) (_x8 : ¬ p false 1 3) (_x7 : p false 1 2) (_x6 : p false 0 6) (_x5 : p false 0 5) (_x3 : p false 0 3) : False := by
  have h0 : ¬ p false 3 4 := fun t => c124 h _x5 _x3 t _x13 _x7 _x10
  have h1 : ¬ p false 4 6 := fun t => c490 h _x6 _x5 _x10 _x7 _x13 t
  exact c1712 h _x8 _x12 h0 _x17 _x11 _x15 h1 _x21
theorem c3116 (_x24 : p true 0 3) (_x27 : ¬ p true 0 6) (_x22 : ¬ p true 0 1) (_x37 : ¬ p true 3 4) (_x31 : p true 1 5) (_x30 : ¬ p true 1 4) (_x36 : p true 2 6) (_x42 : p true 5 6) (_x32 : p true 1 6) (_x34 : ¬ p true 2 4) (_x40 : ¬ p true 4 5) (_x35 : p true 2 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 2 := fun t => c345 h _x24 t _x36 _x42 _x31 _x29
  have h1 : ¬ p true 0 5 := fun t => c353 h t _x24 _x29 _x32 _x36 _x35
  exact c1051 h _x22 h0 h1 _x27 _x30 _x34 _x37 _x40
theorem c3117 (_x27 : ¬ p true 0 6) (_x22 : ¬ p true 0 1) (_x37 : ¬ p true 3 4) (_x31 : p true 1 5) (_x33 : p true 2 3) (_x30 : ¬ p true 1 4) (_x36 : p true 2 6) (_x42 : p true 5 6) (_x32 : p true 1 6) (_x34 : ¬ p true 2 4) (_x40 : ¬ p true 4 5) (_x35 : p true 2 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 3 := fun t => c3116 h t _x27 _x22 _x37 _x31 _x30 _x36 _x42 _x32 _x34 _x40 _x35 _x29
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c1056 h _x22 t h0 _x27 _x30 _x34 _x37 _x40)
  have h2 : p true 0 5 := Classical.byContradiction (fun t => c1046 h _x22 h0 t _x27 _x30 _x34 _x37 _x40)
  exact c325 h h2 h1 _x33 _x29 _x32 _x42
theorem c3118 (_x22 : ¬ p true 0 1) (_x37 : ¬ p true 3 4) (_x29 : p true 1 3) (_x31 : p true 1 5) (_x33 : p true 2 3) (_x30 : ¬ p true 1 4) (_x36 : p true 2 6) (_x42 : p true 5 6) (_x32 : p true 1 6) (_x34 : ¬ p true 2 4) (_x40 : ¬ p true 4 5) (_x35 : p true 2 5) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c3117 h t _x22 _x37 _x31 _x33 _x30 _x36 _x42 _x32 _x34 _x40 _x35 _x29)
  have h1 : ¬ p true 0 2 := fun t => c323 h h0 t _x33 _x29 _x31 _x42
  have h2 : ¬ p true 0 5 := fun t => c373 h h0 t _x31 _x29 _x33 _x36
  have h3 : ¬ p true 0 3 := fun t => c359 h h0 t _x33 _x35 _x31 _x32
  exact c1061 h _x22 h1 h3 h2 _x30 _x34 _x37 _x40
theorem c3119 (_x36 : p true 2 6) (_x17 : ¬ p false 3 5) (_x21 : ¬ p false 5 6) (_x34 : ¬ p true 2 4) (_x39 : p true 3 6) (_x40 : ¬ p true 4 5) (_x41 : p true 4 6) (_x35 : p true 2 5) (_x8 : ¬ p false 1 3) (_x7 : p false 1 2) (_x6 : p false 0 6) (_x5 : p false 0 5) (_x3 : p false 0 3) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h4 : ¬ p false 1 6 := fun t => c500 h _x6 _x5 h2 h3 _x7 t
  have h5 : p true 1 6 := Classical.byContradiction (fun t => c11 h h4 t)
  have h6 : p true 1 3 := Classical.byContradiction (fun t => c8 h _x8 t)
  have h7 : ¬ p true 1 4 := fun t => c813 h t h6 h0 _x35 _x36 _x41
  have h8 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h7)
  have h9 : ¬ p false 2 3 := fun t => c114 h _x5 _x3 t _x7 h8 h2
  have h10 : ¬ p false 2 6 := fun t => c498 h _x6 _x5 h2 h8 _x7 t
  have h11 : p true 2 3 := Classical.byContradiction (fun t => c12 h h9 t)
  have h12 : ¬ p false 1 5 := fun t => c3115 h t h10 h9 _x17 _x21 h4 h3 _x8 _x7 _x6 _x5 _x3
  have h13 : p true 1 5 := Classical.byContradiction (fun t => c10 h h12 t)
  have h14 : ¬ p true 3 4 := fun t => c809 h h13 h6 t _x41 _x36 _x35
  have h15 : p true 0 1 := Classical.byContradiction (fun t => c3118 h t h14 h6 h13 h11 h7 _x36 h1 h5 _x34 _x40 _x35)
  have h16 : ¬ p true 0 2 := fun t => c285 h t h15 h6 _x39 h1 _x35
  have h17 : ¬ p true 0 3 := fun t => c307 h t h15 h5 h1 _x35 h11
  have h18 : ¬ p true 0 5 := fun t => c277 h t h15 h6 h11 _x36 h1
  have h19 : ¬ p true 0 6 := fun t => c275 h t h15 h6 h11 _x35 h1
  exact c1041 h h16 h17 h18 h19 h7 _x34 h14 _x40
theorem c3120 (_x24 : p true 0 3) (_x27 : ¬ p true 0 6) (_x22 : ¬ p true 0 1) (_x28 : ¬ p true 1 2) (_x33 : ¬ p true 2 3) (_x31 : p true 1 5) (_x30 : p true 1 4) (_x36 : ¬ p true 2 6) (_x42 : p true 5 6) (_x34 : ¬ p true 2 4) (_x39 : p true 3 6) (_x41 : p true 4 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 4 := fun t => c557 h t _x24 _x29 _x31 _x42 _x41
  have h1 : ¬ p true 0 5 := fun t => c583 h t _x24 _x39 _x41 _x30 _x31
  exact c945 h _x22 h0 h1 _x27 _x28 _x33 _x34 _x36
theorem c3121 (_x27 : ¬ p true 0 6) (_x22 : ¬ p true 0 1) (_x37 : p true 3 4) (_x28 : ¬ p true 1 2) (_x33 : ¬ p true 2 3) (_x31 : p true 1 5) (_x30 : p true 1 4) (_x36 : ¬ p true 2 6) (_x42 : p true 5 6) (_x32 : p true 1 6) (_x34 : ¬ p true 2 4) (_x39 : p true 3 6) (_x41 : p true 4 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 3 := fun t => c3120 h t _x27 _x22 _x28 _x33 _x31 _x30 _x36 _x42 _x34 _x39 _x41 _x29
  have h1 : p true 0 5 := Classical.byContradiction (fun t => c950 h _x22 h0 t _x27 _x28 _x33 _x34 _x36)
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c955 h _x22 h0 t _x27 _x28 _x33 _x34 _x36)
  exact c601 h h1 h2 _x37 _x39 _x32 _x31
theorem c3122 (_x22 : ¬ p true 0 1) (_x37 : p true 3 4) (_x29 : p true 1 3) (_x28 : ¬ p true 1 2) (_x33 : ¬ p true 2 3) (_x31 : p true 1 5) (_x30 : p true 1 4) (_x36 : ¬ p true 2 6) (_x42 : p true 5 6) (_x32 : p true 1 6) (_x34 : ¬ p true 2 4) (_x39 : p true 3 6) (_x41 : p true 4 6) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c3121 h t _x22 _x37 _x28 _x33 _x31 _x30 _x36 _x42 _x32 _x34 _x39 _x41 _x29)
  have h1 : ¬ p true 0 4 := fun t => c595 h h0 t _x37 _x29 _x31 _x42
  have h2 : ¬ p true 0 5 := fun t => c611 h h0 t _x31 _x29 _x37 _x41
  have h3 : ¬ p true 0 3 := fun t => c563 h h0 t _x37 _x30 _x31 _x42
  exact c960 h _x22 h3 h1 h2 _x28 _x33 _x34 _x36
theorem c3123 (_x39 : p true 3 6) (_x41 : p true 4 6) (_x35 : p true 2 5) (_x7 : p false 1 2) (_x6 : p false 0 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p true 4 5 := fun t => c3108 h t _x41 _x35 _x7 _x6 _x5 _x4 _x3 _x2 _x1
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h0)
  have h2 : ¬ p false 1 3 := fun t => c3082 h t _x7 _x6 _x5 _x4 _x3 _x2 _x1
  have h3 : p true 1 3 := Classical.byContradiction (fun t => c8 h h2 t)
  have h4 : ¬ p true 2 4 := fun t => c3114 h t _x39 h0 _x41 _x35 h3 _x7 _x6 _x4 _x3 _x2
  have h5 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h4)
  have h6 : ¬ p false 1 6 := fun t => c500 h _x6 _x5 h1 h5 _x7 t
  have h7 : ¬ p false 5 6 := fun t => c382 h _x6 _x1 _x7 h5 h1 t
  have h8 : ¬ p false 3 5 := fun t => c28 h _x3 _x1 _x7 h5 h1 t
  have h9 : p true 1 6 := Classical.byContradiction (fun t => c11 h h6 t)
  have h10 : p true 5 6 := Classical.byContradiction (fun t => c21 h h7 t)
  have h11 : p true 3 5 := Classical.byContradiction (fun t => c17 h h8 t)
  have h12 : ¬ p true 2 6 := fun t => c3119 h t h8 h7 h4 _x39 h0 _x41 _x35 h2 _x7 _x6 _x5 _x3
  have h13 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h12)
  have h14 : ¬ p false 1 4 := fun t => c498 h _x6 _x5 h1 t _x7 h13
  have h15 : ¬ p false 1 5 := fun t => c482 h _x6 _x4 h1 t _x7 h13
  have h16 : p true 1 4 := Classical.byContradiction (fun t => c9 h h14 t)
  have h17 : p true 1 5 := Classical.byContradiction (fun t => c10 h h15 t)
  have h18 : ¬ p true 2 3 := fun t => c797 h h16 h3 t _x35 h10 _x41
  have h19 : ¬ p true 1 2 := fun t => c769 h h16 t _x35 h11 _x39 _x41
  have h20 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h18)
  have h21 : ¬ p false 3 4 := fun t => c740 h _x6 _x5 h1 t h20 h13
  have h22 : p true 3 4 := Classical.byContradiction (fun t => c16 h h21 t)
  have h23 : p true 0 1 := Classical.byContradiction (fun t => c3122 h t h22 h3 h19 h18 h17 h16 h12 h10 h9 h4 _x39 _x41)
  have h24 : ¬ p true 0 4 := fun t => c547 h t h23 h9 h10 h11 h22
  have h25 : ¬ p true 0 3 := fun t => c525 h t h23 h16 _x41 h10 h11
  have h26 : ¬ p true 0 6 := fun t => c527 h t h23 h17 h11 h22 _x41
  have h27 : ¬ p true 0 5 := fun t => c543 h t h23 h9 _x41 h22 h11
  exact c940 h h25 h24 h27 h26 h19 h18 h4 h12
theorem c3124 (_x38 : p true 3 5) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x18 : p false 3 6) (_x19 : p false 4 5) (_x41 : p true 4 6) (_x35 : p true 2 5) (_x29 : p true 1 3) (_x5 : p false 0 5) (_x3 : p false 0 3) : False := by
  have h0 : ¬ p true 1 6 := fun t => c811 h t _x29 _x38 _x35 _x34 _x41
  have h1 : ¬ p true 1 4 := fun t => c813 h t _x29 _x38 _x35 _x36 _x41
  have h2 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h0)
  have h3 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h1)
  exact c578 h _x5 _x3 _x18 h2 h3 _x19
end A5.SevenCert
