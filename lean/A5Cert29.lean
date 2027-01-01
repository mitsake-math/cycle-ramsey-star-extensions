import A5Cert28
namespace A5.SixCert
variable {p : I → I → Prop} (h : NoHex p)
include h
theorem c5845 (_x3 : p 0 3) (_x23 : ¬ p 4 5) (_x21 : ¬ p 3 6) (_x13 : p 1 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 2 6 := Classical.byContradiction (fun t => c5844 h t _x23 _x21 _x13 _x26 _x27)
  have h1 : ¬ p 1 6 := fun t => c5838 h t _x23 _x21 _x13 _x26 _x27
  have h2 : ¬ p 3 4 := fun t => c5826 h t _x21 _x13 _x26 _x27
  have h3 : ¬ p 2 3 := fun t => c5814 h t _x21 _x13 _x26 _x27
  have h4 : p 0 7 := Classical.byContradiction (fun t => c5797 h t _x13 _x26 _x27)
  have h5 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h6 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h7 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h8 : ¬ p 0 6 := fun t => c1396 h t _x3 h5 _x13 _x27 _x26
  have h9 : ¬ p 1 2 := fun t => c5811 h _x3 t h2 _x23 _x21 _x13 _x26 _x27
  have h10 : p 2 7 := Classical.byContradiction (fun t => c1773 h h8 h7 t h6 h2 _x21)
  have h11 : p 2 5 := Classical.byContradiction (fun t => c1541 h h8 h7 t _x23 h2 _x21)
  have h12 : p 0 4 := Classical.byContradiction (fun t => c177 h t h7 h9 h1 _x21 h2)
  have h13 : ¬ p 3 5 := fun t => c2382 h _x13 h5 t _x26 h0 h10
  have h14 : ¬ p 4 6 := fun t => c1930 h h4 h12 t h0 h11 _x27
  exact c1517 h h8 h7 h3 h13 _x23 h14
theorem c5846 (_x6 : ¬ p 0 6) (_x23 : ¬ p 4 5) (_x21 : ¬ p 3 6) (_x13 : p 1 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 7 := Classical.byContradiction (fun t => c5797 h t _x13 _x26 _x27)
  have h1 : p 2 6 := Classical.byContradiction (fun t => c5844 h t _x23 _x21 _x13 _x26 _x27)
  have h2 : ¬ p 0 3 := fun t => c5845 h t _x23 _x21 _x13 _x26 _x27
  have h3 : p 1 5 := Classical.byContradiction (fun t => c5829 h t h1 h2 _x23 _x21 _x13 _x26 _x27)
  have h4 : ¬ p 0 2 := fun t => c1022 h h0 t h1 _x26 h3 _x13
  have h5 : ¬ p 1 6 := fun t => c5838 h t _x23 _x21 _x13 _x26 _x27
  have h6 : ¬ p 3 4 := fun t => c5826 h t _x21 _x13 _x26 _x27
  have h7 : ¬ p 2 3 := fun t => c5814 h t _x21 _x13 _x26 _x27
  have h8 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h9 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h10 : p 2 7 := Classical.byContradiction (fun t => c1773 h _x6 h4 t h9 h6 _x21)
  have h11 : p 1 4 := Classical.byContradiction (fun t => c185 h _x6 h4 h7 h6 t h5)
  have h12 : ¬ p 3 5 := fun t => c2382 h _x13 h8 t _x26 h1 h10
  have h13 : ¬ p 4 6 := fun t => c2460 h h3 h11 t h1 h10 _x27
  exact c1517 h _x6 h4 h7 h12 _x23 h13
theorem c5847 (_x23 : ¬ p 4 5) (_x21 : ¬ p 3 6) (_x13 : p 1 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 7 := Classical.byContradiction (fun t => c5797 h t _x13 _x26 _x27)
  have h1 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h2 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h3 : p 2 6 := Classical.byContradiction (fun t => c5844 h t _x23 _x21 _x13 _x26 _x27)
  have h4 : ¬ p 0 3 := fun t => c5845 h t _x23 _x21 _x13 _x26 _x27
  have h5 : p 1 5 := Classical.byContradiction (fun t => c5829 h t h3 h4 _x23 _x21 _x13 _x26 _x27)
  have h6 : ¬ p 0 2 := fun t => c1022 h h0 t h3 _x26 h5 _x13
  have h7 : p 0 6 := Classical.byContradiction (fun t => c5846 h t _x23 _x21 _x13 _x26 _x27)
  have h8 : ¬ p 3 7 := fun t => c1438 h h0 h7 _x26 h5 h1 t
  have h9 : ¬ p 2 5 := fun t => c1052 h h0 h7 h3 t h5 _x13
  exact c1663 h h4 h6 h9 _x23 h2 h8
theorem c5848 (_x6 : p 0 6) (_x16 : ¬ p 2 5) (_x17 : p 2 6) (_x21 : ¬ p 3 6) (_x13 : p 1 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 4 5 := Classical.byContradiction (fun t => c5847 h t _x21 _x13 _x26 _x27)
  have h1 : p 0 7 := Classical.byContradiction (fun t => c5797 h t _x13 _x26 _x27)
  have h2 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h3 : ¬ p 3 5 := fun t => c1440 h h1 _x6 _x26 t h2 _x13
  have h4 : ¬ p 2 4 := fun t => c1958 h h1 _x6 _x17 t h0 _x27
  have h5 : ¬ p 1 4 := fun t => c1512 h h1 _x6 _x26 h0 t _x13
  have h6 : ¬ p 0 3 := fun t => c1396 h _x6 t h2 _x13 _x27 _x26
  have h7 : p 0 1 := Classical.byContradiction (fun t => c27 h h6 t h5 h4 _x16 h3)
  have h8 : ¬ p 0 2 := fun t => c1008 h t h7 _x13 _x27 _x26 _x17
  have h9 : ¬ p 1 2 := fun t => c986 h h1 h7 t _x17 _x26 _x27
  have h10 : ¬ p 4 6 := fun t => c1462 h _x6 h7 _x13 _x27 h0 t
  exact c175 h h6 h8 h9 h5 h10 _x21
theorem c5849 (_x2 : ¬ p 0 2) (_x16 : ¬ p 2 5) (_x17 : p 2 6) (_x21 : ¬ p 3 6) (_x13 : p 1 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 6 := fun t => c5848 h t _x16 _x17 _x21 _x13 _x26 _x27
  have h1 : p 4 5 := Classical.byContradiction (fun t => c5847 h t _x21 _x13 _x26 _x27)
  have h2 : ¬ p 3 4 := fun t => c5826 h t _x21 _x13 _x26 _x27
  have h3 : ¬ p 2 3 := fun t => c5814 h t _x21 _x13 _x26 _x27
  have h4 : p 0 7 := Classical.byContradiction (fun t => c5797 h t _x13 _x26 _x27)
  have h5 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h6 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h7 : p 2 7 := Classical.byContradiction (fun t => c1773 h h0 _x2 t h6 h2 _x21)
  have h8 : ¬ p 3 5 := fun t => c2382 h _x13 h5 t _x26 _x17 h7
  have h9 : ¬ p 1 4 := fun t => c2454 h _x13 t h1 _x26 _x17 h7
  have h10 : ¬ p 0 4 := fun t => c1926 h h4 t h1 _x26 _x17 h7
  have h11 : p 4 6 := Classical.byContradiction (fun t => c1537 h h0 _x2 _x16 h8 h2 t)
  have h12 : p 2 4 := Classical.byContradiction (fun t => c1601 h h0 h10 t _x16 h8 _x21)
  have h13 : p 1 6 := Classical.byContradiction (fun t => c185 h h0 _x2 h3 h2 h9 t)
  have h14 : p 1 5 := Classical.byContradiction (fun t => c1145 h h0 h10 h9 t h8 _x21)
  exact c2482 h h13 h14 _x27 h7 h12 h11
theorem c5850 (_x16 : ¬ p 2 5) (_x17 : p 2 6) (_x21 : ¬ p 3 6) (_x13 : p 1 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 2 3 := fun t => c5814 h t _x21 _x13 _x26 _x27
  have h1 : p 0 7 := Classical.byContradiction (fun t => c5797 h t _x13 _x26 _x27)
  have h2 : ¬ p 0 6 := fun t => c5848 h t _x16 _x17 _x21 _x13 _x26 _x27
  have h3 : p 0 2 := Classical.byContradiction (fun t => c5849 h t _x16 _x17 _x21 _x13 _x26 _x27)
  have h4 : ¬ p 1 5 := fun t => c1022 h h1 h3 _x17 _x26 t _x13
  have h5 : ¬ p 0 1 := fun t => c1008 h h3 t _x13 _x27 _x26 _x17
  exact c385 h h2 h5 h4 _x16 h0 _x21
theorem c5851 (_x2 : p 0 2) (_x6 : ¬ p 0 6) (_x17 : p 2 6) (_x21 : ¬ p 3 6) (_x13 : p 1 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 2 5 := Classical.byContradiction (fun t => c5850 h t _x17 _x21 _x13 _x26 _x27)
  have h1 : p 4 5 := Classical.byContradiction (fun t => c5847 h t _x21 _x13 _x26 _x27)
  have h2 : ¬ p 3 4 := fun t => c5826 h t _x21 _x13 _x26 _x27
  have h3 : p 0 7 := Classical.byContradiction (fun t => c5797 h t _x13 _x26 _x27)
  have h4 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h5 : ¬ p 1 5 := fun t => c1022 h h3 _x2 _x17 _x26 t _x13
  have h6 : ¬ p 0 1 := fun t => c1008 h _x2 t _x13 _x27 _x26 _x17
  have h7 : ¬ p 3 5 := fun t => c554 h h3 _x2 h0 t h4 _x13
  have h8 : ¬ p 4 6 := fun t => c1906 h h3 _x2 _x17 t h1 _x27
  exact c1081 h _x6 h6 h5 h7 h2 h8
theorem c5852 (_x6 : ¬ p 0 6) (_x17 : p 2 6) (_x21 : ¬ p 3 6) (_x13 : p 1 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 2 5 := Classical.byContradiction (fun t => c5850 h t _x17 _x21 _x13 _x26 _x27)
  have h1 : p 4 5 := Classical.byContradiction (fun t => c5847 h t _x21 _x13 _x26 _x27)
  have h2 : ¬ p 3 4 := fun t => c5826 h t _x21 _x13 _x26 _x27
  have h3 : ¬ p 2 3 := fun t => c5814 h t _x21 _x13 _x26 _x27
  have h4 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h5 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h6 : ¬ p 0 2 := fun t => c5851 h t _x6 _x17 _x21 _x13 _x26 _x27
  have h7 : p 2 7 := Classical.byContradiction (fun t => c1773 h _x6 h6 t h5 h2 _x21)
  have h8 : ¬ p 1 4 := fun t => c2454 h _x13 t h1 _x26 _x17 h7
  have h9 : p 1 6 := Classical.byContradiction (fun t => c185 h _x6 h6 h3 h2 h8 t)
  have h10 : ¬ p 2 4 := fun t => c2486 h _x13 h9 _x17 t h1 _x27
  have h11 : ¬ p 3 7 := fun t => c2392 h h9 h4 t h7 h0 _x26
  exact c1759 h _x6 h6 h10 h5 h11 _x21
theorem c5853 (_x17 : p 2 6) (_x21 : ¬ p 3 6) (_x13 : p 1 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 4 5 := Classical.byContradiction (fun t => c5847 h t _x21 _x13 _x26 _x27)
  have h1 : ¬ p 3 4 := fun t => c5826 h t _x21 _x13 _x26 _x27
  have h2 : ¬ p 2 3 := fun t => c5814 h t _x21 _x13 _x26 _x27
  have h3 : p 0 7 := Classical.byContradiction (fun t => c5797 h t _x13 _x26 _x27)
  have h4 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h5 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h6 : p 2 5 := Classical.byContradiction (fun t => c5850 h t _x17 _x21 _x13 _x26 _x27)
  have h7 : p 0 6 := Classical.byContradiction (fun t => c5852 h t _x17 _x21 _x13 _x26 _x27)
  have h8 : ¬ p 3 5 := fun t => c1440 h h3 h7 _x26 t h4 _x13
  have h9 : ¬ p 2 4 := fun t => c1958 h h3 h7 _x17 t h0 _x27
  have h10 : ¬ p 1 4 := fun t => c1512 h h3 h7 _x26 h0 t _x13
  have h11 : ¬ p 0 3 := fun t => c1396 h h7 t h4 _x13 _x27 _x26
  have h12 : ¬ p 1 5 := fun t => c1052 h h3 h7 _x17 h6 t _x13
  have h13 : ¬ p 0 1 := fun t => c1006 h h7 t _x13 _x27 h6 _x17
  have h14 : ¬ p 1 2 := fun t => c1056 h h3 h7 _x26 h6 t _x13
  have h15 : p 2 7 := Classical.byContradiction (fun t => c2265 h h12 h10 h5 t h2 h8)
  have h16 : p 0 4 := Classical.byContradiction (fun t => c41 h t h13 h12 h8 h2 h9)
  have h17 : ¬ p 4 6 := fun t => c5674 h t h1 h11 h10 h3 h15 h16 h12 _x26 _x27
  exact c2061 h h12 h14 h9 h17 _x21 h8
theorem c5854 (_x6 : p 0 6) (_x16 : p 2 5) (_x21 : ¬ p 3 6) (_x13 : p 1 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 2 6 := fun t => c5853 h t _x21 _x13 _x26 _x27
  have h1 : p 4 5 := Classical.byContradiction (fun t => c5847 h t _x21 _x13 _x26 _x27)
  have h2 : ¬ p 2 3 := fun t => c5814 h t _x21 _x13 _x26 _x27
  have h3 : p 0 7 := Classical.byContradiction (fun t => c5797 h t _x13 _x26 _x27)
  have h4 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h5 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h6 : ¬ p 1 4 := fun t => c1512 h h3 _x6 _x26 h1 t _x13
  have h7 : ¬ p 0 3 := fun t => c1396 h _x6 t h4 _x13 _x27 _x26
  have h8 : ¬ p 1 2 := fun t => c1056 h h3 _x6 _x26 _x16 t _x13
  have h9 : p 0 4 := Classical.byContradiction (fun t => c227 h t h7 _x21 h0 h8 h6)
  have h10 : p 3 7 := Classical.byContradiction (fun t => c2291 h h6 h8 h0 _x21 t h5)
  have h11 : ¬ p 1 6 := fun t => c1470 h h3 h9 h1 _x26 t _x13
  have h12 : ¬ p 0 1 := fun t => c1188 h h9 t h4 h10 _x27 h1
  have h13 : ¬ p 1 5 := fun t => c1438 h h3 _x6 _x26 t h4 h10
  have h14 : p 2 7 := Classical.byContradiction (fun t => c2337 h h11 h6 h5 t h2 _x21)
  have h15 : p 4 6 := Classical.byContradiction (fun t => c153 h h7 h12 h6 t h0 h2)
  exact c5663 h h15 _x21 h7 h11 h3 h14 h9 h13 _x26 _x27
theorem c5855 (_x18 : p 2 7) (_x10 : ¬ p 1 4) (_x16 : p 2 5) (_x21 : ¬ p 3 6) (_x13 : p 1 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 3 4 := fun t => c5826 h t _x21 _x13 _x26 _x27
  have h1 : ¬ p 2 6 := fun t => c5853 h t _x21 _x13 _x26 _x27
  have h2 : ¬ p 2 3 := fun t => c5814 h t _x21 _x13 _x26 _x27
  have h3 : ¬ p 0 6 := fun t => c5854 h t _x16 _x21 _x13 _x26 _x27
  have h4 : p 0 1 := Classical.byContradiction (fun t => c149 h h3 t _x10 h0 h2 h1)
  have h5 : p 4 5 := Classical.byContradiction (fun t => c5847 h t _x21 _x13 _x26 _x27)
  have h6 : p 0 7 := Classical.byContradiction (fun t => c5797 h t _x13 _x26 _x27)
  have h7 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h8 : ¬ p 0 4 := fun t => c832 h t h4 _x13 _x18 _x16 h5
  have h9 : ¬ p 1 6 := fun t => c998 h h6 h4 t _x26 _x16 _x18
  have h10 : p 1 2 := Classical.byContradiction (fun t => c239 h h3 h8 h0 h2 t h9)
  have h11 : p 3 7 := Classical.byContradiction (fun t => c1811 h h3 h8 h7 t h2 h1)
  have h12 : p 0 3 := Classical.byContradiction (fun t => c219 h h8 t h2 h1 h9 _x10)
  exact c488 h h12 h4 h10 _x16 _x27 h11
theorem c5856 (_x10 : ¬ p 1 4) (_x16 : p 2 5) (_x21 : ¬ p 3 6) (_x13 : p 1 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 6 := fun t => c5854 h t _x16 _x21 _x13 _x26 _x27
  have h1 : ¬ p 2 6 := fun t => c5853 h t _x21 _x13 _x26 _x27
  have h2 : ¬ p 3 4 := fun t => c5826 h t _x21 _x13 _x26 _x27
  have h3 : ¬ p 2 3 := fun t => c5814 h t _x21 _x13 _x26 _x27
  have h4 : p 0 7 := Classical.byContradiction (fun t => c5797 h t _x13 _x26 _x27)
  have h5 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h6 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h7 : ¬ p 2 7 := fun t => c5855 h t _x10 _x16 _x21 _x13 _x26 _x27
  have h8 : p 1 6 := Classical.byContradiction (fun t => c2337 h t _x10 h6 h7 h3 _x21)
  have h9 : p 0 3 := Classical.byContradiction (fun t => c1783 h h0 t h2 h6 h7 h1)
  exact c1394 h h4 h9 h5 h8 _x26 _x27
theorem c5857 (_x16 : p 2 5) (_x21 : ¬ p 3 6) (_x13 : p 1 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 2 6 := fun t => c5853 h t _x21 _x13 _x26 _x27
  have h1 : p 4 5 := Classical.byContradiction (fun t => c5847 h t _x21 _x13 _x26 _x27)
  have h2 : ¬ p 3 4 := fun t => c5826 h t _x21 _x13 _x26 _x27
  have h3 : p 0 7 := Classical.byContradiction (fun t => c5797 h t _x13 _x26 _x27)
  have h4 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h5 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h6 : ¬ p 0 6 := fun t => c5854 h t _x16 _x21 _x13 _x26 _x27
  have h7 : p 1 4 := Classical.byContradiction (fun t => c5856 h t _x16 _x21 _x13 _x26 _x27)
  have h8 : ¬ p 0 3 := fun t => c1226 h h3 t h4 h7 h1 _x27
  have h9 : ¬ p 0 2 := fun t => c866 h h3 t _x16 h1 h7 _x13
  have h10 : p 2 7 := Classical.byContradiction (fun t => c1783 h h6 h8 h2 h5 t h0)
  have h11 : ¬ p 3 7 := fun t => c2240 h h7 h4 t h10 _x16 h1
  have h12 : ¬ p 4 6 := fun t => c2462 h _x13 h7 t _x26 _x16 h10
  exact c1767 h h8 h9 h0 h12 h5 h11
theorem c5858 (_x22 : ¬ p 3 7) (_x10 : p 1 4) (_x6 : ¬ p 0 6) (_x21 : ¬ p 3 6) (_x13 : p 1 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h1 : ¬ p 2 6 := fun t => c5853 h t _x21 _x13 _x26 _x27
  have h2 : ¬ p 3 4 := fun t => c5826 h t _x21 _x13 _x26 _x27
  have h3 : p 0 7 := Classical.byContradiction (fun t => c5797 h t _x13 _x26 _x27)
  have h4 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h5 : p 4 5 := Classical.byContradiction (fun t => c5847 h t _x21 _x13 _x26 _x27)
  have h6 : ¬ p 0 3 := fun t => c1226 h h3 t h4 _x10 h5 _x27
  have h7 : p 2 7 := Classical.byContradiction (fun t => c1783 h _x6 h6 h2 h0 t h1)
  have h8 : ¬ p 2 5 := fun t => c5857 h t _x21 _x13 _x26 _x27
  have h9 : ¬ p 2 3 := fun t => c5814 h t _x21 _x13 _x26 _x27
  have h10 : p 0 4 := Classical.byContradiction (fun t => c1811 h _x6 t h0 _x22 h9 h1)
  have h11 : ¬ p 1 6 := fun t => c1470 h h3 h10 h5 _x26 t _x13
  have h12 : ¬ p 3 5 := fun t => c1280 h h3 h10 h5 t h4 _x13
  have h13 : p 1 2 := Classical.byContradiction (fun t => c463 h _x6 h6 h12 h8 t h11)
  have h14 : p 4 6 := Classical.byContradiction (fun t => c2615 h h1 h8 h12 _x22 h0 t)
  exact c2448 h _x10 h13 h7 _x27 _x26 h14
theorem c5859 (_x10 : p 1 4) (_x6 : ¬ p 0 6) (_x21 : ¬ p 3 6) (_x13 : p 1 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 2 5 := fun t => c5857 h t _x21 _x13 _x26 _x27
  have h1 : p 4 5 := Classical.byContradiction (fun t => c5847 h t _x21 _x13 _x26 _x27)
  have h2 : ¬ p 3 4 := fun t => c5826 h t _x21 _x13 _x26 _x27
  have h3 : ¬ p 2 3 := fun t => c5814 h t _x21 _x13 _x26 _x27
  have h4 : p 0 7 := Classical.byContradiction (fun t => c5797 h t _x13 _x26 _x27)
  have h5 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h6 : p 3 7 := Classical.byContradiction (fun t => c5858 h t _x10 _x6 _x21 _x13 _x26 _x27)
  have h7 : ¬ p 4 6 := fun t => c2520 h _x10 h5 h6 _x27 _x26 t
  have h8 : ¬ p 0 5 := fun t => c1294 h h4 t h1 _x10 h5 h6
  exact c1621 h _x6 h8 h0 h3 h2 h7
theorem c5860 (_x22 : p 3 7) (_x10 : ¬ p 1 4) (_x6 : ¬ p 0 6) (_x16 : ¬ p 2 5) (_x17 : ¬ p 2 6) (_x23 : p 4 5) (_x19 : ¬ p 3 4) (_x14 : ¬ p 2 3) (_x21 : ¬ p 3 6) (_x7 : p 0 7) (_x9 : p 1 3) (_x25 : ¬ p 4 7) : False := by
  have h0 : p 0 1 := Classical.byContradiction (fun t => c149 h _x6 t _x10 _x19 _x14 _x17)
  have h1 : p 1 5 := Classical.byContradiction (fun t => c2139 h t _x10 _x19 _x21 _x17 _x16)
  have h2 : ¬ p 0 4 := fun t => c1278 h _x7 t _x23 h1 _x9 _x22
  have h3 : p 2 7 := Classical.byContradiction (fun t => c1809 h _x6 h2 _x25 t _x14 _x21)
  have h4 : p 0 5 := Classical.byContradiction (fun t => c1611 h t h2 _x19 _x21 _x17 _x16)
  have h5 : p 3 5 := Classical.byContradiction (fun t => c1609 h _x6 h2 _x19 t _x16 _x17)
  have h6 : p 1 2 := Classical.byContradiction (fun t => c229 h _x6 h2 _x10 t _x14 _x21)
  exact c490 h h4 h0 h6 h3 _x22 h5
theorem c5861 (_x6 : ¬ p 0 6) (_x21 : ¬ p 3 6) (_x13 : p 1 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 2 5 := fun t => c5857 h t _x21 _x13 _x26 _x27
  have h1 : ¬ p 2 6 := fun t => c5853 h t _x21 _x13 _x26 _x27
  have h2 : p 4 5 := Classical.byContradiction (fun t => c5847 h t _x21 _x13 _x26 _x27)
  have h3 : ¬ p 3 4 := fun t => c5826 h t _x21 _x13 _x26 _x27
  have h4 : ¬ p 2 3 := fun t => c5814 h t _x21 _x13 _x26 _x27
  have h5 : p 0 7 := Classical.byContradiction (fun t => c5797 h t _x13 _x26 _x27)
  have h6 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h7 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h8 : ¬ p 1 4 := fun t => c5859 h t _x6 _x21 _x13 _x26 _x27
  have h9 : ¬ p 3 7 := fun t => c5860 h t h8 _x6 h0 h1 h2 h3 h4 _x21 h5 h6 h7
  have h10 : p 1 6 := Classical.byContradiction (fun t => c2339 h t h8 h7 h9 h4 h1)
  have h11 : p 0 4 := Classical.byContradiction (fun t => c1811 h _x6 t h7 h9 h4 h1)
  exact c1470 h h5 h11 h2 _x26 h10 _x13
theorem c5862 (_x21 : ¬ p 3 6) (_x13 : p 1 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 7 := Classical.byContradiction (fun t => c5797 h t _x13 _x26 _x27)
  have h1 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h2 : ¬ p 3 4 := fun t => c5826 h t _x21 _x13 _x26 _x27
  have h3 : p 4 5 := Classical.byContradiction (fun t => c5847 h t _x21 _x13 _x26 _x27)
  have h4 : ¬ p 2 6 := fun t => c5853 h t _x21 _x13 _x26 _x27
  have h5 : ¬ p 2 5 := fun t => c5857 h t _x21 _x13 _x26 _x27
  have h6 : p 0 6 := Classical.byContradiction (fun t => c5861 h t _x21 _x13 _x26 _x27)
  have h7 : ¬ p 3 5 := fun t => c1440 h h0 h6 _x26 t h1 _x13
  have h8 : ¬ p 1 4 := fun t => c1512 h h0 h6 _x26 h3 t _x13
  have h9 : ¬ p 0 3 := fun t => c1396 h h6 t h1 _x13 _x27 _x26
  have h10 : p 1 6 := Classical.byContradiction (fun t => c2137 h t h8 h2 h7 h5 h4)
  have h11 : p 1 5 := Classical.byContradiction (fun t => c2139 h t h8 h2 _x21 h4 h5)
  have h12 : ¬ p 0 4 := fun t => c1470 h h0 t h3 _x26 h10 _x13
  have h13 : ¬ p 4 6 := fun t => c1508 h h0 h6 t h3 h11 _x13
  exact c1583 h h12 h9 h7 h5 h4 h13
theorem c5863 (_x10 : ¬ p 1 4) (_x6 : p 0 6) (_x16 : ¬ p 2 5) (_x13 : p 1 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h1 : ¬ p 0 3 := fun t => c1396 h _x6 t h0 _x13 _x27 _x26
  have h2 : p 0 7 := Classical.byContradiction (fun t => c5797 h t _x13 _x26 _x27)
  have h3 : ¬ p 3 5 := fun t => c1440 h h2 _x6 _x26 t h0 _x13
  have h4 : p 3 6 := Classical.byContradiction (fun t => c5862 h t _x13 _x26 _x27)
  have h5 : ¬ p 1 5 := fun t => c1434 h h2 _x6 h4 h0 t _x27
  have h6 : ¬ p 0 5 := fun t => c1424 h h2 t _x26 h4 h0 _x13
  have h7 : ¬ p 0 1 := fun t => c1370 h h2 t h0 h4 _x26 _x27
  have h8 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h9 : p 3 7 := Classical.byContradiction (fun t => c1257 h h6 h1 t h8 _x10 h5)
  have h10 : p 2 7 := Classical.byContradiction (fun t => c813 h h6 h7 _x10 h8 t _x16)
  have h11 : p 2 4 := Classical.byContradiction (fun t => c27 h h1 h7 _x10 t _x16 h3)
  have h12 : ¬ p 1 2 := fun t => c2376 h h0 t h10 _x27 _x26 h4
  have h13 : ¬ p 3 4 := fun t => c2594 h h10 h11 t h4 _x26 _x27
  have h14 : ¬ p 4 5 := fun t => c2598 h h10 h11 t _x26 h4 h9
  exact c11 h h1 h7 h12 _x16 h14 h13
theorem c5864 (_x6 : p 0 6) (_x16 : ¬ p 2 5) (_x13 : p 1 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 7 := Classical.byContradiction (fun t => c5797 h t _x13 _x26 _x27)
  have h1 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h2 : p 3 6 := Classical.byContradiction (fun t => c5862 h t _x13 _x26 _x27)
  have h3 : ¬ p 0 5 := fun t => c1424 h h0 t _x26 h2 h1 _x13
  have h4 : ¬ p 0 1 := fun t => c1370 h h0 t h1 h2 _x26 _x27
  have h5 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h6 : ¬ p 0 3 := fun t => c1396 h _x6 t h1 _x13 _x27 _x26
  have h7 : p 1 4 := Classical.byContradiction (fun t => c5863 h t _x6 _x16 _x13 _x26 _x27)
  have h8 : ¬ p 3 4 := fun t => c2522 h _x13 h7 t h2 _x26 _x27
  have h9 : ¬ p 4 5 := fun t => c1512 h h0 _x6 _x26 t h7 _x13
  have h10 : p 2 7 := Classical.byContradiction (fun t => c1699 h h3 h6 h8 h5 t _x16)
  have h11 : p 1 2 := Classical.byContradiction (fun t => c11 h h6 h4 t _x16 h9 h8)
  exact c2376 h h1 h11 h10 _x27 _x26 h2
theorem c5865 (_x3 : ¬ p 0 3) (_x23 : ¬ p 4 5) (_x19 : ¬ p 3 4) (_x16 : ¬ p 2 5) (_x13 : p 1 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 7 := Classical.byContradiction (fun t => c5797 h t _x13 _x26 _x27)
  have h1 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h2 : p 3 6 := Classical.byContradiction (fun t => c5862 h t _x13 _x26 _x27)
  have h3 : ¬ p 0 5 := fun t => c1424 h h0 t _x26 h2 h1 _x13
  have h4 : ¬ p 0 1 := fun t => c1370 h h0 t h1 h2 _x26 _x27
  have h5 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h6 : p 2 7 := Classical.byContradiction (fun t => c1699 h h3 _x3 _x19 h5 t _x16)
  have h7 : p 1 2 := Classical.byContradiction (fun t => c11 h _x3 h4 t _x16 _x23 _x19)
  exact c2376 h h1 h7 h6 _x27 _x26 h2
theorem c5866 (_x23 : ¬ p 4 5) (_x10 : p 1 4) (_x16 : ¬ p 2 5) (_x13 : p 1 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 3 6 := Classical.byContradiction (fun t => c5862 h t _x13 _x26 _x27)
  have h1 : ¬ p 3 4 := fun t => c2522 h _x13 _x10 t h0 _x26 _x27
  have h2 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h3 : p 0 7 := Classical.byContradiction (fun t => c5797 h t _x13 _x26 _x27)
  have h4 : ¬ p 0 1 := fun t => c1370 h h3 t h2 h0 _x26 _x27
  have h5 : p 0 3 := Classical.byContradiction (fun t => c5865 h t _x23 h1 _x16 _x13 _x26 _x27)
  have h6 : ¬ p 0 2 := fun t => c5541 h h5 t
  have h7 : ¬ p 1 6 := fun t => c1394 h h3 h5 h2 t _x26 _x27
  have h8 : ¬ p 4 6 := fun t => c1334 h h3 h5 h0 t _x10 _x13
  exact c715 h h6 h4 h7 h8 _x23 _x16
theorem c5867 (_x10 : p 1 4) (_x16 : ¬ p 2 5) (_x13 : p 1 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 6 := fun t => c5864 h t _x16 _x13 _x26 _x27
  have h1 : p 0 7 := Classical.byContradiction (fun t => c5797 h t _x13 _x26 _x27)
  have h2 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h3 : p 3 6 := Classical.byContradiction (fun t => c5862 h t _x13 _x26 _x27)
  have h4 : ¬ p 0 5 := fun t => c1424 h h1 t _x26 h3 h2 _x13
  have h5 : ¬ p 3 4 := fun t => c2522 h _x13 _x10 t h3 _x26 _x27
  have h6 : p 4 5 := Classical.byContradiction (fun t => c5866 h t _x10 _x16 _x13 _x26 _x27)
  have h7 : ¬ p 4 6 := fun t => c2506 h _x13 h2 h3 t h6 _x27
  have h8 : ¬ p 0 3 := fun t => c1226 h h1 t h2 _x10 h6 _x27
  have h9 : p 2 3 := Classical.byContradiction (fun t => c1621 h h0 h4 _x16 t h5 h7)
  have h10 : p 2 6 := Classical.byContradiction (fun t => c1579 h h4 h8 h5 h7 t _x16)
  exact c2378 h _x13 h2 h9 h10 _x26 _x27
theorem c5868 (_x16 : ¬ p 2 5) (_x13 : p 1 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 7 := Classical.byContradiction (fun t => c5797 h t _x13 _x26 _x27)
  have h1 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h2 : p 3 6 := Classical.byContradiction (fun t => c5862 h t _x13 _x26 _x27)
  have h3 : ¬ p 0 5 := fun t => c1424 h h0 t _x26 h2 h1 _x13
  have h4 : ¬ p 0 1 := fun t => c1370 h h0 t h1 h2 _x26 _x27
  have h5 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h6 : ¬ p 0 6 := fun t => c5864 h t _x16 _x13 _x26 _x27
  have h7 : ¬ p 1 4 := fun t => c5867 h t _x16 _x13 _x26 _x27
  have h8 : p 2 7 := Classical.byContradiction (fun t => c813 h h3 h4 h7 h5 t _x16)
  have h9 : ¬ p 1 2 := fun t => c2376 h h1 t h8 _x27 _x26 h2
  have h10 : p 4 6 := Classical.byContradiction (fun t => c785 h h6 h3 _x16 h9 h7 t)
  have h11 : ¬ p 3 4 := fun t => c2498 h _x13 h1 t h10 _x26 _x27
  have h12 : ¬ p 0 4 := fun t => c1352 h h0 t h10 h2 h1 _x13
  have h13 : ¬ p 4 5 := fun t => c2506 h _x13 h1 h2 h10 t _x27
  have h14 : p 0 3 := Classical.byContradiction (fun t => c101 h h3 t h11 h7 h9 _x16)
  have h15 : p 1 6 := Classical.byContradiction (fun t => c775 h h6 h12 h13 _x16 h9 t)
  exact c1394 h h0 h14 h1 h15 _x26 _x27
theorem c5869 (_x10 : ¬ p 1 4) (_x13 : p 1 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h1 : p 3 6 := Classical.byContradiction (fun t => c5862 h t _x13 _x26 _x27)
  have h2 : p 2 5 := Classical.byContradiction (fun t => c5868 h t _x13 _x26 _x27)
  have h3 : ¬ p 2 6 := fun t => c2386 h _x13 h0 h1 t h2 _x27
  have h4 : ¬ p 2 7 := fun t => c2390 h _x13 h0 h1 _x26 h2 t
  have h5 : p 0 7 := Classical.byContradiction (fun t => c5797 h t _x13 _x26 _x27)
  have h6 : ¬ p 0 1 := fun t => c1370 h h5 t h0 h1 _x26 _x27
  have h7 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h8 : p 0 6 := Classical.byContradiction (fun t => c919 h t h6 _x10 h7 h4 h3)
  have h9 : ¬ p 1 5 := fun t => c1434 h h5 h8 h1 h0 t _x27
  have h10 : ¬ p 3 5 := fun t => c1440 h h5 h8 _x26 t h0 _x13
  have h11 : ¬ p 2 3 := fun t => c1890 h h5 h8 h1 t h2 _x27
  exact c2265 h h9 _x10 h7 h4 h11 h10
theorem c5870 (_x6 : p 0 6) (_x13 : p 1 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 3 6 := Classical.byContradiction (fun t => c5862 h t _x13 _x26 _x27)
  have h1 : p 1 4 := Classical.byContradiction (fun t => c5869 h t _x13 _x26 _x27)
  have h2 : ¬ p 3 4 := fun t => c2522 h _x13 h1 t h0 _x26 _x27
  have h3 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h4 : p 2 5 := Classical.byContradiction (fun t => c5868 h t _x13 _x26 _x27)
  have h5 : ¬ p 2 7 := fun t => c2390 h _x13 h3 h0 _x26 h4 t
  have h6 : p 0 7 := Classical.byContradiction (fun t => c5797 h t _x13 _x26 _x27)
  have h7 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h8 : ¬ p 1 5 := fun t => c1434 h h6 _x6 h0 h3 t _x27
  have h9 : ¬ p 3 5 := fun t => c1440 h h6 _x6 _x26 t h3 _x13
  have h10 : ¬ p 1 2 := fun t => c1056 h h6 _x6 _x26 h4 t _x13
  exact c2201 h h8 h10 h5 h7 h2 h9
theorem c5871 (_x13 : p 1 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h1 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h2 : p 0 7 := Classical.byContradiction (fun t => c5797 h t _x13 _x26 _x27)
  have h3 : p 3 6 := Classical.byContradiction (fun t => c5862 h t _x13 _x26 _x27)
  have h4 : ¬ p 0 5 := fun t => c1424 h h2 t _x26 h3 h0 _x13
  have h5 : p 2 5 := Classical.byContradiction (fun t => c5868 h t _x13 _x26 _x27)
  have h6 : ¬ p 2 7 := fun t => c2390 h _x13 h0 h3 _x26 h5 t
  have h7 : ¬ p 2 6 := fun t => c2386 h _x13 h0 h3 t h5 _x27
  have h8 : p 1 4 := Classical.byContradiction (fun t => c5869 h t _x13 _x26 _x27)
  have h9 : ¬ p 3 4 := fun t => c2522 h _x13 h8 t h3 _x26 _x27
  have h10 : ¬ p 0 6 := fun t => c5870 h t _x13 _x26 _x27
  have h11 : p 0 3 := Classical.byContradiction (fun t => c1783 h h10 t h9 h1 h6 h7)
  have h12 : p 4 5 := Classical.byContradiction (fun t => c1947 h h10 h4 t h1 h6 h7)
  exact c1226 h h2 h11 h0 h8 h12 _x27
theorem c5872 (_x15 : ¬ p 2 4) (_x19 : ¬ p 3 4) (_x18 : ¬ p 2 7) (_x6 : ¬ p 0 6) (_x7 : p 0 7) (_x16 : p 2 5) (_x21 : p 3 6) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h1 : ¬ p 0 1 := fun t => c1370 h _x7 t h0 _x21 _x26 _x27
  have h2 : ¬ p 1 7 := fun t => c5871 h t _x26 _x27
  have h3 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h4 : p 2 6 := Classical.byContradiction (fun t => c933 h _x6 h1 h2 h3 _x15 t)
  have h5 : p 0 3 := Classical.byContradiction (fun t => c279 h t h1 h2 _x18 _x15 _x19)
  exact c1858 h _x7 h5 _x21 h4 _x16 _x27
theorem c5873 (_x19 : ¬ p 3 4) (_x18 : ¬ p 2 7) (_x6 : ¬ p 0 6) (_x7 : p 0 7) (_x16 : p 2 5) (_x21 : p 3 6) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h1 : ¬ p 0 1 := fun t => c1370 h _x7 t h0 _x21 _x26 _x27
  have h2 : ¬ p 1 7 := fun t => c5871 h t _x26 _x27
  have h3 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h4 : p 2 4 := Classical.byContradiction (fun t => c5872 h t _x19 _x18 _x6 _x7 _x16 _x21 _x26 _x27)
  have h5 : ¬ p 1 4 := fun t => c2124 h t h0 _x21 _x26 _x16 h4
  have h6 : p 2 6 := Classical.byContradiction (fun t => c919 h _x6 h1 h5 h3 _x18 t)
  have h7 : ¬ p 0 3 := fun t => c1858 h _x7 t _x21 h6 _x16 _x27
  have h8 : p 1 2 := Classical.byContradiction (fun t => c251 h h7 h1 t _x18 h3 _x19)
  have h9 : p 1 6 := Classical.byContradiction (fun t => c1327 h _x6 h7 _x19 h3 h2 t)
  have h10 : p 0 2 := Classical.byContradiction (fun t => c319 h h7 t _x18 h2 h5 _x19)
  exact c1010 h _x7 h10 h8 h9 _x26 _x27
theorem c5874 (_x10 : ¬ p 1 4) (_x18 : ¬ p 2 7) (_x6 : ¬ p 0 6) (_x7 : p 0 7) (_x16 : p 2 5) (_x21 : p 3 6) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 3 4 := Classical.byContradiction (fun t => c5873 h t _x18 _x6 _x7 _x16 _x21 _x26 _x27)
  have h1 : ¬ p 0 4 := fun t => c1994 h _x7 t h0 _x21 _x26 _x27
  have h2 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h3 : ¬ p 0 1 := fun t => c1370 h _x7 t h2 _x21 _x26 _x27
  have h4 : ¬ p 1 7 := fun t => c5871 h t _x26 _x27
  have h5 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h6 : p 2 6 := Classical.byContradiction (fun t => c919 h _x6 h3 _x10 h5 _x18 t)
  have h7 : ¬ p 0 3 := fun t => c1858 h _x7 t _x21 h6 _x16 _x27
  have h8 : p 2 3 := Classical.byContradiction (fun t => c273 h h7 h3 _x10 h5 _x18 t)
  have h9 : ¬ p 0 2 := fun t => c1826 h _x7 t h8 _x21 _x26 _x27
  have h10 : p 1 6 := Classical.byContradiction (fun t => c955 h _x6 h9 _x18 h5 _x10 t)
  have h11 : p 4 6 := Classical.byContradiction (fun t => c951 h _x6 h9 _x18 h4 _x10 t)
  have h12 : ¬ p 4 5 := fun t => c2106 h h10 h2 h0 t _x16 h6
  have h13 : ¬ p 3 7 := fun t => c2396 h h10 h2 t _x27 _x16 h6
  have h14 : ¬ p 1 5 := fun t => c2108 h t h2 h0 h11 h6 _x16
  exact c1255 h h1 h7 h13 h4 h14 h12
theorem c5875 (_x18 : ¬ p 2 7) (_x6 : ¬ p 0 6) (_x7 : p 0 7) (_x16 : p 2 5) (_x21 : p 3 6) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h1 : ¬ p 0 1 := fun t => c1370 h _x7 t h0 _x21 _x26 _x27
  have h2 : ¬ p 1 7 := fun t => c5871 h t _x26 _x27
  have h3 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h4 : p 1 4 := Classical.byContradiction (fun t => c5874 h t _x18 _x6 _x7 _x16 _x21 _x26 _x27)
  have h5 : ¬ p 2 4 := fun t => c2124 h h4 h0 _x21 _x26 _x16 t
  have h6 : p 2 6 := Classical.byContradiction (fun t => c933 h _x6 h1 h2 h3 h5 t)
  have h7 : p 4 6 := Classical.byContradiction (fun t => c929 h _x6 h1 h2 _x18 h5 t)
  have h8 : ¬ p 0 3 := fun t => c1858 h _x7 t _x21 h6 _x16 _x27
  have h9 : ¬ p 2 3 := fun t => c2096 h h4 h0 t _x16 _x26 h7
  exact c285 h h8 h1 h2 h3 h5 h9
theorem c5876 (_x10 : p 1 4) (_x6 : ¬ p 0 6) (_x7 : p 0 7) (_x16 : p 2 5) (_x21 : p 3 6) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 2 7 := Classical.byContradiction (fun t => c5875 h t _x6 _x7 _x16 _x21 _x26 _x27)
  have h1 : ¬ p 0 3 := fun t => c1862 h _x7 t _x21 _x26 _x16 h0
  have h2 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h3 : ¬ p 0 1 := fun t => c1370 h _x7 t h2 _x21 _x26 _x27
  have h4 : ¬ p 1 7 := fun t => c5871 h t _x26 _x27
  have h5 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h6 : ¬ p 2 4 := fun t => c2124 h _x10 h2 _x21 _x26 _x16 t
  have h7 : p 2 6 := Classical.byContradiction (fun t => c933 h _x6 h3 h4 h5 h6 t)
  have h8 : p 2 3 := Classical.byContradiction (fun t => c285 h h1 h3 h4 h5 h6 t)
  have h9 : ¬ p 1 5 := fun t => c2388 h t h2 _x21 h7 h0 _x27
  have h10 : ¬ p 4 5 := fun t => c2120 h _x10 h2 _x21 h7 _x16 t
  have h11 : ¬ p 0 2 := fun t => c1826 h _x7 t h8 _x21 _x26 _x27
  have h12 : ¬ p 1 6 := fun t => c2380 h t h2 h8 h0 _x27 _x26
  exact c737 h _x6 h11 h6 h10 h9 h12
theorem c5877 (_x14 : p 2 3) (_x11 : ¬ p 1 5) (_x3 : ¬ p 0 3) (_x18 : p 2 7) (_x7 : p 0 7) (_x21 : p 3 6) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h1 : ¬ p 1 2 := fun t => c2376 h h0 t _x18 _x27 _x26 _x21
  have h2 : ¬ p 1 7 := fun t => c5871 h t _x26 _x27
  have h3 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h4 : ¬ p 0 2 := fun t => c1826 h _x7 t _x14 _x21 _x26 _x27
  have h5 : ¬ p 0 5 := fun t => c1880 h _x7 t _x26 _x21 _x14 _x18
  have h6 : p 3 4 := Classical.byContradiction (fun t => c299 h _x3 h4 h1 h2 h3 t)
  have h7 : p 2 4 := Classical.byContradiction (fun t => c859 h h5 h4 t h3 h2 _x11)
  exact c2594 h _x18 h7 h6 _x21 _x26 _x27
theorem c5878 (_x17 : p 2 6) (_x3 : ¬ p 0 3) (_x18 : p 2 7) (_x7 : p 0 7) (_x21 : p 3 6) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h1 : ¬ p 1 2 := fun t => c2376 h h0 t _x18 _x27 _x26 _x21
  have h2 : ¬ p 0 1 := fun t => c1370 h _x7 t h0 _x21 _x26 _x27
  have h3 : ¬ p 1 7 := fun t => c5871 h t _x26 _x27
  have h4 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h5 : ¬ p 1 5 := fun t => c2388 h t h0 _x21 _x17 _x18 _x27
  have h6 : ¬ p 2 3 := fun t => c5877 h t h5 _x3 _x18 _x7 _x21 _x26 _x27
  have h7 : p 2 4 := Classical.byContradiction (fun t => c285 h _x3 h2 h3 h4 t h6)
  have h8 : p 0 4 := Classical.byContradiction (fun t => c335 h t _x3 h6 h1 h3 h4)
  exact c1922 h _x7 h8 h7 _x17 _x26 _x27
theorem c5879 (_x6 : ¬ p 0 6) (_x7 : p 0 7) (_x16 : p 2 5) (_x21 : p 3 6) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 1 7 := fun t => c5871 h t _x26 _x27
  have h1 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h2 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h3 : p 2 7 := Classical.byContradiction (fun t => c5875 h t _x6 _x7 _x16 _x21 _x26 _x27)
  have h4 : ¬ p 0 3 := fun t => c1862 h _x7 t _x21 _x26 _x16 h3
  have h5 : ¬ p 1 2 := fun t => c2376 h h1 t h3 _x27 _x26 _x21
  have h6 : ¬ p 1 4 := fun t => c5876 h t _x6 _x7 _x16 _x21 _x26 _x27
  have h7 : ¬ p 2 6 := fun t => c5878 h t h4 h3 _x7 _x21 _x26 _x27
  have h8 : p 0 4 := Classical.byContradiction (fun t => c969 h _x6 t h2 h0 h5 h7)
  have h9 : p 3 4 := Classical.byContradiction (fun t => c221 h _x6 h4 t h6 h5 h7)
  exact c1994 h _x7 h8 h9 _x21 _x26 _x27
theorem c5880 (_x18 : p 2 7) (_x14 : ¬ p 2 3) (_x6 : p 0 6) (_x1 : ¬ p 0 1) (_x7 : p 0 7) (_x16 : p 2 5) (_x21 : p 3 6) (_x13 : ¬ p 1 7) (_x25 : ¬ p 4 7) (_x26 : p 5 6) : False := by
  have h0 : ¬ p 0 3 := fun t => c1862 h _x7 t _x21 _x26 _x16 _x18
  have h1 : ¬ p 3 5 := fun t => c1892 h _x7 _x6 _x21 t _x16 _x18
  have h2 : p 2 4 := Classical.byContradiction (fun t => c285 h h0 _x1 _x13 _x25 t _x14)
  have h3 : p 4 5 := Classical.byContradiction (fun t => c1219 h h0 _x1 _x13 _x25 t h1)
  exact c1968 h _x7 _x6 _x26 h3 h2 _x18
theorem c5881 (_x3 : ¬ p 0 3) (_x18 : ¬ p 2 7) (_x14 : ¬ p 2 3) (_x1 : ¬ p 0 1) (_x16 : p 2 5) (_x21 : p 3 6) (_x13 : ¬ p 1 7) (_x9 : p 1 3) (_x25 : ¬ p 4 7) (_x26 : p 5 6) : False := by
  have h0 : p 2 4 := Classical.byContradiction (fun t => c285 h _x3 _x1 _x13 _x25 t _x14)
  have h1 : p 1 4 := Classical.byContradiction (fun t => c273 h _x3 _x1 t _x25 _x18 _x14)
  exact c2124 h h1 _x9 _x21 _x26 _x16 h0
theorem c5882 (_x7 : p 0 7) (_x16 : p 2 5) (_x21 : p 3 6) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 1 7 := fun t => c5871 h t _x26 _x27
  have h1 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h2 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h3 : ¬ p 0 1 := fun t => c1370 h _x7 t h1 _x21 _x26 _x27
  have h4 : p 0 6 := Classical.byContradiction (fun t => c5879 h t _x7 _x16 _x21 _x26 _x27)
  have h5 : ¬ p 2 3 := fun t => c1890 h _x7 h4 _x21 t _x16 _x27
  have h6 : ¬ p 2 7 := fun t => c5880 h t h5 h4 h3 _x7 _x16 _x21 h0 h2 _x26
  have h7 : p 0 3 := Classical.byContradiction (fun t => c5881 h t h6 h5 h3 _x16 _x21 h0 h1 h2 _x26)
  have h8 : ¬ p 0 2 := fun t => c5541 h h7 t
  have h9 : ¬ p 1 6 := fun t => c1394 h _x7 h7 h1 t _x26 _x27
  have h10 : p 4 6 := Classical.byContradiction (fun t => c927 h h8 h3 h9 t h2 h6)
  have h11 : p 3 4 := Classical.byContradiction (fun t => c287 h h8 h3 h0 h2 t h5)
  exact c1970 h _x7 h7 h11 h10 _x26 _x27
theorem c5883 (_x12 : ¬ p 1 6) (_x15 : ¬ p 2 4) (_x19 : p 3 4) (_x1 : ¬ p 0 1) (_x8 : ¬ p 1 2) (_x3 : p 0 3) (_x6 : p 0 6) (_x7 : ¬ p 0 7) (_x16 : p 2 5) (_x13 : ¬ p 1 7) (_x9 : p 1 3) (_x25 : ¬ p 4 7) : False := by
  have h0 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h1 : p 4 6 := Classical.byContradiction (fun t => c941 h _x7 h0 _x15 t _x12 _x13)
  have h2 : p 2 6 := Classical.byContradiction (fun t => c921 h _x7 _x1 _x12 t _x15 _x25)
  have h3 : ¬ p 1 5 := fun t => c2108 h t _x9 _x19 h1 h2 _x16
  have h4 : ¬ p 4 5 := fun t => c1578 h _x6 _x3 _x19 t _x16 h2
  exact c845 h _x7 h0 _x8 h3 h4 _x25
theorem c5884 (_x23 : ¬ p 4 5) (_x24 : p 4 6) (_x12 : p 1 6) (_x15 : ¬ p 2 4) (_x19 : p 3 4) (_x8 : ¬ p 1 2) (_x3 : p 0 3) (_x7 : ¬ p 0 7) (_x13 : ¬ p 1 7) : False := by
  have h0 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h1 : p 1 5 := Classical.byContradiction (fun t => c857 h _x7 h0 _x15 _x23 t _x13)
  have h2 : p 0 5 := Classical.byContradiction (fun t => c911 h _x7 t _x23 _x15 _x8 _x13)
  exact c1124 h h2 _x3 _x19 _x24 _x12 h1
theorem c5885 (_x24 : p 4 6) (_x12 : p 1 6) (_x15 : ¬ p 2 4) (_x1 : ¬ p 0 1) (_x14 : ¬ p 2 3) (_x8 : ¬ p 1 2) (_x3 : p 0 3) (_x6 : p 0 6) (_x7 : ¬ p 0 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h1 : p 3 4 := Classical.byContradiction (fun t => c241 h _x7 _x1 _x8 _x14 t h0)
  have h2 : ¬ p 1 7 := fun t => c5871 h t _x26 _x27
  have h3 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h4 : p 4 5 := Classical.byContradiction (fun t => c5884 h t _x24 _x12 _x15 h1 _x8 _x3 _x7 h2)
  have h5 : ¬ p 1 4 := fun t => c1106 h _x6 _x3 h3 t h4 _x26
  have h6 : ¬ p 3 7 := fun t => c1990 h _x6 _x3 t _x27 h4 _x24
  exact c265 h _x7 _x1 h5 _x15 _x14 h6
theorem c5886 (_x1 : ¬ p 0 1) (_x14 : ¬ p 2 3) (_x3 : p 0 3) (_x6 : p 0 6) (_x7 : ¬ p 0 7) (_x16 : p 2 5) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h1 : ¬ p 1 2 := fun t => c446 h _x6 _x3 h0 t _x16 _x26
  have h2 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h3 : ¬ p 1 7 := fun t => c5871 h t _x26 _x27
  have h4 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h5 : p 3 4 := Classical.byContradiction (fun t => c241 h _x7 _x1 h1 _x14 t h4)
  have h6 : ¬ p 2 4 := fun t => c1574 h _x6 _x3 h5 t _x16 _x26
  have h7 : p 1 6 := Classical.byContradiction (fun t => c5883 h t h6 h5 _x1 h1 _x3 _x6 _x7 _x16 h3 h0 h4)
  have h8 : ¬ p 4 6 := fun t => c5885 h t h7 h6 _x1 _x14 h1 _x3 _x6 _x7 _x26 _x27
  have h9 : p 2 6 := Classical.byContradiction (fun t => c935 h h2 _x1 h3 h4 h8 t)
  have h10 : ¬ p 4 5 := fun t => c1578 h _x6 _x3 h5 t _x16 h9
  have h11 : ¬ p 1 5 := fun t => c450 h _x6 _x3 h0 t _x16 h9
  exact c857 h _x7 h2 h6 h10 h11 h3
theorem c5887 (_x19 : p 3 4) (_x1 : p 0 1) (_x3 : p 0 3) (_x6 : p 0 6) (_x7 : ¬ p 0 7) (_x16 : p 2 5) (_x13 : ¬ p 1 7) (_x9 : p 1 3) (_x26 : p 5 6) : False := by
  have h0 : ¬ p 1 2 := fun t => c446 h _x6 _x3 _x9 t _x16 _x26
  have h1 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h2 : ¬ p 2 4 := fun t => c1574 h _x6 _x3 _x19 t _x16 _x26
  have h3 : ¬ p 4 5 := fun t => c1058 h _x6 _x1 _x9 _x19 t _x26
  have h4 : p 1 5 := Classical.byContradiction (fun t => c857 h _x7 h1 h2 h3 t _x13)
  have h5 : ¬ p 2 6 := fun t => c450 h _x6 _x3 _x9 h4 _x16 t
  have h6 : ¬ p 0 4 := fun t => c1150 h _x6 t _x19 _x9 h4 _x26
  have h7 : ¬ p 4 6 := fun t => c1092 h _x3 _x1 h4 _x26 t _x19
  exact c967 h _x7 h6 h7 h5 h0 _x13
theorem c5888 (_x14 : ¬ p 2 3) (_x3 : p 0 3) (_x6 : p 0 6) (_x16 : p 2 5) (_x21 : p 3 6) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h1 : ¬ p 1 2 := fun t => c446 h _x6 _x3 h0 t _x16 _x26
  have h2 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h3 : ¬ p 0 7 := fun t => c5882 h t _x16 _x21 _x26 _x27
  have h4 : ¬ p 1 7 := fun t => c5871 h t _x26 _x27
  have h5 : p 0 1 := Classical.byContradiction (fun t => c5886 h t _x14 _x3 _x6 h3 _x16 _x26 _x27)
  have h6 : ¬ p 3 4 := fun t => c5887 h t h5 _x3 _x6 h3 _x16 h4 h0 _x26
  have h7 : p 0 4 := Classical.byContradiction (fun t => c359 h h3 t h6 _x14 h1 h4)
  have h8 : p 1 4 := Classical.byContradiction (fun t => c305 h h3 h2 _x14 h6 t h4)
  have h9 : ¬ p 4 5 := fun t => c1068 h h7 h5 h0 _x21 _x26 t
  have h10 : ¬ p 1 5 := fun t => c1140 h h7 _x3 _x21 _x26 t h8
  have h11 : ¬ p 2 4 := fun t => c1596 h h7 _x3 _x21 _x26 _x16 t
  exact c857 h h3 h2 h11 h9 h10 h4
theorem c5889 (_x15 : ¬ p 2 4) (_x19 : ¬ p 3 4) (_x14 : p 2 3) (_x3 : p 0 3) (_x6 : p 0 6) (_x7 : ¬ p 0 7) (_x16 : p 2 5) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h1 : ¬ p 0 1 := fun t => c374 h _x6 t h0 _x14 _x16 _x26
  have h2 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h3 : ¬ p 1 7 := fun t => c5871 h t _x26 _x27
  have h4 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h5 : p 3 7 := Classical.byContradiction (fun t => c283 h h2 h1 h3 t _x19 _x15)
  have h6 : ¬ p 2 6 := fun t => c1868 h _x6 _x3 h5 _x27 _x16 t
  have h7 : p 4 6 := Classical.byContradiction (fun t => c935 h h2 h1 h3 h4 t h6)
  have h8 : p 1 6 := Classical.byContradiction (fun t => c921 h _x7 h1 t h6 _x15 h4)
  have h9 : ¬ p 1 4 := fun t => c2096 h t h0 _x14 _x16 _x26 h7
  have h10 : ¬ p 4 5 := fun t => c2094 h h8 h0 _x14 _x16 t h7
  exact c3339 h _x6 h10 h1 h9 _x19 h0 _x3 h8 _x15 _x26 _x27
theorem c5890 (_x19 : ¬ p 3 4) (_x3 : p 0 3) (_x18 : ¬ p 2 7) (_x6 : p 0 6) (_x16 : p 2 5) (_x21 : p 3 6) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h1 : p 2 3 := Classical.byContradiction (fun t => c5888 h t _x3 _x6 _x16 _x21 _x26 _x27)
  have h2 : ¬ p 0 1 := fun t => c374 h _x6 t h0 h1 _x16 _x26
  have h3 : ¬ p 1 2 := fun t => c446 h _x6 _x3 h0 t _x16 _x26
  have h4 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h5 : ¬ p 0 7 := fun t => c5882 h t _x16 _x21 _x26 _x27
  have h6 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h7 : p 2 4 := Classical.byContradiction (fun t => c5889 h t _x19 h1 _x3 _x6 h5 _x16 _x26 _x27)
  have h8 : ¬ p 1 4 := fun t => c2124 h t h0 _x21 _x26 _x16 h7
  have h9 : ¬ p 0 4 := fun t => c1596 h t _x3 _x21 _x26 _x16 h7
  have h10 : ¬ p 4 5 := fun t => c1562 h _x6 _x3 h1 h7 t _x26
  have h11 : p 3 7 := Classical.byContradiction (fun t => c293 h h5 h4 h3 h8 _x19 t)
  have h12 : p 1 5 := Classical.byContradiction (fun t => c893 h h5 h9 h10 t h3 _x18)
  have h13 : ¬ p 4 6 := fun t => c2604 h _x16 h7 t _x21 h11 _x27
  have h14 : ¬ p 1 6 := fun t => c1412 h _x6 _x3 h11 _x27 h12 t
  exact c927 h h4 h2 h14 h13 h6 _x18
theorem c5891 (_x3 : p 0 3) (_x18 : ¬ p 2 7) (_x6 : p 0 6) (_x16 : p 2 5) (_x21 : p 3 6) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 7 := fun t => c5882 h t _x16 _x21 _x26 _x27
  have h1 : ¬ p 1 7 := fun t => c5871 h t _x26 _x27
  have h2 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h3 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h4 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h5 : ¬ p 1 2 := fun t => c446 h _x6 _x3 h2 t _x16 _x26
  have h6 : p 2 3 := Classical.byContradiction (fun t => c5888 h t _x3 _x6 _x16 _x21 _x26 _x27)
  have h7 : ¬ p 0 1 := fun t => c374 h _x6 t h2 h6 _x16 _x26
  have h8 : p 3 4 := Classical.byContradiction (fun t => c5890 h t _x3 _x18 _x6 _x16 _x21 _x26 _x27)
  have h9 : ¬ p 2 4 := fun t => c1574 h _x6 _x3 h8 t _x16 _x26
  have h10 : p 1 6 := Classical.byContradiction (fun t => c5883 h t h9 h8 h7 h5 _x3 _x6 h0 _x16 h1 h2 h3)
  have h11 : ¬ p 0 5 := fun t => c476 h _x6 t _x16 h6 h2 h10
  have h12 : ¬ p 1 5 := fun t => c458 h _x6 _x3 h6 _x16 t h10
  exact c859 h h11 h4 h9 h3 h1 h12
theorem c5892 (_x12 : p 1 6) (_x2 : ¬ p 0 2) (_x15 : ¬ p 2 4) (_x19 : p 3 4) (_x14 : p 2 3) (_x3 : ¬ p 0 3) (_x18 : ¬ p 2 7) (_x6 : p 0 6) (_x16 : p 2 5) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h1 : ¬ p 0 1 := fun t => c374 h _x6 t h0 _x14 _x16 _x26
  have h2 : ¬ p 1 7 := fun t => c5871 h t _x26 _x27
  have h3 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h4 : ¬ p 1 4 := fun t => c2134 h _x12 t _x19 _x14 _x16 _x26
  have h5 : ¬ p 0 5 := fun t => c476 h _x6 t _x16 _x14 h0 _x12
  have h6 : p 3 7 := Classical.byContradiction (fun t => c267 h _x3 h1 h4 _x15 _x18 t)
  have h7 : p 1 5 := Classical.byContradiction (fun t => c859 h h5 _x2 _x15 h3 h2 t)
  have h8 : ¬ p 2 6 := fun t => c2396 h _x12 h0 h6 _x27 _x16 t
  have h9 : ¬ p 4 6 := fun t => c2150 h _x12 h7 _x16 _x14 _x19 t
  exact c935 h _x2 h1 h2 h3 h9 h8
theorem c5893 (_x2 : ¬ p 0 2) (_x15 : ¬ p 2 4) (_x19 : p 3 4) (_x14 : p 2 3) (_x3 : ¬ p 0 3) (_x18 : ¬ p 2 7) (_x6 : p 0 6) (_x7 : ¬ p 0 7) (_x16 : p 2 5) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h1 : ¬ p 0 1 := fun t => c374 h _x6 t h0 _x14 _x16 _x26
  have h2 : ¬ p 1 7 := fun t => c5871 h t _x26 _x27
  have h3 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h4 : ¬ p 1 6 := fun t => c5892 h t _x2 _x15 _x19 _x14 _x3 _x18 _x6 _x16 _x26 _x27
  have h5 : p 4 6 := Classical.byContradiction (fun t => c941 h _x7 _x2 _x15 t h4 h2)
  have h6 : p 2 6 := Classical.byContradiction (fun t => c921 h _x7 h1 h4 t _x15 h3)
  have h7 : ¬ p 1 2 := fun t => c2076 h h0 t _x16 _x26 h5 _x19
  have h8 : ¬ p 3 7 := fun t => c2626 h h6 _x16 _x27 t _x19 h5
  exact c247 h _x3 h1 h7 _x15 h3 h8
theorem c5894 (_x15 : ¬ p 2 4) (_x19 : p 3 4) (_x14 : p 2 3) (_x3 : ¬ p 0 3) (_x18 : ¬ p 2 7) (_x6 : p 0 6) (_x7 : ¬ p 0 7) (_x16 : p 2 5) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h1 : ¬ p 0 1 := fun t => c374 h _x6 t h0 _x14 _x16 _x26
  have h2 : p 0 2 := Classical.byContradiction (fun t => c5893 h t _x15 _x19 _x14 _x3 _x18 _x6 _x7 _x16 _x26 _x27)
  have h3 : ¬ p 1 5 := fun t => c422 h _x6 h2 _x14 h0 t _x26
  have h4 : ¬ p 4 5 := fun t => c1514 h _x6 h2 _x14 _x19 t _x26
  exact c821 h _x7 h1 h3 h4 _x15 _x18
theorem c5895 (_x19 : p 3 4) (_x14 : p 2 3) (_x18 : ¬ p 2 7) (_x6 : p 0 6) (_x16 : p 2 5) (_x21 : p 3 6) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h1 : ¬ p 0 1 := fun t => c374 h _x6 t h0 _x14 _x16 _x26
  have h2 : ¬ p 0 3 := fun t => c5891 h t _x18 _x6 _x16 _x21 _x26 _x27
  have h3 : ¬ p 0 7 := fun t => c5882 h t _x16 _x21 _x26 _x27
  have h4 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h5 : ¬ p 0 4 := fun t => c1606 h _x6 t _x19 _x14 _x16 _x26
  have h6 : p 2 4 := Classical.byContradiction (fun t => c5894 h t _x19 _x14 h2 _x18 _x6 h3 _x16 _x26 _x27)
  have h7 : ¬ p 1 4 := fun t => c2124 h t h0 _x21 _x26 _x16 h6
  have h8 : ¬ p 0 5 := fun t => c1624 h _x6 t _x16 h6 _x19 _x21
  have h9 : ¬ p 1 6 := fun t => c2102 h t h0 _x19 h6 _x16 _x26
  have h10 : p 2 6 := Classical.byContradiction (fun t => c923 h h5 h1 h9 t _x18 h4)
  have h11 : ¬ p 1 5 := fun t => c2104 h t h0 _x19 h6 h10 _x26
  have h12 : ¬ p 3 7 := fun t => c2596 h h10 h6 _x19 t _x27 _x26
  exact c1257 h h8 h2 h12 h4 h7 h11
theorem c5896 (_x14 : p 2 3) (_x18 : ¬ p 2 7) (_x6 : p 0 6) (_x16 : p 2 5) (_x21 : p 3 6) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 3 := fun t => c5891 h t _x18 _x6 _x16 _x21 _x26 _x27
  have h1 : ¬ p 1 7 := fun t => c5871 h t _x26 _x27
  have h2 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h3 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h4 : ¬ p 0 1 := fun t => c374 h _x6 t h2 _x14 _x16 _x26
  have h5 : ¬ p 3 4 := fun t => c5895 h t _x14 _x18 _x6 _x16 _x21 _x26 _x27
  have h6 : p 1 2 := Classical.byContradiction (fun t => c251 h h0 h4 t _x18 h3 h5)
  have h7 : p 2 4 := Classical.byContradiction (fun t => c279 h h0 h4 h1 _x18 t h5)
  have h8 : ¬ p 4 5 := fun t => c2060 h h2 h6 h7 t _x26 _x21
  have h9 : ¬ p 0 5 := fun t => c474 h _x6 t _x16 h6 h2 _x21
  have h10 : ¬ p 1 4 := fun t => c2124 h t h2 _x21 _x26 _x16 h7
  have h11 : p 3 7 := Classical.byContradiction (fun t => c1253 h h9 h0 t h1 h10 h8)
  have h12 : p 0 2 := Classical.byContradiction (fun t => c869 h h9 t _x18 h1 h10 h8)
  exact c1832 h _x6 h12 _x16 _x27 h11 _x21
theorem c5897 (_x19 : ¬ p 3 4) (_x1 : p 0 1) (_x14 : ¬ p 2 3) (_x3 : ¬ p 0 3) (_x6 : p 0 6) (_x7 : ¬ p 0 7) (_x16 : p 2 5) (_x21 : p 3 6) (_x13 : ¬ p 1 7) (_x9 : p 1 3) (_x25 : ¬ p 4 7) (_x26 : p 5 6) : False := by
  have h0 : ¬ p 0 2 := fun t => c384 h t _x1 _x9 _x21 _x26 _x16
  have h1 : p 1 2 := Classical.byContradiction (fun t => c299 h _x3 h0 t _x13 _x25 _x19)
  have h2 : p 1 4 := Classical.byContradiction (fun t => c305 h _x7 h0 _x14 _x19 t _x13)
  have h3 : ¬ p 0 5 := fun t => c474 h _x6 t _x16 h1 _x9 _x21
  have h4 : ¬ p 3 5 := fun t => c366 h _x6 _x1 h1 _x16 t _x21
  have h5 : ¬ p 2 4 := fun t => c2124 h h2 _x9 _x21 _x26 _x16 t
  exact c1745 h _x7 h3 h4 _x14 h5 _x25
theorem c5898 (_x18 : ¬ p 2 7) (_x6 : p 0 6) (_x16 : p 2 5) (_x21 : p 3 6) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 7 := fun t => c5882 h t _x16 _x21 _x26 _x27
  have h1 : ¬ p 1 7 := fun t => c5871 h t _x26 _x27
  have h2 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h3 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h4 : ¬ p 0 3 := fun t => c5891 h t _x18 _x6 _x16 _x21 _x26 _x27
  have h5 : ¬ p 2 3 := fun t => c5896 h t _x18 _x6 _x16 _x21 _x26 _x27
  have h6 : p 0 1 := Classical.byContradiction (fun t => c5881 h h4 _x18 h5 t _x16 _x21 h1 h2 h3 _x26)
  have h7 : p 3 4 := Classical.byContradiction (fun t => c5897 h t h6 h5 h4 _x6 h0 _x16 _x21 h1 h2 h3 _x26)
  have h8 : ¬ p 4 5 := fun t => c1058 h _x6 h6 h2 h7 t _x26
  have h9 : p 0 5 := Classical.byContradiction (fun t => c1689 h t h4 h5 _x18 h3 h8)
  have h10 : ¬ p 2 4 := fun t => c1624 h _x6 h9 _x16 t h7 _x21
  have h11 : ¬ p 1 4 := fun t => c1072 h h9 h6 t h7 _x21 _x26
  exact c337 h h0 h4 h5 h10 h11 h1
theorem c5899 (_x14 : ¬ p 2 3) (_x3 : ¬ p 0 3) (_x8 : ¬ p 1 2) (_x6 : p 0 6) (_x7 : ¬ p 0 7) (_x16 : p 2 5) (_x21 : p 3 6) (_x13 : ¬ p 1 7) (_x9 : p 1 3) (_x25 : ¬ p 4 7) (_x26 : p 5 6) : False := by
  have h0 : p 1 4 := Classical.byContradiction (fun t => c333 h _x7 _x3 _x14 _x8 t _x25)
  have h1 : p 0 4 := Classical.byContradiction (fun t => c335 h t _x3 _x14 _x8 _x13 _x25)
  have h2 : ¬ p 2 4 := fun t => c2124 h h0 _x9 _x21 _x26 _x16 t
  have h3 : ¬ p 0 5 := fun t => c1144 h t h1 h0 _x9 _x21 _x26
  have h4 : ¬ p 3 5 := fun t => c1142 h _x6 h1 h0 _x9 t _x26
  exact c1745 h _x7 h3 h4 _x14 h2 _x25
theorem c5900 (_x15 : ¬ p 2 4) (_x5 : ¬ p 0 5) (_x1 : ¬ p 0 1) (_x12 : ¬ p 1 6) (_x3 : ¬ p 0 3) (_x8 : ¬ p 1 2) (_x18 : p 2 7) (_x7 : ¬ p 0 7) (_x13 : ¬ p 1 7) (_x25 : ¬ p 4 7) (_x26 : p 5 6) : False := by
  have h0 : p 3 4 := Classical.byContradiction (fun t => c343 h _x7 _x3 t _x15 _x8 _x13)
  have h1 : p 3 7 := Classical.byContradiction (fun t => c247 h _x3 _x1 _x8 _x15 _x25 t)
  have h2 : p 2 6 := Classical.byContradiction (fun t => c921 h _x7 _x1 _x12 t _x15 _x25)
  have h3 : p 4 5 := Classical.byContradiction (fun t => c911 h _x7 _x5 t _x15 _x8 _x13)
  exact c2640 h _x18 h2 _x26 h3 h0 h1
theorem c5901 (_x3 : ¬ p 0 3) (_x6 : p 0 6) (_x16 : p 2 5) (_x21 : p 3 6) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h1 : p 2 7 := Classical.byContradiction (fun t => c5898 h t _x6 _x16 _x21 _x26 _x27)
  have h2 : ¬ p 1 2 := fun t => c2376 h h0 t h1 _x27 _x26 _x21
  have h3 : ¬ p 0 7 := fun t => c5882 h t _x16 _x21 _x26 _x27
  have h4 : ¬ p 1 7 := fun t => c5871 h t _x26 _x27
  have h5 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h6 : p 2 3 := Classical.byContradiction (fun t => c5899 h t _x3 h2 _x6 h3 _x16 _x21 h4 h0 h5 _x26)
  have h7 : ¬ p 1 6 := fun t => c2380 h t h0 h6 h1 _x27 _x26
  have h8 : ¬ p 0 1 := fun t => c374 h _x6 t h0 h6 _x16 _x26
  have h9 : ¬ p 0 5 := fun t => c1882 h _x6 t _x27 h1 h6 _x21
  have h10 : p 2 4 := Classical.byContradiction (fun t => c5900 h t h9 h8 h7 _x3 h2 h1 h3 h4 h5 _x26)
  have h11 : ¬ p 3 4 := fun t => c2594 h h1 h10 t _x21 _x26 _x27
  have h12 : p 0 2 := Classical.byContradiction (fun t => c299 h _x3 t h2 h4 h5 h11)
  have h13 : p 1 5 := Classical.byContradiction (fun t => c1243 h h9 _x3 h11 h5 h4 t)
  exact c422 h _x6 h12 h6 h0 h13 _x26
theorem c5902 (_x6 : p 0 6) (_x16 : p 2 5) (_x27 : p 5 7) (_x21 : p 3 6) (_x26 : p 5 6) : False := by
  have h0 : p 2 7 := Classical.byContradiction (fun t => c5898 h t _x6 _x16 _x21 _x26 _x27)
  have h1 : p 0 3 := Classical.byContradiction (fun t => c5901 h t _x6 _x16 _x21 _x26 _x27)
  have h2 : ¬ p 2 3 := fun t => c1852 h _x6 h1 t h0 _x27 _x26
  exact c5888 h h2 h1 _x6 _x16 _x21 _x26 _x27
theorem c5903 (_x15 : p 2 4) (_x18 : p 2 7) (_x14 : ¬ p 2 3) (_x2 : ¬ p 0 2) (_x16 : p 2 5) (_x21 : p 3 6) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 7 := fun t => c5882 h t _x16 _x21 _x26 _x27
  have h1 : ¬ p 1 7 := fun t => c5871 h t _x26 _x27
  have h2 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h3 : ¬ p 1 4 := fun t => c2124 h t h2 _x21 _x26 _x16 _x15
  have h4 : ¬ p 3 4 := fun t => c2594 h _x18 _x15 t _x21 _x26 _x27
  exact c305 h h0 _x2 _x14 h4 h3 h1
theorem c5904 (_x19 : ¬ p 3 4) (_x22 : ¬ p 3 7) (_x8 : ¬ p 1 2) (_x14 : ¬ p 2 3) (_x3 : p 0 3) (_x6 : ¬ p 0 6) (_x7 : ¬ p 0 7) (_x16 : p 2 5) (_x21 : p 3 6) (_x13 : ¬ p 1 7) (_x9 : p 1 3) (_x25 : ¬ p 4 7) (_x26 : p 5 6) : False := by
  have h0 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h1 : p 4 6 := Classical.byContradiction (fun t => c939 h _x6 h0 _x8 _x13 _x25 t)
  have h2 : p 0 1 := Classical.byContradiction (fun t => c241 h _x7 t _x8 _x14 _x19 _x25)
  have h3 : p 2 6 := Classical.byContradiction (fun t => c1813 h _x7 _x6 t _x14 _x19 _x25)
  have h4 : p 0 4 := Classical.byContradiction (fun t => c297 h t h0 _x8 _x13 _x22 _x19)
  have h5 : ¬ p 4 5 := fun t => c1068 h h4 h2 _x9 _x21 _x26 t
  have h6 : ¬ p 3 5 := fun t => c1584 h h4 _x3 t _x16 h3 h1
  exact c2165 h _x13 _x8 _x14 h6 h5 _x25
theorem c5905 (_x18 : p 2 7) (_x14 : ¬ p 2 3) (_x3 : p 0 3) (_x16 : p 2 5) (_x21 : p 3 6) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h1 : ¬ p 0 6 := fun t => c5902 h t _x16 _x27 _x21 _x26
  have h2 : ¬ p 0 7 := fun t => c5882 h t _x16 _x21 _x26 _x27
  have h3 : ¬ p 1 7 := fun t => c5871 h t _x26 _x27
  have h4 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h5 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h6 : ¬ p 1 2 := fun t => c2376 h h4 t _x18 _x27 _x26 _x21
  have h7 : p 4 6 := Classical.byContradiction (fun t => c939 h h1 h0 h6 h3 h5 t)
  have h8 : ¬ p 2 4 := fun t => c5903 h t _x18 _x14 h0 _x16 _x21 _x26 _x27
  have h9 : p 1 6 := Classical.byContradiction (fun t => c943 h h1 h0 h8 h5 h3 t)
  have h10 : ¬ p 3 7 := fun t => c2392 h h9 h4 t _x18 _x16 _x26
  have h11 : p 3 4 := Classical.byContradiction (fun t => c5904 h t h10 h6 _x14 _x3 h1 h2 _x16 _x21 h3 h4 h5 _x26)
  have h12 : p 4 5 := Classical.byContradiction (fun t => c5884 h t h7 h9 h8 h11 h6 _x3 h2 h3)
  have h13 : ¬ p 2 6 := fun t => c2630 h _x18 t _x21 h11 h12 _x27
  have h14 : ¬ p 0 4 := fun t => c1116 h t _x3 h4 h9 _x26 h12
  exact c969 h h1 h14 h5 h3 h6 h13
theorem c5906 (_x12 : p 1 6) (_x8 : ¬ p 1 2) (_x19 : p 3 4) (_x3 : p 0 3) (_x6 : ¬ p 0 6) (_x7 : ¬ p 0 7) (_x16 : p 2 5) (_x13 : ¬ p 1 7) (_x9 : p 1 3) (_x25 : ¬ p 4 7) (_x26 : p 5 6) : False := by
  have h0 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h1 : p 4 6 := Classical.byContradiction (fun t => c939 h _x6 h0 _x8 _x13 _x25 t)
  have h2 : ¬ p 2 4 := fun t => c2102 h _x12 _x9 _x19 t _x16 _x26
  have h3 : p 4 5 := Classical.byContradiction (fun t => c5884 h t h1 _x12 h2 _x19 _x8 _x3 _x7 _x13)
  have h4 : ¬ p 2 6 := fun t => c2106 h _x12 _x9 _x19 h3 _x16 t
  have h5 : ¬ p 0 4 := fun t => c1116 h t _x3 _x9 _x12 _x26 h3
  exact c969 h _x6 h5 _x25 _x13 _x8 h4
theorem c5907 (_x12 : ¬ p 1 6) (_x18 : ¬ p 2 7) (_x2 : ¬ p 0 2) (_x6 : ¬ p 0 6) (_x16 : p 2 5) (_x21 : p 3 6) (_x13 : ¬ p 1 7) (_x9 : p 1 3) (_x25 : ¬ p 4 7) (_x26 : p 5 6) : False := by
  have h0 : p 2 4 := Classical.byContradiction (fun t => c943 h _x6 _x2 t _x25 _x13 _x12)
  have h1 : p 1 4 := Classical.byContradiction (fun t => c955 h _x6 _x2 _x18 _x25 t _x12)
  exact c2124 h h1 _x9 _x21 _x26 _x16 h0
theorem c5908 (_x19 : p 3 4) (_x14 : ¬ p 2 3) (_x3 : p 0 3) (_x16 : p 2 5) (_x21 : p 3 6) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h1 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h2 : ¬ p 1 7 := fun t => c5871 h t _x26 _x27
  have h3 : ¬ p 0 6 := fun t => c5902 h t _x16 _x27 _x21 _x26
  have h4 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h5 : ¬ p 2 7 := fun t => c5905 h t _x14 _x3 _x16 _x21 _x26 _x27
  have h6 : p 1 6 := Classical.byContradiction (fun t => c5907 h t h5 h4 h3 _x16 _x21 h2 h1 h0 _x26)
  have h7 : ¬ p 0 7 := fun t => c5882 h t _x16 _x21 _x26 _x27
  have h8 : ¬ p 2 4 := fun t => c2102 h h6 h1 _x19 t _x16 _x26
  have h9 : p 1 2 := Classical.byContradiction (fun t => c5906 h h6 t _x19 _x3 h3 h7 _x16 h2 h1 h0 _x26)
  have h10 : ¬ p 0 1 := fun t => c368 h _x3 t h9 _x16 _x26 _x21
  have h11 : ¬ p 1 4 := fun t => c2074 h t h9 _x16 _x26 _x21 _x19
  have h12 : ¬ p 3 7 := fun t => c2360 h h6 h9 _x16 _x27 t _x21
  exact c265 h h7 h10 h11 h8 _x14 h12
theorem c5909 (_x14 : ¬ p 2 3) (_x3 : p 0 3) (_x16 : p 2 5) (_x21 : p 3 6) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h1 : ¬ p 0 6 := fun t => c5902 h t _x16 _x27 _x21 _x26
  have h2 : ¬ p 0 7 := fun t => c5882 h t _x16 _x21 _x26 _x27
  have h3 : ¬ p 1 7 := fun t => c5871 h t _x26 _x27
  have h4 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h5 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h6 : ¬ p 2 7 := fun t => c5905 h t _x14 _x3 _x16 _x21 _x26 _x27
  have h7 : p 1 6 := Classical.byContradiction (fun t => c5907 h t h6 h0 h1 _x16 _x21 h3 h4 h5 _x26)
  have h8 : ¬ p 3 4 := fun t => c5908 h t _x14 _x3 _x16 _x21 _x26 _x27
  have h9 : p 2 6 := Classical.byContradiction (fun t => c1813 h h2 h1 t _x14 h8 h5)
  have h10 : p 0 1 := Classical.byContradiction (fun t => c287 h h0 t h3 h5 h8 _x14)
  have h11 : p 1 4 := Classical.byContradiction (fun t => c305 h h2 h0 _x14 h8 t h3)
  have h12 : ¬ p 0 5 := fun t => c382 h t h10 h4 _x21 h9 _x16
  have h13 : ¬ p 3 5 := fun t => c400 h _x3 h10 h7 h9 _x16 t
  have h14 : ¬ p 2 4 := fun t => c2124 h h11 h4 _x21 _x26 _x16 t
  exact c1745 h h2 h12 h13 _x14 h14 h5
theorem c5910 (_x15 : ¬ p 2 4) (_x1 : ¬ p 0 1) (_x12 : p 1 6) (_x19 : ¬ p 3 4) (_x2 : ¬ p 0 2) (_x6 : ¬ p 0 6) (_x16 : p 2 5) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 1 7 := fun t => c5871 h t _x26 _x27
  have h1 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h2 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h3 : p 3 7 := Classical.byContradiction (fun t => c283 h _x2 _x1 h0 t _x19 _x15)
  have h4 : p 2 6 := Classical.byContradiction (fun t => c933 h _x6 _x1 h0 h2 _x15 t)
  exact c2396 h _x12 h1 h3 _x27 _x16 h4
theorem c5911 (_x12 : p 1 6) (_x19 : ¬ p 3 4) (_x3 : p 0 3) (_x16 : p 2 5) (_x21 : p 3 6) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 2 3 := Classical.byContradiction (fun t => c5909 h t _x3 _x16 _x21 _x26 _x27)
  have h1 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h2 : ¬ p 0 6 := fun t => c5902 h t _x16 _x27 _x21 _x26
  have h3 : ¬ p 1 7 := fun t => c5871 h t _x26 _x27
  have h4 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h5 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h6 : ¬ p 2 7 := fun t => c2380 h _x12 h4 h0 t _x27 _x26
  have h7 : ¬ p 0 1 := fun t => c406 h _x3 t _x12 _x26 _x16 h0
  have h8 : p 2 4 := Classical.byContradiction (fun t => c5910 h t h7 _x12 _x19 h1 h2 _x16 _x26 _x27)
  have h9 : ¬ p 1 4 := fun t => c2124 h t h4 _x21 _x26 _x16 h8
  have h10 : ¬ p 4 5 := fun t => c2090 h _x12 h4 h0 h8 t _x26
  have h11 : p 2 6 := Classical.byContradiction (fun t => c919 h h2 h7 h9 h5 h6 t)
  have h12 : p 0 5 := Classical.byContradiction (fun t => c869 h t h1 h6 h3 h9 h10)
  exact c452 h h12 _x3 h4 _x12 h11 _x16
theorem c5912 (_x19 : ¬ p 3 4) (_x3 : p 0 3) (_x16 : p 2 5) (_x21 : p 3 6) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h1 : ¬ p 0 6 := fun t => c5902 h t _x16 _x27 _x21 _x26
  have h2 : ¬ p 0 7 := fun t => c5882 h t _x16 _x21 _x26 _x27
  have h3 : ¬ p 1 7 := fun t => c5871 h t _x26 _x27
  have h4 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h5 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h6 : ¬ p 1 6 := fun t => c5911 h t _x19 _x3 _x16 _x21 _x26 _x27
  have h7 : p 2 4 := Classical.byContradiction (fun t => c943 h h1 h0 t h5 h3 h6)
  have h8 : p 2 7 := Classical.byContradiction (fun t => c5907 h h6 t h0 h1 _x16 _x21 h3 h4 h5 _x26)
  have h9 : ¬ p 1 4 := fun t => c2124 h t h4 _x21 _x26 _x16 h7
  have h10 : ¬ p 1 2 := fun t => c2376 h h4 t h8 _x27 _x26 _x21
  have h11 : p 3 7 := Classical.byContradiction (fun t => c293 h h2 h0 h10 h9 _x19 t)
  have h12 : p 4 6 := Classical.byContradiction (fun t => c939 h h1 h0 h10 h3 h5 t)
  exact c2604 h _x16 h7 h12 _x21 h11 _x27
theorem c5913 (_x12 : ¬ p 1 6) (_x3 : p 0 3) (_x16 : p 2 5) (_x21 : p 3 6) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 3 4 := Classical.byContradiction (fun t => c5912 h t _x3 _x16 _x21 _x26 _x27)
  have h1 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h2 : ¬ p 0 6 := fun t => c5902 h t _x16 _x27 _x21 _x26
  have h3 : ¬ p 1 7 := fun t => c5871 h t _x26 _x27
  have h4 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h5 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h6 : p 2 4 := Classical.byContradiction (fun t => c943 h h2 h1 t h5 h3 _x12)
  have h7 : p 2 7 := Classical.byContradiction (fun t => c5907 h _x12 t h1 h2 _x16 _x21 h3 h4 h5 _x26)
  exact c2594 h h7 h6 h0 _x21 _x26 _x27
theorem c5914 (_x3 : p 0 3) (_x16 : p 2 5) (_x21 : p 3 6) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 6 := fun t => c5902 h t _x16 _x27 _x21 _x26
  have h1 : ¬ p 0 7 := fun t => c5882 h t _x16 _x21 _x26 _x27
  have h2 : ¬ p 1 7 := fun t => c5871 h t _x26 _x27
  have h3 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h4 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h5 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h6 : p 2 3 := Classical.byContradiction (fun t => c5909 h t _x3 _x16 _x21 _x26 _x27)
  have h7 : p 3 4 := Classical.byContradiction (fun t => c5912 h t _x3 _x16 _x21 _x26 _x27)
  have h8 : p 1 6 := Classical.byContradiction (fun t => c5913 h t _x3 _x16 _x21 _x26 _x27)
  have h9 : ¬ p 2 7 := fun t => c2380 h h8 h3 h6 t _x27 _x26
  have h10 : ¬ p 1 4 := fun t => c2134 h h8 t h7 h6 _x16 _x26
  have h11 : p 1 2 := Classical.byContradiction (fun t => c5906 h h8 t h7 _x3 h0 h1 _x16 h2 h3 h4 _x26)
  have h12 : p 4 6 := Classical.byContradiction (fun t => c951 h h0 h5 h9 h2 h10 t)
  exact c2076 h h3 h11 _x16 _x26 h12 h7
theorem c5915 (_x10 : ¬ p 1 4) (_x2 : ¬ p 0 2) (_x15 : ¬ p 2 4) (_x12 : p 1 6) (_x3 : ¬ p 0 3) (_x6 : ¬ p 0 6) (_x7 : ¬ p 0 7) (_x16 : p 2 5) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 1 7 := fun t => c5871 h t _x26 _x27
  have h1 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h2 : p 2 6 := Classical.byContradiction (fun t => c979 h _x7 _x6 t _x15 _x10 h0)
  have h3 : p 3 7 := Classical.byContradiction (fun t => c311 h _x3 _x2 _x15 _x10 h0 t)
  exact c2396 h _x12 h1 h3 _x27 _x16 h2
theorem c5916 (_x2 : ¬ p 0 2) (_x12 : p 1 6) (_x19 : p 3 4) (_x16 : p 2 5) (_x21 : p 3 6) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h1 : ¬ p 2 4 := fun t => c2102 h _x12 h0 _x19 t _x16 _x26
  have h2 : ¬ p 0 3 := fun t => c5914 h t _x16 _x21 _x26 _x27
  have h3 : ¬ p 0 6 := fun t => c5902 h t _x16 _x27 _x21 _x26
  have h4 : ¬ p 0 7 := fun t => c5882 h t _x16 _x21 _x26 _x27
  have h5 : ¬ p 1 7 := fun t => c5871 h t _x26 _x27
  have h6 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h7 : p 1 4 := Classical.byContradiction (fun t => c5915 h t _x2 h1 _x12 h2 h3 h4 _x16 _x26 _x27)
  have h8 : ¬ p 1 2 := fun t => c2074 h h7 t _x16 _x26 _x21 _x19
  have h9 : ¬ p 2 3 := fun t => c2134 h _x12 h7 _x19 t _x16 _x26
  have h10 : ¬ p 3 7 := fun t => c2524 h _x12 h7 _x19 t _x27 _x26
  have h11 : p 4 6 := Classical.byContradiction (fun t => c939 h h3 _x2 h8 h5 h6 t)
  have h12 : p 0 1 := Classical.byContradiction (fun t => c285 h h2 t h5 h6 h1 h9)
  have h13 : p 2 6 := Classical.byContradiction (fun t => c657 h h3 h2 h10 h5 h8 t)
  have h14 : ¬ p 0 5 := fun t => c694 h t h12 h7 h11 h13 _x16
  have h15 : ¬ p 3 5 := fun t => c2112 h h7 h0 t _x16 h13 h11
  exact c1745 h h4 h14 h15 h9 h1 h6
theorem c5917 (_x12 : p 1 6) (_x19 : p 3 4) (_x16 : p 2 5) (_x21 : p 3 6) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 3 := fun t => c5914 h t _x16 _x21 _x26 _x27
  have h1 : ¬ p 0 6 := fun t => c5902 h t _x16 _x27 _x21 _x26
  have h2 : ¬ p 1 7 := fun t => c5871 h t _x26 _x27
  have h3 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h4 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h5 : ¬ p 2 4 := fun t => c2102 h _x12 h3 _x19 t _x16 _x26
  have h6 : p 0 2 := Classical.byContradiction (fun t => c5916 h t _x12 _x19 _x16 _x21 _x26 _x27)
  have h7 : ¬ p 0 1 := fun t => c384 h h6 t h3 _x21 _x26 _x16
  have h8 : p 2 3 := Classical.byContradiction (fun t => c285 h h0 h7 h2 h4 h5 t)
  have h9 : p 2 6 := Classical.byContradiction (fun t => c933 h h1 h7 h2 h4 h5 t)
  have h10 : ¬ p 2 7 := fun t => c2380 h _x12 h3 h8 t _x27 _x26
  have h11 : ¬ p 1 4 := fun t => c2134 h _x12 t _x19 h8 _x16 _x26
  have h12 : ¬ p 3 7 := fun t => c2396 h _x12 h3 t _x27 _x16 h9
  exact c267 h h0 h7 h11 h5 h10 h12
theorem c5918 (_x15 : ¬ p 2 4) (_x4 : ¬ p 0 4) (_x12 : ¬ p 1 6) (_x16 : p 2 5) (_x21 : p 3 6) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 6 := fun t => c5902 h t _x16 _x27 _x21 _x26
  have h1 : ¬ p 0 7 := fun t => c5882 h t _x16 _x21 _x26 _x27
  have h2 : ¬ p 1 7 := fun t => c5871 h t _x26 _x27
  have h3 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h4 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h5 : p 1 2 := Classical.byContradiction (fun t => c973 h h1 h0 _x12 t _x15 h4)
  have h6 : p 2 7 := Classical.byContradiction (fun t => c963 h h0 _x4 _x15 t h2 _x12)
  exact c2376 h h3 h5 h6 _x27 _x26 _x21
theorem c5919 (_x10 : ¬ p 1 4) (_x18 : ¬ p 2 7) (_x15 : p 2 4) (_x4 : ¬ p 0 4) (_x12 : ¬ p 1 6) (_x19 : p 3 4) (_x3 : ¬ p 0 3) (_x6 : ¬ p 0 6) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 1 7 := fun t => c5871 h t _x26 _x27
  have h1 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h2 : p 3 7 := Classical.byContradiction (fun t => c1339 h _x6 _x3 t h1 _x10 _x12)
  have h3 : ¬ p 2 6 := fun t => c2596 h t _x15 _x19 h2 _x27 _x26
  exact c959 h _x6 _x4 _x10 h0 _x18 h3
theorem c5920 (_x4 : ¬ p 0 4) (_x19 : p 3 4) (_x16 : p 2 5) (_x21 : p 3 6) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 1 6 := fun t => c5917 h t _x19 _x16 _x21 _x26 _x27
  have h1 : ¬ p 0 3 := fun t => c5914 h t _x16 _x21 _x26 _x27
  have h2 : ¬ p 0 6 := fun t => c5902 h t _x16 _x27 _x21 _x26
  have h3 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h4 : p 2 4 := Classical.byContradiction (fun t => c5918 h t _x4 h0 _x16 _x21 _x26 _x27)
  have h5 : ¬ p 2 7 := fun t => c2594 h t h4 _x19 _x21 _x26 _x27
  have h6 : p 1 4 := Classical.byContradiction (fun t => c5919 h t h5 h4 _x4 h0 _x19 h1 h2 _x26 _x27)
  exact c2124 h h6 h3 _x21 _x26 _x16 h4
theorem c5921 (_x19 : p 3 4) (_x16 : p 2 5) (_x21 : p 3 6) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 6 := fun t => c5902 h t _x16 _x27 _x21 _x26
  have h1 : ¬ p 1 7 := fun t => c5871 h t _x26 _x27
  have h2 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h3 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h4 : ¬ p 1 6 := fun t => c5917 h t _x19 _x16 _x21 _x26 _x27
  have h5 : p 0 4 := Classical.byContradiction (fun t => c5920 h t _x19 _x16 _x21 _x26 _x27)
  have h6 : ¬ p 0 2 := fun t => c1546 h h5 t _x16 _x26 _x21 _x19
  have h7 : p 2 4 := Classical.byContradiction (fun t => c943 h h0 h6 t h3 h1 h4)
  have h8 : p 2 7 := Classical.byContradiction (fun t => c5907 h h4 t h6 h0 _x16 _x21 h1 h2 h3 _x26)
  exact c2594 h h8 h7 _x19 _x21 _x26 _x27
theorem c5922 (_x2 : ¬ p 0 2) (_x16 : p 2 5) (_x21 : p 3 6) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 1 7 := fun t => c5871 h t _x26 _x27
  have h1 : ¬ p 0 6 := fun t => c5902 h t _x16 _x27 _x21 _x26
  have h2 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h3 : ¬ p 0 3 := fun t => c5914 h t _x16 _x21 _x26 _x27
  have h4 : ¬ p 3 4 := fun t => c5921 h t _x16 _x21 _x26 _x27
  have h5 : p 1 6 := Classical.byContradiction (fun t => c1327 h h1 h3 h4 h2 h0 t)
  have h6 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h7 : p 1 2 := Classical.byContradiction (fun t => c299 h h3 _x2 t h0 h2 h4)
  have h8 : ¬ p 2 7 := fun t => c2376 h h6 h7 t _x27 _x26 _x21
  have h9 : ¬ p 3 7 := fun t => c2360 h h5 h7 _x16 _x27 t _x21
  have h10 : p 2 6 := Classical.byContradiction (fun t => c1783 h h1 h3 h4 h2 h8 t)
  have h11 : p 1 4 := Classical.byContradiction (fun t => c319 h h3 _x2 h8 h0 t h4)
  have h12 : p 4 6 := Classical.byContradiction (fun t => c1769 h h1 _x2 h8 h9 h4 t)
  have h13 : ¬ p 4 5 := fun t => c2120 h h11 h6 _x21 h10 _x16 t
  have h14 : ¬ p 3 5 := fun t => c2068 h h11 h7 _x16 t _x21 h12
  exact c1675 h h3 _x2 h8 h2 h13 h14
theorem c5923 (_x18 : ¬ p 2 7) (_x16 : p 2 5) (_x21 : p 3 6) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h1 : p 0 2 := Classical.byContradiction (fun t => c5922 h t _x16 _x21 _x26 _x27)
  have h2 : ¬ p 0 1 := fun t => c384 h h1 t h0 _x21 _x26 _x16
  have h3 : ¬ p 1 7 := fun t => c5871 h t _x26 _x27
  have h4 : ¬ p 0 6 := fun t => c5902 h t _x16 _x27 _x21 _x26
  have h5 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h6 : ¬ p 0 3 := fun t => c5914 h t _x16 _x21 _x26 _x27
  have h7 : ¬ p 3 4 := fun t => c5921 h t _x16 _x21 _x26 _x27
  have h8 : p 1 6 := Classical.byContradiction (fun t => c1327 h h4 h6 h7 h5 h3 t)
  have h9 : p 2 6 := Classical.byContradiction (fun t => c1783 h h4 h6 h7 h5 _x18 t)
  have h10 : p 1 2 := Classical.byContradiction (fun t => c251 h h6 h2 t _x18 h5 h7)
  have h11 : p 2 4 := Classical.byContradiction (fun t => c279 h h6 h2 h3 _x18 t h7)
  have h12 : p 2 3 := Classical.byContradiction (fun t => c5881 h h6 _x18 t h2 _x16 _x21 h3 h0 h5 _x26)
  have h13 : ¬ p 3 7 := fun t => c2396 h h8 h0 t _x27 _x16 h9
  have h14 : ¬ p 0 5 := fun t => c412 h t h1 h10 h0 _x21 _x26
  have h15 : ¬ p 1 4 := fun t => c2124 h t h0 _x21 _x26 _x16 h11
  have h16 : ¬ p 4 5 := fun t => c2090 h h8 h0 h12 h11 t _x26
  exact c1253 h h14 h6 h13 h3 h15 h16
theorem c5924 (_x16 : p 2 5) (_x21 : p 3 6) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 1 7 := fun t => c5871 h t _x26 _x27
  have h1 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h2 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h3 : ¬ p 0 7 := fun t => c5882 h t _x16 _x21 _x26 _x27
  have h4 : ¬ p 0 6 := fun t => c5902 h t _x16 _x27 _x21 _x26
  have h5 : ¬ p 0 3 := fun t => c5914 h t _x16 _x21 _x26 _x27
  have h6 : ¬ p 3 4 := fun t => c5921 h t _x16 _x21 _x26 _x27
  have h7 : p 1 6 := Classical.byContradiction (fun t => c1327 h h4 h5 h6 h2 h0 t)
  have h8 : p 0 2 := Classical.byContradiction (fun t => c5922 h t _x16 _x21 _x26 _x27)
  have h9 : ¬ p 0 1 := fun t => c384 h h8 t h1 _x21 _x26 _x16
  have h10 : p 2 7 := Classical.byContradiction (fun t => c5923 h t _x16 _x21 _x26 _x27)
  have h11 : ¬ p 1 2 := fun t => c2376 h h1 t h10 _x27 _x26 _x21
  have h12 : ¬ p 2 3 := fun t => c2380 h h7 h1 t h10 _x27 _x26
  exact c241 h h3 h9 h11 h12 h6 h2
theorem c5925 (_x18 : p 2 7) (_x2 : p 0 2) (_x12 : p 1 6) (_x6 : ¬ p 0 6) (_x19 : ¬ p 3 4) (_x21 : p 3 6) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 3 := fun t => c5541 h t _x2
  have h1 : ¬ p 2 5 := fun t => c5924 h t _x21 _x26 _x27
  have h2 : ¬ p 1 7 := fun t => c5871 h t _x26 _x27
  have h3 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h4 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h5 : ¬ p 1 2 := fun t => c2376 h h3 t _x18 _x27 _x26 _x21
  have h6 : ¬ p 2 3 := fun t => c2380 h _x12 h3 t _x18 _x27 _x26
  have h7 : ¬ p 0 1 := fun t => c1000 h _x2 t _x12 _x26 _x27 _x18
  have h8 : p 3 5 := Classical.byContradiction (fun t => c2185 h h2 h5 h1 t _x19 h4)
  have h9 : p 2 4 := Classical.byContradiction (fun t => c285 h h0 h7 h2 h4 t h6)
  have h10 : p 4 6 := Classical.byContradiction (fun t => c121 h _x6 h7 h5 h6 _x19 t)
  exact c2602 h _x18 h9 h10 _x21 h8 _x27
theorem c5926 (_x2 : p 0 2) (_x12 : p 1 6) (_x6 : ¬ p 0 6) (_x19 : ¬ p 3 4) (_x21 : p 3 6) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 2 5 := fun t => c5924 h t _x21 _x26 _x27
  have h1 : ¬ p 1 7 := fun t => c5871 h t _x26 _x27
  have h2 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h3 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h4 : ¬ p 0 3 := fun t => c5541 h t _x2
  have h5 : ¬ p 2 7 := fun t => c5925 h t _x2 _x12 _x6 _x19 _x21 _x26 _x27
  have h6 : p 0 5 := Classical.byContradiction (fun t => c1699 h t h4 _x19 h3 h5 h0)
  have h7 : p 2 6 := Classical.byContradiction (fun t => c1783 h _x6 h4 _x19 h3 h5 t)
  have h8 : ¬ p 2 3 := fun t => c424 h h6 _x2 t h2 _x12 _x26
  have h9 : ¬ p 1 5 := fun t => c442 h h6 _x2 h7 _x21 h2 t
  exact c2269 h h1 h9 h0 h8 _x19 h3
theorem c5927 (_x3 : ¬ p 0 3) (_x18 : ¬ p 2 7) (_x2 : ¬ p 0 2) (_x6 : ¬ p 0 6) (_x19 : ¬ p 3 4) (_x21 : p 3 6) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 2 5 := fun t => c5924 h t _x21 _x26 _x27
  have h1 : ¬ p 1 7 := fun t => c5871 h t _x26 _x27
  have h2 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h3 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h4 : p 1 2 := Classical.byContradiction (fun t => c299 h _x3 _x2 t h1 h3 _x19)
  have h5 : p 0 5 := Classical.byContradiction (fun t => c1699 h t _x3 _x19 h3 _x18 h0)
  have h6 : p 2 6 := Classical.byContradiction (fun t => c1783 h _x6 _x3 _x19 h3 _x18 t)
  have h7 : p 1 4 := Classical.byContradiction (fun t => c319 h _x3 _x2 _x18 h1 t _x19)
  have h8 : ¬ p 3 7 := fun t => c2368 h h2 h4 h6 _x26 _x27 t
  have h9 : ¬ p 0 4 := fun t => c760 h h5 t h7 h4 h6 _x26
  have h10 : p 4 5 := Classical.byContradiction (fun t => c1663 h _x3 _x2 h0 t h3 h8)
  have h11 : p 3 5 := Classical.byContradiction (fun t => c1659 h h9 _x2 h0 t h8 h3)
  exact c2080 h h7 h4 h6 _x21 h11 h10
theorem c5928 (_x5 : p 0 5) (_x17 : p 2 6) (_x7 : ¬ p 0 7) (_x3 : p 0 3) (_x2 : ¬ p 0 2) (_x12 : p 1 6) (_x6 : ¬ p 0 6) (_x16 : ¬ p 2 5) (_x13 : ¬ p 1 7) (_x9 : p 1 3) (_x25 : ¬ p 4 7) (_x26 : p 5 6) : False := by
  have h0 : ¬ p 1 2 := fun t => c448 h _x5 _x3 _x9 t _x17 _x26
  have h1 : p 4 6 := Classical.byContradiction (fun t => c939 h _x6 _x2 h0 _x13 _x25 t)
  have h2 : ¬ p 1 4 := fun t => c1108 h _x5 _x3 _x9 t h1 _x26
  have h3 : ¬ p 4 5 := fun t => c1114 h _x5 _x3 _x9 _x12 h1 t
  exact c865 h _x7 _x2 _x16 h3 h2 _x13
theorem c5929 (_x8 : ¬ p 1 2) (_x5 : ¬ p 0 5) (_x20 : p 3 5) (_x7 : ¬ p 0 7) (_x3 : p 0 3) (_x12 : p 1 6) (_x16 : ¬ p 2 5) (_x13 : ¬ p 1 7) (_x25 : ¬ p 4 7) (_x26 : p 5 6) : False := by
  have h0 : p 1 4 := Classical.byContradiction (fun t => c905 h _x7 _x5 _x16 _x8 t _x25)
  have h1 : p 0 4 := Classical.byContradiction (fun t => c897 h _x5 t _x25 _x13 _x8 _x16)
  exact c1132 h h1 _x3 _x20 _x26 _x12 h0
theorem c5930 (_x17 : p 2 6) (_x3 : p 0 3) (_x18 : ¬ p 2 7) (_x2 : ¬ p 0 2) (_x12 : p 1 6) (_x6 : ¬ p 0 6) (_x19 : ¬ p 3 4) (_x16 : ¬ p 2 5) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h1 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h2 : ¬ p 0 7 := fun t => c1394 h t _x3 h1 _x12 _x26 _x27
  have h3 : p 3 5 := Classical.byContradiction (fun t => c1657 h h2 _x2 _x16 t _x19 h0)
  have h4 : ¬ p 1 7 := fun t => c5871 h t _x26 _x27
  have h5 : ¬ p 0 5 := fun t => c5928 h t _x17 h2 _x3 _x2 _x12 _x6 _x16 h4 h1 h0 _x26
  have h6 : p 4 6 := Classical.byContradiction (fun t => c1943 h _x6 h5 _x16 _x18 h0 t)
  have h7 : p 1 2 := Classical.byContradiction (fun t => c5929 h t h5 h3 h2 _x3 _x12 _x16 h4 h0 _x26)
  have h8 : ¬ p 2 4 := fun t => c2064 h h1 h7 t h6 _x26 h3
  have h9 : ¬ p 3 7 := fun t => c2368 h h1 h7 _x17 _x26 _x27 t
  have h10 : ¬ p 0 1 := fun t => c372 h _x3 t h7 _x17 _x26 h3
  exact c283 h _x2 h10 h4 h9 _x19 h8
theorem c5931 (_x18 : ¬ p 2 7) (_x12 : p 1 6) (_x6 : ¬ p 0 6) (_x19 : ¬ p 3 4) (_x21 : p 3 6) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 2 := fun t => c5926 h t _x12 _x6 _x19 _x21 _x26 _x27
  have h1 : ¬ p 2 5 := fun t => c5924 h t _x21 _x26 _x27
  have h2 : ¬ p 1 7 := fun t => c5871 h t _x26 _x27
  have h3 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h4 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h5 : p 0 3 := Classical.byContradiction (fun t => c5927 h t _x18 h0 _x6 _x19 _x21 _x26 _x27)
  have h6 : ¬ p 0 7 := fun t => c1394 h t h5 h3 _x12 _x26 _x27
  have h7 : ¬ p 2 6 := fun t => c5930 h t h5 _x18 h0 _x12 _x6 _x19 h1 _x26 _x27
  have h8 : p 2 3 := Classical.byContradiction (fun t => c1813 h h6 _x6 h7 t _x19 h4)
  have h9 : p 4 5 := Classical.byContradiction (fun t => c1959 h h6 _x6 h7 h1 t h4)
  have h10 : ¬ p 2 4 := fun t => c2090 h _x12 h3 h8 t h9 _x26
  have h11 : p 0 1 := Classical.byContradiction (fun t => c933 h _x6 t h2 h4 h10 h7)
  have h12 : p 1 4 := Classical.byContradiction (fun t => c979 h h6 _x6 h7 h10 t h2)
  have h13 : p 3 7 := Classical.byContradiction (fun t => c1815 h h6 _x6 h7 h10 _x19 t)
  exact c1196 h h5 h11 h12 h9 _x27 h13
theorem c5932 (_x12 : p 1 6) (_x6 : ¬ p 0 6) (_x19 : ¬ p 3 4) (_x21 : p 3 6) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 2 5 := fun t => c5924 h t _x21 _x26 _x27
  have h1 : ¬ p 1 7 := fun t => c5871 h t _x26 _x27
  have h2 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h3 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h4 : ¬ p 0 2 := fun t => c5926 h t _x12 _x6 _x19 _x21 _x26 _x27
  have h5 : p 2 7 := Classical.byContradiction (fun t => c5931 h t _x12 _x6 _x19 _x21 _x26 _x27)
  have h6 : ¬ p 1 2 := fun t => c2376 h h2 t h5 _x27 _x26 _x21
  have h7 : ¬ p 2 3 := fun t => c2380 h _x12 h2 t h5 _x27 _x26
  have h8 : p 4 6 := Classical.byContradiction (fun t => c939 h _x6 h4 h6 h1 h3 t)
  have h9 : p 0 3 := Classical.byContradiction (fun t => c299 h t h4 h6 h1 h3 _x19)
  have h10 : p 3 5 := Classical.byContradiction (fun t => c2185 h h1 h6 h0 t _x19 h3)
  have h11 : p 0 1 := Classical.byContradiction (fun t => c287 h h4 t h1 h3 _x19 h7)
  have h12 : ¬ p 2 4 := fun t => c2602 h h5 t h8 _x21 h10 _x27
  have h13 : ¬ p 0 7 := fun t => c1394 h t h9 h2 _x12 _x26 _x27
  have h14 : ¬ p 2 6 := fun t => c2384 h _x12 h2 h10 _x27 h5 t
  have h15 : ¬ p 1 4 := fun t => c1080 h h9 h11 t h8 _x26 h10
  exact c979 h h13 _x6 h14 h12 h15 h1
theorem c5933 (_x18 : p 2 7) (_x6 : ¬ p 0 6) (_x19 : ¬ p 3 4) (_x21 : p 3 6) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 1 7 := fun t => c5871 h t _x26 _x27
  have h1 : ¬ p 1 6 := fun t => c5932 h t _x6 _x19 _x21 _x26 _x27
  have h2 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h3 : p 0 3 := Classical.byContradiction (fun t => c1327 h _x6 t _x19 h2 h0 h1)
  have h4 : ¬ p 0 2 := fun t => c5541 h h3 t
  have h5 : p 2 4 := Classical.byContradiction (fun t => c943 h _x6 h4 t h2 h0 h1)
  have h6 : ¬ p 2 5 := fun t => c5924 h t _x21 _x26 _x27
  have h7 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h8 : ¬ p 1 2 := fun t => c2376 h h7 t _x18 _x27 _x26 _x21
  have h9 : p 4 6 := Classical.byContradiction (fun t => c939 h _x6 h4 h8 h0 h2 t)
  have h10 : p 3 5 := Classical.byContradiction (fun t => c2185 h h0 h8 h6 t _x19 h2)
  exact c2602 h _x18 h5 h9 _x21 h10 _x27
theorem c5934 (_x6 : ¬ p 0 6) (_x19 : ¬ p 3 4) (_x21 : p 3 6) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 2 5 := fun t => c5924 h t _x21 _x26 _x27
  have h1 : ¬ p 1 7 := fun t => c5871 h t _x26 _x27
  have h2 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h3 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h4 : ¬ p 1 6 := fun t => c5932 h t _x6 _x19 _x21 _x26 _x27
  have h5 : p 0 3 := Classical.byContradiction (fun t => c1327 h _x6 t _x19 h3 h1 h4)
  have h6 : ¬ p 0 2 := fun t => c5541 h h5 t
  have h7 : ¬ p 2 7 := fun t => c5933 h t _x6 _x19 _x21 _x26 _x27
  have h8 : p 1 4 := Classical.byContradiction (fun t => c955 h _x6 h6 h7 h3 t h4)
  have h9 : p 0 5 := Classical.byContradiction (fun t => c1035 h _x6 t h0 h7 h1 h4)
  have h10 : ¬ p 0 4 := fun t => c1144 h h9 t h8 h2 _x21 _x26
  have h11 : ¬ p 4 6 := fun t => c1108 h h9 h5 h2 h8 t _x26
  exact c953 h h10 h6 h7 h1 h4 h11
theorem c5935 (_x12 : ¬ p 1 6) (_x24 : ¬ p 4 6) (_x18 : ¬ p 2 7) (_x2 : ¬ p 0 2) (_x16 : ¬ p 2 5) (_x21 : p 3 6) (_x13 : ¬ p 1 7) (_x9 : p 1 3) (_x25 : ¬ p 4 7) (_x26 : p 5 6) : False := by
  have h0 : p 0 1 := Classical.byContradiction (fun t => c927 h _x2 t _x12 _x24 _x25 _x18)
  have h1 : p 0 4 := Classical.byContradiction (fun t => c953 h t _x2 _x18 _x13 _x12 _x24)
  have h2 : p 4 5 := Classical.byContradiction (fun t => c2491 h _x13 _x12 _x24 t _x16 _x18)
  exact c1068 h h1 h0 _x9 _x21 _x26 h2
theorem c5936 (_x1 : p 0 1) (_x4 : p 0 4) (_x2 : ¬ p 0 2) (_x19 : ¬ p 3 4) (_x21 : p 3 6) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 6 := Classical.byContradiction (fun t => c5934 h t _x19 _x21 _x26 _x27)
  have h1 : ¬ p 2 5 := fun t => c5924 h t _x21 _x26 _x27
  have h2 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h3 : ¬ p 0 7 := fun t => c1370 h t _x1 h2 _x21 _x26 _x27
  have h4 : ¬ p 3 7 := fun t => c1372 h h0 _x1 h2 t _x27 _x26
  have h5 : ¬ p 4 5 := fun t => c1068 h _x4 _x1 h2 _x21 _x26 t
  exact c1661 h h3 _x2 h1 h5 _x19 h4
theorem c5937 (_x4 : p 0 4) (_x12 : p 1 6) (_x2 : ¬ p 0 2) (_x19 : ¬ p 3 4) (_x21 : p 3 6) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 6 := Classical.byContradiction (fun t => c5934 h t _x19 _x21 _x26 _x27)
  have h1 : ¬ p 2 5 := fun t => c5924 h t _x21 _x26 _x27
  have h2 : ¬ p 1 7 := fun t => c5871 h t _x26 _x27
  have h3 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h4 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h5 : ¬ p 0 1 := fun t => c5936 h t _x4 _x2 _x19 _x21 _x26 _x27
  have h6 : p 4 5 := Classical.byContradiction (fun t => c835 h _x2 h5 h2 h4 t h1)
  have h7 : p 2 3 := Classical.byContradiction (fun t => c287 h _x2 h5 h2 h4 _x19 t)
  have h8 : ¬ p 2 4 := fun t => c2090 h _x12 h3 h7 t h6 _x26
  have h9 : ¬ p 0 3 := fun t => c1116 h _x4 t h3 _x12 _x26 h6
  have h10 : ¬ p 1 5 := fun t => c1158 h h0 _x4 h6 t h3 _x21
  exact c39 h h9 h5 h10 h1 h8 _x19
theorem c5938 (_x1 : ¬ p 0 1) (_x11 : p 1 5) (_x12 : p 1 6) (_x24 : ¬ p 4 6) (_x2 : ¬ p 0 2) (_x6 : p 0 6) (_x19 : ¬ p 3 4) (_x16 : ¬ p 2 5) (_x13 : ¬ p 1 7) (_x9 : p 1 3) (_x25 : ¬ p 4 7) (_x26 : p 5 6) : False := by
  have h0 : p 4 5 := Classical.byContradiction (fun t => c835 h _x2 _x1 _x13 _x25 t _x16)
  have h1 : p 2 3 := Classical.byContradiction (fun t => c287 h _x2 _x1 _x13 _x25 _x19 t)
  have h2 : p 2 6 := Classical.byContradiction (fun t => c935 h _x2 _x1 _x13 _x25 _x24 t)
  have h3 : ¬ p 2 4 := fun t => c2090 h _x12 _x9 h1 t h0 _x26
  have h4 : ¬ p 0 5 := fun t => c472 h _x6 t _x11 _x9 h1 h2
  exact c833 h h4 _x1 _x13 _x25 h3 _x16
theorem c5939 (_x24 : ¬ p 4 6) (_x18 : ¬ p 2 7) (_x2 : ¬ p 0 2) (_x19 : ¬ p 3 4) (_x21 : p 3 6) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 6 := Classical.byContradiction (fun t => c5934 h t _x19 _x21 _x26 _x27)
  have h1 : ¬ p 2 5 := fun t => c5924 h t _x21 _x26 _x27
  have h2 : ¬ p 1 7 := fun t => c5871 h t _x26 _x27
  have h3 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h4 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h5 : p 1 6 := Classical.byContradiction (fun t => c5935 h t _x24 _x18 _x2 h1 _x21 h2 h3 h4 _x26)
  have h6 : ¬ p 0 4 := fun t => c5937 h t h5 _x2 _x19 _x21 _x26 _x27
  have h7 : p 1 5 := Classical.byContradiction (fun t => c863 h h6 _x2 h1 t h2 h4)
  have h8 : ¬ p 0 7 := fun t => c1434 h t h0 _x21 h3 h7 _x27
  have h9 : p 3 5 := Classical.byContradiction (fun t => c1657 h h8 _x2 h1 t _x19 h4)
  have h10 : p 0 1 := Classical.byContradiction (fun t => c5938 h t h7 h5 _x24 _x2 h0 _x19 h1 h2 h3 h4 _x26)
  have h11 : ¬ p 3 7 := fun t => c1372 h h0 h10 h3 t _x27 _x26
  have h12 : p 0 5 := Classical.byContradiction (fun t => c1731 h t h6 _x19 h11 _x18 h1)
  have h13 : p 1 2 := Classical.byContradiction (fun t => c297 h h6 _x2 t h2 h11 _x19)
  have h14 : p 2 6 := Classical.byContradiction (fun t => c1765 h h8 _x2 t _x24 _x19 h11)
  exact c478 h h0 h12 h9 h3 h13 h14
theorem c5940 (_x1 : p 0 1) (_x7 : ¬ p 0 7) (_x24 : p 4 6) (_x2 : ¬ p 0 2) (_x6 : p 0 6) (_x19 : ¬ p 3 4) (_x16 : ¬ p 2 5) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h1 : p 3 5 := Classical.byContradiction (fun t => c1657 h _x7 _x2 _x16 t _x19 h0)
  have h2 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h3 : ¬ p 3 7 := fun t => c1372 h _x6 _x1 h2 t _x27 _x26
  have h4 : ¬ p 4 5 := fun t => c1062 h _x6 _x1 h2 h1 t _x24
  exact c1661 h _x7 _x2 _x16 h4 _x19 h3
theorem c5941 (_x11 : p 1 5) (_x24 : p 4 6) (_x2 : ¬ p 0 2) (_x19 : ¬ p 3 4) (_x21 : p 3 6) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 6 := Classical.byContradiction (fun t => c5934 h t _x19 _x21 _x26 _x27)
  have h1 : ¬ p 2 5 := fun t => c5924 h t _x21 _x26 _x27
  have h2 : ¬ p 1 7 := fun t => c5871 h t _x26 _x27
  have h3 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h4 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h5 : ¬ p 0 7 := fun t => c1434 h t h0 _x21 h3 _x11 _x27
  have h6 : ¬ p 0 1 := fun t => c5940 h t h5 _x24 _x2 h0 _x19 h1 _x26 _x27
  have h7 : p 4 5 := Classical.byContradiction (fun t => c835 h _x2 h6 h2 h4 t h1)
  have h8 : p 2 3 := Classical.byContradiction (fun t => c287 h _x2 h6 h2 h4 _x19 t)
  have h9 : ¬ p 0 3 := fun t => c1110 h h0 t h3 _x11 h7 _x24
  have h10 : ¬ p 1 2 := fun t => c2050 h _x11 t h8 _x21 _x24 h7
  exact c299 h h9 _x2 h10 h2 h4 _x19
theorem c5942 (_x18 : ¬ p 2 7) (_x2 : ¬ p 0 2) (_x19 : ¬ p 3 4) (_x21 : p 3 6) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 6 := Classical.byContradiction (fun t => c5934 h t _x19 _x21 _x26 _x27)
  have h1 : ¬ p 2 5 := fun t => c5924 h t _x21 _x26 _x27
  have h2 : ¬ p 1 7 := fun t => c5871 h t _x26 _x27
  have h3 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h4 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h5 : p 4 6 := Classical.byContradiction (fun t => c5939 h t _x18 _x2 _x19 _x21 _x26 _x27)
  have h6 : ¬ p 1 5 := fun t => c5941 h t h5 _x2 _x19 _x21 _x26 _x27
  have h7 : p 0 4 := Classical.byContradiction (fun t => c863 h t _x2 h1 h6 h2 h4)
  have h8 : ¬ p 0 1 := fun t => c5936 h t h7 _x2 _x19 _x21 _x26 _x27
  have h9 : p 4 5 := Classical.byContradiction (fun t => c835 h _x2 h8 h2 h4 t h1)
  have h10 : ¬ p 3 7 := fun t => c2000 h h0 h7 h9 _x27 t _x21
  have h11 : p 1 4 := Classical.byContradiction (fun t => c271 h _x2 h8 t _x19 h10 _x18)
  have h12 : p 0 3 := Classical.byContradiction (fun t => c507 h t h8 h6 h1 _x18 h10)
  exact c1106 h h0 h12 h3 h11 h9 _x26
theorem c5943 (_x2 : ¬ p 0 2) (_x19 : ¬ p 3 4) (_x21 : p 3 6) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 6 := Classical.byContradiction (fun t => c5934 h t _x19 _x21 _x26 _x27)
  have h1 : ¬ p 1 7 := fun t => c5871 h t _x26 _x27
  have h2 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h3 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h4 : p 2 7 := Classical.byContradiction (fun t => c5942 h t _x2 _x19 _x21 _x26 _x27)
  have h5 : ¬ p 1 2 := fun t => c2376 h h2 t h4 _x27 _x26 _x21
  have h6 : p 0 3 := Classical.byContradiction (fun t => c299 h t _x2 h5 h1 h3 _x19)
  have h7 : ¬ p 2 3 := fun t => c1852 h h0 h6 t h4 _x27 _x26
  have h8 : p 0 1 := Classical.byContradiction (fun t => c287 h _x2 t h1 h3 _x19 h7)
  have h9 : ¬ p 0 7 := fun t => c1370 h t h8 h2 _x21 _x26 _x27
  have h10 : ¬ p 0 4 := fun t => c5936 h h8 t _x2 _x19 _x21 _x26 _x27
  exact c359 h h9 h10 _x19 h7 h5 h1
theorem c5944 (_x18 : p 2 7) (_x19 : ¬ p 3 4) (_x21 : p 3 6) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 2 := Classical.byContradiction (fun t => c5943 h t _x19 _x21 _x26 _x27)
  have h1 : p 0 6 := Classical.byContradiction (fun t => c5934 h t _x19 _x21 _x26 _x27)
  have h2 : ¬ p 2 5 := fun t => c5924 h t _x21 _x26 _x27
  have h3 : ¬ p 1 7 := fun t => c5871 h t _x26 _x27
  have h4 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h5 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h6 : ¬ p 1 2 := fun t => c2376 h h4 t _x18 _x27 _x26 _x21
  have h7 : ¬ p 3 5 := fun t => c1846 h h1 h0 _x18 _x27 t _x21
  exact c2185 h h3 h6 h2 h7 _x19 h5
theorem c5945 (_x7 : ¬ p 0 7) (_x8 : ¬ p 1 2) (_x5 : p 0 5) (_x18 : ¬ p 2 7) (_x3 : ¬ p 0 3) (_x6 : p 0 6) (_x19 : ¬ p 3 4) (_x16 : ¬ p 2 5) (_x21 : p 3 6) (_x9 : p 1 3) : False := by
  have h0 : p 4 5 := Classical.byContradiction (fun t => c1697 h _x7 _x3 _x19 t _x16 _x18)
  have h1 : ¬ p 1 4 := fun t => c1174 h _x6 _x5 h0 t _x9 _x21
  exact c341 h _x7 _x3 _x19 h1 _x8 _x18
theorem c5946 (_x19 : ¬ p 3 4) (_x21 : p 3 6) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 2 5 := fun t => c5924 h t _x21 _x26 _x27
  have h1 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h2 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h3 : p 0 6 := Classical.byContradiction (fun t => c5934 h t _x19 _x21 _x26 _x27)
  have h4 : p 0 2 := Classical.byContradiction (fun t => c5943 h t _x19 _x21 _x26 _x27)
  have h5 : ¬ p 0 3 := fun t => c5541 h t h4
  have h6 : ¬ p 2 7 := fun t => c5944 h t _x19 _x21 _x26 _x27
  have h7 : p 0 5 := Classical.byContradiction (fun t => c1699 h t h5 _x19 h2 h6 h0)
  have h8 : ¬ p 1 2 := fun t => c412 h h7 h4 t h1 _x21 _x26
  have h9 : p 0 7 := Classical.byContradiction (fun t => c5945 h t h8 h7 h6 h5 h3 _x19 h0 _x21 h1)
  have h10 : p 0 1 := Classical.byContradiction (fun t => c251 h h5 t h8 h6 h2 _x19)
  exact c1370 h h9 h10 h1 _x21 _x26 _x27
theorem c5947 (_x1 : p 0 1) (_x8 : ¬ p 1 2) (_x6 : p 0 6) (_x2 : p 0 2) (_x21 : p 3 6) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 3 := fun t => c5541 h t _x2
  have h1 : p 3 4 := Classical.byContradiction (fun t => c5946 h t _x21 _x26 _x27)
  have h2 : ¬ p 2 5 := fun t => c5924 h t _x21 _x26 _x27
  have h3 : ¬ p 1 7 := fun t => c5871 h t _x26 _x27
  have h4 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h5 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h6 : ¬ p 0 7 := fun t => c1370 h t _x1 h4 _x21 _x26 _x27
  have h7 : ¬ p 4 5 := fun t => c1058 h _x6 _x1 h4 h1 t _x26
  have h8 : p 3 5 := Classical.byContradiction (fun t => c583 h h6 h0 t h2 _x8 h3)
  have h9 : p 0 4 := Classical.byContradiction (fun t => c895 h h6 t h7 h2 _x8 h3)
  have h10 : ¬ p 2 6 := fun t => c380 h _x2 _x1 h4 h8 _x26 t
  have h11 : ¬ p 1 6 := fun t => c1102 h h9 _x1 t _x26 h8 h1
  exact c2487 h h3 h11 h10 h2 h7 h5
theorem c5948 (_x8 : ¬ p 1 2) (_x18 : ¬ p 2 7) (_x6 : p 0 6) (_x2 : p 0 2) (_x21 : p 3 6) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 3 := fun t => c5541 h t _x2
  have h1 : p 3 4 := Classical.byContradiction (fun t => c5946 h t _x21 _x26 _x27)
  have h2 : ¬ p 2 5 := fun t => c5924 h t _x21 _x26 _x27
  have h3 : ¬ p 1 7 := fun t => c5871 h t _x26 _x27
  have h4 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h5 : ¬ p 0 1 := fun t => c5947 h t _x8 _x6 _x2 _x21 _x26 _x27
  have h6 : p 3 5 := Classical.byContradiction (fun t => c519 h h0 h5 h3 _x18 h2 t)
  have h7 : ¬ p 2 4 := fun t => c1526 h _x6 _x2 t h1 h6 _x26
  have h8 : p 2 3 := Classical.byContradiction (fun t => c285 h h0 h5 h3 h4 h7 t)
  have h9 : p 3 7 := Classical.byContradiction (fun t => c247 h h0 h5 _x8 h7 h4 t)
  exact c1828 h _x6 _x2 h8 h9 _x27 _x26
theorem c5949 (_x18 : ¬ p 2 7) (_x6 : p 0 6) (_x2 : p 0 2) (_x21 : p 3 6) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 3 4 := Classical.byContradiction (fun t => c5946 h t _x21 _x26 _x27)
  have h1 : ¬ p 2 5 := fun t => c5924 h t _x21 _x26 _x27
  have h2 : ¬ p 1 7 := fun t => c5871 h t _x26 _x27
  have h3 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h4 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h5 : p 1 2 := Classical.byContradiction (fun t => c5948 h t _x18 _x6 _x2 _x21 _x26 _x27)
  have h6 : ¬ p 1 4 := fun t => c174 h _x6 _x2 h5 t h0 _x21
  have h7 : ¬ p 0 5 := fun t => c412 h t _x2 h5 h3 _x21 _x26
  have h8 : p 0 1 := Classical.byContradiction (fun t => c813 h h7 t h6 h4 _x18 h1)
  have h9 : ¬ p 0 7 := fun t => c1370 h t h8 h3 _x21 _x26 _x27
  have h10 : ¬ p 2 4 := fun t => c126 h _x6 h8 h5 t h0 _x21
  exact c907 h h9 h7 h1 h10 h6 h2
theorem c5950 (_x6 : p 0 6) (_x2 : p 0 2) (_x21 : p 3 6) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 3 := fun t => c5541 h t _x2
  have h1 : p 3 4 := Classical.byContradiction (fun t => c5946 h t _x21 _x26 _x27)
  have h2 : ¬ p 2 5 := fun t => c5924 h t _x21 _x26 _x27
  have h3 : ¬ p 1 7 := fun t => c5871 h t _x26 _x27
  have h4 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h5 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h6 : p 2 7 := Classical.byContradiction (fun t => c5949 h t _x6 _x2 _x21 _x26 _x27)
  have h7 : ¬ p 1 2 := fun t => c2376 h h4 t h6 _x27 _x26 _x21
  have h8 : ¬ p 2 4 := fun t => c2594 h h6 t h1 _x21 _x26 _x27
  have h9 : ¬ p 3 5 := fun t => c1846 h _x6 _x2 h6 _x27 t _x21
  have h10 : ¬ p 0 1 := fun t => c5947 h t h7 _x6 _x2 _x21 _x26 _x27
  have h11 : p 2 3 := Classical.byContradiction (fun t => c285 h h0 h10 h3 h5 h8 t)
  have h12 : p 0 7 := Classical.byContradiction (fun t => c1701 h t h0 h9 h2 h8 h5)
  exact c1826 h h12 _x2 h11 _x21 _x26 _x27
theorem c5951 (_x15 : ¬ p 2 4) (_x1 : ¬ p 0 1) (_x8 : ¬ p 1 2) (_x2 : p 0 2) (_x21 : p 3 6) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 6 := fun t => c5950 h t _x2 _x21 _x26 _x27
  have h1 : ¬ p 0 3 := fun t => c5541 h t _x2
  have h2 : ¬ p 2 5 := fun t => c5924 h t _x21 _x26 _x27
  have h3 : ¬ p 1 7 := fun t => c5871 h t _x26 _x27
  have h4 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h5 : p 2 6 := Classical.byContradiction (fun t => c933 h h0 _x1 h3 h4 _x15 t)
  have h6 : p 3 7 := Classical.byContradiction (fun t => c247 h h1 _x1 _x8 _x15 h4 t)
  have h7 : p 0 5 := Classical.byContradiction (fun t => c833 h t _x1 h3 h4 _x15 h2)
  exact c1836 h h7 _x2 h5 _x21 h6 _x27
theorem c5952 (_x1 : ¬ p 0 1) (_x8 : ¬ p 1 2) (_x2 : p 0 2) (_x21 : p 3 6) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 6 := fun t => c5950 h t _x2 _x21 _x26 _x27
  have h1 : ¬ p 0 3 := fun t => c5541 h t _x2
  have h2 : p 3 4 := Classical.byContradiction (fun t => c5946 h t _x21 _x26 _x27)
  have h3 : ¬ p 2 5 := fun t => c5924 h t _x21 _x26 _x27
  have h4 : ¬ p 1 7 := fun t => c5871 h t _x26 _x27
  have h5 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h6 : p 2 4 := Classical.byContradiction (fun t => c5951 h t _x1 _x8 _x2 _x21 _x26 _x27)
  have h7 : ¬ p 2 7 := fun t => c2594 h t h6 h2 _x21 _x26 _x27
  have h8 : ¬ p 0 5 := fun t => c1528 h t _x2 h6 h2 _x21 _x26
  have h9 : p 3 7 := Classical.byContradiction (fun t => c585 h h8 h1 t h4 _x8 h3)
  have h10 : p 1 6 := Classical.byContradiction (fun t => c1035 h h0 h8 h3 h7 h4 t)
  have h11 : p 1 4 := Classical.byContradiction (fun t => c813 h h8 _x1 t h5 h7 h3)
  exact c2524 h h10 h11 h2 h9 _x27 _x26
theorem c5953 (_x8 : ¬ p 1 2) (_x2 : p 0 2) (_x21 : p 3 6) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 6 := fun t => c5950 h t _x2 _x21 _x26 _x27
  have h1 : ¬ p 0 3 := fun t => c5541 h t _x2
  have h2 : ¬ p 2 5 := fun t => c5924 h t _x21 _x26 _x27
  have h3 : ¬ p 1 7 := fun t => c5871 h t _x26 _x27
  have h4 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h5 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h6 : p 0 1 := Classical.byContradiction (fun t => c5952 h t _x8 _x2 _x21 _x26 _x27)
  have h7 : ¬ p 0 7 := fun t => c1370 h t h6 h4 _x21 _x26 _x27
  have h8 : p 3 5 := Classical.byContradiction (fun t => c583 h h7 h1 t h2 _x8 h3)
  have h9 : ¬ p 2 6 := fun t => c380 h _x2 h6 h4 h8 _x26 t
  have h10 : p 3 7 := Classical.byContradiction (fun t => c657 h h0 h1 t h3 _x8 h9)
  have h11 : p 0 4 := Classical.byContradiction (fun t => c969 h h0 t h5 h3 _x8 h9)
  have h12 : p 4 5 := Classical.byContradiction (fun t => c1959 h h7 h0 h9 h2 t h5)
  exact c1188 h h11 h6 h4 h10 _x27 h12
theorem c5954 (_x2 : p 0 2) (_x21 : p 3 6) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 3 4 := Classical.byContradiction (fun t => c5946 h t _x21 _x26 _x27)
  have h1 : ¬ p 2 5 := fun t => c5924 h t _x21 _x26 _x27
  have h2 : ¬ p 1 7 := fun t => c5871 h t _x26 _x27
  have h3 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h4 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h5 : ¬ p 0 3 := fun t => c5541 h t _x2
  have h6 : ¬ p 0 6 := fun t => c5950 h t _x2 _x21 _x26 _x27
  have h7 : p 1 2 := Classical.byContradiction (fun t => c5953 h t _x2 _x21 _x26 _x27)
  have h8 : ¬ p 2 7 := fun t => c2376 h h3 h7 t _x27 _x26 _x21
  have h9 : ¬ p 0 5 := fun t => c412 h t _x2 h7 h3 _x21 _x26
  have h10 : p 1 6 := Classical.byContradiction (fun t => c1035 h h6 h9 h1 h8 h2 t)
  have h11 : ¬ p 0 4 := fun t => c178 h t _x2 h7 h10 _x21 h0
  have h12 : p 3 5 := Classical.byContradiction (fun t => c1703 h h11 h5 t h1 h8 h4)
  have h13 : p 1 4 := Classical.byContradiction (fun t => c883 h h9 h11 t h2 h8 h1)
  have h14 : ¬ p 2 6 := fun t => c2086 h h13 h7 t _x26 h12 h0
  have h15 : ¬ p 2 4 := fun t => c2054 h h10 h7 t h0 h12 _x26
  have h16 : ¬ p 3 7 := fun t => c2524 h h10 h13 h0 t _x27 _x26
  exact c1795 h h6 h5 h16 h4 h15 h14
theorem c5955 (_x22 : ¬ p 3 7) (_x3 : ¬ p 0 3) (_x8 : p 1 2) (_x6 : ¬ p 0 6) (_x2 : ¬ p 0 2) (_x19 : p 3 4) (_x16 : ¬ p 2 5) (_x21 : p 3 6) (_x13 : ¬ p 1 7) (_x9 : p 1 3) (_x25 : ¬ p 4 7) (_x26 : p 5 6) : False := by
  have h0 : p 1 5 := Classical.byContradiction (fun t => c551 h _x3 _x2 _x16 t _x13 _x22)
  have h1 : p 4 5 := Classical.byContradiction (fun t => c1663 h _x3 _x2 _x16 t _x25 _x22)
  have h2 : ¬ p 2 4 := fun t => c2056 h h0 _x8 t _x19 _x21 _x26
  have h3 : ¬ p 2 6 := fun t => c2088 h _x9 _x8 t _x26 h1 _x19
  exact c1795 h _x6 _x3 _x22 _x25 h2 h3
theorem c5956 (_x15 : ¬ p 2 4) (_x17 : ¬ p 2 6) (_x22 : p 3 7) (_x6 : ¬ p 0 6) (_x21 : p 3 6) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 2 := fun t => c5954 h t _x21 _x26 _x27
  have h1 : p 3 4 := Classical.byContradiction (fun t => c5946 h t _x21 _x26 _x27)
  have h2 : ¬ p 1 7 := fun t => c5871 h t _x26 _x27
  have h3 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h4 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h5 : p 1 6 := Classical.byContradiction (fun t => c943 h _x6 h0 _x15 h4 h2 t)
  have h6 : p 0 1 := Classical.byContradiction (fun t => c933 h _x6 t h2 h4 _x15 _x17)
  have h7 : ¬ p 1 4 := fun t => c2524 h h5 t h1 _x22 _x27 _x26
  have h8 : ¬ p 0 7 := fun t => c1370 h t h6 h3 _x21 _x26 _x27
  exact c979 h h8 _x6 _x17 _x15 h7 h2
theorem c5957 (_x3 : ¬ p 0 3) (_x8 : p 1 2) (_x6 : ¬ p 0 6) (_x21 : p 3 6) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h1 : ¬ p 2 7 := fun t => c2376 h h0 _x8 t _x27 _x26 _x21
  have h2 : ¬ p 0 2 := fun t => c5954 h t _x21 _x26 _x27
  have h3 : p 3 4 := Classical.byContradiction (fun t => c5946 h t _x21 _x26 _x27)
  have h4 : ¬ p 2 5 := fun t => c5924 h t _x21 _x26 _x27
  have h5 : ¬ p 1 7 := fun t => c5871 h t _x26 _x27
  have h6 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h7 : p 3 7 := Classical.byContradiction (fun t => c5955 h t _x3 _x8 _x6 h2 h3 h4 _x21 h5 h0 h6 _x26)
  have h8 : ¬ p 2 6 := fun t => c2368 h h0 _x8 t _x26 _x27 h7
  have h9 : p 2 4 := Classical.byContradiction (fun t => c5956 h t h8 h7 _x6 _x21 _x26 _x27)
  have h10 : ¬ p 1 5 := fun t => c2056 h t _x8 h9 h3 _x21 _x26
  have h11 : ¬ p 4 5 := fun t => c2757 h _x8 h8 h3 _x3 _x6 h4 h9 h7 t _x27
  have h12 : p 4 6 := Classical.byContradiction (fun t => c2469 h h5 h10 h4 h8 t h6)
  have h13 : p 0 4 := Classical.byContradiction (fun t => c863 h t h2 h4 h10 h5 h6)
  have h14 : p 3 5 := Classical.byContradiction (fun t => c559 h _x3 h2 h1 h5 h10 t)
  have h15 : p 0 1 := Classical.byContradiction (fun t => c823 h h2 t h10 h11 h6 h1)
  exact c1064 h h13 h15 h0 h14 _x26 h12
theorem c5958 (_x22 : p 3 7) (_x8 : p 1 2) (_x6 : ¬ p 0 6) (_x21 : p 3 6) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 3 := Classical.byContradiction (fun t => c5957 h t _x8 _x6 _x21 _x26 _x27)
  have h1 : p 3 4 := Classical.byContradiction (fun t => c5946 h t _x21 _x26 _x27)
  have h2 : ¬ p 2 5 := fun t => c5924 h t _x21 _x26 _x27
  have h3 : ¬ p 1 7 := fun t => c5871 h t _x26 _x27
  have h4 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h5 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h6 : ¬ p 2 6 := fun t => c2368 h h4 _x8 t _x26 _x27 _x22
  have h7 : p 2 4 := Classical.byContradiction (fun t => c5956 h t h6 _x22 _x6 _x21 _x26 _x27)
  have h8 : ¬ p 1 5 := fun t => c2056 h t _x8 h7 h1 _x21 _x26
  have h9 : p 4 6 := Classical.byContradiction (fun t => c2469 h h3 h8 h2 h6 t h5)
  have h10 : p 0 7 := Classical.byContradiction (fun t => c1051 h t _x6 h6 h2 h8 h3)
  exact c1970 h h10 h0 h1 h9 _x26 _x27
theorem c5959 (_x11 : ¬ p 1 5) (_x17 : ¬ p 2 6) (_x3 : p 0 3) (_x6 : ¬ p 0 6) (_x21 : p 3 6) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 3 4 := Classical.byContradiction (fun t => c5946 h t _x21 _x26 _x27)
  have h1 : ¬ p 2 5 := fun t => c5924 h t _x21 _x26 _x27
  have h2 : ¬ p 1 7 := fun t => c5871 h t _x26 _x27
  have h3 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h4 : p 4 6 := Classical.byContradiction (fun t => c2469 h h2 _x11 h1 _x17 t h3)
  have h5 : p 0 7 := Classical.byContradiction (fun t => c1051 h t _x6 _x17 h1 _x11 h2)
  exact c1970 h h5 _x3 h0 h4 _x26 _x27
theorem c5960 (_x17 : ¬ p 2 6) (_x8 : p 1 2) (_x6 : ¬ p 0 6) (_x21 : p 3 6) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 3 := Classical.byContradiction (fun t => c5957 h t _x8 _x6 _x21 _x26 _x27)
  have h1 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h2 : ¬ p 2 7 := fun t => c2376 h h1 _x8 t _x27 _x26 _x21
  have h3 : ¬ p 0 2 := fun t => c5954 h t _x21 _x26 _x27
  have h4 : p 3 4 := Classical.byContradiction (fun t => c5946 h t _x21 _x26 _x27)
  have h5 : ¬ p 2 5 := fun t => c5924 h t _x21 _x26 _x27
  have h6 : ¬ p 1 7 := fun t => c5871 h t _x26 _x27
  have h7 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h8 : p 1 5 := Classical.byContradiction (fun t => c5959 h t _x17 h0 _x6 _x21 _x26 _x27)
  have h9 : ¬ p 2 4 := fun t => c2056 h h8 _x8 t h4 _x21 _x26
  have h10 : p 1 6 := Classical.byContradiction (fun t => c943 h _x6 h3 h9 h7 h6 t)
  have h11 : p 0 1 := Classical.byContradiction (fun t => c933 h _x6 t h6 h7 h9 _x17)
  have h12 : ¬ p 0 7 := fun t => c1394 h t h0 h1 h10 _x26 _x27
  have h13 : ¬ p 4 5 := fun t => c1104 h h0 h11 h10 _x26 t h4
  have h14 : ¬ p 4 6 := fun t => c1092 h h0 h11 h8 _x26 t h4
  exact c1963 h h12 _x6 h14 h13 h5 h2
theorem c5961 (_x8 : p 1 2) (_x6 : ¬ p 0 6) (_x21 : p 3 6) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 2 := fun t => c5954 h t _x21 _x26 _x27
  have h1 : p 3 4 := Classical.byContradiction (fun t => c5946 h t _x21 _x26 _x27)
  have h2 : ¬ p 2 5 := fun t => c5924 h t _x21 _x26 _x27
  have h3 : ¬ p 1 7 := fun t => c5871 h t _x26 _x27
  have h4 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h5 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h6 : ¬ p 2 7 := fun t => c2376 h h4 _x8 t _x27 _x26 _x21
  have h7 : p 0 3 := Classical.byContradiction (fun t => c5957 h t _x8 _x6 _x21 _x26 _x27)
  have h8 : ¬ p 3 7 := fun t => c5958 h t _x8 _x6 _x21 _x26 _x27
  have h9 : p 2 6 := Classical.byContradiction (fun t => c5960 h t _x8 _x6 _x21 _x26 _x27)
  have h10 : ¬ p 4 5 := fun t => c2088 h h4 _x8 h9 _x26 t h1
  have h11 : ¬ p 0 5 := fun t => c448 h t h7 h4 _x8 h9 _x26
  have h12 : p 1 4 := Classical.byContradiction (fun t => c869 h h11 h0 h6 h3 t h10)
  have h13 : p 0 1 := Classical.byContradiction (fun t => c835 h h0 t h3 h5 h10 h2)
  have h14 : p 4 6 := Classical.byContradiction (fun t => c1943 h _x6 h11 h2 h6 h5 t)
  have h15 : p 2 3 := Classical.byContradiction (fun t => c1641 h h11 h0 t h8 h5 h10)
  exact c154 h h7 h13 h12 h14 h9 h15
theorem c5962 (_x1 : p 0 1) (_x7 : ¬ p 0 7) (_x3 : p 0 3) (_x24 : p 4 6) (_x8 : ¬ p 1 2) (_x2 : ¬ p 0 2) (_x19 : p 3 4) (_x16 : ¬ p 2 5) (_x21 : p 3 6) (_x13 : ¬ p 1 7) (_x9 : p 1 3) (_x25 : ¬ p 4 7) (_x26 : p 5 6) : False := by
  have h0 : ¬ p 1 5 := fun t => c1092 h _x3 _x1 t _x26 _x24 _x19
  have h1 : p 0 4 := Classical.byContradiction (fun t => c863 h t _x2 _x16 h0 _x13 _x25)
  have h2 : p 4 5 := Classical.byContradiction (fun t => c845 h _x7 _x2 _x8 h0 t _x25)
  exact c1068 h h1 _x1 _x9 _x21 _x26 h2
theorem c5963 (_x11 : ¬ p 1 5) (_x18 : ¬ p 2 7) (_x23 : p 4 5) (_x7 : ¬ p 0 7) (_x3 : p 0 3) (_x6 : ¬ p 0 6) (_x2 : ¬ p 0 2) (_x16 : ¬ p 2 5) (_x13 : ¬ p 1 7) (_x9 : p 1 3) (_x25 : ¬ p 4 7) (_x26 : p 5 6) : False := by
  have h0 : p 0 4 := Classical.byContradiction (fun t => c863 h t _x2 _x16 _x11 _x13 _x25)
  have h1 : p 1 6 := Classical.byContradiction (fun t => c1047 h _x7 _x6 t _x11 _x16 _x18)
  exact c1116 h h0 _x3 _x9 h1 _x26 _x23
theorem c5964 (_x17 : p 2 6) (_x3 : p 0 3) (_x6 : ¬ p 0 6) (_x21 : p 3 6) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 2 := fun t => c5954 h t _x21 _x26 _x27
  have h1 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h2 : ¬ p 2 5 := fun t => c5924 h t _x21 _x26 _x27
  have h3 : ¬ p 1 7 := fun t => c5871 h t _x26 _x27
  have h4 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h5 : p 3 4 := Classical.byContradiction (fun t => c5946 h t _x21 _x26 _x27)
  have h6 : ¬ p 1 2 := fun t => c5961 h t _x6 _x21 _x26 _x27
  have h7 : p 4 6 := Classical.byContradiction (fun t => c939 h _x6 h0 h6 h3 h1 t)
  have h8 : ¬ p 0 7 := fun t => c1970 h t _x3 h5 h7 _x26 _x27
  have h9 : ¬ p 0 1 := fun t => c5962 h t h8 _x3 h7 h6 h0 h5 h2 _x21 h3 h4 h1 _x26
  have h10 : p 4 5 := Classical.byContradiction (fun t => c835 h h0 h9 h3 h1 t h2)
  have h11 : ¬ p 2 7 := fun t => c2630 h t _x17 _x21 h5 h10 _x27
  have h12 : p 1 5 := Classical.byContradiction (fun t => c5963 h t h11 h10 h8 _x3 _x6 h0 h2 h3 h4 h1 _x26)
  have h13 : ¬ p 2 4 := fun t => c2104 h h12 h4 h5 t _x17 _x26
  have h14 : p 1 6 := Classical.byContradiction (fun t => c943 h _x6 h0 h13 h1 h3 t)
  have h15 : p 0 5 := Classical.byContradiction (fun t => c833 h t h9 h3 h1 h13 h2)
  exact c5928 h h15 _x17 h8 _x3 h0 h14 _x6 h2 h3 h4 h1 _x26
theorem c5965 (_x3 : p 0 3) (_x6 : ¬ p 0 6) (_x21 : p 3 6) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h1 : ¬ p 1 7 := fun t => c5871 h t _x26 _x27
  have h2 : ¬ p 0 2 := fun t => c5954 h t _x21 _x26 _x27
  have h3 : ¬ p 1 2 := fun t => c5961 h t _x6 _x21 _x26 _x27
  have h4 : p 4 6 := Classical.byContradiction (fun t => c939 h _x6 h2 h3 h1 h0 t)
  have h5 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h6 : ¬ p 2 6 := fun t => c5964 h t _x3 _x6 _x21 _x26 _x27
  have h7 : p 0 4 := Classical.byContradiction (fun t => c969 h _x6 t h0 h1 h3 h6)
  have h8 : p 1 5 := Classical.byContradiction (fun t => c5959 h t h6 _x3 _x6 _x21 _x26 _x27)
  exact c1112 h h7 _x3 h5 h8 _x26 h4
theorem c5966 (_x17 : ¬ p 2 6) (_x11 : p 1 5) (_x6 : ¬ p 0 6) (_x21 : p 3 6) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 3 := fun t => c5965 h t _x6 _x21 _x26 _x27
  have h1 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h2 : ¬ p 1 7 := fun t => c5871 h t _x26 _x27
  have h3 : ¬ p 0 2 := fun t => c5954 h t _x21 _x26 _x27
  have h4 : ¬ p 1 2 := fun t => c5961 h t _x6 _x21 _x26 _x27
  have h5 : p 4 6 := Classical.byContradiction (fun t => c939 h _x6 h3 h4 h2 h1 t)
  have h6 : p 3 4 := Classical.byContradiction (fun t => c5946 h t _x21 _x26 _x27)
  have h7 : ¬ p 2 5 := fun t => c5924 h t _x21 _x26 _x27
  have h8 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h9 : p 3 7 := Classical.byContradiction (fun t => c657 h _x6 h0 t h2 h4 _x17)
  have h10 : p 0 4 := Classical.byContradiction (fun t => c969 h _x6 t h1 h2 h4 _x17)
  have h11 : ¬ p 1 4 := fun t => c2520 h t h8 h9 _x27 _x26 h5
  have h12 : ¬ p 0 7 := fun t => c1994 h t h10 h6 _x21 _x26 _x27
  have h13 : ¬ p 0 5 := fun t => c1164 h t h10 h5 _x21 h8 _x11
  exact c905 h h12 h13 h7 h4 h11 h1
theorem c5967 (_x11 : p 1 5) (_x6 : ¬ p 0 6) (_x21 : p 3 6) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 3 := fun t => c5965 h t _x6 _x21 _x26 _x27
  have h1 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h2 : ¬ p 1 7 := fun t => c5871 h t _x26 _x27
  have h3 : ¬ p 0 2 := fun t => c5954 h t _x21 _x26 _x27
  have h4 : ¬ p 1 2 := fun t => c5961 h t _x6 _x21 _x26 _x27
  have h5 : p 4 6 := Classical.byContradiction (fun t => c939 h _x6 h3 h4 h2 h1 t)
  have h6 : p 3 4 := Classical.byContradiction (fun t => c5946 h t _x21 _x26 _x27)
  have h7 : ¬ p 2 5 := fun t => c5924 h t _x21 _x26 _x27
  have h8 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h9 : p 2 6 := Classical.byContradiction (fun t => c5966 h t _x11 _x6 _x21 _x26 _x27)
  have h10 : ¬ p 2 4 := fun t => c2104 h _x11 h8 h6 t h9 _x26
  have h11 : p 1 6 := Classical.byContradiction (fun t => c943 h _x6 h3 h10 h1 h2 t)
  have h12 : ¬ p 3 7 := fun t => c2554 h h11 _x11 _x27 t h6 h5
  have h13 : p 4 5 := Classical.byContradiction (fun t => c1663 h h0 h3 h7 t h1 h12)
  have h14 : p 0 1 := Classical.byContradiction (fun t => c247 h h0 t h4 h10 h1 h12)
  have h15 : p 0 4 := Classical.byContradiction (fun t => c345 h t h0 h12 h2 h4 h10)
  exact c1068 h h15 h14 h8 _x21 _x26 h13
theorem c5968 (_x6 : ¬ p 0 6) (_x21 : p 3 6) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 2 := fun t => c5954 h t _x21 _x26 _x27
  have h1 : p 3 4 := Classical.byContradiction (fun t => c5946 h t _x21 _x26 _x27)
  have h2 : ¬ p 2 5 := fun t => c5924 h t _x21 _x26 _x27
  have h3 : ¬ p 1 7 := fun t => c5871 h t _x26 _x27
  have h4 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h5 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h6 : ¬ p 1 2 := fun t => c5961 h t _x6 _x21 _x26 _x27
  have h7 : p 4 6 := Classical.byContradiction (fun t => c939 h _x6 h0 h6 h3 h5 t)
  have h8 : ¬ p 0 3 := fun t => c5965 h t _x6 _x21 _x26 _x27
  have h9 : ¬ p 1 5 := fun t => c5967 h t _x6 _x21 _x26 _x27
  have h10 : p 0 4 := Classical.byContradiction (fun t => c863 h t h0 h2 h9 h3 h5)
  have h11 : p 3 7 := Classical.byContradiction (fun t => c551 h h8 h0 h2 h9 h3 t)
  have h12 : ¬ p 0 7 := fun t => c1994 h t h10 h1 _x21 _x26 _x27
  have h13 : ¬ p 1 4 := fun t => c2520 h t h4 h11 _x27 _x26 h7
  exact c861 h h12 h0 h2 h9 h13 h5
theorem c5969 (_x11 : ¬ p 1 5) (_x3 : ¬ p 0 3) (_x21 : p 3 6) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 6 := Classical.byContradiction (fun t => c5968 h t _x21 _x26 _x27)
  have h1 : ¬ p 0 2 := fun t => c5954 h t _x21 _x26 _x27
  have h2 : p 3 4 := Classical.byContradiction (fun t => c5946 h t _x21 _x26 _x27)
  have h3 : ¬ p 2 5 := fun t => c5924 h t _x21 _x26 _x27
  have h4 : ¬ p 1 7 := fun t => c5871 h t _x26 _x27
  have h5 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h6 : p 0 4 := Classical.byContradiction (fun t => c863 h t h1 h3 _x11 h4 h5)
  have h7 : p 3 7 := Classical.byContradiction (fun t => c551 h _x3 h1 h3 _x11 h4 t)
  exact c1996 h h0 h6 h2 h7 _x27 _x26
theorem c5970 (_x24 : p 4 6) (_x1 : ¬ p 0 1) (_x22 : p 3 7) (_x4 : ¬ p 0 4) (_x21 : p 3 6) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 6 := Classical.byContradiction (fun t => c5968 h t _x21 _x26 _x27)
  have h1 : p 3 4 := Classical.byContradiction (fun t => c5946 h t _x21 _x26 _x27)
  have h2 : ¬ p 2 5 := fun t => c5924 h t _x21 _x26 _x27
  have h3 : ¬ p 1 7 := fun t => c5871 h t _x26 _x27
  have h4 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h5 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h6 : ¬ p 0 5 := fun t => c2026 h h0 t _x27 _x22 h1 _x24
  have h7 : ¬ p 1 4 := fun t => c2520 h t h4 _x22 _x27 _x26 _x24
  have h8 : p 1 2 := Classical.byContradiction (fun t => c897 h h6 _x4 h5 h3 t h2)
  have h9 : p 2 7 := Classical.byContradiction (fun t => c813 h h6 _x1 h7 h5 t h2)
  exact c2376 h h4 h8 h9 _x27 _x26 _x21
theorem c5971 (_x22 : p 3 7) (_x11 : p 1 5) (_x21 : p 3 6) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 3 4 := Classical.byContradiction (fun t => c5946 h t _x21 _x26 _x27)
  have h1 : p 0 6 := Classical.byContradiction (fun t => c5968 h t _x21 _x26 _x27)
  have h2 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h3 : ¬ p 0 4 := fun t => c1150 h h1 t h0 h2 _x11 _x26
  have h4 : ¬ p 0 7 := fun t => c1434 h t h1 _x21 h2 _x11 _x27
  have h5 : ¬ p 0 2 := fun t => c5954 h t _x21 _x26 _x27
  have h6 : ¬ p 2 5 := fun t => c5924 h t _x21 _x26 _x27
  have h7 : ¬ p 1 7 := fun t => c5871 h t _x26 _x27
  have h8 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h9 : ¬ p 0 1 := fun t => c1376 h h1 t _x11 _x27 _x22 _x21
  have h10 : p 4 5 := Classical.byContradiction (fun t => c835 h h5 h9 h7 h8 t h6)
  have h11 : ¬ p 4 6 := fun t => c5970 h t h9 _x22 h3 _x21 _x26 _x27
  have h12 : p 2 6 := Classical.byContradiction (fun t => c935 h h5 h9 h7 h8 h11 t)
  have h13 : ¬ p 1 2 := fun t => c2088 h h2 t h12 _x26 h10 h0
  have h14 : p 0 5 := Classical.byContradiction (fun t => c897 h t h3 h8 h7 h13 h6)
  have h15 : p 1 6 := Classical.byContradiction (fun t => c937 h h4 h5 h13 t h11 h8)
  exact c1176 h h1 h14 h10 h0 h2 h15
theorem c5972 (_x24 : ¬ p 4 6) (_x22 : ¬ p 3 7) (_x4 : ¬ p 0 4) (_x3 : ¬ p 0 3) (_x6 : p 0 6) (_x2 : ¬ p 0 2) (_x19 : p 3 4) (_x16 : ¬ p 2 5) (_x13 : ¬ p 1 7) (_x9 : p 1 3) (_x25 : ¬ p 4 7) (_x26 : p 5 6) : False := by
  have h0 : p 4 5 := Classical.byContradiction (fun t => c1663 h _x3 _x2 _x16 t _x25 _x22)
  have h1 : ¬ p 0 1 := fun t => c1058 h _x6 t _x9 _x19 h0 _x26
  have h2 : p 2 6 := Classical.byContradiction (fun t => c935 h _x2 h1 _x13 _x25 _x24 t)
  have h3 : p 1 6 := Classical.byContradiction (fun t => c1337 h _x4 _x3 _x22 _x13 t _x24)
  have h4 : ¬ p 1 2 := fun t => c2088 h _x9 t h2 _x26 h0 _x19
  have h5 : ¬ p 0 5 := fun t => c1176 h _x6 t h0 _x19 _x9 h3
  exact c897 h h5 _x4 _x25 _x13 h4 _x16
theorem c5973 (_x3 : ¬ p 0 3) (_x21 : p 3 6) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 6 := Classical.byContradiction (fun t => c5968 h t _x21 _x26 _x27)
  have h1 : ¬ p 0 2 := fun t => c5954 h t _x21 _x26 _x27
  have h2 : p 3 4 := Classical.byContradiction (fun t => c5946 h t _x21 _x26 _x27)
  have h3 : ¬ p 2 5 := fun t => c5924 h t _x21 _x26 _x27
  have h4 : ¬ p 1 7 := fun t => c5871 h t _x26 _x27
  have h5 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h6 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h7 : p 1 5 := Classical.byContradiction (fun t => c5969 h t _x3 _x21 _x26 _x27)
  have h8 : ¬ p 0 4 := fun t => c1150 h h0 t h2 h5 h7 _x26
  have h9 : ¬ p 3 7 := fun t => c5971 h t h7 _x21 _x26 _x27
  have h10 : p 4 6 := Classical.byContradiction (fun t => c5972 h t h9 h8 _x3 h0 h1 h2 h3 h4 h5 h6 _x26)
  have h11 : ¬ p 0 5 := fun t => c1166 h h0 t h7 h5 h2 h10
  have h12 : p 1 2 := Classical.byContradiction (fun t => c585 h h11 _x3 h9 h4 t h3)
  have h13 : p 2 4 := Classical.byContradiction (fun t => c1713 h h11 _x3 h9 h6 t h3)
  exact c2056 h h7 h12 h13 h2 _x21 _x26
theorem c5974 (_x11 : p 1 5) (_x21 : p 3 6) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 3 := Classical.byContradiction (fun t => c5973 h t _x21 _x26 _x27)
  have h1 : p 0 6 := Classical.byContradiction (fun t => c5968 h t _x21 _x26 _x27)
  have h2 : ¬ p 0 2 := fun t => c5954 h t _x21 _x26 _x27
  have h3 : p 3 4 := Classical.byContradiction (fun t => c5946 h t _x21 _x26 _x27)
  have h4 : ¬ p 2 5 := fun t => c5924 h t _x21 _x26 _x27
  have h5 : ¬ p 1 7 := fun t => c5871 h t _x26 _x27
  have h6 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h7 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h8 : ¬ p 0 7 := fun t => c1434 h t h1 _x21 h6 _x11 _x27
  have h9 : ¬ p 0 4 := fun t => c1150 h h1 t h3 h6 _x11 _x26
  have h10 : ¬ p 1 4 := fun t => c1118 h h1 h0 h3 t _x11 _x26
  have h11 : ¬ p 3 7 := fun t => c5971 h t _x11 _x21 _x26 _x27
  have h12 : p 4 5 := Classical.byContradiction (fun t => c865 h h8 h2 h4 t h10 h5)
  have h13 : p 2 3 := Classical.byContradiction (fun t => c307 h h9 h2 t h11 h5 h10)
  have h14 : ¬ p 0 1 := fun t => c1058 h h1 t h6 h3 h12 _x26
  have h15 : ¬ p 1 6 := fun t => c1122 h h1 h0 h3 h12 _x11 t
  have h16 : ¬ p 4 6 := fun t => c1110 h h1 h0 h6 _x11 h12 t
  have h17 : ¬ p 2 7 := fun t => c1852 h h1 h0 h13 t _x27 _x26
  exact c927 h h2 h14 h15 h16 h7 h17
theorem c5975 (_x21 : p 3 6) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 1 7 := fun t => c5871 h t _x26 _x27
  have h1 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h2 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h3 : ¬ p 2 5 := fun t => c5924 h t _x21 _x26 _x27
  have h4 : p 3 4 := Classical.byContradiction (fun t => c5946 h t _x21 _x26 _x27)
  have h5 : ¬ p 0 2 := fun t => c5954 h t _x21 _x26 _x27
  have h6 : p 0 6 := Classical.byContradiction (fun t => c5968 h t _x21 _x26 _x27)
  have h7 : p 0 3 := Classical.byContradiction (fun t => c5973 h t _x21 _x26 _x27)
  have h8 : ¬ p 1 5 := fun t => c5974 h t _x21 _x26 _x27
  have h9 : p 0 4 := Classical.byContradiction (fun t => c863 h t h5 h3 h8 h0 h2)
  have h10 : ¬ p 0 7 := fun t => c1994 h t h9 h4 _x21 _x26 _x27
  have h11 : p 1 4 := Classical.byContradiction (fun t => c861 h h10 h5 h3 h8 t h2)
  have h12 : ¬ p 4 5 := fun t => c1106 h h6 h7 h1 h11 t _x26
  have h13 : p 1 2 := Classical.byContradiction (fun t => c845 h h10 h5 t h8 h12 h2)
  have h14 : p 2 4 := Classical.byContradiction (fun t => c857 h h10 h5 t h12 h8 h0)
  exact c234 h h6 h9 h14 h13 h1 _x21
theorem c5976 (_x23 : ¬ p 4 5) (_x3 : p 0 3) (_x8 : ¬ p 1 2) (_x22 : ¬ p 3 7) (_x19 : p 3 4) (_x11 : ¬ p 1 5) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h1 : ¬ p 3 6 := fun t => c5975 h t _x26 _x27
  have h2 : ¬ p 1 7 := fun t => c5871 h t _x26 _x27
  have h3 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h4 : p 4 6 := Classical.byContradiction (fun t => c2545 h h2 _x11 _x23 t h1 _x22)
  have h5 : p 0 7 := Classical.byContradiction (fun t => c845 h t h0 _x8 _x11 _x23 h3)
  exact c1970 h h5 _x3 _x19 h4 _x26 _x27
theorem c5977 (_x3 : p 0 3) (_x17 : p 2 6) (_x19 : p 3 4) (_x4 : p 0 4) (_x11 : ¬ p 1 5) (_x6 : p 0 6) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h1 : ¬ p 1 2 := fun t => c238 h _x6 _x4 _x19 h0 t _x17
  have h2 : ¬ p 3 7 := fun t => c1996 h _x6 _x4 _x19 t _x27 _x26
  have h3 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h4 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h5 : p 4 5 := Classical.byContradiction (fun t => c5976 h t _x3 h1 h2 _x19 _x11 _x26 _x27)
  have h6 : ¬ p 0 1 := fun t => c1058 h _x6 t h0 _x19 h5 _x26
  have h7 : ¬ p 1 4 := fun t => c1106 h _x6 _x3 h0 t h5 _x26
  have h8 : ¬ p 2 3 := fun t => c1572 h _x4 _x3 t _x17 _x26 h5
  exact c275 h h4 h6 h7 h3 h2 h8
theorem c5978 (_x19 : p 3 4) (_x16 : ¬ p 2 5) (_x4 : p 0 4) (_x11 : ¬ p 1 5) (_x6 : p 0 6) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 3 6 := fun t => c5975 h t _x26 _x27
  have h1 : ¬ p 1 7 := fun t => c5871 h t _x26 _x27
  have h2 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h3 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h4 : ¬ p 3 7 := fun t => c1996 h _x6 _x4 _x19 t _x27 _x26
  have h5 : p 2 6 := Classical.byContradiction (fun t => c2397 h h1 _x11 _x16 t h0 h4)
  have h6 : ¬ p 0 3 := fun t => c5977 h t h5 _x19 _x4 _x11 _x6 _x26 _x27
  have h7 : p 0 2 := Classical.byContradiction (fun t => c551 h h6 t _x16 _x11 h1 h4)
  have h8 : ¬ p 1 6 := fun t => c198 h _x4 h7 h5 t h2 _x19
  have h9 : ¬ p 3 5 := fun t => c1558 h _x4 h7 h5 _x26 t _x19
  have h10 : p 4 5 := Classical.byContradiction (fun t => c2547 h h8 _x11 t h3 h4 h0)
  have h11 : p 2 7 := Classical.byContradiction (fun t => c2399 h h8 _x11 _x16 t h4 h0)
  have h12 : p 4 6 := Classical.byContradiction (fun t => c2543 h h8 _x11 h9 h4 h3 t)
  exact c1918 h _x6 h7 h11 _x27 h10 h12
theorem c5979 (_x2 : p 0 2) (_x5 : p 0 5) (_x16 : ¬ p 2 5) (_x4 : p 0 4) (_x11 : ¬ p 1 5) (_x6 : p 0 6) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 1 7 := fun t => c5871 h t _x26 _x27
  have h1 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h2 : ¬ p 3 4 := fun t => c5978 h t _x16 _x4 _x11 _x6 _x26 _x27
  have h3 : p 2 3 := Classical.byContradiction (fun t => c2269 h h0 _x11 _x16 t h2 h1)
  have h4 : ¬ p 3 6 := fun t => c5975 h t _x26 _x27
  have h5 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h6 : ¬ p 3 7 := fun t => c1828 h _x6 _x2 h3 t _x27 _x26
  have h7 : ¬ p 1 6 := fun t => c424 h _x5 _x2 h3 h5 t _x26
  have h8 : p 2 4 := Classical.byContradiction (fun t => c2271 h h0 _x11 _x16 t h2 h6)
  have h9 : p 2 7 := Classical.byContradiction (fun t => c2399 h h7 _x11 _x16 t h6 h4)
  exact c1924 h _x6 _x4 h8 h9 _x27 _x26
theorem c5980 (_x3 : ¬ p 0 3) (_x16 : ¬ p 2 5) (_x4 : p 0 4) (_x11 : ¬ p 1 5) (_x6 : p 0 6) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 3 4 := fun t => c5978 h t _x16 _x4 _x11 _x6 _x26 _x27
  have h1 : ¬ p 3 6 := fun t => c5975 h t _x26 _x27
  have h2 : ¬ p 1 7 := fun t => c5871 h t _x26 _x27
  have h3 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h4 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h5 : p 0 5 := Classical.byContradiction (fun t => c1243 h t _x3 h0 h4 h2 _x11)
  have h6 : ¬ p 0 2 := fun t => c5979 h t h5 _x16 _x4 _x11 _x6 _x26 _x27
  have h7 : p 1 6 := Classical.byContradiction (fun t => c431 h _x3 h6 _x16 _x11 t h1)
  have h8 : p 3 7 := Classical.byContradiction (fun t => c551 h _x3 h6 _x16 _x11 h2 t)
  exact c1428 h _x6 h5 _x27 h8 h3 h7
theorem c5981 (_x22 : p 3 7) (_x16 : ¬ p 2 5) (_x4 : p 0 4) (_x11 : ¬ p 1 5) (_x6 : p 0 6) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 1 7 := fun t => c5871 h t _x26 _x27
  have h1 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h2 : ¬ p 3 4 := fun t => c5978 h t _x16 _x4 _x11 _x6 _x26 _x27
  have h3 : p 2 3 := Classical.byContradiction (fun t => c2269 h h0 _x11 _x16 t h2 h1)
  have h4 : p 0 3 := Classical.byContradiction (fun t => c5980 h t _x16 _x4 _x11 _x6 _x26 _x27)
  have h5 : ¬ p 2 7 := fun t => c1852 h _x6 h4 h3 t _x27 _x26
  have h6 : ¬ p 0 2 := fun t => c5541 h h4 t
  have h7 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h8 : ¬ p 0 1 := fun t => c1372 h _x6 t h7 _x22 _x27 _x26
  have h9 : ¬ p 4 6 := fun t => c1992 h _x4 h4 _x22 _x27 _x26 t
  have h10 : p 4 5 := Classical.byContradiction (fun t => c835 h h6 h8 h0 h1 t _x16)
  have h11 : p 1 6 := Classical.byContradiction (fun t => c2471 h t _x11 _x16 h5 h1 h9)
  exact c1116 h _x4 h4 h7 h11 _x26 h10
theorem c5982 (_x16 : ¬ p 2 5) (_x4 : p 0 4) (_x11 : ¬ p 1 5) (_x6 : p 0 6) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 3 6 := fun t => c5975 h t _x26 _x27
  have h1 : ¬ p 1 7 := fun t => c5871 h t _x26 _x27
  have h2 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h3 : ¬ p 3 4 := fun t => c5978 h t _x16 _x4 _x11 _x6 _x26 _x27
  have h4 : p 2 3 := Classical.byContradiction (fun t => c2269 h h1 _x11 _x16 t h3 h2)
  have h5 : p 0 3 := Classical.byContradiction (fun t => c5980 h t _x16 _x4 _x11 _x6 _x26 _x27)
  have h6 : ¬ p 2 7 := fun t => c1852 h _x6 h5 h4 t _x27 _x26
  have h7 : ¬ p 3 7 := fun t => c5981 h t _x16 _x4 _x11 _x6 _x26 _x27
  have h8 : p 2 6 := Classical.byContradiction (fun t => c2397 h h1 _x11 _x16 t h0 h7)
  have h9 : p 1 6 := Classical.byContradiction (fun t => c2399 h t _x11 _x16 h6 h7 h0)
  have h10 : p 1 4 := Classical.byContradiction (fun t => c2259 h _x11 t h3 h7 h6 _x16)
  exact c220 h _x4 h5 h4 h8 h9 h10
theorem c5983 (_x12 : p 1 6) (_x8 : ¬ p 1 2) (_x3 : p 0 3) (_x4 : p 0 4) (_x11 : ¬ p 1 5) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h1 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h2 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h3 : ¬ p 0 7 := fun t => c1394 h t _x3 h1 _x12 _x26 _x27
  have h4 : ¬ p 4 5 := fun t => c1116 h _x4 _x3 h1 _x12 _x26 t
  exact c845 h h3 h0 _x8 _x11 h4 h2
theorem c5984 (_x22 : ¬ p 3 7) (_x3 : p 0 3) (_x4 : p 0 4) (_x11 : ¬ p 1 5) (_x6 : p 0 6) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h1 : p 2 5 := Classical.byContradiction (fun t => c5982 h t _x4 _x11 _x6 _x26 _x27)
  have h2 : ¬ p 1 2 := fun t => c446 h _x6 _x3 h0 t h1 _x26
  have h3 : ¬ p 1 6 := fun t => c5983 h t h2 _x3 _x4 _x11 _x26 _x27
  have h4 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h5 : ¬ p 3 6 := fun t => c5975 h t _x26 _x27
  have h6 : ¬ p 1 7 := fun t => c5871 h t _x26 _x27
  have h7 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h8 : p 4 5 := Classical.byContradiction (fun t => c2547 h h3 _x11 t h7 _x22 h5)
  have h9 : p 0 7 := Classical.byContradiction (fun t => c625 h t h4 h2 h3 h5 _x22)
  have h10 : p 2 4 := Classical.byContradiction (fun t => c2287 h h3 h2 t h7 _x22 h5)
  have h11 : ¬ p 1 4 := fun t => c1106 h _x6 _x3 h0 t h8 _x26
  have h12 : ¬ p 2 7 := fun t => c1924 h _x6 _x4 h10 t _x27 _x26
  have h13 : ¬ p 2 3 := fun t => c1562 h _x6 _x3 t h10 h8 _x26
  have h14 : ¬ p 4 6 := fun t => c1962 h h9 _x6 t h10 h1 _x27
  exact c2335 h h6 h11 h14 h5 h13 h12
theorem c5985 (_x3 : p 0 3) (_x4 : p 0 4) (_x11 : ¬ p 1 5) (_x6 : p 0 6) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 2 5 := Classical.byContradiction (fun t => c5982 h t _x4 _x11 _x6 _x26 _x27)
  have h1 : ¬ p 3 6 := fun t => c5975 h t _x26 _x27
  have h2 : ¬ p 1 7 := fun t => c5871 h t _x26 _x27
  have h3 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h4 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h5 : ¬ p 1 2 := fun t => c446 h _x6 _x3 h3 t h0 _x26
  have h6 : p 3 7 := Classical.byContradiction (fun t => c5984 h t _x3 _x4 _x11 _x6 _x26 _x27)
  have h7 : ¬ p 2 6 := fun t => c1868 h _x6 _x3 h6 _x27 h0 t
  have h8 : ¬ p 3 4 := fun t => c1996 h _x6 _x4 t h6 _x27 _x26
  exact c2289 h h2 h5 h7 h1 h8 h4
theorem c5986 (_x22 : p 3 7) (_x8 : ¬ p 1 2) (_x3 : ¬ p 0 3) (_x4 : p 0 4) (_x6 : p 0 6) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 3 6 := fun t => c5975 h t _x26 _x27
  have h1 : ¬ p 1 7 := fun t => c5871 h t _x26 _x27
  have h2 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h3 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h4 : ¬ p 0 1 := fun t => c1372 h _x6 t h2 _x22 _x27 _x26
  have h5 : ¬ p 3 4 := fun t => c1996 h _x6 _x4 t _x22 _x27 _x26
  have h6 : p 4 6 := Classical.byContradiction (fun t => c1319 h _x3 h4 h1 h3 t h0)
  have h7 : p 0 2 := Classical.byContradiction (fun t => c299 h _x3 t _x8 h1 h3 h5)
  have h8 : p 2 7 := Classical.byContradiction (fun t => c251 h _x3 h4 _x8 t h3 h5)
  exact c1920 h _x4 h7 h8 _x27 _x26 h6
theorem c5987 (_x18 : p 2 7) (_x2 : p 0 2) (_x17 : p 2 6) (_x22 : ¬ p 3 7) (_x4 : p 0 4) (_x11 : ¬ p 1 5) (_x6 : p 0 6) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 3 6 := fun t => c5975 h t _x26 _x27
  have h1 : ¬ p 1 7 := fun t => c5871 h t _x26 _x27
  have h2 : ¬ p 4 6 := fun t => c1920 h _x4 _x2 _x18 _x27 _x26 t
  have h3 : ¬ p 4 5 := fun t => c1928 h _x6 _x4 t _x27 _x18 _x17
  exact c2545 h h1 _x11 h3 h2 h0 _x22
theorem c5988 (_x19 : ¬ p 3 4) (_x8 : ¬ p 1 2) (_x4 : p 0 4) (_x11 : ¬ p 1 5) (_x6 : p 0 6) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 3 := fun t => c5985 h t _x4 _x11 _x6 _x26 _x27
  have h1 : ¬ p 3 7 := fun t => c5986 h t _x8 h0 _x4 _x6 _x26 _x27
  have h2 : p 2 5 := Classical.byContradiction (fun t => c5982 h t _x4 _x11 _x6 _x26 _x27)
  have h3 : ¬ p 3 6 := fun t => c5975 h t _x26 _x27
  have h4 : ¬ p 1 7 := fun t => c5871 h t _x26 _x27
  have h5 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h6 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h7 : p 2 6 := Classical.byContradiction (fun t => c2289 h h4 _x8 t h3 _x19 h6)
  have h8 : p 0 2 := Classical.byContradiction (fun t => c299 h h0 t _x8 h4 h6 _x19)
  have h9 : ¬ p 2 7 := fun t => c5987 h t h8 h7 h1 _x4 _x11 _x6 _x26 _x27
  have h10 : p 1 6 := Classical.byContradiction (fun t => c2301 h t _x8 h9 h6 _x19 h3)
  have h11 : p 3 5 := Classical.byContradiction (fun t => c2201 h _x11 _x8 h9 h6 _x19 t)
  exact c434 h _x6 h8 h2 h11 h5 h10
theorem c5989 (_x8 : ¬ p 1 2) (_x4 : p 0 4) (_x11 : ¬ p 1 5) (_x6 : p 0 6) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 3 := fun t => c5985 h t _x4 _x11 _x6 _x26 _x27
  have h1 : p 2 5 := Classical.byContradiction (fun t => c5982 h t _x4 _x11 _x6 _x26 _x27)
  have h2 : ¬ p 3 6 := fun t => c5975 h t _x26 _x27
  have h3 : ¬ p 1 7 := fun t => c5871 h t _x26 _x27
  have h4 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h5 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h6 : ¬ p 3 7 := fun t => c5986 h t _x8 h0 _x4 _x6 _x26 _x27
  have h7 : p 3 4 := Classical.byContradiction (fun t => c5988 h t _x8 _x4 _x11 _x6 _x26 _x27)
  have h8 : ¬ p 2 3 := fun t => c1606 h _x6 _x4 h7 t h1 _x26
  have h9 : p 4 5 := Classical.byContradiction (fun t => c2169 h _x11 _x8 h8 h6 h5 t)
  have h10 : p 4 6 := Classical.byContradiction (fun t => c2281 h h3 _x8 h8 h2 t h5)
  have h11 : ¬ p 0 1 := fun t => c1058 h _x6 t h4 h7 h9 _x26
  have h12 : p 2 4 := Classical.byContradiction (fun t => c247 h h0 h11 _x8 t h5 h6)
  have h13 : ¬ p 2 7 := fun t => c1924 h _x6 _x4 h12 t _x27 _x26
  have h14 : ¬ p 1 6 := fun t => c2102 h t h4 h7 h12 h1 _x26
  have h15 : ¬ p 0 7 := fun t => c1962 h t _x6 h10 h12 h1 _x27
  exact c653 h h15 h0 h2 h14 _x8 h13
theorem c5990 (_x18 : ¬ p 2 7) (_x19 : ¬ p 3 4) (_x4 : p 0 4) (_x11 : ¬ p 1 5) (_x6 : p 0 6) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 2 5 := Classical.byContradiction (fun t => c5982 h t _x4 _x11 _x6 _x26 _x27)
  have h1 : p 1 2 := Classical.byContradiction (fun t => c5989 h t _x4 _x11 _x6 _x26 _x27)
  have h2 : ¬ p 1 4 := fun t => c758 h _x6 _x4 t h1 h0 _x26
  have h3 : ¬ p 0 3 := fun t => c5985 h t _x4 _x11 _x6 _x26 _x27
  have h4 : ¬ p 3 6 := fun t => c5975 h t _x26 _x27
  have h5 : ¬ p 1 7 := fun t => c5871 h t _x26 _x27
  have h6 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h7 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h8 : p 0 2 := Classical.byContradiction (fun t => c319 h h3 t _x18 h5 h2 _x19)
  have h9 : p 2 6 := Classical.byContradiction (fun t => c2329 h h5 h2 _x19 h4 t _x18)
  have h10 : ¬ p 3 5 := fun t => c410 h _x6 h8 h1 h6 t _x26
  have h11 : p 4 6 := Classical.byContradiction (fun t => c2541 h h5 _x11 h10 h4 t h7)
  have h12 : p 0 7 := Classical.byContradiction (fun t => c1245 h t h3 h10 _x11 h2 h7)
  exact c1930 h h12 _x4 h11 h9 h0 _x27
theorem c5991 (_x5 : p 0 5) (_x4 : p 0 4) (_x11 : ¬ p 1 5) (_x6 : p 0 6) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 1 2 := Classical.byContradiction (fun t => c5989 h t _x4 _x11 _x6 _x26 _x27)
  have h1 : ¬ p 0 3 := fun t => c5985 h t _x4 _x11 _x6 _x26 _x27
  have h2 : p 2 5 := Classical.byContradiction (fun t => c5982 h t _x4 _x11 _x6 _x26 _x27)
  have h3 : ¬ p 3 6 := fun t => c5975 h t _x26 _x27
  have h4 : ¬ p 1 7 := fun t => c5871 h t _x26 _x27
  have h5 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h6 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h7 : ¬ p 3 4 := fun t => c118 h _x5 _x4 t h5 h0 h2
  have h8 : p 2 7 := Classical.byContradiction (fun t => c5990 h t h7 _x4 _x11 _x6 _x26 _x27)
  have h9 : ¬ p 0 1 := fun t => c988 h _x6 t h0 h8 _x27 _x26
  have h10 : ¬ p 1 6 := fun t => c1044 h _x6 _x5 _x27 h8 h0 t
  have h11 : p 4 6 := Classical.byContradiction (fun t => c1319 h h1 h9 h4 h6 t h3)
  have h12 : p 0 7 := Classical.byContradiction (fun t => c1305 h t h9 h10 h3 h7 h6)
  exact c5663 h h11 h3 h1 h10 h12 h8 _x4 _x11 _x26 _x27
theorem c5992 (_x4 : p 0 4) (_x11 : ¬ p 1 5) (_x6 : p 0 6) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 1 7 := fun t => c5871 h t _x26 _x27
  have h1 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h2 : p 2 5 := Classical.byContradiction (fun t => c5982 h t _x4 _x11 _x6 _x26 _x27)
  have h3 : ¬ p 0 3 := fun t => c5985 h t _x4 _x11 _x6 _x26 _x27
  have h4 : p 1 2 := Classical.byContradiction (fun t => c5989 h t _x4 _x11 _x6 _x26 _x27)
  have h5 : ¬ p 1 4 := fun t => c758 h _x6 _x4 t h4 h2 _x26
  have h6 : ¬ p 0 5 := fun t => c5991 h t _x4 _x11 _x6 _x26 _x27
  have h7 : p 3 4 := Classical.byContradiction (fun t => c1243 h h6 h3 t h1 h0 _x11)
  have h8 : p 3 7 := Classical.byContradiction (fun t => c1257 h h6 h3 t h1 h5 _x11)
  exact c1996 h _x6 _x4 h7 h8 _x27 _x26
theorem c5993 (_x24 : ¬ p 4 6) (_x16 : p 2 5) (_x2 : ¬ p 0 2) (_x7 : ¬ p 0 7) (_x3 : ¬ p 0 3) (_x6 : p 0 6) (_x21 : ¬ p 3 6) (_x13 : ¬ p 1 7) (_x9 : p 1 3) (_x25 : ¬ p 4 7) (_x26 : p 5 6) : False := by
  have h0 : p 0 1 := Classical.byContradiction (fun t => c1319 h _x3 t _x13 _x25 _x24 _x21)
  have h1 : p 2 3 := Classical.byContradiction (fun t => c1753 h _x7 _x2 t _x21 _x24 _x25)
  exact c374 h _x6 h0 _x9 h1 _x16 _x26
theorem c5994 (_x8 : p 1 2) (_x7 : ¬ p 0 7) (_x3 : ¬ p 0 3) (_x4 : ¬ p 0 4) (_x11 : ¬ p 1 5) (_x6 : p 0 6) (_x21 : ¬ p 3 6) (_x13 : ¬ p 1 7) (_x9 : p 1 3) (_x25 : ¬ p 4 7) (_x26 : p 5 6) : False := by
  have h0 : p 3 5 := Classical.byContradiction (fun t => c1247 h _x4 _x3 t _x11 _x13 _x25)
  have h1 : ¬ p 0 2 := fun t => c410 h _x6 t _x8 _x9 h0 _x26
  have h2 : p 2 5 := Classical.byContradiction (fun t => c863 h _x4 h1 t _x11 _x13 _x25)
  have h3 : p 4 6 := Classical.byContradiction (fun t => c5993 h t h2 h1 _x7 _x3 _x6 _x21 _x13 _x9 _x25 _x26)
  have h4 : ¬ p 3 4 := fun t => c2076 h _x9 _x8 h2 _x26 h3 t
  have h5 : p 0 5 := Classical.byContradiction (fun t => c1243 h t _x3 h4 _x25 _x13 _x11)
  have h6 : p 2 6 := Classical.byContradiction (fun t => c1761 h _x7 h1 t _x21 h4 _x25)
  exact c478 h _x6 h5 h0 _x9 _x8 h6
theorem c5995 (_x3 : ¬ p 0 3) (_x11 : ¬ p 1 5) (_x6 : p 0 6) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 4 := fun t => c5992 h t _x11 _x6 _x26 _x27
  have h1 : ¬ p 3 6 := fun t => c5975 h t _x26 _x27
  have h2 : ¬ p 1 7 := fun t => c5871 h t _x26 _x27
  have h3 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h4 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h5 : p 1 6 := Classical.byContradiction (fun t => c1331 h h0 _x3 h1 t h2 h4)
  have h6 : p 3 5 := Classical.byContradiction (fun t => c1247 h h0 _x3 t _x11 h2 h4)
  have h7 : ¬ p 0 7 := fun t => c1430 h t _x6 h5 h3 h6 _x27
  have h8 : ¬ p 1 2 := fun t => c5994 h t h7 _x3 h0 _x11 _x6 h1 h2 h3 h4 _x26
  have h9 : p 2 3 := Classical.byContradiction (fun t => c335 h h0 _x3 t h8 h2 h4)
  have h10 : p 2 6 := Classical.byContradiction (fun t => c655 h h7 _x3 h1 t h8 h2)
  have h11 : ¬ p 2 7 := fun t => c2380 h h5 h3 h9 t _x27 _x26
  have h12 : p 4 5 := Classical.byContradiction (fun t => c893 h h7 h0 t _x11 h8 h11)
  have h13 : p 0 5 := Classical.byContradiction (fun t => c899 h t h0 h4 h11 h8 _x11)
  have h14 : ¬ p 1 4 := fun t => c2100 h t h3 h9 h10 _x26 h12
  have h15 : ¬ p 3 7 := fun t => c1428 h _x6 h13 _x27 t h3 h5
  have h16 : ¬ p 0 2 := fun t => c424 h h13 t h9 h3 h5 _x26
  exact c295 h _x3 h16 h8 h14 h4 h15
theorem c5996 (_x7 : ¬ p 0 7) (_x11 : ¬ p 1 5) (_x6 : p 0 6) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h1 : p 0 3 := Classical.byContradiction (fun t => c5995 h t _x11 _x6 _x26 _x27)
  have h2 : ¬ p 1 7 := fun t => c5871 h t _x26 _x27
  have h3 : ¬ p 0 4 := fun t => c5992 h t _x11 _x6 _x26 _x27
  have h4 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h5 : ¬ p 0 2 := fun t => c5541 h h1 t
  have h6 : p 2 5 := Classical.byContradiction (fun t => c863 h h3 h5 t _x11 h2 h4)
  have h7 : ¬ p 1 2 := fun t => c446 h _x6 h1 h0 t h6 _x26
  have h8 : ¬ p 3 6 := fun t => c5975 h t _x26 _x27
  have h9 : p 4 5 := Classical.byContradiction (fun t => c845 h _x7 h5 h7 _x11 t h4)
  have h10 : ¬ p 1 4 := fun t => c1106 h _x6 h1 h0 t h9 _x26
  have h11 : ¬ p 3 7 := fun t => c5698 h _x6 t h10 h6 h9 h2 _x7 h1 _x27
  have h12 : p 1 6 := Classical.byContradiction (fun t => c1341 h _x7 h3 h10 t h8 h11)
  have h13 : p 2 6 := Classical.byContradiction (fun t => c1763 h h3 h5 t h8 h11 h4)
  have h14 : p 3 4 := Classical.byContradiction (fun t => c297 h h3 h5 h7 h2 h11 t)
  exact c2106 h h12 h0 h14 h9 h6 h13
theorem c5997 (_x11 : ¬ p 1 5) (_x6 : p 0 6) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 3 6 := fun t => c5975 h t _x26 _x27
  have h1 : ¬ p 1 7 := fun t => c5871 h t _x26 _x27
  have h2 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h3 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h4 : ¬ p 0 4 := fun t => c5992 h t _x11 _x6 _x26 _x27
  have h5 : p 0 3 := Classical.byContradiction (fun t => c5995 h t _x11 _x6 _x26 _x27)
  have h6 : ¬ p 0 2 := fun t => c5541 h h5 t
  have h7 : p 2 5 := Classical.byContradiction (fun t => c863 h h4 h6 t _x11 h1 h3)
  have h8 : ¬ p 1 2 := fun t => c446 h _x6 h5 h2 t h7 _x26
  have h9 : p 0 7 := Classical.byContradiction (fun t => c5996 h t _x11 _x6 _x26 _x27)
  have h10 : ¬ p 1 6 := fun t => c1394 h h9 h5 h2 t _x26 _x27
  have h11 : p 2 6 := Classical.byContradiction (fun t => c947 h h4 h6 t h10 h1 h3)
  have h12 : p 3 4 := Classical.byContradiction (fun t => c177 h h4 h6 h8 h10 h0 t)
  have h13 : ¬ p 3 7 := fun t => c1868 h _x6 h5 t _x27 h7 h11
  have h14 : p 4 5 := Classical.byContradiction (fun t => c5976 h t h5 h8 h13 h12 _x11 _x26 _x27)
  exact c1578 h _x6 h5 h12 h14 h7 h11
theorem c5998 (_x7 : p 0 7) (_x8 : ¬ p 1 2) (_x3 : p 0 3) (_x4 : ¬ p 0 4) (_x6 : p 0 6) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h1 : p 1 5 := Classical.byContradiction (fun t => c5997 h t _x6 _x26 _x27)
  have h2 : ¬ p 3 6 := fun t => c5975 h t _x26 _x27
  have h3 : ¬ p 1 7 := fun t => c5871 h t _x26 _x27
  have h4 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h5 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h6 : ¬ p 1 6 := fun t => c1394 h _x7 _x3 h4 t _x26 _x27
  have h7 : ¬ p 3 7 := fun t => c1438 h _x7 _x6 _x26 h1 h4 t
  have h8 : p 2 6 := Classical.byContradiction (fun t => c947 h _x4 h0 t h6 h3 h5)
  have h9 : p 3 4 := Classical.byContradiction (fun t => c177 h _x4 h0 _x8 h6 h2 t)
  have h10 : p 2 4 := Classical.byContradiction (fun t => c2287 h h6 _x8 t h5 h7 h2)
  exact c2104 h h1 h4 h9 h10 h8 _x26
theorem c5999 (_x12 : ¬ p 1 6) (_x7 : ¬ p 0 7) (_x8 : ¬ p 1 2) (_x3 : p 0 3) (_x4 : ¬ p 0 4) (_x11 : p 1 5) (_x6 : p 0 6) (_x21 : ¬ p 3 6) (_x13 : ¬ p 1 7) (_x9 : p 1 3) (_x25 : ¬ p 4 7) (_x26 : p 5 6) : False := by
  have h0 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h1 : p 3 4 := Classical.byContradiction (fun t => c1345 h _x7 _x4 t _x21 _x12 _x13)
  have h2 : p 2 6 := Classical.byContradiction (fun t => c947 h _x4 h0 t _x12 _x13 _x25)
  have h3 : p 2 3 := Classical.byContradiction (fun t => c629 h _x7 h0 t _x21 _x12 _x13)
  have h4 : ¬ p 1 4 := fun t => c1118 h _x6 _x3 h1 t _x11 _x26
  have h5 : ¬ p 2 5 := fun t => c450 h _x6 _x3 _x9 _x11 t h2
  have h6 : ¬ p 0 5 := fun t => c472 h _x6 t _x11 _x9 h3 h2
  exact c905 h _x7 h6 h5 _x8 h4 _x25
theorem c6000 (_x8 : ¬ p 1 2) (_x3 : p 0 3) (_x4 : ¬ p 0 4) (_x6 : p 0 6) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h1 : p 1 5 := Classical.byContradiction (fun t => c5997 h t _x6 _x26 _x27)
  have h2 : ¬ p 3 6 := fun t => c5975 h t _x26 _x27
  have h3 : ¬ p 1 7 := fun t => c5871 h t _x26 _x27
  have h4 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h5 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h6 : ¬ p 0 7 := fun t => c5998 h t _x8 _x3 _x4 _x6 _x26 _x27
  have h7 : p 1 6 := Classical.byContradiction (fun t => c5999 h t h6 _x8 _x3 _x4 h1 _x6 h2 h3 h4 h5 _x26)
  have h8 : ¬ p 3 7 := fun t => c1412 h _x6 _x3 t _x27 h1 h7
  have h9 : p 2 6 := Classical.byContradiction (fun t => c1763 h _x4 h0 t h2 h8 h5)
  have h10 : p 3 4 := Classical.byContradiction (fun t => c297 h _x4 h0 _x8 h3 h8 t)
  have h11 : ¬ p 2 5 := fun t => c450 h _x6 _x3 h4 h1 t h9
  have h12 : ¬ p 4 5 := fun t => c1122 h _x6 _x3 h10 t h1 h7
  exact c895 h h6 _x4 h12 h11 _x8 h3
theorem c6001 (_x7 : ¬ p 0 7) (_x3 : p 0 3) (_x4 : ¬ p 0 4) (_x6 : p 0 6) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h1 : p 1 2 := Classical.byContradiction (fun t => c6000 h t _x3 _x4 _x6 _x26 _x27)
  have h2 : ¬ p 2 5 := fun t => c446 h _x6 _x3 h0 h1 t _x26
  have h3 : p 1 5 := Classical.byContradiction (fun t => c5997 h t _x6 _x26 _x27)
  have h4 : ¬ p 2 3 := fun t => c454 h _x6 _x3 t h1 h3 _x26
  have h5 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h6 : ¬ p 3 6 := fun t => c5975 h t _x26 _x27
  have h7 : ¬ p 1 7 := fun t => c5871 h t _x26 _x27
  have h8 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h9 : p 4 6 := Classical.byContradiction (fun t => c1753 h _x7 h5 h4 h6 t h8)
  have h10 : p 1 6 := Classical.byContradiction (fun t => c629 h _x7 h5 h4 h6 t h7)
  have h11 : ¬ p 4 5 := fun t => c1110 h _x6 _x3 h0 h3 t h9
  have h12 : ¬ p 3 7 := fun t => c1412 h _x6 _x3 t _x27 h3 h10
  exact c1733 h _x7 _x4 h11 h2 h4 h12
theorem c6002 (_x3 : p 0 3) (_x4 : ¬ p 0 4) (_x6 : p 0 6) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 1 5 := Classical.byContradiction (fun t => c5997 h t _x6 _x26 _x27)
  have h1 : ¬ p 1 7 := fun t => c5871 h t _x26 _x27
  have h2 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h3 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h4 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h5 : p 1 2 := Classical.byContradiction (fun t => c6000 h t _x3 _x4 _x6 _x26 _x27)
  have h6 : p 0 7 := Classical.byContradiction (fun t => c6001 h t _x3 _x4 _x6 _x26 _x27)
  have h7 : ¬ p 1 6 := fun t => c1394 h h6 _x3 h2 t _x26 _x27
  have h8 : ¬ p 2 6 := fun t => c1050 h h6 _x6 t h5 h0 _x27
  exact c947 h _x4 h4 h8 h7 h1 h3
theorem c6003 (_x2 : ¬ p 0 2) (_x7 : p 0 7) (_x4 : ¬ p 0 4) (_x6 : p 0 6) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h1 : p 1 5 := Classical.byContradiction (fun t => c5997 h t _x6 _x26 _x27)
  have h2 : ¬ p 3 7 := fun t => c1438 h _x7 _x6 _x26 h1 h0 t
  have h3 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h4 : ¬ p 1 7 := fun t => c5871 h t _x26 _x27
  have h5 : ¬ p 3 6 := fun t => c5975 h t _x26 _x27
  have h6 : ¬ p 0 3 := fun t => c6002 h t _x4 _x6 _x26 _x27
  have h7 : p 1 6 := Classical.byContradiction (fun t => c1331 h _x4 h6 h5 t h4 h3)
  have h8 : ¬ p 3 5 := fun t => c1430 h _x7 _x6 h7 h0 t _x27
  have h9 : p 2 6 := Classical.byContradiction (fun t => c1763 h _x4 _x2 t h5 h2 h3)
  have h10 : p 2 5 := Classical.byContradiction (fun t => c1659 h _x4 _x2 t h8 h2 h3)
  have h11 : ¬ p 1 2 := fun t => c1050 h _x7 _x6 h9 t h1 _x27
  have h12 : ¬ p 0 1 := fun t => c994 h _x7 t h7 h9 h10 _x27
  have h13 : p 2 3 := Classical.byContradiction (fun t => c335 h _x4 h6 t h11 h4 h3)
  have h14 : p 3 4 := Classical.byContradiction (fun t => c299 h h6 _x2 h11 h4 h3 t)
  have h15 : p 4 6 := Classical.byContradiction (fun t => c1319 h h6 h12 h4 h3 t h5)
  exact c2150 h h7 h1 h10 h13 h14 h15
theorem c6004 (_x7 : p 0 7) (_x4 : ¬ p 0 4) (_x6 : p 0 6) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h1 : ¬ p 1 7 := fun t => c5871 h t _x26 _x27
  have h2 : ¬ p 3 6 := fun t => c5975 h t _x26 _x27
  have h3 : ¬ p 0 3 := fun t => c6002 h t _x4 _x6 _x26 _x27
  have h4 : p 1 6 := Classical.byContradiction (fun t => c1331 h _x4 h3 h2 t h1 h0)
  have h5 : p 1 5 := Classical.byContradiction (fun t => c5997 h t _x6 _x26 _x27)
  have h6 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h7 : p 0 2 := Classical.byContradiction (fun t => c6003 h t _x7 _x4 _x6 _x26 _x27)
  have h8 : ¬ p 1 2 := fun t => c1010 h _x7 h7 t h4 _x26 _x27
  have h9 : ¬ p 2 3 := fun t => c422 h _x6 h7 t h6 h5 _x26
  exact c335 h _x4 h3 h9 h8 h1 h0
theorem c6005 (_x2 : p 0 2) (_x4 : ¬ p 0 4) (_x6 : p 0 6) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 7 := fun t => c6004 h t _x4 _x6 _x26 _x27
  have h1 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h2 : ¬ p 1 7 := fun t => c5871 h t _x26 _x27
  have h3 : ¬ p 3 6 := fun t => c5975 h t _x26 _x27
  have h4 : ¬ p 0 3 := fun t => c6002 h t _x4 _x6 _x26 _x27
  have h5 : p 1 6 := Classical.byContradiction (fun t => c1331 h _x4 h4 h3 t h2 h1)
  have h6 : p 1 5 := Classical.byContradiction (fun t => c5997 h t _x6 _x26 _x27)
  have h7 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h8 : ¬ p 2 3 := fun t => c422 h _x6 _x2 t h7 h6 _x26
  have h9 : ¬ p 2 7 := fun t => c1028 h _x6 _x2 t _x27 h6 h5
  have h10 : p 1 2 := Classical.byContradiction (fun t => c335 h _x4 h4 h8 t h2 h1)
  have h11 : p 1 4 := Classical.byContradiction (fun t => c339 h _x4 h4 h8 h9 h2 t)
  have h12 : p 4 6 := Classical.byContradiction (fun t => c1807 h h0 _x4 t h3 h8 h9)
  have h13 : ¬ p 3 5 := fun t => c410 h _x6 _x2 h10 h7 t _x26
  have h14 : ¬ p 2 4 := fun t => c734 h _x6 _x2 t h11 h6 _x26
  have h15 : ¬ p 0 5 := fun t => c724 h t _x2 h10 h11 h12 _x26
  exact c1745 h h0 h15 h13 h8 h14 h1
theorem c6006 (_x20 : ¬ p 3 5) (_x14 : ¬ p 2 3) (_x8 : p 1 2) (_x4 : ¬ p 0 4) (_x6 : p 0 6) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h1 : ¬ p 0 7 := fun t => c6004 h t _x4 _x6 _x26 _x27
  have h2 : ¬ p 3 6 := fun t => c5975 h t _x26 _x27
  have h3 : ¬ p 0 2 := fun t => c6005 h t _x4 _x6 _x26 _x27
  have h4 : p 4 6 := Classical.byContradiction (fun t => c1753 h h1 h3 _x14 h2 t h0)
  have h5 : ¬ p 1 7 := fun t => c5871 h t _x26 _x27
  have h6 : ¬ p 0 3 := fun t => c6002 h t _x4 _x6 _x26 _x27
  have h7 : p 1 6 := Classical.byContradiction (fun t => c1331 h _x4 h6 h2 t h5 h0)
  have h8 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h9 : p 4 5 := Classical.byContradiction (fun t => c1637 h h1 h3 _x14 _x20 t h0)
  have h10 : ¬ p 3 7 := fun t => c2518 h h7 h8 t _x27 h9 h4
  have h11 : ¬ p 2 7 := fun t => c2446 h h7 _x8 t _x27 h9 h4
  have h12 : p 1 4 := Classical.byContradiction (fun t => c307 h _x4 h3 _x14 h10 h5 t)
  have h13 : p 2 5 := Classical.byContradiction (fun t => c1659 h _x4 h3 t _x20 h10 h0)
  have h14 : p 0 5 := Classical.byContradiction (fun t => c1737 h t _x4 h0 h11 _x14 _x20)
  exact c786 h _x6 h14 h13 _x8 h12 h4
theorem c6007 (_x14 : ¬ p 2 3) (_x8 : p 1 2) (_x4 : ¬ p 0 4) (_x6 : p 0 6) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 2 := fun t => c6005 h t _x4 _x6 _x26 _x27
  have h1 : ¬ p 0 7 := fun t => c6004 h t _x4 _x6 _x26 _x27
  have h2 : ¬ p 0 3 := fun t => c6002 h t _x4 _x6 _x26 _x27
  have h3 : p 1 5 := Classical.byContradiction (fun t => c5997 h t _x6 _x26 _x27)
  have h4 : ¬ p 3 6 := fun t => c5975 h t _x26 _x27
  have h5 : ¬ p 1 7 := fun t => c5871 h t _x26 _x27
  have h6 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h7 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h8 : p 4 6 := Classical.byContradiction (fun t => c1753 h h1 h0 _x14 h4 t h7)
  have h9 : p 3 5 := Classical.byContradiction (fun t => c6006 h t _x14 _x8 _x4 _x6 _x26 _x27)
  have h10 : ¬ p 2 4 := fun t => c2064 h h6 _x8 t h8 _x26 h9
  have h11 : p 2 6 := Classical.byContradiction (fun t => c1785 h h1 h2 h4 t h10 h7)
  have h12 : p 1 4 := Classical.byContradiction (fun t => c337 h h1 h2 _x14 h10 t h5)
  have h13 : p 0 1 := Classical.byContradiction (fun t => c285 h h2 t h5 h7 h10 _x14)
  have h14 : ¬ p 3 4 := fun t => c2082 h h3 _x8 h11 h8 t h9
  have h15 : ¬ p 2 5 := fun t => c2112 h h12 h6 h9 t h11 h8
  exact c5940 h h13 h1 h8 h0 _x6 h14 h15 _x26 _x27
theorem c6008 (_x8 : p 1 2) (_x4 : ¬ p 0 4) (_x6 : p 0 6) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 2 := fun t => c6005 h t _x4 _x6 _x26 _x27
  have h1 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h2 : ¬ p 1 7 := fun t => c5871 h t _x26 _x27
  have h3 : ¬ p 3 6 := fun t => c5975 h t _x26 _x27
  have h4 : ¬ p 0 3 := fun t => c6002 h t _x4 _x6 _x26 _x27
  have h5 : p 1 6 := Classical.byContradiction (fun t => c1331 h _x4 h4 h3 t h2 h1)
  have h6 : p 1 5 := Classical.byContradiction (fun t => c5997 h t _x6 _x26 _x27)
  have h7 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h8 : p 2 3 := Classical.byContradiction (fun t => c6007 h t _x8 _x4 _x6 _x26 _x27)
  have h9 : ¬ p 2 7 := fun t => c2380 h h5 h7 h8 t _x27 _x26
  have h10 : ¬ p 3 7 := fun t => c2356 h h5 _x8 h8 t _x27 _x26
  have h11 : p 2 6 := Classical.byContradiction (fun t => c1787 h _x4 h4 h3 t h9 h1)
  have h12 : p 4 6 := Classical.byContradiction (fun t => c1775 h h4 h0 h9 h1 t h3)
  have h13 : ¬ p 4 5 := fun t => c2098 h h6 h7 h8 h11 h12 t
  have h14 : ¬ p 0 5 := fun t => c472 h _x6 t h6 h7 h8 h11
  have h15 : ¬ p 3 4 := fun t => c2044 h h6 _x8 h8 t h12 _x26
  exact c1669 h h14 h0 h9 h10 h15 h13
theorem c6009 (_x4 : ¬ p 0 4) (_x6 : p 0 6) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 1 5 := Classical.byContradiction (fun t => c5997 h t _x6 _x26 _x27)
  have h1 : ¬ p 3 6 := fun t => c5975 h t _x26 _x27
  have h2 : ¬ p 1 7 := fun t => c5871 h t _x26 _x27
  have h3 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h4 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h5 : ¬ p 0 3 := fun t => c6002 h t _x4 _x6 _x26 _x27
  have h6 : p 1 6 := Classical.byContradiction (fun t => c1331 h _x4 h5 h1 t h2 h4)
  have h7 : ¬ p 0 7 := fun t => c6004 h t _x4 _x6 _x26 _x27
  have h8 : ¬ p 0 2 := fun t => c6005 h t _x4 _x6 _x26 _x27
  have h9 : ¬ p 1 2 := fun t => c6008 h t _x4 _x6 _x26 _x27
  have h10 : p 2 3 := Classical.byContradiction (fun t => c335 h _x4 h5 t h9 h2 h4)
  have h11 : p 3 4 := Classical.byContradiction (fun t => c299 h h5 h8 h9 h2 h4 t)
  have h12 : p 2 6 := Classical.byContradiction (fun t => c655 h h7 h5 h1 t h9 h2)
  have h13 : ¬ p 2 7 := fun t => c2380 h h6 h3 h10 t _x27 _x26
  have h14 : ¬ p 1 4 := fun t => c2136 h h0 t h11 h10 h12 _x26
  have h15 : ¬ p 3 7 := fun t => c2412 h h6 h0 _x27 t h10 h12
  exact c347 h _x4 h5 h15 h13 h9 h14
theorem c6010 (_x8 : ¬ p 1 2) (_x2 : ¬ p 0 2) (_x6 : p 0 6) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 1 5 := Classical.byContradiction (fun t => c5997 h t _x6 _x26 _x27)
  have h1 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h2 : p 0 4 := Classical.byContradiction (fun t => c6009 h t _x6 _x26 _x27)
  have h3 : ¬ p 3 4 := fun t => c1150 h _x6 h2 t h1 h0 _x26
  have h4 : ¬ p 3 6 := fun t => c5975 h t _x26 _x27
  have h5 : ¬ p 1 7 := fun t => c5871 h t _x26 _x27
  have h6 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h7 : p 0 3 := Classical.byContradiction (fun t => c299 h t _x2 _x8 h5 h6 h3)
  have h8 : p 2 6 := Classical.byContradiction (fun t => c2289 h h5 _x8 t h4 h3 h6)
  have h9 : ¬ p 4 6 := fun t => c1112 h h2 h7 h1 h0 _x26 t
  have h10 : ¬ p 2 5 := fun t => c450 h _x6 h7 h1 h0 t h8
  have h11 : p 2 3 := Classical.byContradiction (fun t => c2281 h h5 _x8 t h4 h9 h6)
  have h12 : p 3 5 := Classical.byContradiction (fun t => c2185 h h5 _x8 h10 t h3 h6)
  have h13 : ¬ p 2 7 := fun t => c1852 h _x6 h7 h11 t _x27 _x26
  have h14 : ¬ p 0 7 := fun t => c1850 h t h7 h11 h8 _x26 _x27
  have h15 : ¬ p 0 5 := fun t => c472 h _x6 t h0 h1 h11 h8
  have h16 : p 1 6 := Classical.byContradiction (fun t => c2301 h t _x8 h13 h6 h3 h4)
  exact c5929 h _x8 h15 h12 h14 h7 h16 h10 h5 h6 _x26
theorem c6011 (_x17 : p 2 6) (_x14 : p 2 3) (_x2 : ¬ p 0 2) (_x6 : p 0 6) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 1 5 := Classical.byContradiction (fun t => c5997 h t _x6 _x26 _x27)
  have h1 : p 1 2 := Classical.byContradiction (fun t => c6010 h t _x2 _x6 _x26 _x27)
  have h2 : ¬ p 0 3 := fun t => c454 h _x6 t _x14 h1 h0 _x26
  have h3 : p 0 4 := Classical.byContradiction (fun t => c6009 h t _x6 _x26 _x27)
  have h4 : ¬ p 2 4 := fun t => c766 h _x6 h3 t h1 h0 _x26
  have h5 : ¬ p 1 7 := fun t => c5871 h t _x26 _x27
  have h6 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h7 : ¬ p 3 7 := fun t => c2368 h h6 h1 _x17 _x26 _x27 t
  have h8 : ¬ p 1 4 := fun t => c232 h _x6 h3 t h6 _x14 _x17
  exact c311 h h2 _x2 h4 h8 h5 h7
theorem c6012 (_x14 : p 2 3) (_x2 : ¬ p 0 2) (_x6 : p 0 6) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 4 := Classical.byContradiction (fun t => c6009 h t _x6 _x26 _x27)
  have h1 : p 1 5 := Classical.byContradiction (fun t => c5997 h t _x6 _x26 _x27)
  have h2 : p 1 2 := Classical.byContradiction (fun t => c6010 h t _x2 _x6 _x26 _x27)
  have h3 : ¬ p 2 4 := fun t => c766 h _x6 h0 t h2 h1 _x26
  have h4 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h5 : ¬ p 3 4 := fun t => c1150 h _x6 h0 t h4 h1 _x26
  have h6 : ¬ p 3 6 := fun t => c5975 h t _x26 _x27
  have h7 : ¬ p 1 7 := fun t => c5871 h t _x26 _x27
  have h8 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h9 : ¬ p 0 3 := fun t => c454 h _x6 t _x14 h2 h1 _x26
  have h10 : ¬ p 2 6 := fun t => c6011 h t _x14 _x2 _x6 _x26 _x27
  have h11 : p 0 7 := Classical.byContradiction (fun t => c1785 h t h9 h6 h10 h3 h8)
  have h12 : ¬ p 3 7 := fun t => c1438 h h11 _x6 _x26 h1 h4 t
  have h13 : p 1 6 := Classical.byContradiction (fun t => c2343 h h7 t h10 h3 h5 h12)
  have h14 : p 4 6 := Classical.byContradiction (fun t => c1767 h h9 _x2 h10 t h8 h12)
  exact c1474 h h11 h0 h14 h13 h1 _x27
theorem c6013 (_x3 : ¬ p 0 3) (_x2 : ¬ p 0 2) (_x6 : p 0 6) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 1 2 := Classical.byContradiction (fun t => c6010 h t _x2 _x6 _x26 _x27)
  have h1 : ¬ p 1 7 := fun t => c5871 h t _x26 _x27
  have h2 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h3 : p 1 5 := Classical.byContradiction (fun t => c5997 h t _x6 _x26 _x27)
  have h4 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h5 : p 0 4 := Classical.byContradiction (fun t => c6009 h t _x6 _x26 _x27)
  have h6 : ¬ p 3 4 := fun t => c1150 h _x6 h5 t h4 h3 _x26
  have h7 : ¬ p 2 3 := fun t => c6012 h t _x2 _x6 _x26 _x27
  have h8 : p 0 1 := Classical.byContradiction (fun t => c287 h _x2 t h1 h2 h6 h7)
  have h9 : ¬ p 2 7 := fun t => c988 h _x6 h8 h0 t _x27 _x26
  have h10 : ¬ p 3 7 := fun t => c1372 h _x6 h8 h4 t _x27 _x26
  have h11 : ¬ p 2 4 := fun t => c766 h _x6 h5 t h0 h3 _x26
  have h12 : ¬ p 3 6 := fun t => c5975 h t _x26 _x27
  have h13 : p 1 6 := Classical.byContradiction (fun t => c2345 h h1 t h12 h7 h11 h2)
  have h14 : p 1 4 := Classical.byContradiction (fun t => c311 h _x3 _x2 h11 t h1 h10)
  have h15 : p 4 6 := Classical.byContradiction (fun t => c1775 h _x3 _x2 h9 h2 t h12)
  have h16 : ¬ p 2 5 := fun t => c758 h _x6 h5 h14 h0 t _x26
  have h17 : ¬ p 0 7 := fun t => c1466 h t h5 h14 h13 _x26 _x27
  exact c5940 h h8 h17 h15 _x2 _x6 h6 h16 _x26 _x27
theorem c6014 (_x2 : ¬ p 0 2) (_x6 : p 0 6) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 4 := Classical.byContradiction (fun t => c6009 h t _x6 _x26 _x27)
  have h1 : p 1 5 := Classical.byContradiction (fun t => c5997 h t _x6 _x26 _x27)
  have h2 : ¬ p 3 6 := fun t => c5975 h t _x26 _x27
  have h3 : ¬ p 1 7 := fun t => c5871 h t _x26 _x27
  have h4 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h5 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h6 : p 1 2 := Classical.byContradiction (fun t => c6010 h t _x2 _x6 _x26 _x27)
  have h7 : ¬ p 2 4 := fun t => c766 h _x6 h0 t h6 h1 _x26
  have h8 : ¬ p 2 3 := fun t => c6012 h t _x2 _x6 _x26 _x27
  have h9 : p 1 6 := Classical.byContradiction (fun t => c2345 h h3 t h2 h8 h7 h5)
  have h10 : p 0 3 := Classical.byContradiction (fun t => c6013 h t _x2 _x6 _x26 _x27)
  have h11 : ¬ p 4 6 := fun t => c1112 h h0 h10 h4 h1 _x26 t
  have h12 : ¬ p 0 7 := fun t => c1394 h t h10 h4 h9 _x26 _x27
  exact c1753 h h12 _x2 h8 h2 h11 h5
theorem c6015 (_x8 : p 1 2) (_x6 : p 0 6) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h1 : p 1 5 := Classical.byContradiction (fun t => c5997 h t _x6 _x26 _x27)
  have h2 : p 0 2 := Classical.byContradiction (fun t => c6014 h t _x6 _x26 _x27)
  have h3 : ¬ p 2 3 := fun t => c422 h _x6 h2 t h0 h1 _x26
  have h4 : ¬ p 0 3 := fun t => c5541 h t h2
  have h5 : p 0 4 := Classical.byContradiction (fun t => c6009 h t _x6 _x26 _x27)
  have h6 : ¬ p 3 6 := fun t => c5975 h t _x26 _x27
  have h7 : ¬ p 1 7 := fun t => c5871 h t _x26 _x27
  have h8 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h9 : ¬ p 3 5 := fun t => c410 h _x6 h2 _x8 h0 t _x26
  have h10 : ¬ p 2 4 := fun t => c766 h _x6 h5 t _x8 h1 _x26
  have h11 : p 1 6 := Classical.byContradiction (fun t => c2345 h h7 t h6 h3 h10 h8)
  have h12 : ¬ p 4 5 := fun t => c732 h h5 h2 _x8 h11 _x26 t
  have h13 : ¬ p 2 7 := fun t => c1028 h _x6 h2 t _x27 h1 h11
  have h14 : ¬ p 0 7 := fun t => c1010 h t h2 _x8 h11 _x26 _x27
  exact c1705 h h14 h4 h9 h12 h10 h13
theorem c6016 (_x6 : p 0 6) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 3 6 := fun t => c5975 h t _x26 _x27
  have h1 : ¬ p 1 7 := fun t => c5871 h t _x26 _x27
  have h2 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h3 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h4 : p 1 5 := Classical.byContradiction (fun t => c5997 h t _x6 _x26 _x27)
  have h5 : p 0 4 := Classical.byContradiction (fun t => c6009 h t _x6 _x26 _x27)
  have h6 : ¬ p 3 4 := fun t => c1150 h _x6 h5 t h2 h4 _x26
  have h7 : p 0 2 := Classical.byContradiction (fun t => c6014 h t _x6 _x26 _x27)
  have h8 : ¬ p 0 3 := fun t => c5541 h t h7
  have h9 : ¬ p 2 3 := fun t => c422 h _x6 h7 t h2 h4 _x26
  have h10 : ¬ p 1 2 := fun t => c6015 h t _x6 _x26 _x27
  have h11 : p 2 6 := Classical.byContradiction (fun t => c2289 h h1 h10 t h0 h6 h3)
  have h12 : p 4 6 := Classical.byContradiction (fun t => c2281 h h1 h10 h9 h0 t h3)
  have h13 : ¬ p 1 4 := fun t => c756 h h5 h7 h11 _x26 h4 t
  have h14 : ¬ p 2 7 := fun t => c1920 h h5 h7 t _x27 _x26 h12
  have h15 : p 0 7 := Classical.byContradiction (fun t => c333 h t h8 h9 h10 h13 h3)
  have h16 : p 1 6 := Classical.byContradiction (fun t => c2301 h t h10 h14 h3 h6 h0)
  exact c1474 h h15 h5 h12 h16 h4 _x27
theorem c6017 (_x14 : ¬ p 2 3) (_x7 : p 0 7) (_x12 : p 1 6) (_x8 : ¬ p 1 2) (_x2 : p 0 2) (_x4 : p 0 4) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 1 4 := fun t => c1466 h _x7 _x4 t _x12 _x26 _x27
  have h1 : ¬ p 0 3 := fun t => c5541 h t _x2
  have h2 : ¬ p 0 6 := fun t => c6016 h t _x26 _x27
  have h3 : ¬ p 3 6 := fun t => c5975 h t _x26 _x27
  have h4 : ¬ p 1 7 := fun t => c5871 h t _x26 _x27
  have h5 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h6 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h7 : p 4 6 := Classical.byContradiction (fun t => c2281 h h4 _x8 _x14 h3 t h6)
  have h8 : ¬ p 2 7 := fun t => c1920 h _x4 _x2 t _x27 _x26 h7
  have h9 : ¬ p 3 7 := fun t => c1350 h _x7 _x4 h7 _x12 h5 t
  have h10 : ¬ p 1 5 := fun t => c1474 h _x7 _x4 h7 _x12 t _x27
  have h11 : p 0 1 := Classical.byContradiction (fun t => c617 h h2 t h4 h8 _x14 h3)
  have h12 : p 3 5 := Classical.byContradiction (fun t => c2265 h h10 h0 h6 h8 _x14 t)
  have h13 : p 2 6 := Classical.byContradiction (fun t => c657 h h2 h1 h9 h4 _x8 t)
  exact c380 h _x2 h11 h5 h12 _x26 h13
theorem c6018 (_x7 : p 0 7) (_x12 : p 1 6) (_x8 : ¬ p 1 2) (_x2 : p 0 2) (_x4 : p 0 4) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 6 := fun t => c6016 h t _x26 _x27
  have h1 : ¬ p 1 7 := fun t => c5871 h t _x26 _x27
  have h2 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h3 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h4 : p 2 3 := Classical.byContradiction (fun t => c6017 h t _x7 _x12 _x8 _x2 _x4 _x26 _x27)
  have h5 : ¬ p 1 5 := fun t => c542 h _x7 _x2 h4 h2 t _x27
  have h6 : ¬ p 0 5 := fun t => c424 h t _x2 h4 h2 _x12 _x26
  have h7 : ¬ p 4 6 := fun t => c184 h _x4 _x2 h4 h2 _x12 t
  exact c1487 h h0 h6 h5 h1 h3 h7
theorem c6019 (_x12 : p 1 6) (_x8 : ¬ p 1 2) (_x2 : p 0 2) (_x4 : p 0 4) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 3 := fun t => c5541 h t _x2
  have h1 : ¬ p 0 6 := fun t => c6016 h t _x26 _x27
  have h2 : ¬ p 3 6 := fun t => c5975 h t _x26 _x27
  have h3 : ¬ p 1 7 := fun t => c5871 h t _x26 _x27
  have h4 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h5 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h6 : ¬ p 0 7 := fun t => c6018 h t _x12 _x8 _x2 _x4 _x26 _x27
  have h7 : p 2 6 := Classical.byContradiction (fun t => c655 h h6 h0 h2 t _x8 h3)
  have h8 : p 2 3 := Classical.byContradiction (fun t => c671 h h6 h1 h2 t _x8 h3)
  have h9 : ¬ p 3 4 := fun t => c198 h _x4 _x2 h7 _x12 h4 t
  have h10 : ¬ p 0 5 := fun t => c424 h t _x2 h8 h4 _x12 _x26
  have h11 : ¬ p 2 7 := fun t => c2380 h _x12 h4 h8 t _x27 _x26
  have h12 : p 1 4 := Classical.byContradiction (fun t => c1363 h h6 h1 h2 h9 t h3)
  have h13 : p 2 5 := Classical.byContradiction (fun t => c1699 h h10 h0 h9 h5 h11 t)
  exact c748 h _x4 _x2 h13 _x26 _x12 h12
theorem c6020 (_x7 : ¬ p 0 7) (_x8 : ¬ p 1 2) (_x2 : p 0 2) (_x4 : p 0 4) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 1 7 := fun t => c5871 h t _x26 _x27
  have h1 : ¬ p 0 3 := fun t => c5541 h t _x2
  have h2 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h3 : ¬ p 0 6 := fun t => c6016 h t _x26 _x27
  have h4 : ¬ p 1 6 := fun t => c6019 h t _x8 _x2 _x4 _x26 _x27
  have h5 : p 3 4 := Classical.byContradiction (fun t => c1327 h h3 h1 t h2 h0 h4)
  have h6 : ¬ p 3 6 := fun t => c5975 h t _x26 _x27
  have h7 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h8 : p 2 6 := Classical.byContradiction (fun t => c655 h _x7 h1 h6 t _x8 h0)
  have h9 : p 2 3 := Classical.byContradiction (fun t => c671 h _x7 h3 h6 t _x8 h0)
  have h10 : p 2 7 := Classical.byContradiction (fun t => c653 h _x7 h1 h6 h4 _x8 t)
  have h11 : p 1 4 := Classical.byContradiction (fun t => c1329 h _x7 h1 h6 h4 t h2)
  have h12 : ¬ p 3 5 := fun t => c1558 h _x4 _x2 h8 _x26 t h5
  have h13 : ¬ p 4 6 := fun t => c2570 h h10 h9 h5 t _x26 _x27
  have h14 : ¬ p 1 5 := fun t => c2136 h t h11 h5 h9 h8 _x26
  have h15 : ¬ p 2 5 := fun t => c4532 h t h2 h14 _x27 h13 h6 h11 h7 _x4 _x2
  exact c583 h _x7 h1 h12 h15 _x8 h0
theorem c6021 (_x14 : p 2 3) (_x8 : ¬ p 1 2) (_x2 : p 0 2) (_x4 : p 0 4) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h1 : ¬ p 1 7 := fun t => c5871 h t _x26 _x27
  have h2 : ¬ p 0 3 := fun t => c5541 h t _x2
  have h3 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h4 : ¬ p 0 6 := fun t => c6016 h t _x26 _x27
  have h5 : ¬ p 1 6 := fun t => c6019 h t _x8 _x2 _x4 _x26 _x27
  have h6 : p 3 4 := Classical.byContradiction (fun t => c1327 h h4 h2 t h3 h1 h5)
  have h7 : p 0 7 := Classical.byContradiction (fun t => c6020 h t _x8 _x2 _x4 _x26 _x27)
  have h8 : ¬ p 1 5 := fun t => c1270 h h7 _x4 h6 h0 t _x27
  have h9 : ¬ p 3 6 := fun t => c5975 h t _x26 _x27
  have h10 : ¬ p 2 5 := fun t => c1726 h h7 _x4 h6 _x14 t _x27
  have h11 : ¬ p 4 5 := fun t => c1634 h h7 _x2 _x14 h6 t _x27
  have h12 : p 3 5 := Classical.byContradiction (fun t => c463 h h4 h2 t h10 _x8 h5)
  have h13 : p 3 7 := Classical.byContradiction (fun t => c2547 h h5 h8 h11 h3 t h9)
  have h14 : p 2 6 := Classical.byContradiction (fun t => c2487 h h1 h5 t h10 h11 h3)
  exact c1838 h h7 _x2 h14 _x26 h12 h13
theorem c6022 (_x8 : ¬ p 1 2) (_x2 : p 0 2) (_x4 : p 0 4) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 3 := fun t => c5541 h t _x2
  have h1 : ¬ p 0 6 := fun t => c6016 h t _x26 _x27
  have h2 : ¬ p 3 6 := fun t => c5975 h t _x26 _x27
  have h3 : ¬ p 1 7 := fun t => c5871 h t _x26 _x27
  have h4 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h5 : ¬ p 1 6 := fun t => c6019 h t _x8 _x2 _x4 _x26 _x27
  have h6 : ¬ p 2 3 := fun t => c6021 h t _x8 _x2 _x4 _x26 _x27
  have h7 : p 4 6 := Classical.byContradiction (fun t => c2281 h h3 _x8 h6 h2 t h4)
  have h8 : p 2 7 := Classical.byContradiction (fun t => c651 h h1 h0 h6 t h3 h5)
  exact c1920 h _x4 _x2 h8 _x27 _x26 h7
theorem c6023 (_x14 : ¬ p 2 3) (_x12 : ¬ p 1 6) (_x2 : p 0 2) (_x4 : p 0 4) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 1 7 := fun t => c5871 h t _x26 _x27
  have h1 : ¬ p 0 3 := fun t => c5541 h t _x2
  have h2 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h3 : ¬ p 0 6 := fun t => c6016 h t _x26 _x27
  have h4 : p 3 4 := Classical.byContradiction (fun t => c1327 h h3 h1 t h2 h0 _x12)
  have h5 : p 1 2 := Classical.byContradiction (fun t => c6022 h t _x2 _x4 _x26 _x27)
  have h6 : ¬ p 3 6 := fun t => c5975 h t _x26 _x27
  have h7 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h8 : p 2 7 := Classical.byContradiction (fun t => c651 h h3 h1 _x14 t h0 _x12)
  have h9 : p 2 4 := Classical.byContradiction (fun t => c2345 h h0 _x12 h6 _x14 t h2)
  have h10 : ¬ p 0 7 := fun t => c358 h t _x4 h4 h7 h5 h8
  have h11 : ¬ p 4 5 := fun t => c2208 h h7 h5 h8 _x27 t h4
  have h12 : ¬ p 1 5 := fun t => c2224 h t h7 h4 h9 h8 _x27
  exact c1503 h h10 h3 _x12 h12 h11 h2
theorem c6025 (_x23 : ¬ p 4 5) (_x12 : ¬ p 1 6) (_x2 : p 0 2) (_x4 : p 0 4) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 2 3 := Classical.byContradiction (fun t => c6023 h t _x12 _x2 _x4 _x26 _x27)
  have h1 : ¬ p 1 7 := fun t => c5871 h t _x26 _x27
  have h2 : ¬ p 0 3 := fun t => c5541 h t _x2
  have h3 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h4 : ¬ p 0 6 := fun t => c6016 h t _x26 _x27
  have h5 : p 3 4 := Classical.byContradiction (fun t => c1327 h h4 h2 t h3 h1 _x12)
  have h6 : p 1 2 := Classical.byContradiction (fun t => c6022 h t _x2 _x4 _x26 _x27)
  have h7 : ¬ p 3 6 := fun t => c5975 h t _x26 _x27
  have h8 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h9 : p 0 5 := Classical.byContradiction (fun t => c1491 h h4 t _x23 h3 h1 _x12)
  have h10 : p 3 5 := Classical.byContradiction (fun t => c2559 h h1 _x12 h7 t _x23 h3)
  have h11 : ¬ p 2 6 := fun t => c1608 h h9 _x4 h5 h0 t _x26
  have h12 : ¬ p 3 7 := fun t => c532 h h9 _x2 h6 h8 t _x27
  have h13 : ¬ p 1 4 := fun t => c54 h h9 _x2 h6 t h5 h10
  have h14 : ¬ p 2 4 := fun t => c114 h h9 _x4 t h6 h8 h10
  exact c4121 h h14 _x27 h11 h8 h5 h12 h13 h4 h9 _x4 _x2
theorem c6026 (_x12 : ¬ p 1 6) (_x2 : p 0 2) (_x4 : p 0 4) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 1 2 := Classical.byContradiction (fun t => c6022 h t _x2 _x4 _x26 _x27)
  have h1 : ¬ p 0 3 := fun t => c5541 h t _x2
  have h2 : ¬ p 0 6 := fun t => c6016 h t _x26 _x27
  have h3 : ¬ p 3 6 := fun t => c5975 h t _x26 _x27
  have h4 : ¬ p 1 7 := fun t => c5871 h t _x26 _x27
  have h5 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h6 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h7 : p 3 4 := Classical.byContradiction (fun t => c1327 h h2 h1 t h6 h4 _x12)
  have h8 : p 2 3 := Classical.byContradiction (fun t => c6023 h t _x12 _x2 _x4 _x26 _x27)
  have h9 : p 4 5 := Classical.byContradiction (fun t => c6025 h t _x12 _x2 _x4 _x26 _x27)
  have h10 : ¬ p 1 5 := fun t => c64 h _x4 _x2 h8 h5 t h9
  have h11 : ¬ p 3 5 := fun t => c52 h _x4 _x2 h0 h5 t h9
  have h12 : ¬ p 0 7 := fun t => c1634 h t _x2 h8 h7 h9 _x27
  exact c1435 h h12 h2 h3 h11 h10 h4
theorem c6027 (_x14 : p 2 3) (_x23 : ¬ p 4 5) (_x12 : p 1 6) (_x8 : p 1 2) (_x2 : p 0 2) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 6 := fun t => c6016 h t _x26 _x27
  have h1 : ¬ p 3 6 := fun t => c5975 h t _x26 _x27
  have h2 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h3 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h4 : ¬ p 0 5 := fun t => c424 h t _x2 _x14 h2 _x12 _x26
  have h5 : ¬ p 3 7 := fun t => c2356 h _x12 _x8 _x14 t _x27 _x26
  exact c2019 h h0 h4 _x23 h3 h5 h1
theorem c6028 (_x2 : p 0 2) (_x4 : p 0 4) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 6 := fun t => c6016 h t _x26 _x27
  have h1 : ¬ p 3 6 := fun t => c5975 h t _x26 _x27
  have h2 : ¬ p 1 7 := fun t => c5871 h t _x26 _x27
  have h3 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h4 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h5 : ¬ p 0 3 := fun t => c5541 h t _x2
  have h6 : p 1 2 := Classical.byContradiction (fun t => c6022 h t _x2 _x4 _x26 _x27)
  have h7 : p 1 6 := Classical.byContradiction (fun t => c6026 h t _x2 _x4 _x26 _x27)
  have h8 : ¬ p 4 5 := fun t => c732 h _x4 _x2 h6 h7 _x26 t
  have h9 : ¬ p 0 7 := fun t => c1010 h t _x2 h6 h7 _x26 _x27
  have h10 : p 3 5 := Classical.byContradiction (fun t => c2031 h h9 h0 h1 t h8 h4)
  have h11 : ¬ p 2 3 := fun t => c6027 h t h8 h7 h6 _x2 _x26 _x27
  have h12 : p 2 4 := Classical.byContradiction (fun t => c1817 h h9 h0 h1 h11 t h4)
  have h13 : p 2 5 := Classical.byContradiction (fun t => c1685 h h9 h5 h11 t h8 h4)
  have h14 : ¬ p 0 1 := fun t => c718 h _x4 t h7 _x26 h13 h12
  have h15 : ¬ p 4 6 := fun t => c2064 h h3 h6 h12 t _x26 h10
  exact c1319 h h5 h14 h2 h4 h15 h1
theorem c6029 (_x7 : ¬ p 0 7) (_x20 : p 3 5) (_x14 : ¬ p 2 3) (_x8 : p 1 2) (_x2 : ¬ p 0 2) (_x6 : ¬ p 0 6) (_x21 : ¬ p 3 6) (_x9 : p 1 3) (_x25 : ¬ p 4 7) (_x26 : p 5 6) : False := by
  have h0 : p 4 6 := Classical.byContradiction (fun t => c1753 h _x7 _x2 _x14 _x21 t _x25)
  have h1 : p 2 4 := Classical.byContradiction (fun t => c1817 h _x7 _x6 _x21 _x14 t _x25)
  exact c2064 h _x9 _x8 h1 h0 _x26 _x20
theorem c6030 (_x15 : p 2 4) (_x7 : p 0 7) (_x20 : p 3 5) (_x14 : ¬ p 2 3) (_x8 : p 1 2) (_x2 : ¬ p 0 2) (_x4 : p 0 4) (_x6 : ¬ p 0 6) (_x9 : p 1 3) (_x25 : ¬ p 4 7) (_x26 : p 5 6) : False := by
  have h0 : ¬ p 4 6 := fun t => c2064 h _x9 _x8 _x15 t _x26 _x20
  have h1 : ¬ p 3 7 := fun t => c354 h _x7 _x4 _x15 _x8 _x9 t
  exact c1755 h _x6 _x2 _x14 h1 _x25 h0
theorem c6031 (_x20 : p 3 5) (_x23 : ¬ p 4 5) (_x14 : ¬ p 2 3) (_x12 : p 1 6) (_x8 : p 1 2) (_x2 : ¬ p 0 2) (_x4 : p 0 4) (_x6 : ¬ p 0 6) (_x21 : ¬ p 3 6) (_x9 : p 1 3) (_x25 : ¬ p 4 7) (_x26 : p 5 6) : False := by
  have h0 : p 0 7 := Classical.byContradiction (fun t => c6029 h t _x20 _x14 _x8 _x2 _x6 _x21 _x9 _x25 _x26)
  have h1 : ¬ p 2 4 := fun t => c6030 h t h0 _x20 _x14 _x8 _x2 _x4 _x6 _x9 _x25 _x26
  have h2 : p 0 5 := Classical.byContradiction (fun t => c1629 h _x6 t _x23 h1 _x14 _x21)
  have h3 : p 3 7 := Classical.byContradiction (fun t => c1759 h _x6 _x2 h1 _x25 t _x21)
  exact c1422 h h0 h2 _x26 _x12 _x9 h3
theorem c6032 (_x23 : ¬ p 4 5) (_x14 : ¬ p 2 3) (_x12 : p 1 6) (_x8 : p 1 2) (_x4 : p 0 4) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 2 := fun t => c6028 h t _x4 _x26 _x27
  have h1 : ¬ p 0 6 := fun t => c6016 h t _x26 _x27
  have h2 : ¬ p 3 6 := fun t => c5975 h t _x26 _x27
  have h3 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h4 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h5 : ¬ p 3 5 := fun t => c6031 h t _x23 _x14 _x12 _x8 h0 _x4 h1 h2 h3 h4 _x26
  have h6 : p 0 7 := Classical.byContradiction (fun t => c2031 h t h1 h2 h5 _x23 h4)
  have h7 : p 4 6 := Classical.byContradiction (fun t => c1517 h h1 h0 _x14 h5 _x23 t)
  have h8 : ¬ p 0 3 := fun t => c1394 h h6 t h3 _x12 _x26 _x27
  have h9 : ¬ p 2 7 := fun t => c966 h h6 _x4 h7 _x12 _x8 t
  exact c1675 h h8 h0 h9 h4 _x23 h5
theorem c6033 (_x24 : p 4 6) (_x7 : p 0 7) (_x23 : p 4 5) (_x12 : p 1 6) (_x4 : p 0 4) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 1 4 := fun t => c1466 h _x7 _x4 t _x12 _x26 _x27
  have h1 : ¬ p 0 6 := fun t => c6016 h t _x26 _x27
  have h2 : ¬ p 3 6 := fun t => c5975 h t _x26 _x27
  have h3 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h4 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h5 : ¬ p 3 7 := fun t => c1350 h _x7 _x4 _x24 _x12 h3 t
  have h6 : ¬ p 0 1 := fun t => c1450 h _x7 t _x12 _x24 _x23 _x27
  exact c1303 h h1 h6 h0 h4 h5 h2
theorem c6035 (_x7 : ¬ p 0 7) (_x14 : ¬ p 2 3) (_x12 : p 1 6) (_x8 : p 1 2) (_x4 : p 0 4) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 4 5 := Classical.byContradiction (fun t => c6032 h t _x14 _x12 _x8 _x4 _x26 _x27)
  have h1 : ¬ p 0 2 := fun t => c6028 h t _x4 _x26 _x27
  have h2 : ¬ p 0 6 := fun t => c6016 h t _x26 _x27
  have h3 : ¬ p 3 6 := fun t => c5975 h t _x26 _x27
  have h4 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h5 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h6 : p 4 6 := Classical.byContradiction (fun t => c1753 h _x7 h1 _x14 h3 t h5)
  have h7 : p 2 4 := Classical.byContradiction (fun t => c1817 h _x7 h2 h3 _x14 t h5)
  have h8 : ¬ p 3 7 := fun t => c2518 h _x12 h4 t _x27 h0 h6
  have h9 : ¬ p 2 7 := fun t => c2446 h _x12 _x8 t _x27 h0 h6
  have h10 : ¬ p 0 5 := fun t => c768 h t _x4 h7 _x8 _x12 _x26
  have h11 : p 2 5 := Classical.byContradiction (fun t => c1871 h h2 h10 t h9 h8 h3)
  have h12 : p 3 4 := Classical.byContradiction (fun t => c1773 h h2 h1 h9 h5 t h3)
  exact c2076 h h4 _x8 h11 _x26 h6 h12
theorem c6036 (_x14 : ¬ p 2 3) (_x12 : p 1 6) (_x8 : p 1 2) (_x4 : p 0 4) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 2 := fun t => c6028 h t _x4 _x26 _x27
  have h1 : ¬ p 0 6 := fun t => c6016 h t _x26 _x27
  have h2 : ¬ p 3 6 := fun t => c5975 h t _x26 _x27
  have h3 : ¬ p 1 7 := fun t => c5871 h t _x26 _x27
  have h4 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h5 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h6 : p 4 5 := Classical.byContradiction (fun t => c6032 h t _x14 _x12 _x8 _x4 _x26 _x27)
  have h7 : ¬ p 0 3 := fun t => c1116 h _x4 t h4 _x12 _x26 h6
  have h8 : p 0 7 := Classical.byContradiction (fun t => c6035 h t _x14 _x12 _x8 _x4 _x26 _x27)
  have h9 : ¬ p 4 6 := fun t => c6033 h t h8 h6 _x12 _x4 _x26 _x27
  have h10 : p 0 1 := Classical.byContradiction (fun t => c1319 h h7 t h3 h5 h9 h2)
  have h11 : p 3 7 := Classical.byContradiction (fun t => c1755 h h1 h0 _x14 t h5 h9)
  exact c1188 h _x4 h10 h4 h11 _x27 h6
theorem c6037 (_x12 : p 1 6) (_x8 : p 1 2) (_x4 : p 0 4) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 2 := fun t => c6028 h t _x4 _x26 _x27
  have h1 : ¬ p 0 6 := fun t => c6016 h t _x26 _x27
  have h2 : ¬ p 3 6 := fun t => c5975 h t _x26 _x27
  have h3 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h4 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h5 : p 2 3 := Classical.byContradiction (fun t => c6036 h t _x12 _x8 _x4 _x26 _x27)
  have h6 : ¬ p 2 7 := fun t => c2380 h _x12 h3 h5 t _x27 _x26
  have h7 : ¬ p 3 7 := fun t => c2356 h _x12 _x8 h5 t _x27 _x26
  have h8 : p 3 4 := Classical.byContradiction (fun t => c1773 h h1 h0 h6 h4 t h2)
  have h9 : ¬ p 0 5 := fun t => c1152 h t _x4 h8 h3 _x12 _x26
  have h10 : ¬ p 4 5 := fun t => c2042 h _x12 _x8 h5 h8 t _x26
  exact c2019 h h1 h9 h10 h4 h7 h2
theorem c6038 (_x23 : ¬ p 4 5) (_x15 : p 2 4) (_x12 : ¬ p 1 6) (_x8 : p 1 2) (_x4 : p 0 4) (_x6 : ¬ p 0 6) (_x21 : ¬ p 3 6) (_x13 : ¬ p 1 7) (_x9 : p 1 3) (_x25 : ¬ p 4 7) : False := by
  have h0 : p 0 5 := Classical.byContradiction (fun t => c1491 h _x6 t _x23 _x25 _x13 _x12)
  have h1 : p 3 5 := Classical.byContradiction (fun t => c2559 h _x13 _x12 _x21 t _x23 _x25)
  exact c114 h h0 _x4 _x15 _x8 _x9 h1
theorem c6039 (_x5 : p 0 5) (_x14 : p 2 3) (_x8 : p 1 2) (_x4 : p 0 4) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h1 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h2 : ¬ p 1 7 := fun t => c5871 h t _x26 _x27
  have h3 : ¬ p 3 6 := fun t => c5975 h t _x26 _x27
  have h4 : ¬ p 0 6 := fun t => c6016 h t _x26 _x27
  have h5 : ¬ p 1 6 := fun t => c6037 h t _x8 _x4 _x26 _x27
  have h6 : ¬ p 0 2 := fun t => c6028 h t _x4 _x26 _x27
  have h7 : p 2 4 := Classical.byContradiction (fun t => c943 h h4 h6 t h0 h2 h5)
  have h8 : p 4 5 := Classical.byContradiction (fun t => c6038 h t h7 h5 _x8 _x4 h4 h3 h2 h1 h0)
  have h9 : ¬ p 1 5 := fun t => c116 h _x5 _x4 h7 _x14 h1 t
  have h10 : ¬ p 3 5 := fun t => c114 h _x5 _x4 h7 _x8 h1 t
  have h11 : ¬ p 0 3 := fun t => c86 h _x5 t h1 _x8 h7 h8
  have h12 : p 0 7 := Classical.byContradiction (fun t => c1435 h t h4 h3 h10 h9 h2)
  have h13 : p 4 6 := Classical.byContradiction (fun t => c2541 h h2 h9 h10 h3 t h0)
  have h14 : ¬ p 2 7 := fun t => c5663 h h13 h3 h11 h5 h12 t _x4 h9 _x26 _x27
  exact c559 h h11 h6 h14 h2 h9 h10
theorem c6040 (_x14 : p 2 3) (_x8 : p 1 2) (_x4 : p 0 4) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 1 7 := fun t => c5871 h t _x26 _x27
  have h1 : ¬ p 0 2 := fun t => c6028 h t _x4 _x26 _x27
  have h2 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h3 : ¬ p 0 6 := fun t => c6016 h t _x26 _x27
  have h4 : ¬ p 1 6 := fun t => c6037 h t _x8 _x4 _x26 _x27
  have h5 : p 2 4 := Classical.byContradiction (fun t => c943 h h3 h1 t h2 h0 h4)
  have h6 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h7 : ¬ p 3 6 := fun t => c5975 h t _x26 _x27
  have h8 : p 4 5 := Classical.byContradiction (fun t => c6038 h t h5 h4 _x8 _x4 h3 h7 h0 h6 h2)
  have h9 : ¬ p 3 7 := fun t => c2180 h h6 _x8 h5 h8 _x27 t
  have h10 : ¬ p 0 5 := fun t => c6039 h t _x14 _x8 _x4 _x26 _x27
  have h11 : p 1 5 := Classical.byContradiction (fun t => c1415 h h3 h10 t h0 h9 h7)
  have h12 : p 3 5 := Classical.byContradiction (fun t => c1419 h h3 h10 t h9 h0 h4)
  have h13 : ¬ p 0 3 := fun t => c106 h _x4 t h12 h11 _x8 h5
  have h14 : ¬ p 4 6 := fun t => c2092 h h11 h6 _x14 h5 t _x26
  have h15 : ¬ p 0 1 := fun t => c4 h _x4 t _x8 _x14 h12 h8
  exact c1319 h h13 h15 h0 h2 h14 h7
theorem c6041 (_x8 : p 1 2) (_x4 : p 0 4) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 2 := fun t => c6028 h t _x4 _x26 _x27
  have h1 : ¬ p 0 6 := fun t => c6016 h t _x26 _x27
  have h2 : ¬ p 3 6 := fun t => c5975 h t _x26 _x27
  have h3 : ¬ p 1 7 := fun t => c5871 h t _x26 _x27
  have h4 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h5 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h6 : ¬ p 1 6 := fun t => c6037 h t _x8 _x4 _x26 _x27
  have h7 : p 2 4 := Classical.byContradiction (fun t => c943 h h1 h0 t h5 h3 h6)
  have h8 : p 4 5 := Classical.byContradiction (fun t => c6038 h t h7 h6 _x8 _x4 h1 h2 h3 h4 h5)
  have h9 : ¬ p 3 7 := fun t => c2180 h h4 _x8 h7 h8 _x27 t
  have h10 : ¬ p 2 3 := fun t => c6040 h t _x8 _x4 _x26 _x27
  exact c631 h h1 h0 h10 h9 h3 h6
theorem c6042 (_x12 : ¬ p 1 6) (_x4 : p 0 4) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h1 : ¬ p 0 2 := fun t => c6028 h t _x4 _x26 _x27
  have h2 : ¬ p 1 7 := fun t => c5871 h t _x26 _x27
  have h3 : ¬ p 1 2 := fun t => c6041 h t _x4 _x26 _x27
  have h4 : ¬ p 0 6 := fun t => c6016 h t _x26 _x27
  have h5 : p 4 6 := Classical.byContradiction (fun t => c939 h h4 h1 h3 h2 h0 t)
  have h6 : ¬ p 3 6 := fun t => c5975 h t _x26 _x27
  have h7 : p 3 7 := Classical.byContradiction (fun t => c627 h h4 h1 h3 h2 t h6)
  have h8 : ¬ p 0 3 := fun t => c1992 h _x4 t h7 _x27 _x26 h5
  have h9 : p 3 4 := Classical.byContradiction (fun t => c299 h h8 h1 h3 h2 h0 t)
  have h10 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h11 : ¬ p 1 4 := fun t => c2520 h t h10 h7 _x27 _x26 h5
  have h12 : p 2 4 := Classical.byContradiction (fun t => c943 h h4 h1 t h0 h2 _x12)
  have h13 : p 2 7 := Classical.byContradiction (fun t => c641 h h8 h1 t h2 _x12 h6)
  have h14 : p 0 7 := Classical.byContradiction (fun t => c1329 h t h8 h6 _x12 h11 h0)
  have h15 : p 1 5 := Classical.byContradiction (fun t => c5663 h h5 h6 h8 _x12 h14 h13 _x4 t _x26 _x27)
  exact c2224 h h15 h10 h9 h12 h13 _x27
theorem c6043 (_x4 : p 0 4) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 6 := fun t => c6016 h t _x26 _x27
  have h1 : ¬ p 3 6 := fun t => c5975 h t _x26 _x27
  have h2 : ¬ p 1 7 := fun t => c5871 h t _x26 _x27
  have h3 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h4 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h5 : ¬ p 0 2 := fun t => c6028 h t _x4 _x26 _x27
  have h6 : ¬ p 1 2 := fun t => c6041 h t _x4 _x26 _x27
  have h7 : p 4 6 := Classical.byContradiction (fun t => c939 h h0 h5 h6 h2 h4 t)
  have h8 : p 3 7 := Classical.byContradiction (fun t => c627 h h0 h5 h6 h2 t h1)
  have h9 : ¬ p 0 3 := fun t => c1992 h _x4 t h8 _x27 _x26 h7
  have h10 : p 3 4 := Classical.byContradiction (fun t => c299 h h9 h5 h6 h2 h4 t)
  have h11 : p 1 6 := Classical.byContradiction (fun t => c6042 h t _x4 _x26 _x27)
  have h12 : ¬ p 4 5 := fun t => c2518 h h11 h3 h8 _x27 t h7
  have h13 : ¬ p 0 7 := fun t => c1350 h t _x4 h7 h11 h3 h8
  have h14 : ¬ p 1 5 := fun t => c2554 h h11 t _x27 h8 h10 h7
  exact c845 h h13 h5 h6 h14 h12 h4
theorem c6044 (_x11 : ¬ p 1 5) (_x3 : ¬ p 0 3) (_x24 : p 4 6) (_x2 : ¬ p 0 2) (_x12 : p 1 6) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 4 := fun t => c6043 h t _x26 _x27
  have h1 : ¬ p 0 6 := fun t => c6016 h t _x26 _x27
  have h2 : ¬ p 3 6 := fun t => c5975 h t _x26 _x27
  have h3 : ¬ p 1 7 := fun t => c5871 h t _x26 _x27
  have h4 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h5 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h6 : p 3 5 := Classical.byContradiction (fun t => c1247 h h0 _x3 t _x11 h3 h5)
  have h7 : p 2 5 := Classical.byContradiction (fun t => c863 h h0 _x2 t _x11 h3 h5)
  have h8 : ¬ p 2 4 := fun t => c2110 h _x12 h4 h6 h7 t _x24
  have h9 : p 3 7 := Classical.byContradiction (fun t => c1759 h h1 _x2 h8 h5 t h2)
  have h10 : p 0 5 := Classical.byContradiction (fun t => c859 h t _x2 h8 h5 h3 _x11)
  have h11 : ¬ p 1 4 := fun t => c2520 h t h4 h9 _x27 _x26 _x24
  have h12 : ¬ p 0 7 := fun t => c1422 h t h10 _x26 _x12 h4 h9
  exact c5915 h h11 _x2 h8 _x12 _x3 h1 h12 h7 _x26 _x27
theorem c6045 (_x22 : p 3 7) (_x7 : ¬ p 0 7) (_x11 : p 1 5) (_x24 : p 4 6) (_x12 : p 1 6) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 6 := fun t => c6016 h t _x26 _x27
  have h1 : ¬ p 3 6 := fun t => c5975 h t _x26 _x27
  have h2 : ¬ p 1 7 := fun t => c5871 h t _x26 _x27
  have h3 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h4 : ¬ p 1 4 := fun t => c2520 h t h3 _x22 _x27 _x26 _x24
  have h5 : ¬ p 3 4 := fun t => c2554 h _x12 _x11 _x27 _x22 t _x24
  exact c1363 h _x7 h0 h1 h5 h4 h2
theorem c6046 (_x22 : ¬ p 3 7) (_x11 : p 1 5) (_x2 : ¬ p 0 2) (_x12 : p 1 6) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 4 := fun t => c6043 h t _x26 _x27
  have h1 : ¬ p 0 6 := fun t => c6016 h t _x26 _x27
  have h2 : ¬ p 3 6 := fun t => c5975 h t _x26 _x27
  have h3 : ¬ p 1 7 := fun t => c5871 h t _x26 _x27
  have h4 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h5 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h6 : p 1 4 := Classical.byContradiction (fun t => c1343 h h1 h0 t h3 _x22 h2)
  have h7 : p 2 4 := Classical.byContradiction (fun t => c1759 h h1 _x2 t h5 _x22 h2)
  have h8 : p 2 6 := Classical.byContradiction (fun t => c1763 h h0 _x2 t h2 _x22 h5)
  have h9 : ¬ p 2 7 := fun t => c2452 h _x12 h6 h7 t _x27 _x26
  have h10 : ¬ p 3 4 := fun t => c2104 h _x11 h4 t h7 h8 _x26
  exact c1773 h h1 _x2 h9 h5 h10 h2
end A5.SixCert
