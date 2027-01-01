import A5Cert29
namespace A5.SixCert
variable {p : I → I → Prop} (h : NoHex p)
include h
theorem c6047 (_x11 : p 1 5) (_x24 : p 4 6) (_x2 : ¬ p 0 2) (_x12 : p 1 6) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 6 := fun t => c6016 h t _x26 _x27
  have h1 : ¬ p 3 6 := fun t => c5975 h t _x26 _x27
  have h2 : ¬ p 1 7 := fun t => c5871 h t _x26 _x27
  have h3 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h4 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h5 : p 3 7 := Classical.byContradiction (fun t => c6046 h t _x11 _x2 _x12 _x26 _x27)
  have h6 : ¬ p 4 5 := fun t => c2518 h _x12 h3 h5 _x27 t _x24
  have h7 : ¬ p 3 4 := fun t => c2554 h _x12 _x11 _x27 h5 t _x24
  have h8 : p 0 7 := Classical.byContradiction (fun t => c6045 h h5 t _x11 _x24 _x12 _x26 _x27)
  have h9 : p 0 1 := Classical.byContradiction (fun t => c1317 h h0 t h2 h4 h7 h1)
  have h10 : p 2 7 := Classical.byContradiction (fun t => c1773 h h0 _x2 t h4 h7 h1)
  have h11 : p 2 5 := Classical.byContradiction (fun t => c1541 h h0 _x2 t h6 h7 h1)
  exact c998 h h8 h9 _x12 _x26 h11 h10
theorem c6048 (_x24 : p 4 6) (_x2 : ¬ p 0 2) (_x12 : p 1 6) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 4 := fun t => c6043 h t _x26 _x27
  have h1 : ¬ p 0 6 := fun t => c6016 h t _x26 _x27
  have h2 : ¬ p 3 6 := fun t => c5975 h t _x26 _x27
  have h3 : ¬ p 1 7 := fun t => c5871 h t _x26 _x27
  have h4 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h5 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h6 : ¬ p 1 5 := fun t => c6047 h t _x24 _x2 _x12 _x26 _x27
  have h7 : p 2 5 := Classical.byContradiction (fun t => c863 h h0 _x2 t h6 h3 h5)
  have h8 : p 0 3 := Classical.byContradiction (fun t => c6044 h h6 t _x24 _x2 _x12 _x26 _x27)
  have h9 : ¬ p 0 7 := fun t => c1394 h t h8 h4 _x12 _x26 _x27
  have h10 : p 3 5 := Classical.byContradiction (fun t => c1435 h h9 h1 h2 t h6 h3)
  have h11 : ¬ p 2 4 := fun t => c2110 h _x12 h4 h10 h7 t _x24
  have h12 : p 3 7 := Classical.byContradiction (fun t => c1759 h h1 _x2 h11 h5 t h2)
  have h13 : p 4 5 := Classical.byContradiction (fun t => c857 h h9 _x2 h11 t h6 h3)
  exact c2518 h _x12 h4 h12 _x27 h13 _x24
theorem c6049 (_x14 : p 2 3) (_x2 : ¬ p 0 2) (_x12 : p 1 6) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h1 : ¬ p 0 6 := fun t => c6016 h t _x26 _x27
  have h2 : ¬ p 1 7 := fun t => c5871 h t _x26 _x27
  have h3 : ¬ p 4 6 := fun t => c6048 h t _x2 _x12 _x26 _x27
  have h4 : p 1 2 := Classical.byContradiction (fun t => c939 h h1 _x2 t h2 h0 h3)
  have h5 : ¬ p 0 4 := fun t => c6043 h t _x26 _x27
  have h6 : ¬ p 3 6 := fun t => c5975 h t _x26 _x27
  have h7 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h8 : ¬ p 2 7 := fun t => c2380 h _x12 h7 _x14 t _x27 _x26
  have h9 : ¬ p 3 7 := fun t => c2356 h _x12 h4 _x14 t _x27 _x26
  exact c1771 h h5 _x2 h8 h9 h6 h3
theorem c6050 (_x2 : ¬ p 0 2) (_x12 : p 1 6) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 4 := fun t => c6043 h t _x26 _x27
  have h1 : ¬ p 0 6 := fun t => c6016 h t _x26 _x27
  have h2 : ¬ p 3 6 := fun t => c5975 h t _x26 _x27
  have h3 : ¬ p 1 7 := fun t => c5871 h t _x26 _x27
  have h4 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h5 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h6 : ¬ p 4 6 := fun t => c6048 h t _x2 _x12 _x26 _x27
  have h7 : p 1 2 := Classical.byContradiction (fun t => c939 h h1 _x2 t h3 h5 h6)
  have h8 : ¬ p 2 3 := fun t => c6049 h t _x2 _x12 _x26 _x27
  have h9 : p 2 7 := Classical.byContradiction (fun t => c1809 h h1 h0 h5 t h8 h2)
  have h10 : p 3 7 := Classical.byContradiction (fun t => c1755 h h1 _x2 h8 t h5 h6)
  have h11 : p 0 7 := Classical.byContradiction (fun t => c1753 h t _x2 h8 h2 h6 h5)
  have h12 : ¬ p 0 5 := fun t => c1038 h h11 t _x26 _x12 h7 h9
  have h13 : ¬ p 2 5 := fun t => c2392 h _x12 h4 h10 h9 t _x26
  exact c1619 h h12 h0 h6 h2 h8 h13
theorem c6051 (_x24 : ¬ p 4 6) (_x12 : p 1 6) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 2 := Classical.byContradiction (fun t => c6050 h t _x12 _x26 _x27)
  have h1 : ¬ p 0 3 := fun t => c5541 h t h0
  have h2 : ¬ p 0 4 := fun t => c6043 h t _x26 _x27
  have h3 : ¬ p 0 6 := fun t => c6016 h t _x26 _x27
  have h4 : ¬ p 3 6 := fun t => c5975 h t _x26 _x27
  have h5 : ¬ p 1 7 := fun t => c5871 h t _x26 _x27
  have h6 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h7 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h8 : p 0 1 := Classical.byContradiction (fun t => c1319 h h1 t h5 h7 _x24 h4)
  have h9 : ¬ p 2 7 := fun t => c1000 h h0 h8 _x12 _x26 _x27 t
  have h10 : p 2 6 := Classical.byContradiction (fun t => c1787 h h2 h1 h4 t h9 h7)
  have h11 : p 2 3 := Classical.byContradiction (fun t => c1779 h h3 h1 t h9 h7 _x24)
  have h12 : ¬ p 3 5 := fun t => c380 h h0 h8 h6 t _x26 h10
  have h13 : ¬ p 0 5 := fun t => c376 h t h8 h6 h11 h10 _x26
  have h14 : p 1 5 := Classical.byContradiction (fun t => c1247 h h2 h1 h12 t h5 h7)
  have h15 : p 0 7 := Classical.byContradiction (fun t => c2013 h t h13 h12 h4 _x24 h7)
  exact c1018 h h15 h0 h10 _x12 h14 _x27
theorem c6052 (_x7 : p 0 7) (_x12 : p 1 6) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 4 6 := Classical.byContradiction (fun t => c6051 h t _x12 _x26 _x27)
  have h1 : p 0 2 := Classical.byContradiction (fun t => c6050 h t _x12 _x26 _x27)
  have h2 : ¬ p 0 3 := fun t => c5541 h t h1
  have h3 : ¬ p 0 4 := fun t => c6043 h t _x26 _x27
  have h4 : ¬ p 0 6 := fun t => c6016 h t _x26 _x27
  have h5 : ¬ p 1 7 := fun t => c5871 h t _x26 _x27
  have h6 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h7 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h8 : ¬ p 1 2 := fun t => c1010 h _x7 h1 t _x12 _x26 _x27
  have h9 : ¬ p 2 4 := fun t => c1898 h _x7 h1 t h0 _x26 _x27
  have h10 : p 2 6 := Classical.byContradiction (fun t => c969 h h4 h3 h7 h5 h8 t)
  have h11 : p 3 7 := Classical.byContradiction (fun t => c345 h h3 h2 t h5 h8 h9)
  exact c634 h _x7 h1 h10 _x12 h6 h11
theorem c6053 (_x22 : p 3 7) (_x17 : p 2 6) (_x12 : p 1 6) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 7 := fun t => c6052 h t _x12 _x26 _x27
  have h1 : p 4 6 := Classical.byContradiction (fun t => c6051 h t _x12 _x26 _x27)
  have h2 : ¬ p 0 4 := fun t => c6043 h t _x26 _x27
  have h3 : ¬ p 1 7 := fun t => c5871 h t _x26 _x27
  have h4 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h5 : ¬ p 4 5 := fun t => c2518 h _x12 h4 _x22 _x27 t h1
  have h6 : ¬ p 1 2 := fun t => c2368 h h4 t _x17 _x26 _x27 _x22
  have h7 : ¬ p 2 5 := fun t => c2396 h _x12 h4 _x22 _x27 t _x17
  exact c895 h h0 h2 h5 h7 h6 h3
theorem c6054 (_x8 : ¬ p 1 2) (_x10 : p 1 4) (_x24 : p 4 6) (_x2 : p 0 2) (_x12 : p 1 6) (_x4 : ¬ p 0 4) (_x13 : ¬ p 1 7) (_x9 : p 1 3) (_x25 : ¬ p 4 7) (_x26 : p 5 6) : False := by
  have h0 : ¬ p 0 3 := fun t => c5541 h t _x2
  have h1 : p 2 3 := Classical.byContradiction (fun t => c335 h _x4 h0 t _x8 _x13 _x25)
  have h2 : ¬ p 0 5 := fun t => c424 h t _x2 h1 _x9 _x12 _x26
  have h3 : ¬ p 2 5 := fun t => c2096 h _x10 _x9 h1 t _x26 _x24
  exact c897 h h2 _x4 _x25 _x13 _x8 h3
theorem c6055 (_x22 : ¬ p 3 7) (_x12 : p 1 6) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 4 6 := Classical.byContradiction (fun t => c6051 h t _x12 _x26 _x27)
  have h1 : p 0 2 := Classical.byContradiction (fun t => c6050 h t _x12 _x26 _x27)
  have h2 : ¬ p 0 4 := fun t => c6043 h t _x26 _x27
  have h3 : ¬ p 0 6 := fun t => c6016 h t _x26 _x27
  have h4 : ¬ p 3 6 := fun t => c5975 h t _x26 _x27
  have h5 : ¬ p 1 7 := fun t => c5871 h t _x26 _x27
  have h6 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h7 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h8 : p 1 4 := Classical.byContradiction (fun t => c1343 h h3 h2 t h5 _x22 h4)
  have h9 : p 1 2 := Classical.byContradiction (fun t => c6054 h t h8 h0 h1 _x12 h2 h5 h6 h7 _x26)
  have h10 : ¬ p 0 5 := fun t => c724 h t h1 h9 h8 h0 _x26
  have h11 : ¬ p 2 7 := fun t => c2448 h h8 h9 t _x27 _x26 h0
  have h12 : p 4 5 := Classical.byContradiction (fun t => c2019 h h3 h10 t h7 _x22 h4)
  have h13 : p 2 3 := Classical.byContradiction (fun t => c1809 h h3 h2 h7 h11 t h4)
  have h14 : p 2 4 := Classical.byContradiction (fun t => c1799 h h3 h2 t h11 _x22 h4)
  exact c2090 h _x12 h6 h13 h14 h12 _x26
theorem c6056 (_x12 : p 1 6) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 4 := fun t => c6043 h t _x26 _x27
  have h1 : ¬ p 0 6 := fun t => c6016 h t _x26 _x27
  have h2 : ¬ p 3 6 := fun t => c5975 h t _x26 _x27
  have h3 : ¬ p 1 7 := fun t => c5871 h t _x26 _x27
  have h4 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h5 : p 0 2 := Classical.byContradiction (fun t => c6050 h t _x12 _x26 _x27)
  have h6 : ¬ p 0 3 := fun t => c5541 h t h5
  have h7 : p 4 6 := Classical.byContradiction (fun t => c6051 h t _x12 _x26 _x27)
  have h8 : ¬ p 0 7 := fun t => c6052 h t _x12 _x26 _x27
  have h9 : p 3 7 := Classical.byContradiction (fun t => c6055 h t _x12 _x26 _x27)
  have h10 : ¬ p 1 4 := fun t => c2520 h t h4 h9 _x27 _x26 h7
  have h11 : ¬ p 4 5 := fun t => c2518 h _x12 h4 h9 _x27 t h7
  have h12 : ¬ p 2 6 := fun t => c6053 h h9 t _x12 _x26 _x27
  have h13 : p 3 4 := Classical.byContradiction (fun t => c1363 h h8 h1 h2 t h10 h3)
  have h14 : p 1 2 := Classical.byContradiction (fun t => c655 h h8 h6 h2 h12 t h3)
  have h15 : p 2 5 := Classical.byContradiction (fun t => c1591 h h0 h6 h2 h12 t h11)
  exact c2076 h h4 h14 h15 _x26 h7 h13
theorem c6057 (_x22 : p 3 7) (_x24 : p 4 6) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 1 7 := fun t => c5871 h t _x26 _x27
  have h1 : ¬ p 1 6 := fun t => c6056 h t _x26 _x27
  have h2 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h3 : ¬ p 0 6 := fun t => c6016 h t _x26 _x27
  have h4 : ¬ p 0 4 := fun t => c6043 h t _x26 _x27
  have h5 : ¬ p 3 6 := fun t => c5975 h t _x26 _x27
  have h6 : p 0 3 := Classical.byContradiction (fun t => c1331 h h4 t h5 h1 h0 h2)
  have h7 : ¬ p 0 2 := fun t => c5541 h h6 t
  have h8 : p 2 4 := Classical.byContradiction (fun t => c943 h h3 h7 t h2 h0 h1)
  have h9 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h10 : ¬ p 1 4 := fun t => c2520 h t h9 _x22 _x27 _x26 _x24
  have h11 : ¬ p 2 3 := fun t => c2592 h h8 t _x22 _x27 _x26 _x24
  exact c187 h h4 h7 h11 h5 h1 h10
theorem c6058 (_x24 : p 4 6) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h1 : ¬ p 1 7 := fun t => c5871 h t _x26 _x27
  have h2 : ¬ p 1 6 := fun t => c6056 h t _x26 _x27
  have h3 : ¬ p 0 4 := fun t => c6043 h t _x26 _x27
  have h4 : ¬ p 3 6 := fun t => c5975 h t _x26 _x27
  have h5 : p 0 3 := Classical.byContradiction (fun t => c1331 h h3 t h4 h2 h1 h0)
  have h6 : ¬ p 0 2 := fun t => c5541 h h5 t
  have h7 : p 2 6 := Classical.byContradiction (fun t => c947 h h3 h6 t h2 h1 h0)
  have h8 : ¬ p 0 6 := fun t => c6016 h t _x26 _x27
  have h9 : ¬ p 3 7 := fun t => c6057 h t _x24 _x26 _x27
  have h10 : p 1 4 := Classical.byContradiction (fun t => c1343 h h8 h3 t h1 h9 h4)
  have h11 : p 2 3 := Classical.byContradiction (fun t => c631 h h8 h6 t h9 h1 h2)
  have h12 : p 0 1 := Classical.byContradiction (fun t => c1307 h h3 t h2 h4 h9 h0)
  exact c154 h h5 h12 h10 _x24 h7 h11
theorem c6059 (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h1 : p 1 3 := Classical.byContradiction (fun t => c5755 h t _x26 _x27)
  have h2 : ¬ p 1 7 := fun t => c5871 h t _x26 _x27
  have h3 : ¬ p 3 6 := fun t => c5975 h t _x26 _x27
  have h4 : ¬ p 0 6 := fun t => c6016 h t _x26 _x27
  have h5 : ¬ p 0 4 := fun t => c6043 h t _x26 _x27
  have h6 : ¬ p 1 6 := fun t => c6056 h t _x26 _x27
  have h7 : p 0 3 := Classical.byContradiction (fun t => c1331 h h5 t h3 h6 h2 h0)
  have h8 : ¬ p 0 2 := fun t => c5541 h h7 t
  have h9 : p 2 4 := Classical.byContradiction (fun t => c943 h h4 h8 t h0 h2 h6)
  have h10 : p 2 6 := Classical.byContradiction (fun t => c947 h h5 h8 t h6 h2 h0)
  have h11 : ¬ p 4 6 := fun t => c6058 h t _x26 _x27
  have h12 : p 1 2 := Classical.byContradiction (fun t => c939 h h4 h8 t h2 h0 h11)
  have h13 : ¬ p 3 7 := fun t => c2368 h h1 h12 h10 _x26 _x27 t
  have h14 : ¬ p 0 5 := fun t => c448 h t h7 h1 h12 h10 _x26
  have h15 : p 1 4 := Classical.byContradiction (fun t => c1343 h h4 h5 t h2 h13 h3)
  have h16 : p 3 5 := Classical.byContradiction (fun t => c2015 h h4 h14 t h13 h0 h11)
  exact c2116 h h15 h1 h16 _x26 h10 h9
theorem c6060 (_x6 : ¬ p 0 6) (_x13 : ¬ p 1 7) (_x10 : p 1 4) (_x21 : ¬ p 3 6) (_x2 : ¬ p 0 2) (_x22 : ¬ p 3 7) (_x4 : ¬ p 0 4) (_x24 : ¬ p 4 6) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 3 := Classical.byContradiction (fun t => c1337 h _x4 t _x22 _x13 _x12 _x24)
  have h1 : p 2 7 := Classical.byContradiction (fun t => c1771 h _x4 _x2 t _x22 _x21 _x24)
  have h2 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h3 : p 3 4 := Classical.byContradiction (fun t => c1347 h _x6 _x4 t _x22 _x13 _x12)
  have h4 : p 1 2 := Classical.byContradiction (fun t => c627 h _x6 _x2 t _x13 _x22 _x21)
  have h5 : ¬ p 0 7 := fun t => c342 h t h0 h3 _x10 h4 h1
  have h6 : ¬ p 3 5 := fun t => c2206 h _x10 h4 h1 _x27 t h3
  exact c2005 h h5 _x4 _x24 h2 h6 _x22
theorem c6061 (_x20 : ¬ p 3 5) (_x13 : ¬ p 1 7) (_x10 : p 1 4) (_x21 : ¬ p 3 6) (_x2 : ¬ p 0 2) (_x22 : ¬ p 3 7) (_x4 : ¬ p 0 4) (_x24 : ¬ p 4 6) (_x12 : ¬ p 1 6) (_x26 : ¬ p 5 6) : False := by
  have h0 : p 0 1 := Classical.byContradiction (fun t => c1315 h _x4 t _x13 _x22 _x21 _x24)
  have h1 : p 0 3 := Classical.byContradiction (fun t => c1337 h _x4 t _x22 _x13 _x12 _x24)
  have h2 : p 2 5 := Classical.byContradiction (fun t => c1539 h _x4 _x2 t _x20 _x21 _x24)
  have h3 : p 4 5 := Classical.byContradiction (fun t => c2563 h _x13 _x12 _x24 t _x20 _x22)
  have h4 : p 2 3 := Classical.byContradiction (fun t => c1519 h _x4 _x2 t _x20 _x26 _x24)
  exact c34 h h1 h0 _x10 h3 h2 h4
theorem c6062 (_x13 : ¬ p 1 7) (_x10 : p 1 4) (_x21 : ¬ p 3 6) (_x2 : ¬ p 0 2) (_x22 : ¬ p 3 7) (_x4 : ¬ p 0 4) (_x24 : ¬ p 4 6) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : p 2 7 := Classical.byContradiction (fun t => c1771 h _x4 _x2 t _x22 _x21 _x24)
  have h1 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h2 : p 0 3 := Classical.byContradiction (fun t => c1337 h _x4 t _x22 _x13 _x12 _x24)
  have h3 : p 0 1 := Classical.byContradiction (fun t => c1315 h _x4 t _x13 _x22 _x21 _x24)
  have h4 : p 0 6 := Classical.byContradiction (fun t => c6060 h t _x13 _x10 _x21 _x2 _x22 _x4 _x24 _x12 _x27)
  have h5 : p 3 5 := Classical.byContradiction (fun t => c6061 h t _x13 _x10 _x21 _x2 _x22 _x4 _x24 _x12 h1)
  have h6 : ¬ p 4 7 := fun t => c1200 h h2 h3 _x10 t _x27 h5
  have h7 : ¬ p 2 6 := fun t => c1856 h h4 h2 h5 _x27 h0 t
  exact c1763 h _x4 _x2 h7 _x21 _x22 h6
theorem c6063 (_x1 : p 0 1) (_x20 : p 3 5) (_x3 : p 0 3) (_x10 : p 1 4) (_x21 : ¬ p 3 6) (_x2 : ¬ p 0 2) (_x22 : ¬ p 3 7) (_x4 : ¬ p 0 4) (_x24 : ¬ p 4 6) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : p 1 7 := Classical.byContradiction (fun t => c6062 h t _x10 _x21 _x2 _x22 _x4 _x24 _x12 _x27)
  have h1 : p 2 7 := Classical.byContradiction (fun t => c1771 h _x4 _x2 t _x22 _x21 _x24)
  have h2 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h3 : ¬ p 2 5 := fun t => c520 h _x3 _x1 h0 h1 t _x20
  have h4 : ¬ p 4 7 := fun t => c1200 h _x3 _x1 _x10 t _x27 _x20
  have h5 : ¬ p 1 2 := fun t => c492 h _x3 _x1 t h1 _x27 _x20
  have h6 : p 0 7 := Classical.byContradiction (fun t => c1829 h t _x2 h3 h2 _x21 _x22)
  have h7 : p 0 5 := Classical.byContradiction (fun t => c777 h t _x4 _x24 _x12 h5 h3)
  have h8 : p 1 3 := Classical.byContradiction (fun t => c291 h _x4 _x2 h5 t _x22 h4)
  exact c5799 h _x10 h5 h7 h3 _x12 _x3 _x21 h6 h0 h8 _x27
theorem c6064 (_x8 : ¬ p 1 2) (_x3 : p 0 3) (_x13 : p 1 7) (_x21 : ¬ p 3 6) (_x2 : ¬ p 0 2) (_x22 : ¬ p 3 7) (_x4 : ¬ p 0 4) (_x24 : ¬ p 4 6) (_x12 : ¬ p 1 6) (_x26 : ¬ p 5 6) : False := by
  have h0 : p 1 5 := Classical.byContradiction (fun t => c727 h _x4 _x2 _x8 t _x26 _x24)
  have h1 : p 3 4 := Classical.byContradiction (fun t => c177 h _x4 _x2 _x8 _x12 _x21 t)
  have h2 : p 0 7 := Classical.byContradiction (fun t => c625 h t _x2 _x8 _x12 _x21 _x22)
  have h3 : p 4 5 := Classical.byContradiction (fun t => c731 h _x4 _x2 _x8 _x12 _x26 t)
  exact c1242 h h2 _x3 h1 h3 h0 _x13
theorem c6065 (_x20 : p 3 5) (_x3 : p 0 3) (_x10 : p 1 4) (_x21 : ¬ p 3 6) (_x2 : ¬ p 0 2) (_x22 : ¬ p 3 7) (_x4 : ¬ p 0 4) (_x24 : ¬ p 4 6) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h1 : p 1 7 := Classical.byContradiction (fun t => c6062 h t _x10 _x21 _x2 _x22 _x4 _x24 _x12 _x27)
  have h2 : p 1 2 := Classical.byContradiction (fun t => c6064 h t _x3 h1 _x21 _x2 _x22 _x4 _x24 _x12 h0)
  have h3 : p 2 7 := Classical.byContradiction (fun t => c1771 h _x4 _x2 t _x22 _x21 _x24)
  have h4 : ¬ p 0 1 := fun t => c6063 h t _x20 _x3 _x10 _x21 _x2 _x22 _x4 _x24 _x12 _x27
  have h5 : p 4 7 := Classical.byContradiction (fun t => c1307 h _x4 h4 _x12 _x21 _x22 t)
  have h6 : ¬ p 3 4 := fun t => c2206 h _x10 h2 h3 _x27 _x20 t
  have h7 : ¬ p 2 3 := fun t => c2168 h _x10 h2 t _x20 _x27 h5
  exact c167 h _x2 h4 _x12 _x24 h6 h7
theorem c6066 (_x3 : p 0 3) (_x10 : p 1 4) (_x21 : ¬ p 3 6) (_x2 : ¬ p 0 2) (_x22 : ¬ p 3 7) (_x4 : ¬ p 0 4) (_x24 : ¬ p 4 6) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : p 1 7 := Classical.byContradiction (fun t => c6062 h t _x10 _x21 _x2 _x22 _x4 _x24 _x12 _x27)
  have h1 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h2 : p 1 2 := Classical.byContradiction (fun t => c6064 h t _x3 h0 _x21 _x2 _x22 _x4 _x24 _x12 h1)
  have h3 : ¬ p 3 5 := fun t => c6065 h t _x3 _x10 _x21 _x2 _x22 _x4 _x24 _x12 _x27
  have h4 : p 2 5 := Classical.byContradiction (fun t => c1539 h _x4 _x2 t h3 _x21 _x24)
  have h5 : p 0 7 := Classical.byContradiction (fun t => c2005 h t _x4 _x24 h1 h3 _x22)
  have h6 : p 2 3 := Classical.byContradiction (fun t => c1519 h _x4 _x2 t h3 h1 _x24)
  have h7 : ¬ p 1 3 := fun t => c566 h h5 _x3 t h2 h4 _x27
  have h8 : ¬ p 1 5 := fun t => c578 h h5 _x3 h6 h4 t h0
  have h9 : ¬ p 0 5 := fun t => c576 h t _x3 h6 h2 h0 _x27
  exact c1163 h h9 _x4 _x24 _x21 h7 h8
theorem c6067 (_x20 : ¬ p 3 5) (_x10 : p 1 4) (_x21 : ¬ p 3 6) (_x2 : ¬ p 0 2) (_x22 : ¬ p 3 7) (_x4 : ¬ p 0 4) (_x24 : ¬ p 4 6) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 3 := fun t => c6066 h t _x10 _x21 _x2 _x22 _x4 _x24 _x12 _x27
  have h1 : p 1 7 := Classical.byContradiction (fun t => c6062 h t _x10 _x21 _x2 _x22 _x4 _x24 _x12 _x27)
  have h2 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h3 : p 2 4 := Classical.byContradiction (fun t => c1535 h h0 _x2 t _x24 h2 _x20)
  have h4 : p 2 5 := Classical.byContradiction (fun t => c1539 h _x4 _x2 t _x20 _x21 _x24)
  have h5 : p 0 7 := Classical.byContradiction (fun t => c2005 h t _x4 _x24 h2 _x20 _x22)
  have h6 : p 2 3 := Classical.byContradiction (fun t => c1519 h _x4 _x2 t _x20 h2 _x24)
  have h7 : ¬ p 0 1 := fun t => c806 h h5 t _x10 h3 h4 _x27
  have h8 : ¬ p 3 4 := fun t => c2254 h h1 _x10 t h6 h4 _x27
  exact c1101 h _x4 h7 _x12 h2 _x20 h8
theorem c6068 (_x14 : p 2 3) (_x20 : p 3 5) (_x3 : ¬ p 0 3) (_x13 : p 1 7) (_x10 : p 1 4) (_x18 : p 2 7) (_x21 : ¬ p 3 6) (_x2 : ¬ p 0 2) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h1 : ¬ p 2 4 := fun t => c2246 h _x13 _x10 t _x14 _x20 _x27
  have h2 : ¬ p 4 5 := fun t => c2264 h _x13 _x10 t _x20 _x14 _x18
  exact c1531 h _x3 _x2 h1 h2 h0 _x21
theorem c6069 (_x8 : p 1 2) (_x9 : p 1 3) (_x14 : ¬ p 2 3) (_x20 : p 3 5) (_x10 : p 1 4) (_x18 : p 2 7) (_x21 : ¬ p 3 6) (_x2 : ¬ p 0 2) (_x22 : ¬ p 3 7) (_x24 : ¬ p 4 6) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h1 : ¬ p 3 4 := fun t => c2206 h _x10 _x8 _x18 _x27 _x20 t
  have h2 : p 0 5 := Classical.byContradiction (fun t => c1515 h t _x2 _x14 h1 _x24 h0)
  have h3 : p 0 1 := Classical.byContradiction (fun t => c167 h _x2 t _x12 _x24 h1 _x14)
  have h4 : ¬ p 2 4 := fun t => c808 h h2 h3 _x10 t _x18 _x27
  have h5 : ¬ p 0 7 := fun t => c598 h t h2 _x20 _x9 _x8 _x18
  exact c1757 h h5 _x2 h4 _x24 _x21 _x22
theorem c6070 (_x10 : p 1 4) (_x21 : ¬ p 3 6) (_x2 : ¬ p 0 2) (_x22 : ¬ p 3 7) (_x4 : ¬ p 0 4) (_x24 : ¬ p 4 6) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : p 2 7 := Classical.byContradiction (fun t => c1771 h _x4 _x2 t _x22 _x21 _x24)
  have h1 : p 1 7 := Classical.byContradiction (fun t => c6062 h t _x10 _x21 _x2 _x22 _x4 _x24 _x12 _x27)
  have h2 : ¬ p 0 3 := fun t => c6066 h t _x10 _x21 _x2 _x22 _x4 _x24 _x12 _x27
  have h3 : p 3 5 := Classical.byContradiction (fun t => c6067 h t _x10 _x21 _x2 _x22 _x4 _x24 _x12 _x27)
  have h4 : ¬ p 2 3 := fun t => c6068 h t h3 h2 h1 _x10 h0 _x21 _x2 _x27
  have h5 : p 1 3 := Classical.byContradiction (fun t => c183 h _x4 _x2 h4 t _x12 _x24)
  have h6 : ¬ p 1 2 := fun t => c6069 h t h5 h4 h3 _x10 h0 _x21 _x2 _x22 _x24 _x12 _x27
  exact c215 h _x4 h2 h4 h6 _x12 _x24
theorem c6071 (_x3 : ¬ p 0 3) (_x10 : ¬ p 1 4) (_x21 : ¬ p 3 6) (_x2 : ¬ p 0 2) (_x22 : ¬ p 3 7) (_x4 : ¬ p 0 4) (_x24 : ¬ p 4 6) (_x12 : ¬ p 1 6) (_x26 : ¬ p 5 6) : False := by
  have h0 : p 2 3 := Classical.byContradiction (fun t => c187 h _x4 _x2 t _x21 _x12 _x10)
  have h1 : p 0 7 := Classical.byContradiction (fun t => c1341 h t _x4 _x10 _x12 _x21 _x22)
  have h2 : p 2 7 := Classical.byContradiction (fun t => c1771 h _x4 _x2 t _x22 _x21 _x24)
  have h3 : p 1 7 := Classical.byContradiction (fun t => c1337 h _x4 _x3 _x22 t _x12 _x24)
  have h4 : p 1 5 := Classical.byContradiction (fun t => c1139 h _x4 _x3 _x21 _x26 t _x10)
  have h5 : p 2 4 := Classical.byContradiction (fun t => c191 h _x3 _x2 t _x10 _x12 _x21)
  have h6 : p 3 5 := Classical.byContradiction (fun t => c1131 h _x4 _x3 t _x26 _x12 _x10)
  have h7 : ¬ p 0 1 := fun t => c510 h h1 t h4 h6 h0 h2
  have h8 : ¬ p 4 7 := fun t => c2274 h h3 h4 h6 h0 h5 t
  exact c1311 h _x3 h7 _x12 _x24 h8 _x22
theorem c6072 (_x13 : p 1 7) (_x20 : p 3 5) (_x3 : p 0 3) (_x16 : p 2 5) (_x7 : p 0 7) (_x21 : ¬ p 3 6) (_x2 : ¬ p 0 2) (_x22 : ¬ p 3 7) (_x4 : ¬ p 0 4) (_x24 : ¬ p 4 6) (_x12 : ¬ p 1 6) (_x26 : ¬ p 5 6) : False := by
  have h0 : ¬ p 1 2 := fun t => c584 h _x7 _x3 _x20 _x16 t _x13
  exact c6064 h h0 _x3 _x13 _x21 _x2 _x22 _x4 _x24 _x12 _x26
theorem c6073 (_x20 : p 3 5) (_x21 : ¬ p 3 6) (_x2 : ¬ p 0 2) (_x22 : ¬ p 3 7) (_x4 : ¬ p 0 4) (_x24 : ¬ p 4 6) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h1 : ¬ p 1 4 := fun t => c6070 h t _x21 _x2 _x22 _x4 _x24 _x12 _x27
  have h2 : p 0 3 := Classical.byContradiction (fun t => c6071 h t h1 _x21 _x2 _x22 _x4 _x24 _x12 h0)
  have h3 : p 2 5 := Classical.byContradiction (fun t => c747 h _x4 _x2 t h0 _x12 h1)
  have h4 : p 2 3 := Classical.byContradiction (fun t => c187 h _x4 _x2 t _x21 _x12 h1)
  have h5 : p 0 7 := Classical.byContradiction (fun t => c1341 h t _x4 h1 _x12 _x21 _x22)
  have h6 : p 2 7 := Classical.byContradiction (fun t => c1771 h _x4 _x2 t _x22 _x21 _x24)
  have h7 : ¬ p 1 7 := fun t => c6072 h t _x20 h2 h3 h5 _x21 _x2 _x22 _x4 _x24 _x12 h0
  have h8 : p 0 1 := Classical.byContradiction (fun t => c1315 h _x4 t h7 _x22 _x21 _x24)
  have h9 : ¬ p 1 2 := fun t => c492 h h2 h8 t h6 _x27 _x20
  have h10 : ¬ p 1 5 := fun t => c514 h h2 h8 t _x27 h6 h4
  exact c727 h _x4 _x2 h9 h10 h0 _x24
theorem c6074 (_x21 : ¬ p 3 6) (_x2 : ¬ p 0 2) (_x22 : ¬ p 3 7) (_x4 : ¬ p 0 4) (_x24 : ¬ p 4 6) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h1 : ¬ p 1 4 := fun t => c6070 h t _x21 _x2 _x22 _x4 _x24 _x12 _x27
  have h2 : p 2 3 := Classical.byContradiction (fun t => c187 h _x4 _x2 t _x21 _x12 h1)
  have h3 : p 0 3 := Classical.byContradiction (fun t => c6071 h t h1 _x21 _x2 _x22 _x4 _x24 _x12 h0)
  have h4 : ¬ p 3 5 := fun t => c6073 h t _x21 _x2 _x22 _x4 _x24 _x12 _x27
  have h5 : p 1 7 := Classical.byContradiction (fun t => c2533 h t h1 _x24 h0 h4 _x22)
  have h6 : p 0 5 := Classical.byContradiction (fun t => c1147 h t _x4 h1 _x12 _x21 h4)
  have h7 : p 1 2 := Classical.byContradiction (fun t => c6064 h t h3 h5 _x21 _x2 _x22 _x4 _x24 _x12 h0)
  exact c576 h h6 h3 h2 h7 h5 _x27
theorem c6075 (_x8 : p 1 2) (_x13 : p 1 7) (_x7 : p 0 7) (_x20 : ¬ p 3 5) (_x3 : p 0 3) (_x21 : p 3 6) (_x2 : ¬ p 0 2) (_x4 : ¬ p 0 4) (_x24 : ¬ p 4 6) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h1 : p 2 3 := Classical.byContradiction (fun t => c1519 h _x4 _x2 t _x20 h0 _x24)
  have h2 : ¬ p 1 5 := fun t => c574 h _x7 _x3 h1 _x8 t _x27
  have h3 : ¬ p 0 5 := fun t => c576 h t _x3 h1 _x8 _x13 _x27
  have h4 : ¬ p 2 6 := fun t => c656 h _x7 _x3 _x21 t _x8 _x13
  have h5 : p 2 5 := Classical.byContradiction (fun t => c743 h _x4 _x2 t h2 _x12 _x24)
  have h6 : p 1 3 := Classical.byContradiction (fun t => c437 h h3 _x2 h4 _x12 t _x20)
  exact c566 h _x7 _x3 h6 _x8 h5 _x27
theorem c6076 (_x13 : p 1 7) (_x20 : ¬ p 3 5) (_x3 : p 0 3) (_x2 : ¬ p 0 2) (_x22 : ¬ p 3 7) (_x4 : ¬ p 0 4) (_x24 : ¬ p 4 6) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h1 : p 2 3 := Classical.byContradiction (fun t => c1519 h _x4 _x2 t _x20 h0 _x24)
  have h2 : p 0 7 := Classical.byContradiction (fun t => c2005 h t _x4 _x24 h0 _x20 _x22)
  have h3 : p 3 6 := Classical.byContradiction (fun t => c6074 h t _x2 _x22 _x4 _x24 _x12 _x27)
  have h4 : ¬ p 1 2 := fun t => c6075 h t _x13 h2 _x20 _x3 h3 _x2 _x4 _x24 _x12 _x27
  have h5 : p 1 5 := Classical.byContradiction (fun t => c727 h _x4 _x2 h4 t h0 _x24)
  have h6 : p 2 7 := Classical.byContradiction (fun t => c2369 h _x12 h4 t _x22 _x20 h0)
  have h7 : p 4 5 := Classical.byContradiction (fun t => c731 h _x4 _x2 h4 _x12 h0 t)
  have h8 : ¬ p 0 1 := fun t => c514 h _x3 t h5 _x27 h6 h1
  have h9 : ¬ p 3 4 := fun t => c2280 h _x13 h5 h7 t h1 h6
  exact c1101 h _x4 h8 _x12 h0 _x20 h9
theorem c6077 (_x20 : ¬ p 3 5) (_x3 : p 0 3) (_x2 : ¬ p 0 2) (_x22 : ¬ p 3 7) (_x4 : ¬ p 0 4) (_x24 : ¬ p 4 6) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h1 : p 0 7 := Classical.byContradiction (fun t => c2005 h t _x4 _x24 h0 _x20 _x22)
  have h2 : p 2 3 := Classical.byContradiction (fun t => c1519 h _x4 _x2 t _x20 h0 _x24)
  have h3 : ¬ p 1 7 := fun t => c6076 h t _x20 _x3 _x2 _x22 _x4 _x24 _x12 _x27
  have h4 : p 2 7 := Classical.byContradiction (fun t => c953 h _x4 _x2 t h3 _x12 _x24)
  have h5 : p 1 4 := Classical.byContradiction (fun t => c2533 h h3 t _x24 h0 _x20 _x22)
  have h6 : p 4 5 := Classical.byContradiction (fun t => c2563 h h3 _x12 _x24 t _x20 _x22)
  have h7 : ¬ p 1 3 := fun t => c2220 h h5 t h2 h4 _x27 h6
  have h8 : ¬ p 2 4 := fun t => c1682 h h1 _x3 h2 t h6 _x27
  have h9 : p 0 1 := Classical.byContradiction (fun t => c1063 h _x4 t h7 _x20 h0 _x24)
  have h10 : p 2 5 := Classical.byContradiction (fun t => c2109 h _x12 h7 _x20 t h8 _x24)
  exact c34 h _x3 h9 h5 h6 h10 h2
theorem c6078 (_x1 : p 0 1) (_x14 : p 2 3) (_x18 : p 2 7) (_x20 : p 3 5) (_x3 : p 0 3) (_x2 : ¬ p 0 2) (_x4 : ¬ p 0 4) (_x24 : ¬ p 4 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h1 : ¬ p 1 2 := fun t => c492 h _x3 _x1 t _x18 _x27 _x20
  have h2 : ¬ p 1 5 := fun t => c514 h _x3 _x1 t _x27 _x18 _x14
  exact c727 h _x4 _x2 h1 h2 h0 _x24
theorem c6079 (_x8 : ¬ p 1 2) (_x7 : p 0 7) (_x1 : ¬ p 0 1) (_x13 : ¬ p 1 7) (_x3 : p 0 3) (_x2 : ¬ p 0 2) (_x22 : ¬ p 3 7) (_x4 : ¬ p 0 4) (_x24 : ¬ p 4 6) (_x12 : ¬ p 1 6) (_x26 : ¬ p 5 6) : False := by
  have h0 : p 2 7 := Classical.byContradiction (fun t => c953 h _x4 _x2 t _x13 _x12 _x24)
  have h1 : p 3 4 := Classical.byContradiction (fun t => c297 h _x4 _x2 _x8 _x13 _x22 t)
  have h2 : p 4 5 := Classical.byContradiction (fun t => c731 h _x4 _x2 _x8 _x12 _x26 t)
  have h3 : p 2 5 := Classical.byContradiction (fun t => c679 h _x4 _x1 _x8 t _x26 _x24)
  exact c1698 h _x7 _x3 h1 h2 h3 h0
theorem c6080 (_x7 : p 0 7) (_x14 : p 2 3) (_x13 : ¬ p 1 7) (_x3 : p 0 3) (_x2 : ¬ p 0 2) (_x22 : ¬ p 3 7) (_x4 : ¬ p 0 4) (_x24 : ¬ p 4 6) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : p 3 5 := Classical.byContradiction (fun t => c6077 h t _x3 _x2 _x22 _x4 _x24 _x12 _x27)
  have h1 : p 2 7 := Classical.byContradiction (fun t => c953 h _x4 _x2 t _x13 _x12 _x24)
  have h2 : ¬ p 0 1 := fun t => c6078 h t _x14 h1 h0 _x3 _x2 _x4 _x24 _x27
  have h3 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h4 : p 1 2 := Classical.byContradiction (fun t => c6079 h t _x7 h2 _x13 _x3 _x2 _x22 _x4 _x24 _x12 h3)
  have h5 : ¬ p 1 5 := fun t => c574 h _x7 _x3 _x14 h4 t _x27
  have h6 : p 2 5 := Classical.byContradiction (fun t => c743 h _x4 _x2 t h5 _x12 _x24)
  have h7 : p 3 4 := Classical.byContradiction (fun t => c2551 h _x13 h5 h3 _x24 t _x22)
  have h8 : p 2 4 := Classical.byContradiction (fun t => c707 h _x2 h2 h5 h3 _x24 t)
  exact c1694 h _x7 _x3 h7 h8 h6 _x27
theorem c6081 (_x14 : p 2 3) (_x13 : ¬ p 1 7) (_x3 : p 0 3) (_x2 : ¬ p 0 2) (_x22 : ¬ p 3 7) (_x4 : ¬ p 0 4) (_x24 : ¬ p 4 6) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : p 2 7 := Classical.byContradiction (fun t => c953 h _x4 _x2 t _x13 _x12 _x24)
  have h1 : p 3 5 := Classical.byContradiction (fun t => c6077 h t _x3 _x2 _x22 _x4 _x24 _x12 _x27)
  have h2 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h3 : ¬ p 0 1 := fun t => c6078 h t _x14 h0 h1 _x3 _x2 _x4 _x24 _x27
  have h4 : ¬ p 0 7 := fun t => c6080 h t _x14 _x13 _x3 _x2 _x22 _x4 _x24 _x12 _x27
  have h5 : p 1 3 := Classical.byContradiction (fun t => c1349 h h4 _x4 _x24 _x12 t _x22)
  have h6 : p 1 5 := Classical.byContradiction (fun t => c1477 h h4 _x4 _x24 h2 t _x13)
  have h7 : p 2 4 := Classical.byContradiction (fun t => c941 h h4 _x2 t _x24 _x12 _x13)
  have h8 : p 3 4 := Classical.byContradiction (fun t => c1309 h h4 h3 _x12 _x24 t _x22)
  exact c2224 h h6 h5 h8 h7 h0 _x27
theorem c6082 (_x13 : ¬ p 1 7) (_x3 : p 0 3) (_x2 : ¬ p 0 2) (_x22 : ¬ p 3 7) (_x4 : ¬ p 0 4) (_x24 : ¬ p 4 6) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : p 3 5 := Classical.byContradiction (fun t => c6077 h t _x3 _x2 _x22 _x4 _x24 _x12 _x27)
  have h1 : p 2 7 := Classical.byContradiction (fun t => c953 h _x4 _x2 t _x13 _x12 _x24)
  have h2 : ¬ p 2 3 := fun t => c6081 h t _x13 _x3 _x2 _x22 _x4 _x24 _x12 _x27
  have h3 : p 2 4 := Classical.byContradiction (fun t => c2349 h _x13 _x12 _x24 t h2 _x22)
  have h4 : p 1 4 := Classical.byContradiction (fun t => c307 h _x4 _x2 h2 _x22 _x13 t)
  have h5 : p 1 3 := Classical.byContradiction (fun t => c183 h _x4 _x2 h2 t _x12 _x24)
  exact c2236 h h4 h5 h0 _x27 h1 h3
theorem c6083 (_x18 : p 2 7) (_x15 : p 2 4) (_x14 : ¬ p 2 3) (_x13 : p 1 7) (_x20 : p 3 5) (_x3 : p 0 3) (_x2 : ¬ p 0 2) (_x4 : ¬ p 0 4) (_x24 : ¬ p 4 6) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : p 1 3 := Classical.byContradiction (fun t => c183 h _x4 _x2 _x14 t _x12 _x24)
  have h1 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h2 : ¬ p 1 4 := fun t => c2236 h t h0 _x20 _x27 _x18 _x15
  have h3 : p 2 5 := Classical.byContradiction (fun t => c747 h _x4 _x2 t h1 _x12 h2)
  have h4 : ¬ p 0 1 := fun t => c520 h _x3 t _x13 _x18 h3 _x20
  have h5 : ¬ p 3 4 := fun t => c2222 h _x13 h0 t _x15 h3 _x27
  exact c167 h _x2 h4 _x12 _x24 h5 _x14
theorem c6084 (_x10 : ¬ p 1 4) (_x18 : ¬ p 2 7) (_x15 : p 2 4) (_x9 : p 1 3) (_x13 : p 1 7) (_x21 : p 3 6) (_x2 : ¬ p 0 2) (_x22 : ¬ p 3 7) (_x4 : ¬ p 0 4) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h1 : p 2 5 := Classical.byContradiction (fun t => c747 h _x4 _x2 t h0 _x12 _x10)
  have h2 : ¬ p 3 4 := fun t => c2222 h _x13 _x9 t _x15 h1 _x27
  have h3 : ¬ p 2 6 := fun t => c2386 h _x13 _x9 _x21 t h1 _x27
  exact c2331 h _x12 _x10 h2 _x22 _x18 h3
theorem c6085 (_x19 : ¬ p 3 4) (_x18 : ¬ p 2 7) (_x9 : p 1 3) (_x14 : ¬ p 2 3) (_x13 : p 1 7) (_x21 : p 3 6) (_x2 : ¬ p 0 2) (_x22 : ¬ p 3 7) (_x24 : ¬ p 4 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h1 : p 0 6 := Classical.byContradiction (fun t => c1769 h t _x2 _x18 _x22 _x19 _x24)
  have h2 : p 0 5 := Classical.byContradiction (fun t => c1515 h t _x2 _x14 _x19 _x24 h0)
  exact c1426 h h1 h2 _x27 _x13 _x9 _x21
theorem c6086 (_x15 : p 2 4) (_x14 : ¬ p 2 3) (_x3 : p 0 3) (_x2 : ¬ p 0 2) (_x22 : ¬ p 3 7) (_x4 : ¬ p 0 4) (_x24 : ¬ p 4 6) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : p 1 3 := Classical.byContradiction (fun t => c183 h _x4 _x2 _x14 t _x12 _x24)
  have h1 : p 1 7 := Classical.byContradiction (fun t => c6082 h t _x3 _x2 _x22 _x4 _x24 _x12 _x27)
  have h2 : p 3 5 := Classical.byContradiction (fun t => c6077 h t _x3 _x2 _x22 _x4 _x24 _x12 _x27)
  have h3 : p 3 6 := Classical.byContradiction (fun t => c6074 h t _x2 _x22 _x4 _x24 _x12 _x27)
  have h4 : ¬ p 2 7 := fun t => c6083 h t _x15 _x14 h1 h2 _x3 _x2 _x4 _x24 _x12 _x27
  have h5 : p 1 4 := Classical.byContradiction (fun t => c6084 h t h4 _x15 h0 h1 h3 _x2 _x22 _x4 _x12 _x27)
  have h6 : p 3 4 := Classical.byContradiction (fun t => c6085 h t h4 h0 _x14 h1 h3 _x2 _x22 _x24 _x27)
  have h7 : ¬ p 2 5 := fun t => c2222 h h1 h0 h6 _x15 t _x27
  have h8 : ¬ p 0 5 := fun t => c1240 h t _x3 h6 h5 h1 _x27
  have h9 : ¬ p 1 2 := fun t => c2174 h h1 t _x15 h6 h2 _x27
  exact c777 h h8 _x4 _x24 _x12 h9 h7
theorem c6087 (_x5 : ¬ p 0 5) (_x18 : ¬ p 2 7) (_x15 : ¬ p 2 4) (_x20 : p 3 5) (_x3 : p 0 3) (_x2 : ¬ p 0 2) (_x24 : ¬ p 4 6) (_x12 : ¬ p 1 6) (_x26 : ¬ p 5 6) : False := by
  have h0 : p 4 7 := Classical.byContradiction (fun t => c1915 h _x5 _x2 _x18 t _x24 _x26)
  have h1 : p 0 7 := Classical.byContradiction (fun t => c1951 h t _x5 _x26 _x24 _x15 _x18)
  have h2 : p 1 5 := Classical.byContradiction (fun t => c739 h _x5 _x2 _x15 _x24 _x12 t)
  have h3 : p 1 4 := Classical.byContradiction (fun t => c735 h _x5 _x2 _x15 t _x12 _x26)
  exact c1246 h h1 _x3 _x20 h2 h3 h0
theorem c6088 (_x18 : ¬ p 2 7) (_x15 : ¬ p 2 4) (_x9 : p 1 3) (_x14 : ¬ p 2 3) (_x13 : p 1 7) (_x20 : p 3 5) (_x3 : p 0 3) (_x21 : p 3 6) (_x2 : ¬ p 0 2) (_x22 : ¬ p 3 7) (_x24 : ¬ p 4 6) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h1 : p 3 4 := Classical.byContradiction (fun t => c6085 h t _x18 _x9 _x14 _x13 _x21 _x2 _x22 _x24 _x27)
  have h2 : p 0 5 := Classical.byContradiction (fun t => c6087 h t _x18 _x15 _x20 _x3 _x2 _x24 _x12 h0)
  have h3 : ¬ p 0 6 := fun t => c1426 h t h2 _x27 _x13 _x9 _x21
  have h4 : ¬ p 1 4 := fun t => c1240 h h2 _x3 h1 t _x13 _x27
  have h5 : p 4 7 := Classical.byContradiction (fun t => c1755 h h3 _x2 _x14 _x22 t _x24)
  have h6 : p 0 7 := Classical.byContradiction (fun t => c1821 h t h3 _x24 _x15 _x14 _x22)
  have h7 : p 1 5 := Classical.byContradiction (fun t => c733 h h3 _x2 _x15 h4 t h0)
  exact c1286 h h6 h2 h7 _x9 h1 h5
theorem c6089 (_x5 : p 0 5) (_x18 : p 2 7) (_x9 : p 1 3) (_x14 : ¬ p 2 3) (_x13 : p 1 7) (_x3 : p 0 3) (_x21 : p 3 6) (_x22 : ¬ p 3 7) (_x4 : ¬ p 0 4) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h1 : ¬ p 2 6 := fun t => c1860 h _x5 _x3 _x21 t _x18 _x27
  have h2 : ¬ p 2 5 := fun t => c572 h _x5 _x3 _x9 _x13 _x18 t
  have h3 : ¬ p 0 6 := fun t => c1426 h t _x5 _x27 _x13 _x9 _x21
  exact c5278 h h3 h1 h2 _x14 _x9 _x13 h0 _x22 _x5 _x27 _x4 _x3
theorem c6090 (_x14 : ¬ p 2 3) (_x3 : p 0 3) (_x2 : ¬ p 0 2) (_x22 : ¬ p 3 7) (_x4 : ¬ p 0 4) (_x24 : ¬ p 4 6) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : p 1 7 := Classical.byContradiction (fun t => c6082 h t _x3 _x2 _x22 _x4 _x24 _x12 _x27)
  have h1 : p 3 5 := Classical.byContradiction (fun t => c6077 h t _x3 _x2 _x22 _x4 _x24 _x12 _x27)
  have h2 : p 3 6 := Classical.byContradiction (fun t => c6074 h t _x2 _x22 _x4 _x24 _x12 _x27)
  have h3 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h4 : p 1 3 := Classical.byContradiction (fun t => c183 h _x4 _x2 _x14 t _x12 _x24)
  have h5 : ¬ p 2 4 := fun t => c6086 h t _x14 _x3 _x2 _x22 _x4 _x24 _x12 _x27
  have h6 : p 2 7 := Classical.byContradiction (fun t => c6088 h t h5 h4 _x14 h0 h1 _x3 h2 _x2 _x22 _x24 _x12 _x27)
  have h7 : ¬ p 0 5 := fun t => c6089 h t h6 h4 _x14 h0 _x3 h2 _x22 _x4 _x27
  have h8 : p 1 2 := Classical.byContradiction (fun t => c767 h h7 _x4 h5 t _x12 h3)
  have h9 : p 3 4 := Classical.byContradiction (fun t => c1515 h h7 _x2 _x14 t _x24 h3)
  have h10 : p 1 4 := Classical.byContradiction (fun t => c735 h h7 _x2 h5 t _x12 h3)
  exact c2206 h h10 h8 h6 _x27 h1 h9
theorem c6091 (_x18 : p 2 7) (_x15 : ¬ p 2 4) (_x14 : p 2 3) (_x13 : p 1 7) (_x20 : p 3 5) (_x3 : p 0 3) (_x2 : ¬ p 0 2) (_x4 : ¬ p 0 4) (_x24 : ¬ p 4 6) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h1 : ¬ p 0 1 := fun t => c6078 h t _x14 _x18 _x20 _x3 _x2 _x4 _x24 _x27
  have h2 : p 1 5 := Classical.byContradiction (fun t => c707 h _x2 h1 t h0 _x24 _x15)
  have h3 : p 4 5 := Classical.byContradiction (fun t => c719 h _x2 h1 _x12 h0 t _x15)
  have h4 : ¬ p 0 5 := fun t => c580 h t _x3 _x14 _x18 _x13 h2
  have h5 : ¬ p 1 4 := fun t => c2264 h _x13 t h3 _x20 _x14 _x18
  exact c735 h h4 _x2 _x15 h5 _x12 h0
theorem c6092 (_x15 : ¬ p 2 4) (_x3 : p 0 3) (_x2 : ¬ p 0 2) (_x22 : ¬ p 3 7) (_x4 : ¬ p 0 4) (_x24 : ¬ p 4 6) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : p 2 3 := Classical.byContradiction (fun t => c6090 h t _x3 _x2 _x22 _x4 _x24 _x12 _x27)
  have h1 : p 1 7 := Classical.byContradiction (fun t => c6082 h t _x3 _x2 _x22 _x4 _x24 _x12 _x27)
  have h2 : p 3 5 := Classical.byContradiction (fun t => c6077 h t _x3 _x2 _x22 _x4 _x24 _x12 _x27)
  have h3 : p 3 6 := Classical.byContradiction (fun t => c6074 h t _x2 _x22 _x4 _x24 _x12 _x27)
  have h4 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h5 : ¬ p 2 7 := fun t => c6091 h t _x15 h0 h1 h2 _x3 _x2 _x4 _x24 _x12 _x27
  have h6 : p 0 5 := Classical.byContradiction (fun t => c6087 h t h5 _x15 h2 _x3 _x2 _x24 _x12 h4)
  have h7 : p 1 3 := Classical.byContradiction (fun t => c2319 h _x12 t _x22 h5 _x15 _x24)
  have h8 : ¬ p 0 6 := fun t => c1426 h t h6 _x27 h1 h7 h3
  have h9 : ¬ p 1 2 := fun t => c576 h h6 _x3 h0 t h1 _x27
  have h10 : p 3 4 := Classical.byContradiction (fun t => c1769 h h8 _x2 h5 _x22 t _x24)
  have h11 : p 1 5 := Classical.byContradiction (fun t => c727 h _x4 _x2 h9 t h4 _x24)
  have h12 : p 0 7 := Classical.byContradiction (fun t => c965 h t _x4 _x24 _x12 h9 h5)
  have h13 : p 4 5 := Classical.byContradiction (fun t => c731 h _x4 _x2 h9 _x12 h4 t)
  exact c1242 h h12 _x3 h10 h13 h11 h1
theorem c6093 (_x18 : ¬ p 2 7) (_x15 : p 2 4) (_x27 : p 5 7) (_x10 : ¬ p 1 4) (_x13 : p 1 7) (_x21 : p 3 6) (_x2 : ¬ p 0 2) (_x22 : ¬ p 3 7) (_x4 : ¬ p 0 4) (_x12 : ¬ p 1 6) : False := by
  have h0 : ¬ p 1 3 := fun t => c6084 h _x10 _x18 _x15 t _x13 _x21 _x2 _x22 _x4 _x12 _x27
  exact c321 h _x4 _x2 _x18 _x22 h0 _x10
theorem c6094 (_x9 : ¬ p 1 3) (_x18 : p 2 7) (_x1 : ¬ p 0 1) (_x16 : p 2 5) (_x15 : p 2 4) (_x20 : p 3 5) (_x3 : p 0 3) (_x21 : p 3 6) (_x22 : ¬ p 3 7) (_x4 : ¬ p 0 4) (_x24 : ¬ p 4 6) (_x12 : ¬ p 1 6) : False := by
  have h0 : p 0 7 := Classical.byContradiction (fun t => c1349 h t _x4 _x24 _x12 _x9 _x22)
  have h1 : ¬ p 0 6 := fun t => c1892 h h0 t _x21 _x20 _x16 _x18
  have h2 : ¬ p 4 7 := fun t => c1702 h h0 _x3 _x20 _x16 _x15 t
  exact c1299 h h1 _x1 _x9 _x22 h2 _x24
theorem c6095 (_x3 : p 0 3) (_x2 : ¬ p 0 2) (_x22 : ¬ p 3 7) (_x4 : ¬ p 0 4) (_x24 : ¬ p 4 6) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : p 3 6 := Classical.byContradiction (fun t => c6074 h t _x2 _x22 _x4 _x24 _x12 _x27)
  have h1 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h2 : p 3 5 := Classical.byContradiction (fun t => c6077 h t _x3 _x2 _x22 _x4 _x24 _x12 _x27)
  have h3 : p 1 7 := Classical.byContradiction (fun t => c6082 h t _x3 _x2 _x22 _x4 _x24 _x12 _x27)
  have h4 : p 2 3 := Classical.byContradiction (fun t => c6090 h t _x3 _x2 _x22 _x4 _x24 _x12 _x27)
  have h5 : p 2 4 := Classical.byContradiction (fun t => c6092 h t _x3 _x2 _x22 _x4 _x24 _x12 _x27)
  have h6 : ¬ p 1 4 := fun t => c2246 h h3 t h5 h4 h2 _x27
  have h7 : p 2 5 := Classical.byContradiction (fun t => c747 h _x4 _x2 t h1 _x12 h6)
  have h8 : ¬ p 0 1 := fun t => c526 h _x3 t h3 _x27 h7 h4
  have h9 : p 2 7 := Classical.byContradiction (fun t => c6093 h t h5 _x27 h6 h3 h0 _x2 _x22 _x4 _x12)
  have h10 : p 1 3 := Classical.byContradiction (fun t => c6094 h t h9 h8 h7 h5 h2 _x3 h0 _x22 _x4 _x24 _x12)
  have h11 : ¬ p 4 5 := fun t => c2210 h h3 h10 h4 h5 t _x27
  have h12 : ¬ p 2 6 := fun t => c2386 h h3 h10 h0 t h7 _x27
  have h13 : ¬ p 0 5 := fun t => c572 h t _x3 h10 h3 h9 h7
  exact c749 h h13 _x2 h12 _x12 h6 h11
theorem c6096 (_x9 : p 1 3) (_x16 : p 2 5) (_x15 : p 2 4) (_x14 : p 2 3) (_x13 : p 1 7) (_x3 : ¬ p 0 3) (_x21 : p 3 6) (_x2 : ¬ p 0 2) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h1 : ¬ p 4 5 := fun t => c2210 h _x13 _x9 _x14 _x15 t _x27
  have h2 : ¬ p 3 4 := fun t => c2222 h _x13 _x9 t _x15 _x16 _x27
  have h3 : ¬ p 2 6 := fun t => c2386 h _x13 _x9 _x21 t _x16 _x27
  exact c1559 h _x3 _x2 h3 h0 h1 h2
theorem c6097 (_x20 : p 3 5) (_x15 : p 2 4) (_x14 : p 2 3) (_x2 : ¬ p 0 2) (_x22 : ¬ p 3 7) (_x4 : ¬ p 0 4) (_x24 : ¬ p 4 6) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 3 := fun t => c6095 h t _x2 _x22 _x4 _x24 _x12 _x27
  have h1 : p 1 7 := Classical.byContradiction (fun t => c1337 h _x4 h0 _x22 t _x12 _x24)
  have h2 : p 3 6 := Classical.byContradiction (fun t => c6074 h t _x2 _x22 _x4 _x24 _x12 _x27)
  have h3 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h4 : ¬ p 1 4 := fun t => c2246 h h1 t _x15 _x14 _x20 _x27
  have h5 : p 2 5 := Classical.byContradiction (fun t => c747 h _x4 _x2 t h3 _x12 h4)
  have h6 : p 2 7 := Classical.byContradiction (fun t => c6093 h t _x15 _x27 h4 h1 h2 _x2 _x22 _x4 _x12)
  have h7 : ¬ p 1 3 := fun t => c6096 h t h5 _x15 _x14 h1 h0 h2 _x2 _x27
  have h8 : p 0 5 := Classical.byContradiction (fun t => c1107 h t h0 h7 h4 _x24 h3)
  have h9 : p 0 7 := Classical.byContradiction (fun t => c1349 h t _x4 _x24 _x12 h7 _x22)
  have h10 : p 2 6 := Classical.byContradiction (fun t => c203 h h0 _x2 t _x24 h4 h7)
  exact c1874 h h9 h8 _x20 h2 h10 h6
theorem c6098 (_x15 : p 2 4) (_x14 : p 2 3) (_x2 : ¬ p 0 2) (_x22 : ¬ p 3 7) (_x4 : ¬ p 0 4) (_x24 : ¬ p 4 6) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 3 := fun t => c6095 h t _x2 _x22 _x4 _x24 _x12 _x27
  have h1 : p 1 7 := Classical.byContradiction (fun t => c1337 h _x4 h0 _x22 t _x12 _x24)
  have h2 : p 3 6 := Classical.byContradiction (fun t => c6074 h t _x2 _x22 _x4 _x24 _x12 _x27)
  have h3 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h4 : ¬ p 3 5 := fun t => c6097 h t _x15 _x14 _x2 _x22 _x4 _x24 _x12 _x27
  have h5 : p 1 2 := Classical.byContradiction (fun t => c419 h h0 _x2 t _x12 h3 h4)
  have h6 : p 1 5 := Classical.byContradiction (fun t => c1127 h _x4 h0 h4 t _x12 _x24)
  have h7 : p 0 7 := Classical.byContradiction (fun t => c2005 h t _x4 _x24 h3 h4 _x22)
  have h8 : ¬ p 0 6 := fun t => c672 h h7 t h2 _x14 h5 h1
  have h9 : p 4 7 := Classical.byContradiction (fun t => c2007 h h8 _x4 t _x22 h4 h3)
  have h10 : ¬ p 3 4 := fun t => c2164 h h6 h5 _x14 t h9 _x27
  have h11 : ¬ p 1 3 := fun t => c2212 h h6 t _x14 _x15 h9 _x27
  have h12 : ¬ p 0 5 := fun t => c902 h h7 t h6 h5 _x15 h9
  exact c1151 h h12 _x4 h10 h11 _x12 h3
theorem c6099 (_x5 : ¬ p 0 5) (_x15 : ¬ p 2 4) (_x2 : ¬ p 0 2) (_x22 : ¬ p 3 7) (_x4 : ¬ p 0 4) (_x24 : ¬ p 4 6) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 3 := fun t => c6095 h t _x2 _x22 _x4 _x24 _x12 _x27
  have h1 : p 1 3 := Classical.byContradiction (fun t => c195 h h0 _x2 _x15 _x24 _x12 t)
  have h2 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h3 : p 3 5 := Classical.byContradiction (fun t => c1535 h h0 _x2 _x15 _x24 h2 t)
  have h4 : p 4 7 := Classical.byContradiction (fun t => c1987 h _x5 h0 _x22 t _x24 h2)
  have h5 : p 1 5 := Classical.byContradiction (fun t => c739 h _x5 _x2 _x15 _x24 _x12 t)
  have h6 : p 1 4 := Classical.byContradiction (fun t => c735 h _x5 _x2 _x15 t _x12 h2)
  exact c5578 h h5 _x27 h0 h3 _x4 h6 _x15 _x5 h4 h1 h2
theorem c6100 (_x14 : p 2 3) (_x2 : ¬ p 0 2) (_x22 : ¬ p 3 7) (_x4 : ¬ p 0 4) (_x24 : ¬ p 4 6) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 3 := fun t => c6095 h t _x2 _x22 _x4 _x24 _x12 _x27
  have h1 : p 1 7 := Classical.byContradiction (fun t => c1337 h _x4 h0 _x22 t _x12 _x24)
  have h2 : p 3 6 := Classical.byContradiction (fun t => c6074 h t _x2 _x22 _x4 _x24 _x12 _x27)
  have h3 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h4 : ¬ p 2 4 := fun t => c6098 h t _x14 _x2 _x22 _x4 _x24 _x12 _x27
  have h5 : p 3 5 := Classical.byContradiction (fun t => c1535 h h0 _x2 h4 _x24 h3 t)
  have h6 : p 1 3 := Classical.byContradiction (fun t => c195 h h0 _x2 h4 _x24 _x12 t)
  have h7 : p 0 5 := Classical.byContradiction (fun t => c6099 h t h4 _x2 _x22 _x4 _x24 _x12 _x27)
  have h8 : ¬ p 0 6 := fun t => c1426 h t h7 _x27 h1 h6 h2
  have h9 : p 2 7 := Classical.byContradiction (fun t => c1791 h h8 h0 _x22 t h4 _x24)
  have h10 : ¬ p 0 1 := fun t => c518 h h7 t h1 h9 _x14 h5
  have h11 : p 4 7 := Classical.byContradiction (fun t => c1311 h h0 h10 _x12 _x24 t _x22)
  have h12 : p 2 5 := Classical.byContradiction (fun t => c717 h _x4 h10 _x12 h3 t h4)
  have h13 : p 4 5 := Classical.byContradiction (fun t => c719 h _x2 h10 _x12 h3 t h4)
  exact c2214 h h1 h6 _x14 h12 h13 h11
theorem c6101 (_x2 : ¬ p 0 2) (_x22 : ¬ p 3 7) (_x4 : ¬ p 0 4) (_x24 : ¬ p 4 6) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h1 : p 3 6 := Classical.byContradiction (fun t => c6074 h t _x2 _x22 _x4 _x24 _x12 _x27)
  have h2 : ¬ p 0 3 := fun t => c6095 h t _x2 _x22 _x4 _x24 _x12 _x27
  have h3 : p 1 7 := Classical.byContradiction (fun t => c1337 h _x4 h2 _x22 t _x12 _x24)
  have h4 : ¬ p 2 3 := fun t => c6100 h t _x2 _x22 _x4 _x24 _x12 _x27
  have h5 : p 3 5 := Classical.byContradiction (fun t => c1519 h _x4 _x2 h4 t h0 _x24)
  have h6 : p 1 2 := Classical.byContradiction (fun t => c215 h _x4 h2 h4 t _x12 _x24)
  have h7 : p 1 3 := Classical.byContradiction (fun t => c183 h _x4 _x2 h4 t _x12 _x24)
  have h8 : ¬ p 2 6 := fun t => c2362 h h3 h6 t h1 h5 _x27
  have h9 : p 4 5 := Classical.byContradiction (fun t => c1571 h _x4 h2 h4 h8 h0 t)
  have h10 : p 2 7 := Classical.byContradiction (fun t => c1793 h _x4 h2 _x22 t h8 _x24)
  have h11 : p 4 7 := Classical.byContradiction (fun t => c1767 h h2 _x2 h8 _x24 t _x22)
  exact c2204 h h7 h6 h10 h11 h9 h5
theorem c6102 (_x20 : p 3 5) (_x9 : p 1 3) (_x14 : ¬ p 2 3) (_x22 : ¬ p 3 7) (_x4 : ¬ p 0 4) (_x24 : ¬ p 4 6) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h1 : p 0 2 := Classical.byContradiction (fun t => c6101 h t _x22 _x4 _x24 _x12 _x27)
  have h2 : ¬ p 0 3 := fun t => c5541 h t h1
  have h3 : p 2 5 := Classical.byContradiction (fun t => c1567 h _x4 h2 _x14 t h0 _x24)
  have h4 : p 1 2 := Classical.byContradiction (fun t => c215 h _x4 h2 _x14 t _x12 _x24)
  have h5 : p 1 7 := Classical.byContradiction (fun t => c1337 h _x4 h2 _x22 t _x12 _x24)
  have h6 : ¬ p 0 7 := fun t => c554 h t h1 h3 _x20 _x9 h5
  have h7 : p 2 6 := Classical.byContradiction (fun t => c1805 h h6 _x4 _x24 t _x14 _x22)
  have h8 : ¬ p 3 6 := fun t => c2386 h h5 _x9 t h7 h3 _x27
  have h9 : p 4 5 := Classical.byContradiction (fun t => c1997 h h6 _x4 t h0 h8 _x22)
  have h10 : p 1 4 := Classical.byContradiction (fun t => c1341 h h6 _x4 t _x12 h8 _x22)
  have h11 : p 2 7 := Classical.byContradiction (fun t => c1807 h h6 _x4 _x24 h8 _x14 t)
  have h12 : ¬ p 3 4 := fun t => c2226 h h5 _x9 t h9 h3 h11
  have h13 : ¬ p 0 5 := fun t => c870 h t h1 h11 h5 h10 h9
  have h14 : ¬ p 4 7 := fun t => c2204 h _x9 h4 h11 t h9 _x20
  exact c2021 h h6 h13 h0 h8 h12 h14
theorem c6103 (_x20 : ¬ p 3 5) (_x14 : ¬ p 2 3) (_x22 : ¬ p 3 7) (_x4 : ¬ p 0 4) (_x24 : ¬ p 4 6) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h1 : p 0 2 := Classical.byContradiction (fun t => c6101 h t _x22 _x4 _x24 _x12 _x27)
  have h2 : ¬ p 0 3 := fun t => c5541 h t h1
  have h3 : p 2 5 := Classical.byContradiction (fun t => c1567 h _x4 h2 _x14 t h0 _x24)
  have h4 : p 1 2 := Classical.byContradiction (fun t => c215 h _x4 h2 _x14 t _x12 _x24)
  have h5 : p 1 7 := Classical.byContradiction (fun t => c1337 h _x4 h2 _x22 t _x12 _x24)
  have h6 : p 1 4 := Classical.byContradiction (fun t => c1131 h _x4 h2 _x20 h0 _x12 t)
  have h7 : p 1 5 := Classical.byContradiction (fun t => c1127 h _x4 h2 _x20 t _x12 _x24)
  have h8 : p 0 7 := Classical.byContradiction (fun t => c2005 h t _x4 _x24 h0 _x20 _x22)
  have h9 : ¬ p 4 7 := fun t => c862 h h8 h1 h3 h7 h6 t
  have h10 : ¬ p 4 5 := fun t => c866 h h8 h1 h3 t h6 h5
  have h11 : p 0 5 := Classical.byContradiction (fun t => c1987 h t h2 _x22 h9 _x24 h0)
  have h12 : p 0 6 := Classical.byContradiction (fun t => c2007 h t _x4 h9 _x22 _x20 h0)
  have h13 : p 2 6 := Classical.byContradiction (fun t => c1571 h _x4 h2 _x14 t h0 h10)
  exact c1042 h h12 h11 _x27 h5 h4 h13
theorem c6104 (_x14 : ¬ p 2 3) (_x22 : ¬ p 3 7) (_x4 : ¬ p 0 4) (_x24 : ¬ p 4 6) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 2 := Classical.byContradiction (fun t => c6101 h t _x22 _x4 _x24 _x12 _x27)
  have h1 : ¬ p 0 3 := fun t => c5541 h t h0
  have h2 : p 1 7 := Classical.byContradiction (fun t => c1337 h _x4 h1 _x22 t _x12 _x24)
  have h3 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h4 : p 1 2 := Classical.byContradiction (fun t => c215 h _x4 h1 _x14 t _x12 _x24)
  have h5 : p 2 5 := Classical.byContradiction (fun t => c1567 h _x4 h1 _x14 t h3 _x24)
  have h6 : p 3 5 := Classical.byContradiction (fun t => c6103 h t _x14 _x22 _x4 _x24 _x12 _x27)
  have h7 : ¬ p 1 3 := fun t => c6102 h h6 t _x14 _x22 _x4 _x24 _x12 _x27
  have h8 : p 4 5 := Classical.byContradiction (fun t => c1115 h _x4 h1 h7 _x12 h3 t)
  have h9 : p 0 7 := Classical.byContradiction (fun t => c1349 h t _x4 _x24 _x12 h7 _x22)
  have h10 : p 1 5 := Classical.byContradiction (fun t => c1111 h _x4 h1 h7 t h3 _x24)
  have h11 : ¬ p 1 4 := fun t => c866 h h9 h0 h5 h8 t h2
  have h12 : ¬ p 2 4 := fun t => c858 h h9 h0 t h8 h10 h2
  have h13 : p 2 6 := Classical.byContradiction (fun t => c219 h _x4 h1 _x14 t _x12 h11)
  have h14 : p 0 6 := Classical.byContradiction (fun t => c217 h t h1 _x14 h12 h11 _x12)
  exact c1050 h h9 h14 h13 h4 h10 _x27
theorem c6105 (_x9 : ¬ p 1 3) (_x22 : ¬ p 3 7) (_x4 : ¬ p 0 4) (_x24 : ¬ p 4 6) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : p 2 3 := Classical.byContradiction (fun t => c6104 h t _x22 _x4 _x24 _x12 _x27)
  have h1 : p 0 2 := Classical.byContradiction (fun t => c6101 h t _x22 _x4 _x24 _x12 _x27)
  have h2 : ¬ p 0 3 := fun t => c5541 h t h1
  have h3 : p 1 7 := Classical.byContradiction (fun t => c1337 h _x4 h2 _x22 t _x12 _x24)
  have h4 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h5 : p 4 5 := Classical.byContradiction (fun t => c1115 h _x4 h2 _x9 _x12 h4 t)
  have h6 : p 0 7 := Classical.byContradiction (fun t => c1349 h t _x4 _x24 _x12 _x9 _x22)
  have h7 : p 1 5 := Classical.byContradiction (fun t => c1111 h _x4 h2 _x9 t h4 _x24)
  have h8 : ¬ p 3 4 := fun t => c1634 h h6 h1 h0 t h5 _x27
  have h9 : ¬ p 2 4 := fun t => c858 h h6 h1 t h5 h7 h3
  have h10 : ¬ p 3 5 := fun t => c546 h h6 h1 h0 t h7 h3
  have h11 : p 0 1 := Classical.byContradiction (fun t => c1101 h _x4 t _x12 h4 h10 h8)
  have h12 : p 2 7 := Classical.byContradiction (fun t => c2605 h t h9 _x24 h4 h10 _x22)
  have h13 : p 1 4 := Classical.byContradiction (fun t => c1131 h _x4 h2 h10 h4 _x12 t)
  exact c812 h h1 h11 h13 h5 _x27 h12
theorem c6106 (_x20 : ¬ p 3 5) (_x25 : p 4 7) (_x9 : p 1 3) (_x14 : p 2 3) (_x2 : p 0 2) (_x22 : ¬ p 3 7) (_x4 : ¬ p 0 4) (_x24 : ¬ p 4 6) (_x12 : ¬ p 1 6) (_x26 : ¬ p 5 6) : False := by
  have h0 : ¬ p 0 3 := fun t => c5541 h t _x2
  have h1 : p 1 4 := Classical.byContradiction (fun t => c1131 h _x4 h0 _x20 _x26 _x12 t)
  have h2 : p 0 7 := Classical.byContradiction (fun t => c2005 h t _x4 _x24 _x26 _x20 _x22)
  exact c302 h h2 _x2 _x14 _x9 h1 _x25
theorem c6107 (_x10 : p 1 4) (_x20 : p 3 5) (_x25 : p 4 7) (_x5 : ¬ p 0 5) (_x14 : p 2 3) (_x13 : p 1 7) (_x4 : ¬ p 0 4) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h1 : ¬ p 2 4 := fun t => c2246 h _x13 _x10 t _x14 _x20 _x27
  have h2 : ¬ p 1 2 := fun t => c2168 h _x10 t _x14 _x20 _x27 _x25
  exact c767 h _x5 _x4 h1 h2 _x12 h0
theorem c6108 (_x15 : ¬ p 2 4) (_x19 : p 3 4) (_x1 : ¬ p 0 1) (_x20 : p 3 5) (_x25 : p 4 7) (_x5 : ¬ p 0 5) (_x13 : p 1 7) (_x4 : ¬ p 0 4) (_x12 : ¬ p 1 6) (_x26 : ¬ p 5 6) : False := by
  have h0 : p 1 2 := Classical.byContradiction (fun t => c767 h _x5 _x4 _x15 t _x12 _x26)
  have h1 : p 2 5 := Classical.byContradiction (fun t => c717 h _x4 _x1 _x12 _x26 t _x15)
  exact c2186 h _x13 h0 h1 _x20 _x19 _x25
theorem c6109 (_x22 : ¬ p 3 7) (_x4 : ¬ p 0 4) (_x24 : ¬ p 4 6) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h1 : p 0 2 := Classical.byContradiction (fun t => c6101 h t _x22 _x4 _x24 _x12 _x27)
  have h2 : ¬ p 0 3 := fun t => c5541 h t h1
  have h3 : p 1 7 := Classical.byContradiction (fun t => c1337 h _x4 h2 _x22 t _x12 _x24)
  have h4 : p 2 3 := Classical.byContradiction (fun t => c6104 h t _x22 _x4 _x24 _x12 _x27)
  have h5 : p 1 3 := Classical.byContradiction (fun t => c6105 h t _x22 _x4 _x24 _x12 _x27)
  have h6 : ¬ p 0 5 := fun t => c544 h t h1 h4 h5 h3 _x27
  have h7 : p 4 7 := Classical.byContradiction (fun t => c1987 h h6 h2 _x22 t _x24 h0)
  have h8 : p 3 5 := Classical.byContradiction (fun t => c6106 h t h7 h5 h4 h1 _x22 _x4 _x24 _x12 h0)
  have h9 : ¬ p 0 1 := fun t => c528 h h1 t h3 _x27 h8 h4
  have h10 : ¬ p 1 4 := fun t => c6107 h t h8 h7 h6 h4 h3 _x4 _x12 _x27
  have h11 : p 3 4 := Classical.byContradiction (fun t => c1119 h h6 h2 t h10 _x12 h0)
  have h12 : p 2 4 := Classical.byContradiction (fun t => c6108 h t h11 h9 h8 h7 h6 h3 _x4 _x12 h0)
  have h13 : ¬ p 1 2 := fun t => c2174 h h3 t h12 h11 h8 _x27
  have h14 : ¬ p 2 5 := fun t => c2222 h h3 h5 h11 h12 t _x27
  exact c777 h h6 _x4 _x24 _x12 h13 h14
theorem c6110 (_x5 : ¬ p 0 5) (_x10 : ¬ p 1 4) (_x20 : p 3 5) (_x25 : ¬ p 4 7) (_x9 : p 1 3) (_x14 : p 2 3) (_x2 : p 0 2) (_x4 : ¬ p 0 4) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 3 := fun t => c5541 h t _x2
  have h1 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h2 : p 1 7 := Classical.byContradiction (fun t => c1481 h _x5 _x4 _x25 t _x12 h1)
  have h3 : p 0 7 := Classical.byContradiction (fun t => c1493 h t _x5 h1 _x12 _x10 _x25)
  have h4 : p 3 4 := Classical.byContradiction (fun t => c1119 h _x5 h0 t _x10 _x12 h1)
  have h5 : ¬ p 0 1 := fun t => c528 h _x2 t h2 _x27 _x20 _x14
  have h6 : ¬ p 2 5 := fun t => c554 h h3 _x2 t _x20 _x9 h2
  have h7 : ¬ p 2 4 := fun t => c1646 h h3 _x2 t h4 _x20 _x27
  exact c717 h _x4 h5 _x12 h1 h6 h7
theorem c6111 (_x5 : p 0 5) (_x9 : p 1 3) (_x14 : p 2 3) (_x2 : p 0 2) (_x4 : ¬ p 0 4) (_x24 : ¬ p 4 6) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h1 : p 3 7 := Classical.byContradiction (fun t => c6109 h t _x4 _x24 _x12 _x27)
  have h2 : ¬ p 4 7 := fun t => c5619 h t h1 _x9 h0 _x2
  have h3 : ¬ p 0 3 := fun t => c5541 h t _x2
  have h4 : ¬ p 1 7 := fun t => c544 h _x5 _x2 _x14 _x9 t _x27
  have h5 : ¬ p 1 2 := fun t => c532 h _x5 _x2 t _x9 h1 _x27
  have h6 : p 3 6 := Classical.byContradiction (fun t => c1331 h _x4 h3 t _x12 h4 h2)
  have h7 : p 2 5 := Classical.byContradiction (fun t => c2429 h h4 h5 t h0 _x24 h2)
  have h8 : ¬ p 2 6 := fun t => c1836 h _x5 _x2 t h6 h1 _x27
  have h9 : ¬ p 0 6 := fun t => c1832 h t _x2 h7 _x27 h1 h6
  exact c969 h h9 _x4 h2 h4 h5 h8
theorem c6112 (_x20 : p 3 5) (_x5 : ¬ p 0 5) (_x9 : p 1 3) (_x14 : p 2 3) (_x2 : p 0 2) (_x22 : p 3 7) (_x4 : ¬ p 0 4) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h1 : ¬ p 4 7 := fun t => c5619 h t _x22 _x9 h0 _x2
  have h2 : p 1 7 := Classical.byContradiction (fun t => c1481 h _x5 _x4 h1 t _x12 h0)
  have h3 : p 1 4 := Classical.byContradiction (fun t => c6110 h _x5 t _x20 h1 _x9 _x14 _x2 _x4 _x12 _x27)
  have h4 : ¬ p 0 1 := fun t => c528 h _x2 t h2 _x27 _x20 _x14
  have h5 : ¬ p 2 4 := fun t => c2246 h h2 h3 t _x14 _x20 _x27
  have h6 : p 1 2 := Classical.byContradiction (fun t => c767 h _x5 _x4 h5 t _x12 h0)
  have h7 : ¬ p 0 7 := fun t => c530 h t _x2 h6 _x9 _x20 _x27
  have h8 : ¬ p 4 5 := fun t => c2172 h h3 h6 _x14 _x22 _x27 t
  exact c1453 h h7 h4 _x12 h0 h8 h1
theorem c6113 (_x9 : p 1 3) (_x14 : p 2 3) (_x2 : p 0 2) (_x4 : ¬ p 0 4) (_x24 : ¬ p 4 6) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 3 := fun t => c5541 h t _x2
  have h1 : p 3 7 := Classical.byContradiction (fun t => c6109 h t _x4 _x24 _x12 _x27)
  have h2 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h3 : ¬ p 4 7 := fun t => c5619 h t h1 _x9 h2 _x2
  have h4 : ¬ p 0 5 := fun t => c6111 h t _x9 _x14 _x2 _x4 _x24 _x12 _x27
  have h5 : ¬ p 3 5 := fun t => c6112 h t h4 _x9 _x14 _x2 h1 _x4 _x12 _x27
  have h6 : p 1 5 := Classical.byContradiction (fun t => c1127 h _x4 h0 h5 t _x12 _x24)
  have h7 : p 0 7 := Classical.byContradiction (fun t => c1973 h t h0 h5 h2 _x24 h3)
  exact c542 h h7 _x2 _x14 _x9 h6 _x27
theorem c6114 (_x25 : ¬ p 4 7) (_x14 : p 2 3) (_x2 : p 0 2) (_x4 : ¬ p 0 4) (_x24 : ¬ p 4 6) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h1 : ¬ p 1 3 := fun t => c6113 h t _x14 _x2 _x4 _x24 _x12 _x27
  have h2 : p 3 7 := Classical.byContradiction (fun t => c6109 h t _x4 _x24 _x12 _x27)
  have h3 : ¬ p 0 3 := fun t => c5541 h t _x2
  have h4 : p 1 5 := Classical.byContradiction (fun t => c1111 h _x4 h3 h1 t h0 _x24)
  have h5 : ¬ p 0 1 := fun t => c516 h _x2 t h4 _x27 h2 _x14
  have h6 : p 3 5 := Classical.byContradiction (fun t => c1063 h _x4 h5 h1 t h0 _x24)
  have h7 : p 4 5 := Classical.byContradiction (fun t => c1115 h _x4 h3 h1 _x12 h0 t)
  have h8 : p 0 7 := Classical.byContradiction (fun t => c1321 h t h3 h1 _x12 _x24 _x25)
  have h9 : ¬ p 1 7 := fun t => c546 h h8 _x2 _x14 h6 h4 t
  have h10 : ¬ p 3 4 := fun t => c1634 h h8 _x2 _x14 t h7 _x27
  have h11 : ¬ p 1 2 := fun t => c534 h h8 _x2 t h4 h6 h2
  have h12 : p 3 6 := Classical.byContradiction (fun t => c1331 h _x4 h3 t _x12 h9 _x25)
  have h13 : p 0 5 := Classical.byContradiction (fun t => c1481 h t _x4 _x25 h9 _x12 h0)
  have h14 : p 2 6 := Classical.byContradiction (fun t => c131 h h3 h5 h11 t _x24 h10)
  exact c1836 h h13 _x2 h14 h12 h2 _x27
theorem c6115 (_x14 : p 2 3) (_x2 : p 0 2) (_x4 : ¬ p 0 4) (_x24 : ¬ p 4 6) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 3 := fun t => c5541 h t _x2
  have h1 : p 3 7 := Classical.byContradiction (fun t => c6109 h t _x4 _x24 _x12 _x27)
  have h2 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h3 : ¬ p 1 3 := fun t => c6113 h t _x14 _x2 _x4 _x24 _x12 _x27
  have h4 : p 4 5 := Classical.byContradiction (fun t => c1115 h _x4 h0 h3 _x12 h2 t)
  have h5 : p 1 5 := Classical.byContradiction (fun t => c1111 h _x4 h0 h3 t h2 _x24)
  have h6 : ¬ p 0 1 := fun t => c516 h _x2 t h5 _x27 h1 _x14
  have h7 : p 3 5 := Classical.byContradiction (fun t => c1063 h _x4 h6 h3 t h2 _x24)
  have h8 : p 4 7 := Classical.byContradiction (fun t => c6114 h t _x14 _x2 _x4 _x24 _x12 _x27)
  have h9 : ¬ p 0 5 := fun t => c1642 h t _x2 _x14 h1 h8 h4
  have h10 : ¬ p 1 2 := fun t => c2170 h h5 t _x14 h1 h8 h4
  have h11 : ¬ p 0 7 := fun t => c1638 h t _x2 _x14 h7 h4 h8
  have h12 : p 3 4 := Classical.byContradiction (fun t => c1151 h h9 _x4 t h3 _x12 h2)
  have h13 : p 1 4 := Classical.byContradiction (fun t => c1107 h h9 h0 h3 t _x24 h2)
  have h14 : p 2 5 := Classical.byContradiction (fun t => c777 h h9 _x4 _x24 _x12 h10 t)
  have h15 : p 2 7 := Classical.byContradiction (fun t => c965 h h11 _x4 _x24 _x12 h10 t)
  exact c2260 h h5 h13 h12 h1 h15 h14
theorem c6116 (_x20 : p 3 5) (_x9 : ¬ p 1 3) (_x14 : ¬ p 2 3) (_x2 : p 0 2) (_x22 : p 3 7) (_x4 : ¬ p 0 4) (_x24 : ¬ p 4 6) (_x12 : ¬ p 1 6) (_x26 : ¬ p 5 6) : False := by
  have h0 : ¬ p 0 3 := fun t => c5541 h t _x2
  have h1 : p 1 5 := Classical.byContradiction (fun t => c1111 h _x4 h0 _x9 t _x26 _x24)
  have h2 : p 2 5 := Classical.byContradiction (fun t => c1567 h _x4 h0 _x14 t _x26 _x24)
  have h3 : p 1 2 := Classical.byContradiction (fun t => c215 h _x4 h0 _x14 t _x12 _x24)
  have h4 : ¬ p 0 7 := fun t => c534 h t _x2 h3 h1 _x20 _x22
  have h5 : p 4 7 := Classical.byContradiction (fun t => c1321 h h4 h0 _x9 _x12 _x24 t)
  have h6 : ¬ p 1 4 := fun t => c2188 h t h3 h2 _x20 _x22 h5
  have h7 : ¬ p 2 4 := fun t => c2182 h h1 h3 t h5 _x22 _x20
  have h8 : p 2 6 := Classical.byContradiction (fun t => c219 h _x4 h0 _x14 t _x12 h6)
  have h9 : p 0 6 := Classical.byContradiction (fun t => c217 h t h0 _x14 h7 h6 _x12)
  have h10 : p 0 5 := Classical.byContradiction (fun t => c1107 h t h0 _x9 h6 _x24 _x26)
  have h11 : p 2 7 := Classical.byContradiction (fun t => c351 h h4 _x4 h6 _x9 _x14 t)
  have h12 : p 1 7 := Classical.byContradiction (fun t => c337 h h4 h0 _x14 h7 h6 t)
  exact c1032 h h9 h10 h1 h12 h11 h8
theorem c6117 (_x9 : ¬ p 1 3) (_x2 : p 0 2) (_x4 : ¬ p 0 4) (_x24 : ¬ p 4 6) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h1 : ¬ p 0 3 := fun t => c5541 h t _x2
  have h2 : ¬ p 2 3 := fun t => c6115 h t _x2 _x4 _x24 _x12 _x27
  have h3 : p 2 5 := Classical.byContradiction (fun t => c1567 h _x4 h1 h2 t h0 _x24)
  have h4 : p 1 2 := Classical.byContradiction (fun t => c215 h _x4 h1 h2 t _x12 _x24)
  have h5 : p 3 7 := Classical.byContradiction (fun t => c6109 h t _x4 _x24 _x12 _x27)
  have h6 : p 4 5 := Classical.byContradiction (fun t => c1115 h _x4 h1 _x9 _x12 h0 t)
  have h7 : ¬ p 3 5 := fun t => c6116 h t _x9 h2 _x2 h5 _x4 _x24 _x12 h0
  have h8 : p 1 4 := Classical.byContradiction (fun t => c1131 h _x4 h1 h7 h0 _x12 t)
  have h9 : p 0 1 := Classical.byContradiction (fun t => c1063 h _x4 t _x9 h7 h0 _x24)
  have h10 : ¬ p 0 7 := fun t => c842 h t _x2 h4 h8 h6 _x27
  have h11 : ¬ p 4 7 := fun t => c816 h _x2 h9 h8 t _x27 h3
  exact c1973 h h10 h1 h7 h0 _x24 h11
theorem c6118 (_x2 : p 0 2) (_x4 : ¬ p 0 4) (_x24 : ¬ p 4 6) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : p 3 7 := Classical.byContradiction (fun t => c6109 h t _x4 _x24 _x12 _x27)
  have h1 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h2 : ¬ p 0 3 := fun t => c5541 h t _x2
  have h3 : ¬ p 2 3 := fun t => c6115 h t _x2 _x4 _x24 _x12 _x27
  have h4 : p 1 2 := Classical.byContradiction (fun t => c215 h _x4 h2 h3 t _x12 _x24)
  have h5 : p 2 5 := Classical.byContradiction (fun t => c1567 h _x4 h2 h3 t h1 _x24)
  have h6 : p 1 3 := Classical.byContradiction (fun t => c6117 h t _x2 _x4 _x24 _x12 _x27)
  have h7 : ¬ p 4 7 := fun t => c5619 h t h0 h6 h1 _x2
  have h8 : ¬ p 0 5 := fun t => c532 h t _x2 h4 h6 h0 _x27
  have h9 : ¬ p 0 1 := fun t => c504 h _x2 t h6 h0 _x27 h5
  have h10 : p 1 7 := Classical.byContradiction (fun t => c1481 h h8 _x4 h7 t _x12 h1)
  have h11 : p 2 4 := Classical.byContradiction (fun t => c1563 h h8 h2 h3 t _x24 h1)
  have h12 : ¬ p 3 4 := fun t => c2222 h h10 h6 t h11 h5 _x27
  have h13 : ¬ p 4 5 := fun t => c2180 h h6 h4 h11 t _x27 h0
  exact c1103 h h2 h9 _x12 h1 h13 h12
theorem c6119 (_x1 : ¬ p 0 1) (_x3 : ¬ p 0 3) (_x25 : ¬ p 4 7) (_x14 : ¬ p 2 3) (_x4 : ¬ p 0 4) (_x24 : ¬ p 4 6) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h1 : p 2 5 := Classical.byContradiction (fun t => c1567 h _x4 _x3 _x14 t h0 _x24)
  have h2 : p 1 2 := Classical.byContradiction (fun t => c215 h _x4 _x3 _x14 t _x12 _x24)
  have h3 : ¬ p 0 2 := fun t => c6118 h t _x4 _x24 _x12 _x27
  have h4 : p 1 3 := Classical.byContradiction (fun t => c183 h _x4 h3 _x14 t _x12 _x24)
  have h5 : p 3 7 := Classical.byContradiction (fun t => c6109 h t _x4 _x24 _x12 _x27)
  have h6 : p 3 4 := Classical.byContradiction (fun t => c167 h h3 _x1 _x12 _x24 t _x14)
  have h7 : p 2 4 := Classical.byContradiction (fun t => c165 h _x3 _x1 _x12 _x24 t _x14)
  have h8 : ¬ p 1 4 := fun t => c2194 h t h2 h1 _x27 h5 h6
  have h9 : ¬ p 1 7 := fun t => c2222 h t h4 h6 h7 h1 _x27
  have h10 : ¬ p 1 5 := fun t => c2176 h t h2 h7 h6 h5 _x27
  have h11 : p 3 6 := Classical.byContradiction (fun t => c187 h _x4 h3 _x14 t _x12 h8)
  have h12 : p 0 5 := Classical.byContradiction (fun t => c1481 h t _x4 _x25 h9 _x12 h0)
  have h13 : p 0 6 := Classical.byContradiction (fun t => c1479 h t _x4 _x25 h9 h10 h0)
  exact c474 h h13 h12 h1 h2 h4 h11
theorem c6120 (_x3 : ¬ p 0 3) (_x25 : ¬ p 4 7) (_x14 : ¬ p 2 3) (_x4 : ¬ p 0 4) (_x24 : ¬ p 4 6) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 2 := fun t => c6118 h t _x4 _x24 _x12 _x27
  have h1 : p 1 3 := Classical.byContradiction (fun t => c183 h _x4 h0 _x14 t _x12 _x24)
  have h2 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h3 : p 3 5 := Classical.byContradiction (fun t => c1519 h _x4 h0 _x14 t h2 _x24)
  have h4 : p 3 7 := Classical.byContradiction (fun t => c6109 h t _x4 _x24 _x12 _x27)
  have h5 : p 1 2 := Classical.byContradiction (fun t => c215 h _x4 _x3 _x14 t _x12 _x24)
  have h6 : p 2 5 := Classical.byContradiction (fun t => c1567 h _x4 _x3 _x14 t h2 _x24)
  have h7 : p 0 1 := Classical.byContradiction (fun t => c6119 h t _x3 _x25 _x14 _x4 _x24 _x12 _x27)
  have h8 : ¬ p 0 7 := fun t => c486 h t h7 h5 h6 h3 h4
  have h9 : p 3 6 := Classical.byContradiction (fun t => c1753 h h8 h0 _x14 t _x24 _x25)
  have h10 : p 2 6 := Classical.byContradiction (fun t => c1777 h h8 _x3 _x14 t _x24 _x25)
  have h11 : ¬ p 0 6 := fun t => c366 h t h7 h5 h6 h3 h9
  have h12 : ¬ p 1 7 := fun t => c2386 h t h1 h9 h10 h6 _x27
  have h13 : ¬ p 1 5 := fun t => c2364 h t h5 h10 h9 h4 _x27
  have h14 : ¬ p 0 5 := fun t => c370 h t h7 h5 h10 h9 h3
  exact c1487 h h11 h14 h13 h12 _x25 _x24
theorem c6121 (_x16 : p 2 5) (_x8 : p 1 2) (_x25 : ¬ p 4 7) (_x14 : ¬ p 2 3) (_x4 : ¬ p 0 4) (_x24 : ¬ p 4 6) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 3 := Classical.byContradiction (fun t => c6120 h t _x25 _x14 _x4 _x24 _x12 _x27)
  have h1 : ¬ p 0 2 := fun t => c6118 h t _x4 _x24 _x12 _x27
  have h2 : p 1 3 := Classical.byContradiction (fun t => c183 h _x4 h1 _x14 t _x12 _x24)
  have h3 : p 3 7 := Classical.byContradiction (fun t => c6109 h t _x4 _x24 _x12 _x27)
  have h4 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h5 : ¬ p 0 7 := fun t => c566 h t h0 h2 _x8 _x16 _x27
  have h6 : ¬ p 0 1 := fun t => c488 h h0 t _x8 _x16 _x27 h3
  have h7 : p 1 5 := Classical.byContradiction (fun t => c1445 h h5 h6 t h4 _x24 _x25)
  have h8 : p 4 5 := Classical.byContradiction (fun t => c1453 h h5 h6 _x12 h4 t _x25)
  have h9 : p 3 4 := Classical.byContradiction (fun t => c167 h h1 h6 _x12 _x24 t _x14)
  have h10 : p 2 7 := Classical.byContradiction (fun t => c927 h h1 h6 _x12 _x24 _x25 t)
  exact c2198 h h7 _x8 h10 h3 h9 h8
theorem c6122 (_x8 : p 1 2) (_x25 : ¬ p 4 7) (_x14 : ¬ p 2 3) (_x4 : ¬ p 0 4) (_x24 : ¬ p 4 6) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 3 := Classical.byContradiction (fun t => c6120 h t _x25 _x14 _x4 _x24 _x12 _x27)
  have h1 : ¬ p 0 2 := fun t => c6118 h t _x4 _x24 _x12 _x27
  have h2 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h3 : p 3 5 := Classical.byContradiction (fun t => c1519 h _x4 h1 _x14 t h2 _x24)
  have h4 : ¬ p 2 5 := fun t => c6121 h t _x8 _x25 _x14 _x4 _x24 _x12 _x27
  have h5 : p 1 4 := Classical.byContradiction (fun t => c747 h _x4 h1 h4 h2 _x12 t)
  have h6 : p 1 5 := Classical.byContradiction (fun t => c743 h _x4 h1 h4 t _x12 _x24)
  have h7 : p 0 7 := Classical.byContradiction (fun t => c1901 h t h1 h4 h2 _x24 _x25)
  have h8 : ¬ p 2 7 := fun t => c582 h h7 h0 h3 h6 _x8 t
  have h9 : ¬ p 3 4 := fun t => c1238 h h7 h0 t h5 h6 _x27
  have h10 : p 3 6 := Classical.byContradiction (fun t => c2621 h h8 h4 h2 t h9 _x25)
  have h11 : p 1 7 := Classical.byContradiction (fun t => c953 h _x4 h1 h8 t _x12 _x24)
  have h12 : p 0 6 := Classical.byContradiction (fun t => c1935 h t _x4 _x25 h8 h4 h2)
  exact c1436 h h7 h12 h10 h3 h6 h11
theorem c6123 (_x25 : ¬ p 4 7) (_x14 : ¬ p 2 3) (_x4 : ¬ p 0 4) (_x24 : ¬ p 4 6) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 2 := fun t => c6118 h t _x4 _x24 _x12 _x27
  have h1 : p 1 3 := Classical.byContradiction (fun t => c183 h _x4 h0 _x14 t _x12 _x24)
  have h2 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h3 : p 0 3 := Classical.byContradiction (fun t => c6120 h t _x25 _x14 _x4 _x24 _x12 _x27)
  have h4 : ¬ p 1 2 := fun t => c6122 h t _x25 _x14 _x4 _x24 _x12 _x27
  have h5 : p 1 5 := Classical.byContradiction (fun t => c727 h _x4 h0 h4 t h2 _x24)
  have h6 : p 4 5 := Classical.byContradiction (fun t => c731 h _x4 h0 h4 _x12 h2 t)
  have h7 : p 0 7 := Classical.byContradiction (fun t => c937 h t h0 h4 _x12 _x24 _x25)
  have h8 : ¬ p 1 4 := fun t => c1226 h h7 h3 h1 t h6 _x27
  have h9 : p 3 6 := Classical.byContradiction (fun t => c187 h _x4 h0 _x14 t _x12 h8)
  have h10 : p 2 5 := Classical.byContradiction (fun t => c747 h _x4 h0 t h2 _x12 h8)
  have h11 : ¬ p 0 6 := fun t => c1434 h h7 t h9 h1 h5 _x27
  have h12 : ¬ p 2 7 := fun t => c570 h h7 h3 h1 h5 h10 t
  exact c955 h h11 h0 h12 _x25 h8 _x12
theorem c6124 (_x8 : ¬ p 1 2) (_x3 : p 0 3) (_x25 : p 4 7) (_x14 : ¬ p 2 3) (_x2 : ¬ p 0 2) (_x22 : p 3 7) (_x4 : ¬ p 0 4) (_x24 : ¬ p 4 6) (_x12 : ¬ p 1 6) (_x26 : ¬ p 5 6) : False := by
  have h0 : p 1 3 := Classical.byContradiction (fun t => c183 h _x4 _x2 _x14 t _x12 _x24)
  have h1 : p 1 5 := Classical.byContradiction (fun t => c727 h _x4 _x2 _x8 t _x26 _x24)
  have h2 : p 4 5 := Classical.byContradiction (fun t => c731 h _x4 _x2 _x8 _x12 _x26 t)
  have h3 : ¬ p 0 7 := fun t => c1230 h t _x3 h0 h1 h2 _x25
  have h4 : ¬ p 0 1 := fun t => c1208 h _x3 t h1 h2 _x25 _x22
  have h5 : p 2 7 := Classical.byContradiction (fun t => c965 h h3 _x4 _x24 _x12 _x8 t)
  have h6 : p 3 4 := Classical.byContradiction (fun t => c167 h _x2 h4 _x12 _x24 t _x14)
  have h7 : p 2 5 := Classical.byContradiction (fun t => c679 h _x4 h4 _x8 t _x26 _x24)
  exact c2228 h h1 h0 h6 _x25 h5 h7
theorem c6125 (_x16 : p 2 5) (_x3 : p 0 3) (_x14 : ¬ p 2 3) (_x4 : ¬ p 0 4) (_x24 : ¬ p 4 6) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h1 : p 3 7 := Classical.byContradiction (fun t => c6109 h t _x4 _x24 _x12 _x27)
  have h2 : ¬ p 0 2 := fun t => c6118 h t _x4 _x24 _x12 _x27
  have h3 : p 4 7 := Classical.byContradiction (fun t => c6123 h t _x14 _x4 _x24 _x12 _x27)
  have h4 : p 1 2 := Classical.byContradiction (fun t => c6124 h t _x3 h3 _x14 h2 h1 _x4 _x24 _x12 h0)
  have h5 : p 1 3 := Classical.byContradiction (fun t => c183 h _x4 h2 _x14 t _x12 _x24)
  have h6 : ¬ p 0 1 := fun t => c488 h _x3 t h4 _x16 _x27 h1
  have h7 : ¬ p 3 4 := fun t => c2196 h h5 h4 _x16 _x27 h3 t
  exact c167 h h2 h6 _x12 _x24 h7 _x14
theorem c6126 (_x3 : p 0 3) (_x14 : ¬ p 2 3) (_x4 : ¬ p 0 4) (_x24 : ¬ p 4 6) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : p 4 7 := Classical.byContradiction (fun t => c6123 h t _x14 _x4 _x24 _x12 _x27)
  have h1 : ¬ p 0 2 := fun t => c6118 h t _x4 _x24 _x12 _x27
  have h2 : p 1 3 := Classical.byContradiction (fun t => c183 h _x4 h1 _x14 t _x12 _x24)
  have h3 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h4 : p 3 5 := Classical.byContradiction (fun t => c1519 h _x4 h1 _x14 t h3 _x24)
  have h5 : p 3 7 := Classical.byContradiction (fun t => c6109 h t _x4 _x24 _x12 _x27)
  have h6 : p 1 2 := Classical.byContradiction (fun t => c6124 h t _x3 h0 _x14 h1 h5 _x4 _x24 _x12 h3)
  have h7 : ¬ p 2 4 := fun t => c2184 h h2 h6 t h0 _x27 h4
  have h8 : ¬ p 2 5 := fun t => c6125 h t _x3 _x14 _x4 _x24 _x12 _x27
  have h9 : p 1 4 := Classical.byContradiction (fun t => c747 h _x4 h1 h8 h3 _x12 t)
  have h10 : p 0 1 := Classical.byContradiction (fun t => c717 h _x4 t _x12 h3 h8 h7)
  exact c1200 h _x3 h10 h9 h0 _x27 h4
theorem c6127 (_x14 : ¬ p 2 3) (_x4 : ¬ p 0 4) (_x24 : ¬ p 4 6) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 2 := fun t => c6118 h t _x4 _x24 _x12 _x27
  have h1 : p 3 7 := Classical.byContradiction (fun t => c6109 h t _x4 _x24 _x12 _x27)
  have h2 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h3 : p 3 5 := Classical.byContradiction (fun t => c1519 h _x4 h0 _x14 t h2 _x24)
  have h4 : p 1 3 := Classical.byContradiction (fun t => c183 h _x4 h0 _x14 t _x12 _x24)
  have h5 : p 4 7 := Classical.byContradiction (fun t => c6123 h t _x14 _x4 _x24 _x12 _x27)
  have h6 : ¬ p 0 3 := fun t => c6126 h t _x14 _x4 _x24 _x12 _x27
  have h7 : p 1 2 := Classical.byContradiction (fun t => c215 h _x4 h6 _x14 t _x12 _x24)
  have h8 : p 2 5 := Classical.byContradiction (fun t => c1567 h _x4 h6 _x14 t h2 _x24)
  have h9 : ¬ p 2 4 := fun t => c2184 h h4 h7 t h5 _x27 h3
  have h10 : ¬ p 4 5 := fun t => c2192 h h4 h7 h8 t h5 h1
  have h11 : ¬ p 1 4 := fun t => c2188 h t h7 h8 h3 h1 h5
  have h12 : p 0 5 := Classical.byContradiction (fun t => c1563 h t h6 _x14 h9 _x24 h2)
  have h13 : p 0 6 := Classical.byContradiction (fun t => c217 h t h6 _x14 h9 h11 _x12)
  have h14 : p 3 6 := Classical.byContradiction (fun t => c1523 h _x4 h0 _x14 t h2 h10)
  exact c474 h h13 h12 h8 h7 h4 h14
theorem c6128 (_x9 : p 1 3) (_x16 : p 2 5) (_x8 : p 1 2) (_x3 : ¬ p 0 3) (_x25 : p 4 7) (_x14 : p 2 3) (_x22 : p 3 7) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h1 : ¬ p 4 5 := fun t => c2192 h _x9 _x8 _x16 t _x25 _x22
  have h2 : ¬ p 3 4 := fun t => c2196 h _x9 _x8 _x16 _x27 _x25 t
  have h3 : ¬ p 1 4 := fun t => c2216 h t _x9 _x14 _x16 _x27 _x25
  have h4 : p 0 1 := Classical.byContradiction (fun t => c1103 h _x3 t _x12 h0 h1 h2)
  have h5 : p 0 5 := Classical.byContradiction (fun t => c1119 h t _x3 h2 h3 _x12 h0)
  exact c484 h h5 h4 _x8 _x14 _x22 _x27
theorem c6129 (_x9 : ¬ p 1 3) (_x8 : p 1 2) (_x3 : ¬ p 0 3) (_x25 : p 4 7) (_x14 : p 2 3) (_x22 : p 3 7) (_x4 : ¬ p 0 4) (_x24 : ¬ p 4 6) (_x12 : ¬ p 1 6) (_x26 : ¬ p 5 6) : False := by
  have h0 : p 4 5 := Classical.byContradiction (fun t => c1115 h _x4 _x3 _x9 _x12 _x26 t)
  have h1 : p 1 5 := Classical.byContradiction (fun t => c1111 h _x4 _x3 _x9 t _x26 _x24)
  exact c2170 h h1 _x8 _x14 _x22 _x25 h0
theorem c6130 (_x8 : p 1 2) (_x3 : ¬ p 0 3) (_x25 : p 4 7) (_x4 : ¬ p 0 4) (_x24 : ¬ p 4 6) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : p 2 3 := Classical.byContradiction (fun t => c6127 h t _x4 _x24 _x12 _x27)
  have h1 : ¬ p 0 2 := fun t => c6118 h t _x4 _x24 _x12 _x27
  have h2 : p 3 7 := Classical.byContradiction (fun t => c6109 h t _x4 _x24 _x12 _x27)
  have h3 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h4 : p 1 3 := Classical.byContradiction (fun t => c6129 h t _x8 _x3 _x25 h0 h2 _x4 _x24 _x12 h3)
  have h5 : ¬ p 2 5 := fun t => c6128 h h4 t _x8 _x3 _x25 h0 h2 _x12 _x27
  have h6 : p 3 4 := Classical.byContradiction (fun t => c1547 h _x3 h1 h5 h3 _x24 t)
  have h7 : p 1 5 := Classical.byContradiction (fun t => c743 h _x4 h1 h5 t _x12 _x24)
  exact c2164 h h7 _x8 h0 h6 _x25 _x27
theorem c6131 (_x16 : ¬ p 2 5) (_x20 : p 3 5) (_x8 : ¬ p 1 2) (_x25 : p 4 7) (_x2 : ¬ p 0 2) (_x22 : p 3 7) (_x4 : ¬ p 0 4) (_x24 : ¬ p 4 6) (_x12 : ¬ p 1 6) (_x26 : ¬ p 5 6) : False := by
  have h0 : p 1 4 := Classical.byContradiction (fun t => c747 h _x4 _x2 _x16 _x26 _x12 t)
  have h1 : p 0 5 := Classical.byContradiction (fun t => c777 h t _x4 _x24 _x12 _x8 _x16)
  have h2 : p 0 1 := Classical.byContradiction (fun t => c679 h _x4 t _x8 _x16 _x26 _x24)
  exact c1198 h h1 h2 h0 _x25 _x22 _x20
theorem c6132 (_x3 : ¬ p 0 3) (_x25 : p 4 7) (_x4 : ¬ p 0 4) (_x24 : ¬ p 4 6) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : p 2 3 := Classical.byContradiction (fun t => c6127 h t _x4 _x24 _x12 _x27)
  have h1 : ¬ p 0 2 := fun t => c6118 h t _x4 _x24 _x12 _x27
  have h2 : p 3 7 := Classical.byContradiction (fun t => c6109 h t _x4 _x24 _x12 _x27)
  have h3 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h4 : ¬ p 1 2 := fun t => c6130 h t _x3 _x25 _x4 _x24 _x12 _x27
  have h5 : p 1 5 := Classical.byContradiction (fun t => c727 h _x4 h1 h4 t h3 _x24)
  have h6 : p 3 4 := Classical.byContradiction (fun t => c179 h _x3 h1 h4 _x12 _x24 t)
  have h7 : p 4 5 := Classical.byContradiction (fun t => c731 h _x4 h1 h4 _x12 h3 t)
  have h8 : p 3 5 := Classical.byContradiction (fun t => c419 h _x3 h1 h4 _x12 h3 t)
  have h9 : p 2 5 := Classical.byContradiction (fun t => c6131 h t h8 h4 _x25 h1 h2 _x4 _x24 _x12 h3)
  have h10 : ¬ p 1 4 := fun t => c2268 h h5 t _x25 h2 h0 h9
  have h11 : ¬ p 1 7 := fun t => c2270 h t h5 h9 h0 h6 _x25
  have h12 : p 0 5 := Classical.byContradiction (fun t => c723 h t h1 h4 h10 _x24 h3)
  have h13 : p 3 6 := Classical.byContradiction (fun t => c175 h _x3 h1 h4 h10 _x24 t)
  have h14 : ¬ p 0 7 := fun t => c1742 h t h12 h9 h0 h6 _x25
  have h15 : ¬ p 2 6 := fun t => c2620 h t h9 h7 _x25 h2 h13
  exact c949 h h14 h1 h15 _x24 h10 h11
theorem c6133 (_x8 : ¬ p 1 2) (_x3 : p 0 3) (_x25 : p 4 7) (_x14 : p 2 3) (_x2 : ¬ p 0 2) (_x22 : p 3 7) (_x4 : ¬ p 0 4) (_x24 : ¬ p 4 6) (_x12 : ¬ p 1 6) (_x26 : ¬ p 5 6) : False := by
  have h0 : p 1 5 := Classical.byContradiction (fun t => c727 h _x4 _x2 _x8 t _x26 _x24)
  have h1 : p 4 5 := Classical.byContradiction (fun t => c731 h _x4 _x2 _x8 _x12 _x26 t)
  have h2 : ¬ p 0 1 := fun t => c1208 h _x3 t h0 h1 _x25 _x22
  have h3 : p 2 5 := Classical.byContradiction (fun t => c679 h _x4 h2 _x8 t _x26 _x24)
  have h4 : ¬ p 1 4 := fun t => c2268 h h0 t _x25 _x22 _x14 h3
  have h5 : ¬ p 0 7 := fun t => c1686 h t _x3 _x14 h3 h1 _x25
  have h6 : p 0 5 := Classical.byContradiction (fun t => c723 h t _x2 _x8 h4 _x24 _x26)
  have h7 : p 2 7 := Classical.byContradiction (fun t => c965 h h5 _x4 _x24 _x12 _x8 t)
  exact c1690 h h6 _x3 _x14 h7 _x25 h1
theorem c6134 (_x15 : ¬ p 2 4) (_x1 : ¬ p 0 1) (_x8 : p 1 2) (_x25 : p 4 7) (_x14 : p 2 3) (_x2 : ¬ p 0 2) (_x22 : p 3 7) (_x24 : ¬ p 4 6) (_x12 : ¬ p 1 6) (_x26 : ¬ p 5 6) : False := by
  have h0 : p 4 5 := Classical.byContradiction (fun t => c719 h _x2 _x1 _x12 _x26 t _x15)
  have h1 : p 1 5 := Classical.byContradiction (fun t => c707 h _x2 _x1 t _x26 _x24 _x15)
  exact c2170 h h1 _x8 _x14 _x22 _x25 h0
theorem c6135 (_x11 : p 1 5) (_x5 : ¬ p 0 5) (_x15 : p 2 4) (_x1 : ¬ p 0 1) (_x8 : p 1 2) (_x25 : p 4 7) (_x14 : p 2 3) (_x24 : ¬ p 4 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h1 : ¬ p 3 4 := fun t => c2164 h _x11 _x8 _x14 t _x25 _x27
  have h2 : ¬ p 1 3 := fun t => c2212 h _x11 t _x14 _x15 _x25 _x27
  exact c1059 h _x5 _x1 h2 h1 _x24 h0
theorem c6136 (_x19 : ¬ p 3 4) (_x6 : ¬ p 0 6) (_x11 : ¬ p 1 5) (_x15 : p 2 4) (_x1 : ¬ p 0 1) (_x8 : p 1 2) (_x25 : p 4 7) (_x4 : ¬ p 0 4) (_x24 : ¬ p 4 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h1 : p 1 3 := Classical.byContradiction (fun t => c1149 h _x6 _x4 _x19 t _x11 h0)
  have h2 : p 3 5 := Classical.byContradiction (fun t => c1081 h _x6 _x1 _x11 t _x19 _x24)
  exact c2184 h h1 _x8 _x15 _x25 _x27 h2
theorem c6137 (_x10 : ¬ p 1 4) (_x11 : ¬ p 1 5) (_x15 : p 2 4) (_x16 : p 2 5) (_x8 : p 1 2) (_x3 : p 0 3) (_x25 : p 4 7) (_x2 : ¬ p 0 2) (_x22 : p 3 7) (_x4 : ¬ p 0 4) (_x24 : ¬ p 4 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 5 := fun t => c1714 h t _x3 _x22 _x25 _x15 _x16
  have h1 : ¬ p 0 1 := fun t => c488 h _x3 t _x8 _x16 _x27 _x22
  have h2 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h3 : p 2 6 := Classical.byContradiction (fun t => c755 h _x4 _x2 t h2 _x11 _x10)
  have h4 : ¬ p 0 6 := fun t => c1868 h t _x3 _x22 _x27 _x16 h3
  have h5 : p 3 4 := Classical.byContradiction (fun t => c6136 h t h4 _x11 _x15 h1 _x8 _x25 _x4 _x24 _x27)
  have h6 : ¬ p 1 3 := fun t => c2196 h t _x8 _x16 _x27 _x25 h5
  have h7 : ¬ p 3 6 := fun t => c2628 h h3 _x16 _x27 _x25 h5 t
  exact c1143 h h0 _x4 _x10 h6 h7 h2
theorem c6138 (_x16 : p 2 5) (_x25 : p 4 7) (_x4 : ¬ p 0 4) (_x24 : ¬ p 4 6) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h1 : p 3 7 := Classical.byContradiction (fun t => c6109 h t _x4 _x24 _x12 _x27)
  have h2 : ¬ p 0 2 := fun t => c6118 h t _x4 _x24 _x12 _x27
  have h3 : p 2 3 := Classical.byContradiction (fun t => c6127 h t _x4 _x24 _x12 _x27)
  have h4 : p 0 3 := Classical.byContradiction (fun t => c6132 h t _x25 _x4 _x24 _x12 _x27)
  have h5 : p 1 2 := Classical.byContradiction (fun t => c6133 h t h4 _x25 h3 h2 h1 _x4 _x24 _x12 h0)
  have h6 : ¬ p 0 1 := fun t => c488 h h4 t h5 _x16 _x27 h1
  have h7 : p 2 4 := Classical.byContradiction (fun t => c6134 h t h6 h5 _x25 h3 h2 h1 _x24 _x12 h0)
  have h8 : ¬ p 0 5 := fun t => c1714 h t h4 h1 _x25 h7 _x16
  have h9 : ¬ p 1 5 := fun t => c6135 h t h8 h7 h6 h5 _x25 h3 _x24 _x27
  have h10 : p 1 4 := Classical.byContradiction (fun t => c6137 h t h9 h7 _x16 h5 h4 _x25 h2 h1 _x4 _x24 _x27)
  have h11 : ¬ p 3 5 := fun t => c2168 h h10 h5 h3 t _x27 _x25
  have h12 : ¬ p 1 3 := fun t => c2216 h h10 t h3 _x16 _x27 _x25
  exact c1063 h _x4 h6 h12 h11 h0 _x24
theorem c6139 (_x25 : p 4 7) (_x4 : ¬ p 0 4) (_x24 : ¬ p 4 6) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : p 2 3 := Classical.byContradiction (fun t => c6127 h t _x4 _x24 _x12 _x27)
  have h1 : ¬ p 0 2 := fun t => c6118 h t _x4 _x24 _x12 _x27
  have h2 : p 3 7 := Classical.byContradiction (fun t => c6109 h t _x4 _x24 _x12 _x27)
  have h3 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h4 : p 0 3 := Classical.byContradiction (fun t => c6132 h t _x25 _x4 _x24 _x12 _x27)
  have h5 : p 1 2 := Classical.byContradiction (fun t => c6133 h t h4 _x25 h0 h1 h2 _x4 _x24 _x12 h3)
  have h6 : ¬ p 2 5 := fun t => c6138 h t _x25 _x4 _x24 _x12 _x27
  have h7 : p 1 4 := Classical.byContradiction (fun t => c747 h _x4 h1 h6 h3 _x12 t)
  have h8 : p 1 5 := Classical.byContradiction (fun t => c743 h _x4 h1 h6 t _x12 _x24)
  have h9 : ¬ p 3 5 := fun t => c2168 h h7 h5 h0 t _x27 _x25
  have h10 : ¬ p 4 5 := fun t => c2172 h h7 h5 h0 h2 _x27 t
  have h11 : ¬ p 2 4 := fun t => c2248 h h8 h7 t h0 h2 _x27
  have h12 : ¬ p 0 7 := fun t => c334 h t h4 h0 h5 h7 _x25
  have h13 : ¬ p 0 5 := fun t => c1258 h t h4 h2 _x25 h7 h8
  have h14 : ¬ p 3 4 := fun t => c2164 h h8 h5 h0 t _x25 _x27
  have h15 : p 2 7 := Classical.byContradiction (fun t => c1747 h h12 h13 h9 h14 h11 t)
  have h16 : p 0 1 := Classical.byContradiction (fun t => c715 h h1 t _x12 _x24 h10 h6)
  exact c514 h h4 h16 h8 _x27 h15 h0
theorem c6140 (_x16 : ¬ p 2 5) (_x8 : p 1 2) (_x3 : p 0 3) (_x4 : ¬ p 0 4) (_x24 : ¬ p 4 6) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 7 := fun t => c6139 h t _x4 _x24 _x12 _x27
  have h1 : p 2 3 := Classical.byContradiction (fun t => c6127 h t _x4 _x24 _x12 _x27)
  have h2 : ¬ p 0 2 := fun t => c6118 h t _x4 _x24 _x12 _x27
  have h3 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h4 : p 1 5 := Classical.byContradiction (fun t => c743 h _x4 h2 _x16 t _x12 _x24)
  have h5 : p 0 7 := Classical.byContradiction (fun t => c1901 h t h2 _x16 h3 _x24 h0)
  exact c574 h h5 _x3 h1 _x8 h4 _x27
theorem c6141 (_x11 : p 1 5) (_x18 : p 2 7) (_x1 : ¬ p 0 1) (_x8 : p 1 2) (_x3 : p 0 3) (_x25 : ¬ p 4 7) (_x14 : p 2 3) (_x22 : p 3 7) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h1 : ¬ p 0 7 := fun t => c574 h t _x3 _x14 _x8 _x11 _x27
  have h2 : ¬ p 0 5 := fun t => c588 h t _x3 _x22 _x18 _x8 _x11
  have h3 : p 4 5 := Classical.byContradiction (fun t => c1453 h h1 _x1 _x12 h0 t _x25)
  have h4 : p 1 4 := Classical.byContradiction (fun t => c1493 h h1 h2 h0 _x12 t _x25)
  exact c2172 h h4 _x8 _x14 _x22 _x27 h3
theorem c6142 (_x8 : p 1 2) (_x3 : p 0 3) (_x4 : ¬ p 0 4) (_x24 : ¬ p 4 6) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 7 := fun t => c6139 h t _x4 _x24 _x12 _x27
  have h1 : p 2 3 := Classical.byContradiction (fun t => c6127 h t _x4 _x24 _x12 _x27)
  have h2 : ¬ p 0 2 := fun t => c6118 h t _x4 _x24 _x12 _x27
  have h3 : p 3 7 := Classical.byContradiction (fun t => c6109 h t _x4 _x24 _x12 _x27)
  have h4 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h5 : p 2 5 := Classical.byContradiction (fun t => c6140 h t _x8 _x3 _x4 _x24 _x12 _x27)
  have h6 : ¬ p 0 1 := fun t => c488 h _x3 t _x8 h5 _x27 h3
  have h7 : p 2 7 := Classical.byContradiction (fun t => c927 h h2 h6 _x12 _x24 h0 t)
  have h8 : ¬ p 1 5 := fun t => c6141 h t h7 h6 _x8 _x3 h0 h1 h3 _x12 _x27
  have h9 : p 2 4 := Classical.byContradiction (fun t => c707 h h2 h6 h8 h4 _x24 t)
  have h10 : p 0 7 := Classical.byContradiction (fun t => c1445 h t h6 h8 h4 _x24 h0)
  have h11 : ¬ p 1 3 := fun t => c566 h h10 _x3 t _x8 h5 _x27
  have h12 : ¬ p 4 5 := fun t => c1682 h h10 _x3 h1 h9 t _x27
  have h13 : ¬ p 3 4 := fun t => c1694 h h10 _x3 t h9 h5 _x27
  have h14 : p 3 5 := Classical.byContradiction (fun t => c1063 h _x4 h6 h11 t h4 _x24)
  have h15 : p 2 6 := Classical.byContradiction (fun t => c751 h _x4 h2 t _x12 h8 h12)
  have h16 : p 0 6 := Classical.byContradiction (fun t => c1149 h t _x4 h13 h11 h8 h4)
  have h17 : p 0 5 := Classical.byContradiction (fun t => c1059 h t h6 h11 h13 _x24 h4)
  exact c1876 h h16 h17 h14 h3 h7 h15
theorem c6143 (_x16 : p 2 5) (_x3 : p 0 3) (_x4 : ¬ p 0 4) (_x24 : ¬ p 4 6) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 7 := fun t => c6139 h t _x4 _x24 _x12 _x27
  have h1 : ¬ p 0 2 := fun t => c6118 h t _x4 _x24 _x12 _x27
  have h2 : ¬ p 1 2 := fun t => c6142 h t _x3 _x4 _x24 _x12 _x27
  have h3 : p 0 7 := Classical.byContradiction (fun t => c937 h t h1 h2 _x12 _x24 h0)
  have h4 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h5 : p 1 5 := Classical.byContradiction (fun t => c727 h _x4 h1 h2 t h4 _x24)
  have h6 : p 2 3 := Classical.byContradiction (fun t => c6127 h t _x4 _x24 _x12 _x27)
  have h7 : p 3 7 := Classical.byContradiction (fun t => c6109 h t _x4 _x24 _x12 _x27)
  have h8 : ¬ p 1 7 := fun t => c578 h h3 _x3 h6 _x16 h5 t
  have h9 : p 2 6 := Classical.byContradiction (fun t => c947 h _x4 h1 t _x12 h8 h0)
  have h10 : p 0 6 := Classical.byContradiction (fun t => c939 h t h1 h2 h8 h0 _x24)
  exact c1868 h h10 _x3 h7 _x27 _x16 h9
theorem c6144 (_x3 : p 0 3) (_x4 : ¬ p 0 4) (_x24 : ¬ p 4 6) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 2 := fun t => c6118 h t _x4 _x24 _x12 _x27
  have h1 : p 3 7 := Classical.byContradiction (fun t => c6109 h t _x4 _x24 _x12 _x27)
  have h2 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h3 : ¬ p 1 2 := fun t => c6142 h t _x3 _x4 _x24 _x12 _x27
  have h4 : p 4 5 := Classical.byContradiction (fun t => c731 h _x4 h0 h3 _x12 h2 t)
  have h5 : ¬ p 2 5 := fun t => c6143 h t _x3 _x4 _x24 _x12 _x27
  have h6 : p 1 4 := Classical.byContradiction (fun t => c747 h _x4 h0 h5 h2 _x12 t)
  have h7 : p 0 1 := Classical.byContradiction (fun t => c679 h _x4 t h3 h5 h2 _x24)
  exact c1196 h _x3 h7 h6 h4 _x27 h1
theorem c6145 (_x8 : ¬ p 1 2) (_x3 : ¬ p 0 3) (_x25 : ¬ p 4 7) (_x14 : p 2 3) (_x2 : ¬ p 0 2) (_x22 : p 3 7) (_x4 : ¬ p 0 4) (_x24 : ¬ p 4 6) (_x12 : ¬ p 1 6) (_x26 : ¬ p 5 6) : False := by
  have h0 : p 1 5 := Classical.byContradiction (fun t => c727 h _x4 _x2 _x8 t _x26 _x24)
  have h1 : p 3 4 := Classical.byContradiction (fun t => c179 h _x3 _x2 _x8 _x12 _x24 t)
  have h2 : p 4 5 := Classical.byContradiction (fun t => c731 h _x4 _x2 _x8 _x12 _x26 t)
  have h3 : p 0 7 := Classical.byContradiction (fun t => c937 h t _x2 _x8 _x12 _x24 _x25)
  have h4 : ¬ p 0 1 := fun t => c1206 h h3 t h0 h2 h1 _x22
  have h5 : p 2 7 := Classical.byContradiction (fun t => c927 h _x2 h4 _x12 _x24 _x25 t)
  have h6 : ¬ p 0 5 := fun t => c1752 h h3 t h2 h1 _x14 h5
  have h7 : ¬ p 1 7 := fun t => c2280 h t h0 h2 h1 _x14 h5
  exact c1481 h h6 _x4 _x25 h7 _x12 _x26
theorem c6146 (_x11 : p 1 5) (_x23 : p 4 5) (_x18 : p 2 7) (_x8 : p 1 2) (_x3 : ¬ p 0 3) (_x25 : ¬ p 4 7) (_x14 : p 2 3) (_x2 : ¬ p 0 2) (_x22 : p 3 7) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 1 4 := fun t => c2172 h t _x8 _x14 _x22 _x27 _x23
  have h1 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h2 : ¬ p 3 4 := fun t => c2198 h _x11 _x8 _x18 _x22 t _x23
  have h3 : p 2 6 := Classical.byContradiction (fun t => c199 h _x3 _x2 t _x12 h0 h2)
  have h4 : p 0 5 := Classical.byContradiction (fun t => c1119 h t _x3 h2 h0 _x12 h1)
  have h5 : ¬ p 3 6 := fun t => c2364 h _x11 _x8 h3 t _x22 _x27
  have h6 : ¬ p 0 7 := fun t => c590 h t h4 _x11 _x8 _x14 _x22
  exact c1329 h h6 _x3 h5 _x12 h0 _x25
theorem c6147 (_x23 : p 4 5) (_x1 : ¬ p 0 1) (_x4 : ¬ p 0 4) (_x24 : ¬ p 4 6) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 7 := fun t => c6139 h t _x4 _x24 _x12 _x27
  have h1 : ¬ p 0 2 := fun t => c6118 h t _x4 _x24 _x12 _x27
  have h2 : p 2 7 := Classical.byContradiction (fun t => c927 h h1 _x1 _x12 _x24 h0 t)
  have h3 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h4 : p 3 7 := Classical.byContradiction (fun t => c6109 h t _x4 _x24 _x12 _x27)
  have h5 : p 2 3 := Classical.byContradiction (fun t => c6127 h t _x4 _x24 _x12 _x27)
  have h6 : ¬ p 0 3 := fun t => c6144 h t _x4 _x24 _x12 _x27
  have h7 : p 1 2 := Classical.byContradiction (fun t => c6145 h t h6 h0 h5 h1 h4 _x4 _x24 _x12 h3)
  have h8 : ¬ p 1 5 := fun t => c6146 h t _x23 h2 h7 h6 h0 h5 h1 h4 _x12 _x27
  have h9 : p 1 3 := Classical.byContradiction (fun t => c1111 h _x4 h6 t h8 h3 _x24)
  have h10 : p 2 4 := Classical.byContradiction (fun t => c707 h h1 _x1 h8 h3 _x24 t)
  exact c2180 h h9 h7 h10 _x23 _x27 h4
theorem c6148 (_x1 : ¬ p 0 1) (_x4 : ¬ p 0 4) (_x24 : ¬ p 4 6) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h1 : p 3 7 := Classical.byContradiction (fun t => c6109 h t _x4 _x24 _x12 _x27)
  have h2 : ¬ p 0 2 := fun t => c6118 h t _x4 _x24 _x12 _x27
  have h3 : p 2 3 := Classical.byContradiction (fun t => c6127 h t _x4 _x24 _x12 _x27)
  have h4 : ¬ p 4 7 := fun t => c6139 h t _x4 _x24 _x12 _x27
  have h5 : ¬ p 0 3 := fun t => c6144 h t _x4 _x24 _x12 _x27
  have h6 : p 1 2 := Classical.byContradiction (fun t => c6145 h t h5 h4 h3 h2 h1 _x4 _x24 _x12 h0)
  have h7 : ¬ p 4 5 := fun t => c6147 h t _x1 _x4 _x24 _x12 _x27
  have h8 : p 1 3 := Classical.byContradiction (fun t => c1115 h _x4 h5 t _x12 h0 h7)
  have h9 : p 2 5 := Classical.byContradiction (fun t => c715 h h2 _x1 _x12 _x24 h7 t)
  have h10 : p 0 7 := Classical.byContradiction (fun t => c1453 h t _x1 _x12 h0 h7 h4)
  have h11 : p 2 4 := Classical.byContradiction (fun t => c719 h h2 _x1 _x12 h0 h7 t)
  have h12 : p 3 4 := Classical.byContradiction (fun t => c1103 h h5 _x1 _x12 h0 h7 t)
  have h13 : ¬ p 0 5 := fun t => c594 h h10 t h9 h6 h8 h1
  have h14 : ¬ p 1 7 := fun t => c2222 h t h8 h12 h11 h9 _x27
  exact c1481 h h13 _x4 h4 h14 _x12 h0
theorem c6149 (_x7 : p 0 7) (_x15 : p 2 4) (_x1 : p 0 1) (_x8 : p 1 2) (_x3 : ¬ p 0 3) (_x14 : p 2 3) (_x22 : p 3 7) (_x4 : ¬ p 0 4) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h1 : ¬ p 3 5 := fun t => c482 h _x7 _x1 _x8 _x14 t _x27
  have h2 : ¬ p 1 4 := fun t => c266 h _x7 _x1 t _x15 _x14 _x22
  exact c1131 h _x4 _x3 h1 h0 _x12 h2
theorem c6150 (_x15 : p 2 4) (_x4 : ¬ p 0 4) (_x24 : ¬ p 4 6) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 7 := fun t => c6139 h t _x4 _x24 _x12 _x27
  have h1 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h2 : p 2 3 := Classical.byContradiction (fun t => c6127 h t _x4 _x24 _x12 _x27)
  have h3 : p 3 7 := Classical.byContradiction (fun t => c6109 h t _x4 _x24 _x12 _x27)
  have h4 : ¬ p 0 2 := fun t => c6118 h t _x4 _x24 _x12 _x27
  have h5 : ¬ p 0 3 := fun t => c6144 h t _x4 _x24 _x12 _x27
  have h6 : p 1 2 := Classical.byContradiction (fun t => c6145 h t h5 h0 h2 h4 h3 _x4 _x24 _x12 h1)
  have h7 : p 0 1 := Classical.byContradiction (fun t => c6148 h t _x4 _x24 _x12 _x27)
  have h8 : ¬ p 0 5 := fun t => c484 h t h7 h6 h2 h3 _x27
  have h9 : p 1 7 := Classical.byContradiction (fun t => c1481 h h8 _x4 h0 t _x12 h1)
  have h10 : ¬ p 0 7 := fun t => c6149 h t _x15 h7 h6 h5 h2 h3 _x4 _x12 _x27
  have h11 : p 3 5 := Classical.byContradiction (fun t => c1973 h h10 h5 t h1 _x24 h0)
  have h12 : p 1 4 := Classical.byContradiction (fun t => c1493 h h10 h8 h1 _x12 t h0)
  exact c2246 h h9 h12 _x15 h2 h11 _x27
theorem c6151 (_x23 : ¬ p 4 5) (_x7 : ¬ p 0 7) (_x11 : p 1 5) (_x15 : ¬ p 2 4) (_x8 : p 1 2) (_x3 : ¬ p 0 3) (_x25 : ¬ p 4 7) (_x2 : ¬ p 0 2) (_x22 : p 3 7) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h1 : p 3 6 := Classical.byContradiction (fun t => c1531 h _x3 _x2 _x15 _x23 h0 t)
  have h2 : ¬ p 2 6 := fun t => c2364 h _x11 _x8 t h1 _x22 _x27
  exact c1909 h _x7 _x2 h2 h0 _x23 _x25
theorem c6152 (_x4 : ¬ p 0 4) (_x24 : ¬ p 4 6) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h1 : p 3 7 := Classical.byContradiction (fun t => c6109 h t _x4 _x24 _x12 _x27)
  have h2 : ¬ p 0 2 := fun t => c6118 h t _x4 _x24 _x12 _x27
  have h3 : p 2 3 := Classical.byContradiction (fun t => c6127 h t _x4 _x24 _x12 _x27)
  have h4 : ¬ p 4 7 := fun t => c6139 h t _x4 _x24 _x12 _x27
  have h5 : ¬ p 0 3 := fun t => c6144 h t _x4 _x24 _x12 _x27
  have h6 : p 1 2 := Classical.byContradiction (fun t => c6145 h t h5 h4 h3 h2 h1 _x4 _x24 _x12 h0)
  have h7 : p 0 1 := Classical.byContradiction (fun t => c6148 h t _x4 _x24 _x12 _x27)
  have h8 : ¬ p 0 5 := fun t => c484 h t h7 h6 h3 h1 _x27
  have h9 : p 2 7 := Classical.byContradiction (fun t => c1915 h h8 h2 t h4 _x24 h0)
  have h10 : ¬ p 2 4 := fun t => c6150 h t _x4 _x24 _x12 _x27
  have h11 : p 3 5 := Classical.byContradiction (fun t => c1535 h h5 h2 h10 _x24 h0 t)
  have h12 : p 1 4 := Classical.byContradiction (fun t => c735 h h8 h2 h10 t _x12 h0)
  have h13 : p 1 5 := Classical.byContradiction (fun t => c739 h h8 h2 h10 _x24 _x12 t)
  have h14 : ¬ p 0 7 := fun t => c482 h t h7 h6 h3 h11 _x27
  have h15 : p 4 5 := Classical.byContradiction (fun t => c6151 h t h14 h13 h10 h6 h5 h4 h2 h1 _x27)
  exact c2200 h h12 h6 h9 h1 h11 h15
theorem c6153 (_x5 : ¬ p 0 5) (_x21 : p 3 6) (_x23 : ¬ p 4 5) (_x20 : p 3 5) (_x7 : ¬ p 0 7) (_x15 : ¬ p 2 4) (_x25 : ¬ p 4 7) (_x8 : p 1 2) (_x24 : ¬ p 4 6) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h1 : p 1 7 := Classical.byContradiction (fun t => c1489 h _x7 _x5 _x23 _x24 _x12 t)
  have h2 : p 2 6 := Classical.byContradiction (fun t => c1949 h _x7 _x5 h0 t _x15 _x25)
  exact c2362 h h1 _x8 h2 _x21 _x20 _x27
theorem c6154 (_x7 : ¬ p 0 7) (_x15 : ¬ p 2 4) (_x25 : ¬ p 4 7) (_x1 : p 0 1) (_x22 : p 3 7) (_x8 : p 1 2) (_x3 : ¬ p 0 3) (_x24 : ¬ p 4 6) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 4 := Classical.byContradiction (fun t => c6152 h t _x24 _x12 _x27)
  have h1 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h2 : p 3 5 := Classical.byContradiction (fun t => c1973 h _x7 _x3 t h1 _x24 _x25)
  have h3 : p 1 3 := Classical.byContradiction (fun t => c1321 h _x7 _x3 t _x12 _x24 _x25)
  have h4 : ¬ p 4 5 := fun t => c1188 h h0 _x1 h3 _x22 _x27 t
  have h5 : p 3 6 := Classical.byContradiction (fun t => c1981 h _x7 _x3 t h1 h4 _x25)
  have h6 : p 0 5 := Classical.byContradiction (fun t => c6153 h t h5 h4 h2 _x7 _x15 _x25 _x8 _x24 _x12 _x27)
  have h7 : ¬ p 0 2 := fun t => c532 h h6 t _x8 h3 _x22 _x27
  have h8 : ¬ p 2 6 := fun t => c370 h h6 _x1 _x8 t h5 h2
  exact c1909 h _x7 h7 h8 h1 h4 _x25
theorem c6155 (_x20 : p 3 5) (_x15 : ¬ p 2 4) (_x25 : ¬ p 4 7) (_x1 : p 0 1) (_x22 : p 3 7) (_x8 : p 1 2) (_x3 : ¬ p 0 3) (_x24 : ¬ p 4 6) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 7 := Classical.byContradiction (fun t => c6154 h t _x15 _x25 _x1 _x22 _x8 _x3 _x24 _x12 _x27)
  have h1 : p 0 4 := Classical.byContradiction (fun t => c6152 h t _x24 _x12 _x27)
  have h2 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h3 : ¬ p 2 3 := fun t => c482 h h0 _x1 _x8 t _x20 _x27
  have h4 : ¬ p 2 5 := fun t => c486 h h0 _x1 _x8 t _x20 _x22
  have h5 : p 0 5 := Classical.byContradiction (fun t => c1563 h t _x3 h3 _x15 _x24 h2)
  have h6 : p 1 7 := Classical.byContradiction (fun t => c2493 h t _x12 h2 h4 _x15 _x25)
  have h7 : ¬ p 2 7 := fun t => c490 h h5 _x1 _x8 t _x22 _x20
  have h8 : ¬ p 1 4 := fun t => c1268 h h5 h1 t h6 _x22 _x20
  exact c2463 h _x12 h8 _x25 h7 h4 h2
theorem c6156 (_x14 : ¬ p 2 3) (_x2 : p 0 2) (_x20 : ¬ p 3 5) (_x15 : ¬ p 2 4) (_x25 : ¬ p 4 7) (_x24 : ¬ p 4 6) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 4 := Classical.byContradiction (fun t => c6152 h t _x24 _x12 _x27)
  have h1 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h2 : p 1 4 := Classical.byContradiction (fun t => c2125 h _x12 t _x15 _x14 _x20 h1)
  have h3 : p 1 5 := Classical.byContradiction (fun t => c2153 h _x12 t _x20 _x14 _x15 _x24)
  have h4 : p 2 7 := Classical.byContradiction (fun t => c2573 h t _x14 _x20 h1 _x24 _x25)
  exact c876 h h0 _x2 h4 _x27 h3 h2
theorem c6157 (_x15 : ¬ p 2 4) (_x25 : ¬ p 4 7) (_x1 : p 0 1) (_x22 : p 3 7) (_x8 : p 1 2) (_x3 : ¬ p 0 3) (_x24 : ¬ p 4 6) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 4 := Classical.byContradiction (fun t => c6152 h t _x24 _x12 _x27)
  have h1 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h2 : p 0 7 := Classical.byContradiction (fun t => c6154 h t _x15 _x25 _x1 _x22 _x8 _x3 _x24 _x12 _x27)
  have h3 : ¬ p 3 5 := fun t => c6155 h t _x15 _x25 _x1 _x22 _x8 _x3 _x24 _x12 _x27
  have h4 : p 0 2 := Classical.byContradiction (fun t => c1535 h _x3 t _x15 _x24 h1 h3)
  have h5 : p 2 3 := Classical.byContradiction (fun t => c6156 h t h4 h3 _x15 _x25 _x24 _x12 _x27)
  have h6 : ¬ p 4 5 := fun t => c1644 h h0 h4 h5 _x22 _x27 t
  have h7 : ¬ p 0 5 := fun t => c484 h t _x1 _x8 h5 _x22 _x27
  have h8 : ¬ p 1 4 := fun t => c350 h h2 h0 t _x8 h5 _x22
  have h9 : ¬ p 1 5 := fun t => c516 h h4 _x1 t _x27 _x22 h5
  have h10 : p 1 3 := Classical.byContradiction (fun t => c1113 h h7 _x3 t _x12 _x24 h6)
  have h11 : p 3 4 := Classical.byContradiction (fun t => c1119 h h7 _x3 t h8 _x12 h1)
  have h12 : ¬ p 2 7 := fun t => c358 h h2 h0 h11 h10 _x8 t
  have h13 : ¬ p 1 7 := fun t => c360 h h2 h0 h11 h5 _x8 t
  exact c2479 h h13 h9 h1 _x24 _x15 h12
theorem c6158 (_x20 : ¬ p 3 5) (_x25 : ¬ p 4 7) (_x1 : p 0 1) (_x22 : p 3 7) (_x8 : p 1 2) (_x3 : ¬ p 0 3) (_x24 : ¬ p 4 6) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : p 2 4 := Classical.byContradiction (fun t => c6157 h t _x25 _x1 _x22 _x8 _x3 _x24 _x12 _x27)
  have h1 : p 0 4 := Classical.byContradiction (fun t => c6152 h t _x24 _x12 _x27)
  have h2 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h3 : p 0 7 := Classical.byContradiction (fun t => c1973 h t _x3 _x20 h2 _x24 _x25)
  have h4 : ¬ p 1 3 := fun t => c354 h h3 h1 h0 _x8 t _x22
  have h5 : ¬ p 4 5 := fun t => c794 h h3 _x1 _x8 h0 t _x27
  have h6 : p 1 7 := Classical.byContradiction (fun t => c2501 h t h4 _x20 h2 _x24 _x25)
  have h7 : p 0 5 := Classical.byContradiction (fun t => c1113 h t _x3 h4 _x12 _x24 h5)
  exact c888 h h7 h1 h0 _x8 h6 _x27
theorem c6159 (_x5 : p 0 5) (_x20 : p 3 5) (_x15 : p 2 4) (_x25 : ¬ p 4 7) (_x22 : p 3 7) (_x8 : p 1 2) (_x24 : ¬ p 4 6) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 4 := Classical.byContradiction (fun t => c6152 h t _x24 _x12 _x27)
  have h1 : ¬ p 1 3 := fun t => c114 h _x5 h0 _x15 _x8 t _x20
  have h2 : ¬ p 2 3 := fun t => c1720 h _x5 h0 _x15 t _x22 _x27
  have h3 : ¬ p 2 7 := fun t => c1724 h _x5 h0 _x15 t _x22 _x20
  exact c2307 h _x12 h1 h2 h3 _x25 _x24
theorem c6160 (_x9 : ¬ p 1 3) (_x5 : ¬ p 0 5) (_x15 : p 2 4) (_x25 : ¬ p 4 7) (_x1 : p 0 1) (_x8 : p 1 2) (_x3 : ¬ p 0 3) (_x24 : ¬ p 4 6) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 7 := Classical.byContradiction (fun t => c1321 h t _x3 _x9 _x12 _x24 _x25)
  have h1 : p 4 5 := Classical.byContradiction (fun t => c1113 h _x5 _x3 _x9 _x12 _x24 t)
  exact c794 h h0 _x1 _x8 _x15 h1 _x27
theorem c6161 (_x25 : ¬ p 4 7) (_x1 : p 0 1) (_x22 : p 3 7) (_x8 : p 1 2) (_x3 : ¬ p 0 3) (_x24 : ¬ p 4 6) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 4 := Classical.byContradiction (fun t => c6152 h t _x24 _x12 _x27)
  have h1 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h2 : p 2 4 := Classical.byContradiction (fun t => c6157 h t _x25 _x1 _x22 _x8 _x3 _x24 _x12 _x27)
  have h3 : p 3 5 := Classical.byContradiction (fun t => c6158 h t _x25 _x1 _x22 _x8 _x3 _x24 _x12 _x27)
  have h4 : ¬ p 0 5 := fun t => c6159 h t h3 h2 _x25 _x22 _x8 _x24 _x12 _x27
  have h5 : p 1 3 := Classical.byContradiction (fun t => c6160 h t h4 h2 _x25 _x1 _x8 _x3 _x24 _x12 _x27)
  have h6 : ¬ p 2 5 := fun t => c22 h h0 _x1 h5 h3 t h2
  have h7 : ¬ p 4 5 := fun t => c2180 h h5 _x8 h2 t _x27 _x22
  have h8 : ¬ p 0 7 := fun t => c354 h t h0 h2 _x8 h5 _x22
  have h9 : p 0 2 := Classical.byContradiction (fun t => c1901 h h8 t h6 h1 _x24 _x25)
  have h10 : p 2 3 := Classical.byContradiction (fun t => c1685 h h8 _x3 t h6 h7 _x25)
  have h11 : p 1 7 := Classical.byContradiction (fun t => c1489 h h8 h4 h7 _x24 _x12 t)
  exact c528 h h9 _x1 h11 _x27 h3 h10
theorem c6162 (_x20 : p 3 5) (_x15 : p 2 4) (_x1 : p 0 1) (_x22 : p 3 7) (_x8 : p 1 2) (_x3 : ¬ p 0 3) (_x24 : ¬ p 4 6) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : p 4 7 := Classical.byContradiction (fun t => c6161 h t _x1 _x22 _x8 _x3 _x24 _x12 _x27)
  have h1 : ¬ p 0 5 := fun t => c796 h t _x1 _x8 _x15 h0 _x27
  have h2 : p 0 4 := Classical.byContradiction (fun t => c6152 h t _x24 _x12 _x27)
  have h3 : ¬ p 2 5 := fun t => c800 h h2 _x1 _x8 t _x27 h0
  have h4 : ¬ p 2 3 := fun t => c244 h h2 _x1 _x8 t _x22 h0
  have h5 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h6 : ¬ p 1 5 := fun t => c1204 h h2 _x1 t _x20 _x22 h0
  have h7 : ¬ p 1 3 := fun t => c1184 h h2 _x1 t _x20 _x27 h0
  have h8 : p 2 6 := Classical.byContradiction (fun t => c459 h h1 _x3 h4 t _x12 h6)
  have h9 : p 3 4 := Classical.byContradiction (fun t => c1123 h h1 _x3 t _x24 _x12 h6)
  have h10 : p 0 2 := Classical.byContradiction (fun t => c423 h h1 t h4 h7 _x12 h5)
  have h11 : ¬ p 3 6 := fun t => c1764 h h2 h10 h8 t _x22 h0
  have h12 : ¬ p 2 7 := fun t => c250 h h2 _x1 _x8 t _x22 h9
  have h13 : ¬ p 0 7 := fun t => c246 h t _x1 _x8 _x15 h9 _x22
  exact c1861 h h13 _x3 h11 h5 h3 h12
theorem c6163 (_x9 : ¬ p 1 3) (_x5 : ¬ p 0 5) (_x14 : ¬ p 2 3) (_x25 : p 4 7) (_x1 : p 0 1) (_x8 : p 1 2) (_x3 : ¬ p 0 3) (_x24 : ¬ p 4 6) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 4 := Classical.byContradiction (fun t => c6152 h t _x24 _x12 _x27)
  have h1 : ¬ p 2 5 := fun t => c800 h h0 _x1 _x8 t _x27 _x25
  have h2 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h3 : p 1 4 := Classical.byContradiction (fun t => c1107 h _x5 _x3 _x9 t _x24 h2)
  have h4 : p 4 5 := Classical.byContradiction (fun t => c1113 h _x5 _x3 _x9 _x12 _x24 t)
  have h5 : p 0 2 := Classical.byContradiction (fun t => c423 h _x5 t _x14 _x9 _x12 h2)
  have h6 : p 0 6 := Classical.byContradiction (fun t => c475 h t _x5 h1 _x14 _x9 _x12)
  have h7 : p 2 6 := Classical.byContradiction (fun t => c451 h _x5 _x3 _x9 _x12 t h1)
  have h8 : ¬ p 0 7 := fun t => c978 h t h6 h7 _x8 h3 _x25
  have h9 : ¬ p 2 7 := fun t => c804 h h0 _x1 _x8 t _x27 h4
  have h10 : ¬ p 1 5 := fun t => c848 h h0 h5 _x8 t _x27 _x25
  exact c591 h h8 _x5 h10 _x9 _x14 h9
theorem c6164 (_x15 : p 2 4) (_x1 : p 0 1) (_x22 : p 3 7) (_x8 : p 1 2) (_x3 : ¬ p 0 3) (_x24 : ¬ p 4 6) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 4 := Classical.byContradiction (fun t => c6152 h t _x24 _x12 _x27)
  have h1 : p 4 7 := Classical.byContradiction (fun t => c6161 h t _x1 _x22 _x8 _x3 _x24 _x12 _x27)
  have h2 : ¬ p 2 5 := fun t => c800 h h0 _x1 _x8 t _x27 h1
  have h3 : ¬ p 2 3 := fun t => c244 h h0 _x1 _x8 t _x22 h1
  have h4 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h5 : ¬ p 0 5 := fun t => c796 h t _x1 _x8 _x15 h1 _x27
  have h6 : ¬ p 3 5 := fun t => c6162 h t _x15 _x1 _x22 _x8 _x3 _x24 _x12 _x27
  have h7 : p 1 3 := Classical.byContradiction (fun t => c6163 h t h5 h3 h1 _x1 _x8 _x3 _x24 _x12 _x27)
  have h8 : ¬ p 0 2 := fun t => c5619 h h1 _x22 h7 h4 t
  have h9 : ¬ p 4 5 := fun t => c2180 h h7 _x8 _x15 t _x27 _x22
  have h10 : p 3 4 := Classical.byContradiction (fun t => c1547 h _x3 h8 h2 h4 _x24 t)
  have h11 : p 2 6 := Classical.byContradiction (fun t => c1555 h _x3 h8 t _x24 h9 h6)
  have h12 : p 3 6 := Classical.byContradiction (fun t => c1521 h h5 h8 h3 t _x24 h9)
  exact c130 h h0 _x1 _x8 h11 h12 h10
theorem c6165 (_x9 : p 1 3) (_x15 : ¬ p 2 4) (_x25 : p 4 7) (_x1 : p 0 1) (_x22 : p 3 7) (_x3 : ¬ p 0 3) (_x4 : p 0 4) (_x24 : ¬ p 4 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h1 : ¬ p 0 2 := fun t => c5619 h _x25 _x22 _x9 h0 t
  have h2 : ¬ p 3 5 := fun t => c1184 h _x4 _x1 _x9 t _x27 _x25
  exact c1535 h _x3 h1 _x15 _x24 h0 h2
theorem c6166 (_x1 : p 0 1) (_x22 : p 3 7) (_x8 : p 1 2) (_x3 : ¬ p 0 3) (_x24 : ¬ p 4 6) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 4 := Classical.byContradiction (fun t => c6152 h t _x24 _x12 _x27)
  have h1 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h2 : p 4 7 := Classical.byContradiction (fun t => c6161 h t _x1 _x22 _x8 _x3 _x24 _x12 _x27)
  have h3 : ¬ p 2 3 := fun t => c244 h h0 _x1 _x8 t _x22 h2
  have h4 : ¬ p 2 4 := fun t => c6164 h t _x1 _x22 _x8 _x3 _x24 _x12 _x27
  have h5 : ¬ p 1 3 := fun t => c6165 h t h4 h2 _x1 _x22 _x3 h0 _x24 _x27
  have h6 : p 0 2 := Classical.byContradiction (fun t => c195 h _x3 t h4 _x24 _x12 h5)
  have h7 : p 1 5 := Classical.byContradiction (fun t => c2091 h t h5 h3 h4 _x24 h1)
  exact c848 h h0 h6 _x8 h7 _x27 h2
theorem c6167 (_x15 : ¬ p 2 4) (_x25 : p 4 7) (_x22 : p 3 7) (_x8 : p 1 2) (_x3 : ¬ p 0 3) (_x24 : ¬ p 4 6) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 1 := fun t => c6166 h t _x22 _x8 _x3 _x24 _x12 _x27
  have h1 : p 0 4 := Classical.byContradiction (fun t => c6152 h t _x24 _x12 _x27)
  have h2 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h3 : p 2 3 := Classical.byContradiction (fun t => c165 h _x3 h0 _x12 _x24 _x15 t)
  have h4 : p 0 2 := Classical.byContradiction (fun t => c6134 h _x15 h0 _x8 _x25 h3 t _x22 _x24 _x12 h2)
  have h5 : ¬ p 3 5 := fun t => c1640 h h1 h4 h3 t _x27 _x25
  have h6 : ¬ p 4 5 := fun t => c1644 h h1 h4 h3 _x22 _x27 t
  exact c1099 h _x3 h0 _x12 _x24 h6 h5
theorem c6168 (_x2 : p 0 2) (_x25 : p 4 7) (_x22 : p 3 7) (_x8 : p 1 2) (_x3 : ¬ p 0 3) (_x24 : ¬ p 4 6) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : p 2 4 := Classical.byContradiction (fun t => c6167 h t _x25 _x22 _x8 _x3 _x24 _x12 _x27)
  have h1 : ¬ p 0 1 := fun t => c6166 h t _x22 _x8 _x3 _x24 _x12 _x27
  have h2 : p 0 4 := Classical.byContradiction (fun t => c6152 h t _x24 _x12 _x27)
  have h3 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h4 : ¬ p 1 3 := fun t => c292 h h2 _x2 _x8 t _x22 _x25
  have h5 : ¬ p 1 5 := fun t => c848 h h2 _x2 _x8 t _x27 _x25
  have h6 : p 3 4 := Classical.byContradiction (fun t => c1091 h _x3 h1 h5 h3 _x24 t)
  have h7 : ¬ p 2 5 := fun t => c1666 h h2 _x2 t _x27 _x22 h6
  have h8 : ¬ p 0 5 := fun t => c1648 h t _x2 h0 h6 _x22 _x27
  have h9 : p 2 3 := Classical.byContradiction (fun t => c405 h _x3 h1 _x12 h3 h7 t)
  have h10 : p 4 5 := Classical.byContradiction (fun t => c1113 h h8 _x3 h4 _x12 _x24 t)
  exact c1644 h h2 _x2 h9 _x22 _x27 h10
theorem c6169 (_x23 : p 4 5) (_x5 : ¬ p 0 5) (_x14 : p 2 3) (_x15 : p 2 4) (_x22 : p 3 7) (_x8 : p 1 2) (_x3 : ¬ p 0 3) (_x24 : ¬ p 4 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h1 : ¬ p 1 4 := fun t => c2172 h t _x8 _x14 _x22 _x27 _x23
  have h2 : ¬ p 1 3 := fun t => c2180 h t _x8 _x15 _x23 _x27 _x22
  exact c1107 h _x5 _x3 h2 h1 _x24 h0
theorem c6170 (_x14 : p 2 3) (_x25 : p 4 7) (_x22 : p 3 7) (_x8 : p 1 2) (_x3 : ¬ p 0 3) (_x24 : ¬ p 4 6) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 2 := fun t => c6168 h t _x25 _x22 _x8 _x3 _x24 _x12 _x27
  have h1 : p 2 4 := Classical.byContradiction (fun t => c6167 h t _x25 _x22 _x8 _x3 _x24 _x12 _x27)
  have h2 : ¬ p 0 1 := fun t => c6166 h t _x22 _x8 _x3 _x24 _x12 _x27
  have h3 : p 0 4 := Classical.byContradiction (fun t => c6152 h t _x24 _x12 _x27)
  have h4 : ¬ p 0 5 := fun t => c1720 h t h3 h1 _x14 _x22 _x27
  have h5 : ¬ p 4 5 := fun t => c6169 h t h4 _x14 h1 _x22 _x8 _x3 _x24 _x27
  have h6 : p 2 5 := Classical.byContradiction (fun t => c715 h h0 h2 _x12 _x24 h5 t)
  have h7 : p 1 3 := Classical.byContradiction (fun t => c1113 h h4 _x3 t _x12 _x24 h5)
  exact c6128 h h7 h6 _x8 _x3 _x25 _x14 _x22 _x12 _x27
theorem c6171 (_x25 : p 4 7) (_x22 : p 3 7) (_x8 : p 1 2) (_x3 : ¬ p 0 3) (_x24 : ¬ p 4 6) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 1 := fun t => c6166 h t _x22 _x8 _x3 _x24 _x12 _x27
  have h1 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h2 : p 2 4 := Classical.byContradiction (fun t => c6167 h t _x25 _x22 _x8 _x3 _x24 _x12 _x27)
  have h3 : ¬ p 0 2 := fun t => c6168 h t _x25 _x22 _x8 _x3 _x24 _x12 _x27
  have h4 : ¬ p 2 3 := fun t => c6170 h t _x25 _x22 _x8 _x3 _x24 _x12 _x27
  have h5 : p 3 5 := Classical.byContradiction (fun t => c407 h h3 h0 _x12 h1 t h4)
  have h6 : ¬ p 1 5 := fun t => c2182 h t _x8 h2 _x25 _x22 h5
  have h7 : p 3 6 := Classical.byContradiction (fun t => c395 h h3 h0 h6 h1 t h4)
  have h8 : p 2 6 := Classical.byContradiction (fun t => c393 h _x3 h0 h6 h1 t h4)
  exact c2612 h h8 h2 _x25 _x27 h5 h7
theorem c6172 (_x2 : ¬ p 0 2) (_x16 : p 2 5) (_x14 : ¬ p 2 3) (_x15 : p 2 4) (_x25 : ¬ p 4 7) (_x1 : ¬ p 0 1) (_x22 : p 3 7) (_x8 : p 1 2) (_x24 : ¬ p 4 6) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 4 := Classical.byContradiction (fun t => c6152 h t _x24 _x12 _x27)
  have h1 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h2 : p 2 7 := Classical.byContradiction (fun t => c927 h _x2 _x1 _x12 _x24 _x25 t)
  have h3 : p 3 5 := Classical.byContradiction (fun t => c407 h _x2 _x1 _x12 h1 t _x14)
  have h4 : p 3 4 := Classical.byContradiction (fun t => c167 h _x2 _x1 _x12 _x24 t _x14)
  have h5 : ¬ p 0 5 := fun t => c1732 h t h0 h4 _x22 h2 _x16
  have h6 : ¬ p 1 7 := fun t => c2174 h t _x8 _x15 h4 h3 _x27
  exact c1459 h h5 _x1 h6 _x25 _x24 h1
theorem c6173 (_x14 : ¬ p 2 3) (_x15 : p 2 4) (_x22 : p 3 7) (_x8 : p 1 2) (_x3 : ¬ p 0 3) (_x24 : ¬ p 4 6) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 7 := fun t => c6171 h t _x22 _x8 _x3 _x24 _x12 _x27
  have h1 : ¬ p 0 1 := fun t => c6166 h t _x22 _x8 _x3 _x24 _x12 _x27
  have h2 : p 0 4 := Classical.byContradiction (fun t => c6152 h t _x24 _x12 _x27)
  have h3 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h4 : p 2 5 := Classical.byContradiction (fun t => c405 h _x3 h1 _x12 h3 t _x14)
  have h5 : p 0 2 := Classical.byContradiction (fun t => c6172 h t h4 _x14 _x15 h0 h1 _x22 _x8 _x24 _x12 _x27)
  have h6 : ¬ p 3 4 := fun t => c1666 h h2 h5 h4 _x27 _x22 t
  have h7 : p 4 5 := Classical.byContradiction (fun t => c1103 h _x3 h1 _x12 h3 t h6)
  have h8 : p 1 5 := Classical.byContradiction (fun t => c1091 h _x3 h1 t h3 _x24 h6)
  have h9 : ¬ p 1 7 := fun t => c852 h h2 h5 _x8 t _x27 h7
  have h10 : ¬ p 0 7 := fun t => c886 h t h2 _x15 _x8 h8 _x27
  exact c1325 h h10 _x3 h6 _x24 _x12 h9
theorem c6174 (_x15 : p 2 4) (_x22 : p 3 7) (_x8 : p 1 2) (_x3 : ¬ p 0 3) (_x24 : ¬ p 4 6) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 7 := fun t => c6171 h t _x22 _x8 _x3 _x24 _x12 _x27
  have h1 : ¬ p 0 1 := fun t => c6166 h t _x22 _x8 _x3 _x24 _x12 _x27
  have h2 : p 0 4 := Classical.byContradiction (fun t => c6152 h t _x24 _x12 _x27)
  have h3 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h4 : p 2 3 := Classical.byContradiction (fun t => c6173 h t _x15 _x22 _x8 _x3 _x24 _x12 _x27)
  have h5 : ¬ p 0 5 := fun t => c1720 h t h2 _x15 h4 _x22 _x27
  have h6 : ¬ p 4 5 := fun t => c6169 h t h5 h4 _x15 _x22 _x8 _x3 _x24 _x27
  have h7 : p 1 3 := Classical.byContradiction (fun t => c1113 h h5 _x3 t _x12 _x24 h6)
  have h8 : p 0 7 := Classical.byContradiction (fun t => c1453 h t h1 _x12 h3 h6 h0)
  exact c354 h h8 h2 _x15 _x8 h7 _x22
theorem c6175 (_x23 : ¬ p 4 5) (_x22 : p 3 7) (_x8 : p 1 2) (_x3 : ¬ p 0 3) (_x24 : ¬ p 4 6) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 1 := fun t => c6166 h t _x22 _x8 _x3 _x24 _x12 _x27
  have h1 : ¬ p 2 4 := fun t => c6174 h t _x22 _x8 _x3 _x24 _x12 _x27
  have h2 : p 2 3 := Classical.byContradiction (fun t => c165 h _x3 h0 _x12 _x24 h1 t)
  have h3 : ¬ p 4 7 := fun t => c6171 h t _x22 _x8 _x3 _x24 _x12 _x27
  have h4 : p 0 4 := Classical.byContradiction (fun t => c6152 h t _x24 _x12 _x27)
  have h5 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h6 : p 0 7 := Classical.byContradiction (fun t => c1453 h t h0 _x12 h5 _x23 h3)
  have h7 : p 0 2 := Classical.byContradiction (fun t => c719 h t h0 _x12 h5 _x23 h1)
  have h8 : p 3 4 := Classical.byContradiction (fun t => c1103 h _x3 h0 _x12 h5 _x23 t)
  have h9 : p 3 5 := Classical.byContradiction (fun t => c1099 h _x3 h0 _x12 _x24 _x23 t)
  have h10 : ¬ p 1 4 := fun t => c294 h h6 h7 _x8 t h8 _x22
  have h11 : ¬ p 2 5 := fun t => c1726 h h6 h4 h8 h2 t _x27
  have h12 : ¬ p 2 7 := fun t => c1678 h h4 h7 t _x27 h9 h8
  exact c2463 h _x12 h10 h3 h12 h11 h5
theorem c6176 (_x22 : p 3 7) (_x8 : p 1 2) (_x3 : ¬ p 0 3) (_x24 : ¬ p 4 6) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 4 := Classical.byContradiction (fun t => c6152 h t _x24 _x12 _x27)
  have h1 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h2 : ¬ p 0 1 := fun t => c6166 h t _x22 _x8 _x3 _x24 _x12 _x27
  have h3 : ¬ p 4 7 := fun t => c6171 h t _x22 _x8 _x3 _x24 _x12 _x27
  have h4 : ¬ p 2 4 := fun t => c6174 h t _x22 _x8 _x3 _x24 _x12 _x27
  have h5 : p 2 3 := Classical.byContradiction (fun t => c165 h _x3 h2 _x12 _x24 h4 t)
  have h6 : p 4 5 := Classical.byContradiction (fun t => c6175 h t _x22 _x8 _x3 _x24 _x12 _x27)
  have h7 : ¬ p 0 2 := fun t => c1644 h h0 t h5 _x22 _x27 h6
  have h8 : p 1 5 := Classical.byContradiction (fun t => c707 h h7 h2 t h1 _x24 h4)
  have h9 : p 2 7 := Classical.byContradiction (fun t => c927 h h7 h2 _x12 _x24 h3 t)
  exact c6146 h h8 h6 h9 _x8 _x3 h3 h5 h7 _x22 _x12 _x27
theorem c6177 (_x23 : p 4 5) (_x14 : p 2 3) (_x15 : ¬ p 2 4) (_x1 : p 0 1) (_x22 : ¬ p 3 7) (_x8 : p 1 2) (_x4 : p 0 4) (_x24 : ¬ p 4 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h1 : ¬ p 2 7 := fun t => c804 h _x4 _x1 _x8 t _x27 _x23
  have h2 : ¬ p 3 5 := fun t => c4 h _x4 _x1 _x8 _x14 t _x23
  exact c2605 h h1 _x15 _x24 h0 h2 _x22
theorem c6178 (_x14 : p 2 3) (_x15 : ¬ p 2 4) (_x25 : ¬ p 4 7) (_x8 : p 1 2) (_x3 : ¬ p 0 3) (_x24 : ¬ p 4 6) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 3 7 := fun t => c6176 h t _x8 _x3 _x24 _x12 _x27
  have h1 : p 0 1 := Classical.byContradiction (fun t => c1311 h _x3 t _x12 _x24 _x25 h0)
  have h2 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h3 : p 0 5 := Classical.byContradiction (fun t => c1987 h t _x3 h0 _x25 _x24 h2)
  have h4 : p 0 4 := Classical.byContradiction (fun t => c6152 h t _x24 _x12 _x27)
  have h5 : ¬ p 4 5 := fun t => c6177 h t _x14 _x15 h1 h0 _x8 h4 _x24 _x27
  have h6 : p 1 3 := Classical.byContradiction (fun t => c2513 h _x12 t h0 _x25 h5 h2)
  have h7 : p 0 6 := Classical.byContradiction (fun t => c1985 h t _x3 h0 _x25 h5 h2)
  have h8 : ¬ p 2 7 := fun t => c496 h h3 h1 h6 _x14 t _x27
  have h9 : p 3 5 := Classical.byContradiction (fun t => c2605 h h8 _x15 _x24 h2 t h0)
  have h10 : p 3 6 := Classical.byContradiction (fun t => c2597 h h8 _x15 h5 h2 t h0)
  have h11 : p 1 7 := Classical.byContradiction (fun t => c2495 h t _x12 h2 h5 _x15 h8)
  exact c1390 h h7 h1 h11 _x27 h9 h10
theorem c6179 (_x23 : ¬ p 4 5) (_x13 : p 1 7) (_x16 : p 2 5) (_x14 : ¬ p 2 3) (_x1 : p 0 1) (_x25 : ¬ p 4 7) (_x22 : ¬ p 3 7) (_x3 : ¬ p 0 3) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h1 : p 0 6 := Classical.byContradiction (fun t => c1985 h t _x3 _x22 _x25 _x23 h0)
  have h2 : p 2 6 := Classical.byContradiction (fun t => c2585 h t _x14 _x22 _x25 _x23 h0)
  exact c1006 h h1 _x1 _x13 _x27 _x16 h2
theorem c6180 (_x15 : ¬ p 2 4) (_x25 : ¬ p 4 7) (_x8 : p 1 2) (_x3 : ¬ p 0 3) (_x24 : ¬ p 4 6) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 3 7 := fun t => c6176 h t _x8 _x3 _x24 _x12 _x27
  have h1 : p 0 1 := Classical.byContradiction (fun t => c1311 h _x3 t _x12 _x24 _x25 h0)
  have h2 : p 0 4 := Classical.byContradiction (fun t => c6152 h t _x24 _x12 _x27)
  have h3 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h4 : ¬ p 2 3 := fun t => c6178 h t _x15 _x25 _x8 _x3 _x24 _x12 _x27
  have h5 : p 2 5 := Classical.byContradiction (fun t => c2587 h t h4 h0 _x25 _x24 h3)
  have h6 : p 1 7 := Classical.byContradiction (fun t => c2349 h t _x12 _x24 _x15 h4 h0)
  have h7 : p 4 5 := Classical.byContradiction (fun t => c6179 h t h6 h5 h4 h1 _x25 h0 _x3 _x27)
  have h8 : ¬ p 2 7 := fun t => c804 h h2 h1 _x8 t _x27 h7
  have h9 : ¬ p 0 7 := fun t => c896 h t h2 h7 h5 _x8 h6
  have h10 : p 0 6 := Classical.byContradiction (fun t => c1779 h t _x3 h4 h8 _x25 _x24)
  have h11 : p 2 6 := Classical.byContradiction (fun t => c1777 h h9 _x3 h4 t _x24 _x25)
  exact c1006 h h10 h1 h6 _x27 h5 h11
theorem c6181 (_x23 : p 4 5) (_x14 : ¬ p 2 3) (_x25 : ¬ p 4 7) (_x8 : p 1 2) (_x3 : ¬ p 0 3) (_x24 : ¬ p 4 6) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 3 7 := fun t => c6176 h t _x8 _x3 _x24 _x12 _x27
  have h1 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h2 : p 2 5 := Classical.byContradiction (fun t => c2587 h t _x14 h0 _x25 _x24 h1)
  have h3 : p 2 4 := Classical.byContradiction (fun t => c6180 h t _x25 _x8 _x3 _x24 _x12 _x27)
  have h4 : p 0 1 := Classical.byContradiction (fun t => c1311 h _x3 t _x12 _x24 _x25 h0)
  have h5 : p 0 4 := Classical.byContradiction (fun t => c6152 h t _x24 _x12 _x27)
  have h6 : ¬ p 2 7 := fun t => c804 h h5 h4 _x8 t _x27 _x23
  have h7 : ¬ p 0 7 := fun t => c794 h t h4 _x8 h3 _x23 _x27
  have h8 : p 0 6 := Classical.byContradiction (fun t => c1779 h t _x3 _x14 h6 _x25 _x24)
  have h9 : p 3 5 := Classical.byContradiction (fun t => c2573 h h6 _x14 t h1 _x24 _x25)
  have h10 : p 1 3 := Classical.byContradiction (fun t => c2307 h _x12 t _x14 h6 _x25 _x24)
  have h11 : p 2 6 := Classical.byContradiction (fun t => c1777 h h7 _x3 _x14 t _x24 _x25)
  exact c378 h h8 h4 h10 h9 h2 h11
theorem c6182 (_x14 : ¬ p 2 3) (_x25 : ¬ p 4 7) (_x8 : p 1 2) (_x3 : ¬ p 0 3) (_x24 : ¬ p 4 6) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 4 := Classical.byContradiction (fun t => c6152 h t _x24 _x12 _x27)
  have h1 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h2 : ¬ p 3 7 := fun t => c6176 h t _x8 _x3 _x24 _x12 _x27
  have h3 : p 0 5 := Classical.byContradiction (fun t => c1987 h t _x3 h2 _x25 _x24 h1)
  have h4 : p 2 4 := Classical.byContradiction (fun t => c6180 h t _x25 _x8 _x3 _x24 _x12 _x27)
  have h5 : ¬ p 1 7 := fun t => c888 h h3 h0 h4 _x8 t _x27
  have h6 : p 0 1 := Classical.byContradiction (fun t => c1311 h _x3 t _x12 _x24 _x25 h2)
  have h7 : p 2 5 := Classical.byContradiction (fun t => c2587 h t _x14 h2 _x25 _x24 h1)
  have h8 : ¬ p 4 5 := fun t => c6181 h t _x14 _x25 _x8 _x3 _x24 _x12 _x27
  have h9 : p 1 3 := Classical.byContradiction (fun t => c2513 h _x12 t h2 _x25 h8 h1)
  have h10 : p 3 5 := Classical.byContradiction (fun t => c2563 h h5 _x12 _x24 h8 t h2)
  exact c22 h h0 h6 h9 h10 h7 h4
theorem c6183 (_x23 : ¬ p 4 5) (_x13 : ¬ p 1 7) (_x15 : p 2 4) (_x5 : p 0 5) (_x25 : ¬ p 4 7) (_x22 : ¬ p 3 7) (_x8 : p 1 2) (_x4 : p 0 4) (_x24 : ¬ p 4 6) (_x12 : ¬ p 1 6) (_x26 : ¬ p 5 6) : False := by
  have h0 : p 1 3 := Classical.byContradiction (fun t => c2513 h _x12 t _x22 _x25 _x23 _x26)
  have h1 : p 3 5 := Classical.byContradiction (fun t => c2563 h _x13 _x12 _x24 _x23 t _x22)
  exact c114 h _x5 _x4 _x15 _x8 h0 h1
theorem c6184 (_x25 : ¬ p 4 7) (_x8 : p 1 2) (_x3 : ¬ p 0 3) (_x24 : ¬ p 4 6) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 3 7 := fun t => c6176 h t _x8 _x3 _x24 _x12 _x27
  have h1 : p 0 4 := Classical.byContradiction (fun t => c6152 h t _x24 _x12 _x27)
  have h2 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h3 : p 0 5 := Classical.byContradiction (fun t => c1987 h t _x3 h0 _x25 _x24 h2)
  have h4 : p 0 1 := Classical.byContradiction (fun t => c1311 h _x3 t _x12 _x24 _x25 h0)
  have h5 : p 2 4 := Classical.byContradiction (fun t => c6180 h t _x25 _x8 _x3 _x24 _x12 _x27)
  have h6 : ¬ p 1 7 := fun t => c888 h h3 h1 h5 _x8 t _x27
  have h7 : p 2 3 := Classical.byContradiction (fun t => c6182 h t _x25 _x8 _x3 _x24 _x12 _x27)
  have h8 : p 4 5 := Classical.byContradiction (fun t => c6183 h t h6 h5 h3 _x25 h0 _x8 h1 _x24 _x12 h2)
  have h9 : ¬ p 3 5 := fun t => c4 h h1 h4 _x8 h7 t h8
  have h10 : ¬ p 0 7 := fun t => c794 h t h4 _x8 h5 h8 _x27
  exact c1973 h h10 _x3 h9 h2 _x24 _x25
theorem c6185 (_x13 : ¬ p 1 7) (_x20 : ¬ p 3 5) (_x15 : p 2 4) (_x8 : p 1 2) (_x3 : ¬ p 0 3) (_x24 : ¬ p 4 6) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : p 4 7 := Classical.byContradiction (fun t => c6184 h t _x8 _x3 _x24 _x12 _x27)
  have h1 : ¬ p 3 7 := fun t => c6176 h t _x8 _x3 _x24 _x12 _x27
  have h2 : p 0 4 := Classical.byContradiction (fun t => c6152 h t _x24 _x12 _x27)
  have h3 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h4 : p 0 5 := Classical.byContradiction (fun t => c1409 h t _x3 h1 _x13 _x12 h3)
  have h5 : p 1 4 := Classical.byContradiction (fun t => c2533 h _x13 t _x24 h3 _x20 h1)
  have h6 : p 0 7 := Classical.byContradiction (fun t => c1397 h t _x3 _x20 h3 _x12 _x13)
  have h7 : ¬ p 0 1 := fun t => c796 h h4 t _x8 _x15 h0 _x27
  have h8 : ¬ p 2 7 := fun t => c880 h h4 h2 h5 _x8 t _x27
  have h9 : ¬ p 2 5 := fun t => c906 h h6 h4 t _x8 h5 h0
  exact c519 h _x3 h7 _x13 h8 h9 _x20
theorem c6186 (_x1 : ¬ p 0 1) (_x2 : ¬ p 0 2) (_x5 : ¬ p 0 5) (_x13 : p 1 7) (_x20 : ¬ p 3 5) (_x22 : ¬ p 3 7) (_x8 : p 1 2) (_x4 : p 0 4) (_x24 : ¬ p 4 6) (_x12 : ¬ p 1 6) (_x26 : ¬ p 5 6) : False := by
  have h0 : p 0 7 := Classical.byContradiction (fun t => c1381 h t _x1 _x12 _x26 _x20 _x22)
  have h1 : p 3 4 := Classical.byContradiction (fun t => c1097 h _x5 _x1 _x12 _x24 t _x20)
  have h2 : p 2 3 := Classical.byContradiction (fun t => c407 h _x2 _x1 _x12 _x26 _x20 t)
  exact c360 h h0 _x4 h1 h2 _x8 _x13
theorem c6187 (_x20 : ¬ p 3 5) (_x23 : p 4 5) (_x15 : p 2 4) (_x8 : p 1 2) (_x3 : ¬ p 0 3) (_x24 : ¬ p 4 6) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : p 4 7 := Classical.byContradiction (fun t => c6184 h t _x8 _x3 _x24 _x12 _x27)
  have h1 : ¬ p 3 7 := fun t => c6176 h t _x8 _x3 _x24 _x12 _x27
  have h2 : p 0 4 := Classical.byContradiction (fun t => c6152 h t _x24 _x12 _x27)
  have h3 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h4 : p 1 7 := Classical.byContradiction (fun t => c6185 h t _x20 _x15 _x8 _x3 _x24 _x12 _x27)
  have h5 : ¬ p 0 5 := fun t => c888 h t h2 _x15 _x8 h4 _x27
  have h6 : ¬ p 0 2 := fun t => c852 h h2 t _x8 h4 _x27 _x23
  have h7 : p 0 1 := Classical.byContradiction (fun t => c6186 h t h6 h5 h4 _x20 h1 _x8 h2 _x24 _x12 h3)
  have h8 : ¬ p 2 5 := fun t => c800 h h2 h7 _x8 t _x27 h0
  have h9 : ¬ p 2 7 := fun t => c804 h h2 h7 _x8 t _x27 _x23
  have h10 : ¬ p 0 7 := fun t => c794 h t h7 _x8 _x15 _x23 _x27
  have h11 : p 3 6 := Classical.byContradiction (fun t => c1829 h h10 h6 h8 h3 t h1)
  have h12 : p 1 3 := Classical.byContradiction (fun t => c435 h _x3 h6 h8 h3 _x12 t)
  have h13 : p 2 6 := Classical.byContradiction (fun t => c1865 h h5 _x3 h1 h9 t h3)
  exact c2314 h h4 h12 h11 h13 _x15 h0
theorem c6188 (_x13 : p 1 7) (_x20 : p 3 5) (_x23 : p 4 5) (_x15 : p 2 4) (_x25 : p 4 7) (_x8 : p 1 2) (_x4 : p 0 4) (_x24 : ¬ p 4 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h1 : ¬ p 2 3 := fun t => c2166 h _x13 _x8 t _x20 _x23 _x25
  have h2 : ¬ p 0 5 := fun t => c888 h t _x4 _x15 _x8 _x13 _x27
  have h3 : ¬ p 0 2 := fun t => c852 h _x4 t _x8 _x13 _x27 _x23
  have h4 : ¬ p 3 4 := fun t => c2174 h _x13 _x8 _x15 t _x20 _x27
  exact c1515 h h2 h3 h1 h4 _x24 h0
theorem c6189 (_x2 : ¬ p 0 2) (_x1 : ¬ p 0 1) (_x13 : ¬ p 1 7) (_x9 : ¬ p 1 3) (_x8 : p 1 2) (_x3 : ¬ p 0 3) (_x24 : ¬ p 4 6) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 3 7 := fun t => c6176 h t _x8 _x3 _x24 _x12 _x27
  have h1 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h2 : p 0 5 := Classical.byContradiction (fun t => c1409 h t _x3 h0 _x13 _x12 h1)
  have h3 : p 4 7 := Classical.byContradiction (fun t => c6184 h t _x8 _x3 _x24 _x12 _x27)
  have h4 : p 0 4 := Classical.byContradiction (fun t => c6152 h t _x24 _x12 _x27)
  have h5 : p 2 6 := Classical.byContradiction (fun t => c635 h _x3 _x2 t _x12 _x13 h0)
  have h6 : p 2 5 := Classical.byContradiction (fun t => c435 h _x3 _x2 t h1 _x12 _x9)
  have h7 : ¬ p 0 6 := fun t => c1940 h t h4 h3 _x27 h6 h5
  have h8 : p 1 5 := Classical.byContradiction (fun t => c1407 h h7 _x3 h0 _x13 t h1)
  have h9 : p 3 4 := Classical.byContradiction (fun t => c1313 h h7 _x1 _x13 h0 t _x24)
  have h10 : p 2 3 := Classical.byContradiction (fun t => c631 h h7 _x2 t h0 _x13 _x12)
  exact c120 h h2 h4 h9 h10 _x8 h8
theorem c6190 (_x23 : p 4 5) (_x15 : p 2 4) (_x8 : p 1 2) (_x3 : ¬ p 0 3) (_x24 : ¬ p 4 6) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : p 4 7 := Classical.byContradiction (fun t => c6184 h t _x8 _x3 _x24 _x12 _x27)
  have h1 : ¬ p 3 7 := fun t => c6176 h t _x8 _x3 _x24 _x12 _x27
  have h2 : p 0 4 := Classical.byContradiction (fun t => c6152 h t _x24 _x12 _x27)
  have h3 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h4 : p 3 5 := Classical.byContradiction (fun t => c6187 h t _x23 _x15 _x8 _x3 _x24 _x12 _x27)
  have h5 : ¬ p 1 3 := fun t => c2184 h t _x8 _x15 h0 _x27 h4
  have h6 : ¬ p 1 7 := fun t => c6188 h t h4 _x23 _x15 h0 _x8 h2 _x24 _x27
  have h7 : p 0 5 := Classical.byContradiction (fun t => c1409 h t _x3 h1 h6 _x12 h3)
  have h8 : ¬ p 0 1 := fun t => c796 h h7 t _x8 _x15 h0 _x27
  have h9 : p 0 2 := Classical.byContradiction (fun t => c6189 h t h8 h6 h5 _x8 _x3 _x24 _x12 _x27)
  have h10 : ¬ p 1 5 := fun t => c848 h h2 h9 _x8 t _x27 h0
  have h11 : ¬ p 2 3 := fun t => c1640 h h2 h9 t h4 _x27 h0
  have h12 : p 0 6 := Classical.byContradiction (fun t => c1407 h t _x3 h1 h6 h10 h3)
  have h13 : p 2 6 := Classical.byContradiction (fun t => c393 h _x3 h8 h10 h3 t h11)
  exact c1956 h h12 h7 _x27 h0 _x15 h13
theorem c6191 (_x20 : p 3 5) (_x15 : p 2 4) (_x8 : p 1 2) (_x3 : ¬ p 0 3) (_x24 : ¬ p 4 6) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 5 := fun t => c6190 h t _x15 _x8 _x3 _x24 _x12 _x27
  have h1 : p 4 7 := Classical.byContradiction (fun t => c6184 h t _x8 _x3 _x24 _x12 _x27)
  have h2 : ¬ p 3 7 := fun t => c6176 h t _x8 _x3 _x24 _x12 _x27
  have h3 : p 0 4 := Classical.byContradiction (fun t => c6152 h t _x24 _x12 _x27)
  have h4 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h5 : ¬ p 1 3 := fun t => c2184 h t _x8 _x15 h1 _x27 _x20
  have h6 : p 0 5 := Classical.byContradiction (fun t => c1113 h t _x3 h5 _x12 _x24 h0)
  have h7 : ¬ p 0 1 := fun t => c796 h h6 t _x8 _x15 h1 _x27
  have h8 : ¬ p 1 7 := fun t => c888 h h6 h3 _x15 _x8 t _x27
  have h9 : p 0 2 := Classical.byContradiction (fun t => c6189 h t h7 h8 h5 _x8 _x3 _x24 _x12 _x27)
  have h10 : ¬ p 1 5 := fun t => c848 h h3 h9 _x8 t _x27 h1
  have h11 : p 0 6 := Classical.byContradiction (fun t => c1407 h t _x3 h2 h8 h10 h4)
  have h12 : p 3 6 := Classical.byContradiction (fun t => c2545 h h8 h10 h0 _x24 t h2)
  exact c2012 h h11 h3 h1 _x27 _x20 h12
theorem c6192 (_x2 : p 0 2) (_x15 : p 2 4) (_x8 : p 1 2) (_x3 : ¬ p 0 3) (_x24 : ¬ p 4 6) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 5 := fun t => c6190 h t _x15 _x8 _x3 _x24 _x12 _x27
  have h1 : p 0 4 := Classical.byContradiction (fun t => c6152 h t _x24 _x12 _x27)
  have h2 : ¬ p 3 7 := fun t => c6176 h t _x8 _x3 _x24 _x12 _x27
  have h3 : ¬ p 3 5 := fun t => c6191 h t _x15 _x8 _x3 _x24 _x12 _x27
  have h4 : p 1 7 := Classical.byContradiction (fun t => c2563 h t _x12 _x24 h0 h3 h2)
  have h5 : ¬ p 0 5 := fun t => c888 h t h1 _x15 _x8 h4 _x27
  have h6 : p 1 3 := Classical.byContradiction (fun t => c1113 h h5 _x3 t _x12 _x24 h0)
  have h7 : p 4 7 := Classical.byContradiction (fun t => c6184 h t _x8 _x3 _x24 _x12 _x27)
  have h8 : p 0 1 := Classical.byContradiction (fun t => c1099 h _x3 t _x12 _x24 h0 h3)
  have h9 : ¬ p 2 5 := fun t => c800 h h1 h8 _x8 t _x27 h7
  have h10 : ¬ p 1 5 := fun t => c848 h h1 _x2 _x8 t _x27 h7
  have h11 : ¬ p 2 3 := fun t => c304 h h1 _x2 t h6 h4 h7
  have h12 : p 3 4 := Classical.byContradiction (fun t => c1123 h h5 _x3 t _x24 _x12 h10)
  have h13 : p 2 6 := Classical.byContradiction (fun t => c459 h h5 _x3 h11 t _x12 h10)
  have h14 : p 0 6 := Classical.byContradiction (fun t => c457 h t _x3 h11 h9 h10 _x12)
  exact c238 h h14 h1 h12 h6 _x8 h13
theorem c6193 (_x15 : p 2 4) (_x8 : p 1 2) (_x3 : ¬ p 0 3) (_x24 : ¬ p 4 6) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : p 4 7 := Classical.byContradiction (fun t => c6184 h t _x8 _x3 _x24 _x12 _x27)
  have h1 : ¬ p 3 7 := fun t => c6176 h t _x8 _x3 _x24 _x12 _x27
  have h2 : p 0 4 := Classical.byContradiction (fun t => c6152 h t _x24 _x12 _x27)
  have h3 : ¬ p 4 5 := fun t => c6190 h t _x15 _x8 _x3 _x24 _x12 _x27
  have h4 : ¬ p 3 5 := fun t => c6191 h t _x15 _x8 _x3 _x24 _x12 _x27
  have h5 : p 1 7 := Classical.byContradiction (fun t => c2563 h t _x12 _x24 h3 h4 h1)
  have h6 : p 0 1 := Classical.byContradiction (fun t => c1099 h _x3 t _x12 _x24 h3 h4)
  have h7 : ¬ p 0 5 := fun t => c888 h t h2 _x15 _x8 h5 _x27
  have h8 : ¬ p 2 5 := fun t => c800 h h2 h6 _x8 t _x27 h0
  have h9 : p 1 3 := Classical.byContradiction (fun t => c1113 h h7 _x3 t _x12 _x24 h3)
  have h10 : ¬ p 0 2 := fun t => c6192 h t _x15 _x8 _x3 _x24 _x12 _x27
  have h11 : p 2 6 := Classical.byContradiction (fun t => c1555 h _x3 h10 t _x24 h3 h4)
  have h12 : p 3 6 := Classical.byContradiction (fun t => c1543 h _x3 h10 h8 h3 _x24 t)
  exact c142 h h2 h6 h9 h12 h11 _x15
theorem c6194 (_x2 : ¬ p 0 2) (_x5 : ¬ p 0 5) (_x8 : p 1 2) (_x3 : ¬ p 0 3) (_x24 : ¬ p 4 6) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 2 4 := fun t => c6193 h t _x8 _x3 _x24 _x12 _x27
  have h1 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h2 : p 2 3 := Classical.byContradiction (fun t => c1563 h _x5 _x3 t h0 _x24 h1)
  have h3 : p 4 7 := Classical.byContradiction (fun t => c6184 h t _x8 _x3 _x24 _x12 _x27)
  have h4 : p 3 5 := Classical.byContradiction (fun t => c1535 h _x3 _x2 h0 _x24 h1 t)
  have h5 : p 1 4 := Classical.byContradiction (fun t => c735 h _x5 _x2 h0 t _x12 h1)
  exact c2168 h h5 _x8 h2 h4 _x27 h3
theorem c6195 (_x5 : ¬ p 0 5) (_x13 : p 1 7) (_x8 : p 1 2) (_x3 : ¬ p 0 3) (_x24 : ¬ p 4 6) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 2 4 := fun t => c6193 h t _x8 _x3 _x24 _x12 _x27
  have h1 : p 4 7 := Classical.byContradiction (fun t => c6184 h t _x8 _x3 _x24 _x12 _x27)
  have h2 : p 0 4 := Classical.byContradiction (fun t => c6152 h t _x24 _x12 _x27)
  have h3 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h4 : p 2 3 := Classical.byContradiction (fun t => c1563 h _x5 _x3 t h0 _x24 h3)
  have h5 : p 0 2 := Classical.byContradiction (fun t => c6194 h t _x5 _x8 _x3 _x24 _x12 _x27)
  have h6 : ¬ p 1 3 := fun t => c304 h h2 h5 h4 t _x13 h1
  have h7 : ¬ p 4 5 := fun t => c852 h h2 h5 _x8 _x13 _x27 t
  exact c1113 h _x5 _x3 h6 _x12 _x24 h7
theorem c6196 (_x14 : p 2 3) (_x2 : p 0 2) (_x16 : ¬ p 2 5) (_x13 : p 1 7) (_x15 : ¬ p 2 4) (_x25 : p 4 7) (_x24 : ¬ p 4 6) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 4 := Classical.byContradiction (fun t => c6152 h t _x24 _x12 _x27)
  have h1 : ¬ p 1 3 := fun t => c304 h h0 _x2 _x14 t _x13 _x25
  have h2 : ¬ p 3 5 := fun t => c1640 h h0 _x2 _x14 t _x27 _x25
  exact c2109 h _x12 h1 h2 _x16 _x15 _x24
theorem c6197 (_x2 : p 0 2) (_x13 : p 1 7) (_x8 : p 1 2) (_x3 : ¬ p 0 3) (_x24 : ¬ p 4 6) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : p 4 7 := Classical.byContradiction (fun t => c6184 h t _x8 _x3 _x24 _x12 _x27)
  have h1 : p 0 4 := Classical.byContradiction (fun t => c6152 h t _x24 _x12 _x27)
  have h2 : p 0 5 := Classical.byContradiction (fun t => c6195 h t _x13 _x8 _x3 _x24 _x12 _x27)
  have h3 : ¬ p 2 5 := fun t => c898 h h2 h1 h0 _x13 _x8 t
  have h4 : ¬ p 2 4 := fun t => c6193 h t _x8 _x3 _x24 _x12 _x27
  have h5 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h6 : ¬ p 1 5 := fun t => c848 h h1 _x2 _x8 t _x27 h0
  have h7 : ¬ p 1 4 := fun t => c844 h h2 _x2 _x8 t h0 _x27
  have h8 : ¬ p 2 3 := fun t => c6196 h t _x2 h3 _x13 h4 h0 _x24 _x12 _x27
  have h9 : p 0 1 := Classical.byContradiction (fun t => c165 h _x3 t _x12 _x24 h4 h8)
  have h10 : p 1 3 := Classical.byContradiction (fun t => c2095 h h7 t h8 h3 h5 _x24)
  have h11 : p 3 5 := Classical.byContradiction (fun t => c2153 h _x12 h6 t h8 h4 _x24)
  exact c1184 h h1 h9 h10 h11 _x27 h0
theorem c6198 (_x13 : p 1 7) (_x8 : p 1 2) (_x3 : ¬ p 0 3) (_x24 : ¬ p 4 6) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 2 4 := fun t => c6193 h t _x8 _x3 _x24 _x12 _x27
  have h1 : p 4 7 := Classical.byContradiction (fun t => c6184 h t _x8 _x3 _x24 _x12 _x27)
  have h2 : p 0 4 := Classical.byContradiction (fun t => c6152 h t _x24 _x12 _x27)
  have h3 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h4 : p 0 5 := Classical.byContradiction (fun t => c6195 h t _x13 _x8 _x3 _x24 _x12 _x27)
  have h5 : ¬ p 0 2 := fun t => c6197 h t _x13 _x8 _x3 _x24 _x12 _x27
  have h6 : p 3 5 := Classical.byContradiction (fun t => c1535 h _x3 h5 h0 _x24 h3 t)
  have h7 : p 1 3 := Classical.byContradiction (fun t => c195 h _x3 h5 h0 _x24 _x12 t)
  exact c1282 h h4 h2 h1 _x13 h7 h6
theorem c6199 (_x2 : ¬ p 0 2) (_x14 : p 2 3) (_x13 : ¬ p 1 7) (_x15 : ¬ p 2 4) (_x25 : p 4 7) (_x22 : ¬ p 3 7) (_x8 : p 1 2) (_x3 : ¬ p 0 3) (_x24 : ¬ p 4 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h1 : p 3 5 := Classical.byContradiction (fun t => c1535 h _x3 _x2 _x15 _x24 h0 t)
  have h2 : p 1 4 := Classical.byContradiction (fun t => c311 h _x3 _x2 _x15 t _x13 _x22)
  exact c2168 h h2 _x8 _x14 h1 _x27 _x25
theorem c6200 (_x8 : p 1 2) (_x3 : ¬ p 0 3) (_x24 : ¬ p 4 6) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 4 := Classical.byContradiction (fun t => c6152 h t _x24 _x12 _x27)
  have h1 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h2 : ¬ p 3 7 := fun t => c6176 h t _x8 _x3 _x24 _x12 _x27
  have h3 : p 4 7 := Classical.byContradiction (fun t => c6184 h t _x8 _x3 _x24 _x12 _x27)
  have h4 : ¬ p 2 4 := fun t => c6193 h t _x8 _x3 _x24 _x12 _x27
  have h5 : ¬ p 1 7 := fun t => c6198 h t _x8 _x3 _x24 _x12 _x27
  have h6 : p 0 5 := Classical.byContradiction (fun t => c1409 h t _x3 h2 h5 _x12 h1)
  have h7 : p 2 3 := Classical.byContradiction (fun t => c2349 h h5 _x12 _x24 h4 t h2)
  have h8 : p 0 2 := Classical.byContradiction (fun t => c6199 h t h7 h5 h4 h3 h2 _x8 _x3 _x24 _x27)
  have h9 : ¬ p 1 5 := fun t => c848 h h0 h8 _x8 t _x27 h3
  have h10 : ¬ p 3 4 := fun t => c1636 h h6 h8 h7 t h3 _x27
  exact c2551 h h5 h9 h1 _x24 h10 h2
theorem c6201 (_x14 : p 2 3) (_x13 : ¬ p 1 7) (_x25 : p 4 7) (_x2 : p 0 2) (_x15 : ¬ p 2 4) (_x3 : ¬ p 0 3) (_x24 : ¬ p 4 6) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 1 2 := fun t => c6200 h t _x3 _x24 _x12 _x27
  have h1 : p 0 4 := Classical.byContradiction (fun t => c6152 h t _x24 _x12 _x27)
  have h2 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h3 : ¬ p 3 5 := fun t => c1640 h h1 _x2 _x14 t _x27 _x25
  have h4 : p 1 3 := Classical.byContradiction (fun t => c2063 h t h0 _x15 _x24 h2 h3)
  have h5 : p 3 4 := Classical.byContradiction (fun t => c2053 h _x12 h0 _x15 t h3 h2)
  have h6 : ¬ p 3 7 := fun t => c5619 h _x25 t h4 h2 _x2
  have h7 : ¬ p 0 5 := fun t => c1636 h t _x2 _x14 h5 _x25 _x27
  exact c1409 h h7 _x3 h6 _x13 _x12 h2
theorem c6202 (_x13 : ¬ p 1 7) (_x25 : p 4 7) (_x2 : p 0 2) (_x15 : ¬ p 2 4) (_x3 : ¬ p 0 3) (_x24 : ¬ p 4 6) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 1 2 := fun t => c6200 h t _x3 _x24 _x12 _x27
  have h1 : p 0 4 := Classical.byContradiction (fun t => c6152 h t _x24 _x12 _x27)
  have h2 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h3 : ¬ p 2 3 := fun t => c6201 h t _x13 _x25 _x2 _x15 _x3 _x24 _x12 _x27
  have h4 : p 0 1 := Classical.byContradiction (fun t => c165 h _x3 t _x12 _x24 _x15 h3)
  have h5 : p 3 7 := Classical.byContradiction (fun t => c2349 h _x13 _x12 _x24 _x15 h3 t)
  have h6 : ¬ p 1 3 := fun t => c6165 h t _x15 _x25 h4 h5 _x3 h1 _x24 _x27
  have h7 : p 3 5 := Classical.byContradiction (fun t => c2063 h h6 h0 _x15 _x24 h2 t)
  have h8 : p 1 5 := Classical.byContradiction (fun t => c2091 h t h6 h3 _x15 _x24 h2)
  exact c1204 h h1 h4 h8 h7 h5 _x25
theorem c6203 (_x22 : p 3 7) (_x1 : p 0 1) (_x14 : ¬ p 2 3) (_x25 : p 4 7) (_x15 : ¬ p 2 4) (_x8 : ¬ p 1 2) (_x3 : ¬ p 0 3) (_x4 : p 0 4) (_x24 : ¬ p 4 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h1 : ¬ p 1 3 := fun t => c6165 h t _x15 _x25 _x1 _x22 _x3 _x4 _x24 _x27
  have h2 : p 3 5 := Classical.byContradiction (fun t => c2063 h h1 _x8 _x15 _x24 h0 t)
  have h3 : p 1 5 := Classical.byContradiction (fun t => c2091 h t h1 _x14 _x15 _x24 h0)
  exact c1204 h _x4 _x1 h3 h2 _x22 _x25
theorem c6204 (_x9 : ¬ p 1 3) (_x22 : ¬ p 3 7) (_x1 : p 0 1) (_x14 : ¬ p 2 3) (_x25 : p 4 7) (_x2 : p 0 2) (_x15 : ¬ p 2 4) (_x24 : ¬ p 4 6) (_x12 : ¬ p 1 6) (_x26 : ¬ p 5 6) : False := by
  have h0 : p 2 7 := Classical.byContradiction (fun t => c2319 h _x12 _x9 _x22 t _x15 _x24)
  have h1 : p 4 5 := Classical.byContradiction (fun t => c2089 h _x12 _x9 _x14 _x15 t _x26)
  have h2 : p 1 5 := Classical.byContradiction (fun t => c2091 h t _x9 _x14 _x15 _x24 _x26)
  exact c824 h _x2 _x1 h2 h1 _x25 h0
theorem c6205 (_x14 : ¬ p 2 3) (_x25 : p 4 7) (_x2 : p 0 2) (_x15 : ¬ p 2 4) (_x3 : ¬ p 0 3) (_x24 : ¬ p 4 6) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 1 2 := fun t => c6200 h t _x3 _x24 _x12 _x27
  have h1 : p 0 4 := Classical.byContradiction (fun t => c6152 h t _x24 _x12 _x27)
  have h2 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h3 : p 0 1 := Classical.byContradiction (fun t => c165 h _x3 t _x12 _x24 _x15 _x14)
  have h4 : p 0 5 := Classical.byContradiction (fun t => c1563 h t _x3 _x14 _x15 _x24 h2)
  have h5 : ¬ p 3 7 := fun t => c6203 h t h3 _x14 _x25 _x15 h0 _x3 h1 _x24 _x27
  have h6 : p 1 3 := Classical.byContradiction (fun t => c6204 h t h5 h3 _x14 _x25 _x2 _x15 _x24 _x12 h2)
  have h7 : ¬ p 3 5 := fun t => c1184 h h1 h3 h6 t _x27 _x25
  have h8 : ¬ p 3 4 := fun t => c1180 h h4 h3 h6 t _x25 _x27
  exact c2053 h _x12 h0 _x15 h8 h7 h2
theorem c6206 (_x25 : p 4 7) (_x2 : p 0 2) (_x15 : ¬ p 2 4) (_x3 : ¬ p 0 3) (_x24 : ¬ p 4 6) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 1 2 := fun t => c6200 h t _x3 _x24 _x12 _x27
  have h1 : p 0 4 := Classical.byContradiction (fun t => c6152 h t _x24 _x12 _x27)
  have h2 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h3 : p 1 7 := Classical.byContradiction (fun t => c6202 h t _x25 _x2 _x15 _x3 _x24 _x12 _x27)
  have h4 : p 2 3 := Classical.byContradiction (fun t => c6205 h t _x25 _x2 _x15 _x3 _x24 _x12 _x27)
  have h5 : ¬ p 3 5 := fun t => c1640 h h1 _x2 h4 t _x27 _x25
  have h6 : ¬ p 1 3 := fun t => c304 h h1 _x2 h4 t h3 _x25
  exact c2063 h h6 h0 _x15 _x24 h2 h5
theorem c6207 (_x20 : ¬ p 3 5) (_x14 : p 2 3) (_x2 : p 0 2) (_x15 : ¬ p 2 4) (_x3 : ¬ p 0 3) (_x24 : ¬ p 4 6) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 7 := fun t => c6206 h t _x2 _x15 _x3 _x24 _x12 _x27
  have h1 : ¬ p 1 2 := fun t => c6200 h t _x3 _x24 _x12 _x27
  have h2 : p 0 4 := Classical.byContradiction (fun t => c6152 h t _x24 _x12 _x27)
  have h3 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h4 : p 0 7 := Classical.byContradiction (fun t => c1973 h t _x3 _x20 h3 _x24 h0)
  have h5 : p 1 3 := Classical.byContradiction (fun t => c2063 h t h1 _x15 _x24 h3 _x20)
  have h6 : p 3 4 := Classical.byContradiction (fun t => c2053 h _x12 h1 _x15 t _x20 h3)
  have h7 : ¬ p 2 5 := fun t => c1726 h h4 h2 h6 _x14 t _x27
  have h8 : ¬ p 4 5 := fun t => c1634 h h4 _x2 _x14 h6 t _x27
  have h9 : p 1 7 := Classical.byContradiction (fun t => c2429 h t h1 h7 h3 _x24 h0)
  have h10 : p 2 7 := Classical.byContradiction (fun t => c2441 h _x12 h1 t h0 h8 h3)
  exact c318 h h2 _x2 h10 h9 h5 h6
theorem c6208 (_x13 : p 1 7) (_x9 : p 1 3) (_x20 : p 3 5) (_x14 : p 2 3) (_x2 : p 0 2) (_x15 : ¬ p 2 4) (_x8 : ¬ p 1 2) (_x24 : ¬ p 4 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h1 : ¬ p 0 5 := fun t => c544 h t _x2 _x14 _x9 _x13 _x27
  have h2 : ¬ p 0 1 := fun t => c528 h _x2 t _x13 _x27 _x20 _x14
  exact c675 h h1 h2 _x8 _x15 _x24 h0
theorem c6209 (_x1 : ¬ p 0 1) (_x9 : p 1 3) (_x14 : p 2 3) (_x2 : p 0 2) (_x15 : ¬ p 2 4) (_x3 : ¬ p 0 3) (_x24 : ¬ p 4 6) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 1 2 := fun t => c6200 h t _x3 _x24 _x12 _x27
  have h1 : p 3 5 := Classical.byContradiction (fun t => c6207 h t _x14 _x2 _x15 _x3 _x24 _x12 _x27)
  have h2 : ¬ p 1 7 := fun t => c6208 h t _x9 h1 _x14 _x2 _x15 h0 _x24 _x27
  have h3 : ¬ p 4 7 := fun t => c6206 h t _x2 _x15 _x3 _x24 _x12 _x27
  have h4 : p 0 4 := Classical.byContradiction (fun t => c6152 h t _x24 _x12 _x27)
  have h5 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h6 : p 3 7 := Classical.byContradiction (fun t => c1311 h _x3 _x1 _x12 _x24 h3 t)
  have h7 : p 3 6 := Classical.byContradiction (fun t => c1319 h _x3 _x1 h2 h3 _x24 t)
  have h8 : p 0 5 := Classical.byContradiction (fun t => c675 h t _x1 h0 _x15 _x24 h5)
  have h9 : p 2 6 := Classical.byContradiction (fun t => c4192 h _x14 h1 h5 _x27 t _x9 h6 h8 h4 _x2)
  exact c1836 h h8 _x2 h9 h7 h6 _x27
theorem c6210 (_x9 : p 1 3) (_x14 : p 2 3) (_x2 : p 0 2) (_x15 : ¬ p 2 4) (_x3 : ¬ p 0 3) (_x24 : ¬ p 4 6) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : p 3 5 := Classical.byContradiction (fun t => c6207 h t _x14 _x2 _x15 _x3 _x24 _x12 _x27)
  have h1 : ¬ p 4 7 := fun t => c6206 h t _x2 _x15 _x3 _x24 _x12 _x27
  have h2 : ¬ p 1 2 := fun t => c6200 h t _x3 _x24 _x12 _x27
  have h3 : p 0 4 := Classical.byContradiction (fun t => c6152 h t _x24 _x12 _x27)
  have h4 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h5 : ¬ p 1 7 := fun t => c6208 h t _x9 h0 _x14 _x2 _x15 h2 _x24 _x27
  have h6 : p 2 5 := Classical.byContradiction (fun t => c2429 h h5 h2 t h4 _x24 h1)
  have h7 : p 0 1 := Classical.byContradiction (fun t => c6209 h t _x9 _x14 _x2 _x15 _x3 _x24 _x12 _x27)
  have h8 : ¬ p 2 7 := fun t => c500 h _x2 h7 _x9 h0 _x27 t
  have h9 : ¬ p 4 5 := fun t => c16 h h3 h7 _x9 _x14 h6 t
  exact c2441 h _x12 h2 h8 h1 h9 h4
theorem c6211 (_x14 : p 2 3) (_x2 : p 0 2) (_x15 : ¬ p 2 4) (_x3 : ¬ p 0 3) (_x24 : ¬ p 4 6) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 7 := fun t => c6206 h t _x2 _x15 _x3 _x24 _x12 _x27
  have h1 : ¬ p 1 2 := fun t => c6200 h t _x3 _x24 _x12 _x27
  have h2 : p 0 4 := Classical.byContradiction (fun t => c6152 h t _x24 _x12 _x27)
  have h3 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h4 : p 3 5 := Classical.byContradiction (fun t => c6207 h t _x14 _x2 _x15 _x3 _x24 _x12 _x27)
  have h5 : ¬ p 1 3 := fun t => c6210 h t _x14 _x2 _x15 _x3 _x24 _x12 _x27
  have h6 : p 0 7 := Classical.byContradiction (fun t => c1321 h t _x3 h5 _x12 _x24 h0)
  have h7 : p 0 6 := Classical.byContradiction (fun t => c205 h t _x3 h5 h1 _x15 _x24)
  have h8 : ¬ p 2 6 := fun t => c1886 h h6 h7 t _x14 h4 _x27
  have h9 : p 3 7 := Classical.byContradiction (fun t => c2295 h h5 h1 h8 _x24 h0 t)
  have h10 : ¬ p 4 5 := fun t => c1644 h h2 _x2 _x14 h9 _x27 t
  have h11 : p 3 6 := Classical.byContradiction (fun t => c2059 h h5 h1 _x15 h10 h3 t)
  have h12 : p 2 7 := Classical.byContradiction (fun t => c2441 h _x12 h1 t h0 h10 h3)
  exact c1846 h h7 _x2 h12 _x27 h4 h11
theorem c6212 (_x9 : ¬ p 1 3) (_x20 : p 3 5) (_x22 : p 3 7) (_x14 : ¬ p 2 3) (_x25 : ¬ p 4 7) (_x2 : p 0 2) (_x15 : ¬ p 2 4) (_x4 : p 0 4) (_x24 : ¬ p 4 6) (_x12 : ¬ p 1 6) (_x26 : ¬ p 5 6) : False := by
  have h0 : p 4 5 := Classical.byContradiction (fun t => c2089 h _x12 _x9 _x14 _x15 t _x26)
  have h1 : p 2 7 := Classical.byContradiction (fun t => c2307 h _x12 _x9 _x14 t _x25 _x24)
  exact c1672 h _x4 _x2 h1 _x22 _x20 h0
theorem c6213 (_x2 : p 0 2) (_x15 : ¬ p 2 4) (_x3 : ¬ p 0 3) (_x24 : ¬ p 4 6) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 1 2 := fun t => c6200 h t _x3 _x24 _x12 _x27
  have h1 : p 0 4 := Classical.byContradiction (fun t => c6152 h t _x24 _x12 _x27)
  have h2 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h3 : ¬ p 4 7 := fun t => c6206 h t _x2 _x15 _x3 _x24 _x12 _x27
  have h4 : ¬ p 2 3 := fun t => c6211 h t _x2 _x15 _x3 _x24 _x12 _x27
  have h5 : p 0 1 := Classical.byContradiction (fun t => c165 h _x3 t _x12 _x24 _x15 h4)
  have h6 : p 3 7 := Classical.byContradiction (fun t => c2283 h _x12 h0 h4 t h3 _x24)
  have h7 : p 3 5 := Classical.byContradiction (fun t => c6156 h h4 _x2 t _x15 h3 _x24 _x12 _x27)
  have h8 : p 1 3 := Classical.byContradiction (fun t => c6212 h t h7 h6 h4 h3 _x2 _x15 h1 _x24 _x12 h2)
  have h9 : ¬ p 2 7 := fun t => c500 h _x2 h5 h8 h7 _x27 t
  have h10 : ¬ p 4 5 := fun t => c1188 h h1 h5 h8 h6 _x27 t
  exact c2441 h _x12 h0 h9 h3 h10 h2
theorem c6214 (_x14 : ¬ p 2 3) (_x15 : ¬ p 2 4) (_x3 : ¬ p 0 3) (_x24 : ¬ p 4 6) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 1 2 := fun t => c6200 h t _x3 _x24 _x12 _x27
  have h1 : ¬ p 0 2 := fun t => c6213 h t _x15 _x3 _x24 _x12 _x27
  have h2 : p 3 4 := Classical.byContradiction (fun t => c179 h _x3 h1 h0 _x12 _x24 t)
  have h3 : p 1 3 := Classical.byContradiction (fun t => c195 h _x3 h1 _x15 _x24 _x12 t)
  have h4 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h5 : p 3 5 := Classical.byContradiction (fun t => c1535 h _x3 h1 _x15 _x24 h4 t)
  have h6 : p 0 4 := Classical.byContradiction (fun t => c6152 h t _x24 _x12 _x27)
  have h7 : p 0 1 := Classical.byContradiction (fun t => c165 h _x3 t _x12 _x24 _x15 _x14)
  have h8 : p 0 5 := Classical.byContradiction (fun t => c1563 h t _x3 _x14 _x15 _x24 h4)
  have h9 : ¬ p 4 7 := fun t => c1184 h h6 h7 h3 h5 _x27 t
  have h10 : ¬ p 1 7 := fun t => c1222 h h6 h7 t _x27 h5 h2
  have h11 : p 0 7 := Classical.byContradiction (fun t => c937 h t h1 h0 _x12 _x24 h9)
  have h12 : p 0 6 := Classical.byContradiction (fun t => c943 h t h1 _x15 h9 h10 _x12)
  have h13 : p 3 7 := Classical.byContradiction (fun t => c2283 h _x12 h0 _x14 t h9 _x24)
  have h14 : p 2 5 := Classical.byContradiction (fun t => c2429 h h10 h0 t h4 _x24 h9)
  have h15 : ¬ p 1 4 := fun t => c1262 h h11 h6 t h3 h5 _x27
  have h16 : ¬ p 4 5 := fun t => c1178 h h11 h7 h3 h2 t _x27
  have h17 : ¬ p 2 6 := fun t => c1610 h h12 h6 h2 h5 h14 t
  have h18 : ¬ p 2 7 := fun t => c1732 h h8 h6 h2 h13 t h14
  exact c2453 h h10 h15 h16 h4 h17 h18
theorem c6215 (_x25 : ¬ p 4 7) (_x14 : p 2 3) (_x19 : p 3 4) (_x9 : p 1 3) (_x20 : p 3 5) (_x2 : ¬ p 0 2) (_x8 : ¬ p 1 2) (_x24 : ¬ p 4 6) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 4 := Classical.byContradiction (fun t => c6152 h t _x24 _x12 _x27)
  have h1 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h2 : p 0 7 := Classical.byContradiction (fun t => c937 h t _x2 _x8 _x12 _x24 _x25)
  have h3 : ¬ p 1 4 := fun t => c1262 h h2 h0 t _x9 _x20 _x27
  have h4 : ¬ p 2 5 := fun t => c1726 h h2 h0 _x19 _x14 t _x27
  have h5 : p 0 1 := Classical.byContradiction (fun t => c695 h _x2 t h3 _x24 h1 h4)
  have h6 : p 0 5 := Classical.byContradiction (fun t => c723 h t _x2 _x8 h3 _x24 h1)
  have h7 : p 2 7 := Classical.byContradiction (fun t => c2463 h _x12 h3 _x25 t h4 h1)
  exact c496 h h6 h5 _x9 _x14 h7 _x27
theorem c6216 (_x15 : ¬ p 2 4) (_x3 : ¬ p 0 3) (_x24 : ¬ p 4 6) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 1 2 := fun t => c6200 h t _x3 _x24 _x12 _x27
  have h1 : p 0 4 := Classical.byContradiction (fun t => c6152 h t _x24 _x12 _x27)
  have h2 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h3 : ¬ p 0 2 := fun t => c6213 h t _x15 _x3 _x24 _x12 _x27
  have h4 : p 3 5 := Classical.byContradiction (fun t => c1535 h _x3 h3 _x15 _x24 h2 t)
  have h5 : p 1 3 := Classical.byContradiction (fun t => c195 h _x3 h3 _x15 _x24 _x12 t)
  have h6 : p 3 4 := Classical.byContradiction (fun t => c179 h _x3 h3 h0 _x12 _x24 t)
  have h7 : p 2 3 := Classical.byContradiction (fun t => c6214 h t _x15 _x3 _x24 _x12 _x27)
  have h8 : p 4 7 := Classical.byContradiction (fun t => c6215 h t h7 h6 h5 h4 h3 h0 _x24 _x12 _x27)
  have h9 : ¬ p 0 1 := fun t => c1184 h h1 t h5 h4 _x27 h8
  have h10 : p 1 5 := Classical.byContradiction (fun t => c707 h h3 h9 t h2 _x24 _x15)
  have h11 : p 4 5 := Classical.byContradiction (fun t => c719 h h3 h9 _x12 h2 t _x15)
  have h12 : ¬ p 0 7 := fun t => c1270 h t h1 h6 h5 h10 _x27
  have h13 : ¬ p 2 7 := fun t => c2218 h h10 h5 h7 t h8 h11
  exact c925 h h12 h9 _x12 _x24 _x15 h13
theorem c6217 (_x2 : ¬ p 0 2) (_x9 : p 1 3) (_x20 : p 3 5) (_x14 : p 2 3) (_x3 : ¬ p 0 3) (_x24 : ¬ p 4 6) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : p 2 4 := Classical.byContradiction (fun t => c6216 h t _x3 _x24 _x12 _x27)
  have h1 : p 0 4 := Classical.byContradiction (fun t => c6152 h t _x24 _x12 _x27)
  have h2 : ¬ p 0 7 := fun t => c1718 h t h1 h0 _x14 _x20 _x27
  have h3 : ¬ p 1 2 := fun t => c6200 h t _x3 _x24 _x12 _x27
  have h4 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h5 : p 4 7 := Classical.byContradiction (fun t => c937 h h2 _x2 h3 _x12 _x24 t)
  have h6 : ¬ p 0 1 := fun t => c1184 h h1 t _x9 _x20 _x27 h5
  have h7 : ¬ p 1 5 := fun t => c2212 h t _x9 _x14 h0 h5 _x27
  have h8 : p 3 6 := Classical.byContradiction (fun t => c415 h _x3 _x2 h3 h7 h4 t)
  have h9 : ¬ p 2 6 := fun t => c2612 h t h0 h5 _x27 _x20 h8
  have h10 : p 1 7 := Classical.byContradiction (fun t => c1021 h h2 _x2 h9 h4 h7 t)
  have h11 : p 4 5 := Classical.byContradiction (fun t => c703 h _x2 h6 h7 t _x24 h9)
  exact c2210 h h10 _x9 _x14 h0 h11 _x27
theorem c6218 (_x1 : ¬ p 0 1) (_x25 : ¬ p 4 7) (_x2 : p 0 2) (_x7 : ¬ p 0 7) (_x14 : p 2 3) (_x3 : ¬ p 0 3) (_x24 : ¬ p 4 6) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 4 := Classical.byContradiction (fun t => c6152 h t _x24 _x12 _x27)
  have h1 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h2 : p 3 7 := Classical.byContradiction (fun t => c1311 h _x3 _x1 _x12 _x24 _x25 t)
  have h3 : p 4 5 := Classical.byContradiction (fun t => c1453 h _x7 _x1 _x12 h1 t _x25)
  exact c1644 h h0 _x2 _x14 h2 _x27 h3
theorem c6219 (_x9 : p 1 3) (_x20 : p 3 5) (_x14 : p 2 3) (_x3 : ¬ p 0 3) (_x24 : ¬ p 4 6) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : p 2 4 := Classical.byContradiction (fun t => c6216 h t _x3 _x24 _x12 _x27)
  have h1 : p 0 4 := Classical.byContradiction (fun t => c6152 h t _x24 _x12 _x27)
  have h2 : ¬ p 0 7 := fun t => c1718 h t h1 h0 _x14 _x20 _x27
  have h3 : ¬ p 1 2 := fun t => c6200 h t _x3 _x24 _x12 _x27
  have h4 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h5 : p 0 2 := Classical.byContradiction (fun t => c6217 h t _x9 _x20 _x14 _x3 _x24 _x12 _x27)
  have h6 : ¬ p 4 7 := fun t => c1640 h h1 h5 _x14 _x20 _x27 t
  have h7 : p 0 1 := Classical.byContradiction (fun t => c6218 h t h6 h5 h2 _x14 _x3 _x24 _x12 _x27)
  have h8 : ¬ p 1 7 := fun t => c528 h h5 h7 t _x27 _x20 _x14
  have h9 : ¬ p 2 5 := fun t => c22 h h1 h7 _x9 _x20 t h0
  exact c2429 h h8 h3 h9 h4 _x24 h6
theorem c6221 (_x11 : ¬ p 1 5) (_x2 : ¬ p 0 2) (_x25 : p 4 7) (_x9 : ¬ p 1 3) (_x20 : p 3 5) (_x15 : p 2 4) (_x8 : ¬ p 1 2) (_x3 : ¬ p 0 3) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h1 : p 3 6 := Classical.byContradiction (fun t => c415 h _x3 _x2 _x8 _x11 h0 t)
  have h2 : p 2 6 := Classical.byContradiction (fun t => c443 h _x3 _x2 t h0 _x11 _x9)
  exact c2612 h h2 _x15 _x25 _x27 _x20 h1
theorem c6222 (_x21 : ¬ p 3 6) (_x13 : ¬ p 1 7) (_x19 : p 3 4) (_x2 : ¬ p 0 2) (_x9 : ¬ p 1 3) (_x7 : ¬ p 0 7) (_x8 : ¬ p 1 2) (_x3 : ¬ p 0 3) (_x4 : p 0 4) (_x12 : ¬ p 1 6) (_x26 : ¬ p 5 6) : False := by
  have h0 : p 2 5 := Classical.byContradiction (fun t => c435 h _x3 _x2 t _x26 _x12 _x9)
  have h1 : p 2 7 := Classical.byContradiction (fun t => c641 h _x3 _x2 t _x13 _x12 _x21)
  have h2 : p 3 7 := Classical.byContradiction (fun t => c625 h _x7 _x2 _x8 _x12 _x21 t)
  have h3 : p 0 5 := Classical.byContradiction (fun t => c1423 h _x7 t _x26 _x21 _x9 _x13)
  exact c1732 h h3 _x4 _x19 h2 h1 h0
theorem c6223 (_x17 : ¬ p 2 6) (_x25 : p 4 7) (_x9 : ¬ p 1 3) (_x7 : ¬ p 0 7) (_x20 : p 3 5) (_x14 : p 2 3) (_x8 : ¬ p 1 2) (_x3 : ¬ p 0 3) (_x4 : p 0 4) (_x12 : ¬ p 1 6) (_x26 : ¬ p 5 6) : False := by
  have h0 : p 0 5 := Classical.byContradiction (fun t => c447 h t _x3 _x9 _x8 _x17 _x26)
  have h1 : p 2 7 := Classical.byContradiction (fun t => c645 h _x7 _x3 _x9 _x12 _x17 t)
  exact c1738 h h0 _x4 _x25 h1 _x14 _x20
theorem c6224 (_x20 : p 3 5) (_x14 : p 2 3) (_x3 : ¬ p 0 3) (_x24 : ¬ p 4 6) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : p 2 4 := Classical.byContradiction (fun t => c6216 h t _x3 _x24 _x12 _x27)
  have h1 : ¬ p 1 2 := fun t => c6200 h t _x3 _x24 _x12 _x27
  have h2 : p 0 4 := Classical.byContradiction (fun t => c6152 h t _x24 _x12 _x27)
  have h3 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h4 : ¬ p 0 7 := fun t => c1718 h t h2 h0 _x14 _x20 _x27
  have h5 : ¬ p 1 3 := fun t => c6219 h t _x20 _x14 _x3 _x24 _x12 _x27
  have h6 : p 4 7 := Classical.byContradiction (fun t => c1321 h h4 _x3 h5 _x12 _x24 t)
  have h7 : ¬ p 0 2 := fun t => c1640 h h2 t _x14 _x20 _x27 h6
  have h8 : p 2 5 := Classical.byContradiction (fun t => c435 h _x3 h7 t h3 _x12 h5)
  have h9 : p 3 4 := Classical.byContradiction (fun t => c179 h _x3 h7 h1 _x12 _x24 t)
  have h10 : p 1 5 := Classical.byContradiction (fun t => c6221 h t h7 h6 h5 _x20 h0 h1 _x3 _x27)
  have h11 : p 2 6 := Classical.byContradiction (fun t => c6223 h t h6 h5 h4 _x20 _x14 h1 _x3 h2 _x12 h3)
  have h12 : ¬ p 1 7 := fun t => c2274 h t h10 _x20 _x14 h0 h6
  have h13 : ¬ p 3 6 := fun t => c2628 h h11 h8 _x27 h6 h9 t
  exact c6222 h h13 h12 h9 h7 h5 h4 h1 _x3 h2 _x12 h3
theorem c6225 (_x16 : p 2 5) (_x13 : p 1 7) (_x2 : p 0 2) (_x20 : ¬ p 3 5) (_x15 : p 2 4) (_x3 : ¬ p 0 3) (_x4 : p 0 4) (_x24 : ¬ p 4 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h1 : ¬ p 0 1 := fun t => c838 h _x4 t _x13 _x27 _x16 _x15
  have h2 : ¬ p 1 4 := fun t => c868 h _x4 _x2 _x16 _x27 _x13 t
  exact c1079 h _x3 h1 h2 _x24 h0 _x20
theorem c6226 (_x21 : ¬ p 3 6) (_x16 : ¬ p 2 5) (_x13 : p 1 7) (_x9 : ¬ p 1 3) (_x2 : p 0 2) (_x15 : p 2 4) (_x8 : ¬ p 1 2) (_x3 : ¬ p 0 3) (_x24 : ¬ p 4 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h1 : p 4 5 := Classical.byContradiction (fun t => c2071 h _x9 _x8 _x16 t _x24 _x21)
  have h2 : p 0 1 := Classical.byContradiction (fun t => c367 h _x3 t _x8 _x16 h0 _x21)
  exact c840 h _x2 h2 _x13 _x27 h1 _x15
theorem c6228 (_x7 : ¬ p 0 7) (_x25 : p 4 7) (_x9 : ¬ p 1 3) (_x14 : p 2 3) (_x3 : ¬ p 0 3) (_x24 : ¬ p 4 6) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h1 : ¬ p 1 2 := fun t => c6200 h t _x3 _x24 _x12 _x27
  have h2 : ¬ p 3 5 := fun t => c6224 h t _x14 _x3 _x24 _x12 _x27
  have h3 : p 0 2 := Classical.byContradiction (fun t => c419 h _x3 t h1 _x12 h0 h2)
  have h4 : p 2 4 := Classical.byContradiction (fun t => c6216 h t _x3 _x24 _x12 _x27)
  have h5 : p 0 4 := Classical.byContradiction (fun t => c6152 h t _x24 _x12 _x27)
  have h6 : p 1 7 := Classical.byContradiction (fun t => c1397 h _x7 _x3 h2 h0 _x12 t)
  have h7 : ¬ p 2 5 := fun t => c6225 h t h6 h3 h2 h4 _x3 h5 _x24 _x27
  have h8 : p 0 6 := Classical.byContradiction (fun t => c463 h t _x3 h2 h7 h1 _x12)
  have h9 : p 3 4 := Classical.byContradiction (fun t => c2075 h _x9 h1 h7 h0 _x24 t)
  have h10 : p 3 6 := Classical.byContradiction (fun t => c6226 h t h7 h6 _x9 h3 h4 h1 _x3 _x24 _x27)
  have h11 : ¬ p 2 7 := fun t => c1774 h h8 h3 t _x25 h9 h10
  have h12 : ¬ p 0 5 := fun t => c1636 h t h3 _x14 h9 _x25 _x27
  exact c597 h _x7 h12 h2 _x9 h1 h11
theorem c6229 (_x13 : p 1 7) (_x25 : p 4 7) (_x9 : ¬ p 1 3) (_x14 : p 2 3) (_x3 : ¬ p 0 3) (_x24 : ¬ p 4 6) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 7 := Classical.byContradiction (fun t => c6228 h t _x25 _x9 _x14 _x3 _x24 _x12 _x27)
  have h1 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h2 : ¬ p 1 2 := fun t => c6200 h t _x3 _x24 _x12 _x27
  have h3 : ¬ p 3 5 := fun t => c6224 h t _x14 _x3 _x24 _x12 _x27
  have h4 : p 0 2 := Classical.byContradiction (fun t => c419 h _x3 t h2 _x12 h1 h3)
  have h5 : p 2 4 := Classical.byContradiction (fun t => c6216 h t _x3 _x24 _x12 _x27)
  have h6 : p 0 4 := Classical.byContradiction (fun t => c6152 h t _x24 _x12 _x27)
  have h7 : ¬ p 2 5 := fun t => c6225 h t _x13 h4 h3 h5 _x3 h6 _x24 _x27
  have h8 : p 0 6 := Classical.byContradiction (fun t => c463 h t _x3 h3 h7 h2 _x12)
  have h9 : p 3 6 := Classical.byContradiction (fun t => c6226 h t h7 _x13 _x9 h4 h5 h2 _x3 _x24 _x27)
  exact c1818 h h0 h8 h9 _x14 h5 _x25
theorem c6230 (_x16 : ¬ p 2 5) (_x25 : p 4 7) (_x9 : ¬ p 1 3) (_x14 : p 2 3) (_x3 : ¬ p 0 3) (_x24 : ¬ p 4 6) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 7 := Classical.byContradiction (fun t => c6228 h t _x25 _x9 _x14 _x3 _x24 _x12 _x27)
  have h1 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h2 : ¬ p 1 2 := fun t => c6200 h t _x3 _x24 _x12 _x27
  have h3 : ¬ p 3 5 := fun t => c6224 h t _x14 _x3 _x24 _x12 _x27
  have h4 : p 0 2 := Classical.byContradiction (fun t => c419 h _x3 t h2 _x12 h1 h3)
  have h5 : p 2 4 := Classical.byContradiction (fun t => c6216 h t _x3 _x24 _x12 _x27)
  have h6 : p 0 6 := Classical.byContradiction (fun t => c463 h t _x3 h3 _x16 h2 _x12)
  have h7 : p 3 4 := Classical.byContradiction (fun t => c2075 h _x9 h2 _x16 h1 _x24 t)
  have h8 : ¬ p 3 6 := fun t => c1818 h h0 h6 t _x14 h5 _x25
  have h9 : ¬ p 4 5 := fun t => c1634 h h0 h4 _x14 h7 t _x27
  exact c2071 h _x9 h2 _x16 h9 _x24 h8
theorem c6231 (_x17 : ¬ p 2 6) (_x19 : ¬ p 3 4) (_x16 : p 2 5) (_x13 : ¬ p 1 7) (_x25 : p 4 7) (_x9 : ¬ p 1 3) (_x14 : p 2 3) (_x8 : ¬ p 1 2) (_x3 : ¬ p 0 3) (_x4 : p 0 4) (_x24 : ¬ p 4 6) (_x26 : ¬ p 5 6) : False := by
  have h0 : p 0 5 := Classical.byContradiction (fun t => c447 h t _x3 _x9 _x8 _x17 _x26)
  have h1 : p 3 7 := Classical.byContradiction (fun t => c2293 h _x13 _x8 _x17 _x24 _x19 t)
  exact c1740 h h0 _x4 _x25 h1 _x14 _x16
theorem c6232 (_x22 : ¬ p 3 7) (_x6 : ¬ p 0 6) (_x19 : ¬ p 3 4) (_x13 : ¬ p 1 7) (_x25 : p 4 7) (_x20 : ¬ p 3 5) (_x8 : ¬ p 1 2) (_x3 : ¬ p 0 3) (_x24 : ¬ p 4 6) (_x12 : ¬ p 1 6) (_x26 : ¬ p 5 6) : False := by
  have h0 : p 0 2 := Classical.byContradiction (fun t => c419 h _x3 t _x8 _x12 _x26 _x20)
  have h1 : p 4 5 := Classical.byContradiction (fun t => c2563 h _x13 _x12 _x24 t _x20 _x22)
  have h2 : p 2 7 := Classical.byContradiction (fun t => c2369 h _x12 _x8 t _x22 _x20 _x26)
  have h3 : p 1 5 := Classical.byContradiction (fun t => c1407 h _x6 _x3 _x22 _x13 t _x26)
  have h4 : p 0 1 := Classical.byContradiction (fun t => c1313 h _x6 t _x13 _x22 _x19 _x24)
  exact c824 h h0 h4 h3 h1 _x25 h2
theorem c6233 (_x25 : p 4 7) (_x9 : ¬ p 1 3) (_x14 : p 2 3) (_x3 : ¬ p 0 3) (_x24 : ¬ p 4 6) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h1 : ¬ p 1 2 := fun t => c6200 h t _x3 _x24 _x12 _x27
  have h2 : ¬ p 3 5 := fun t => c6224 h t _x14 _x3 _x24 _x12 _x27
  have h3 : p 0 2 := Classical.byContradiction (fun t => c419 h _x3 t h1 _x12 h0 h2)
  have h4 : p 0 4 := Classical.byContradiction (fun t => c6152 h t _x24 _x12 _x27)
  have h5 : p 0 7 := Classical.byContradiction (fun t => c6228 h t _x25 _x9 _x14 _x3 _x24 _x12 _x27)
  have h6 : ¬ p 1 7 := fun t => c6229 h t _x25 _x9 _x14 _x3 _x24 _x12 _x27
  have h7 : p 2 5 := Classical.byContradiction (fun t => c6230 h t _x25 _x9 _x14 _x3 _x24 _x12 _x27)
  have h8 : ¬ p 3 4 := fun t => c1726 h h5 h4 t _x14 h7 _x27
  have h9 : p 2 6 := Classical.byContradiction (fun t => c6231 h t h8 h7 h6 _x25 _x9 _x14 h1 _x3 h4 _x24 h0)
  have h10 : ¬ p 0 6 := fun t => c1940 h t h4 _x25 _x27 h7 h9
  have h11 : p 3 7 := Classical.byContradiction (fun t => c6232 h t h10 h8 h6 _x25 h2 h1 _x3 _x24 _x12 h0)
  have h12 : ¬ p 4 5 := fun t => c1644 h h4 h3 _x14 h11 _x27 t
  have h13 : ¬ p 0 5 := fun t => c1740 h t h4 _x25 h11 _x14 h7
  exact c1113 h h13 _x3 _x9 _x12 _x24 h12
theorem c6234 (_x9 : ¬ p 1 3) (_x14 : p 2 3) (_x3 : ¬ p 0 3) (_x24 : ¬ p 4 6) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h1 : ¬ p 1 2 := fun t => c6200 h t _x3 _x24 _x12 _x27
  have h2 : ¬ p 3 5 := fun t => c6224 h t _x14 _x3 _x24 _x12 _x27
  have h3 : p 0 2 := Classical.byContradiction (fun t => c419 h _x3 t h1 _x12 h0 h2)
  have h4 : p 2 4 := Classical.byContradiction (fun t => c6216 h t _x3 _x24 _x12 _x27)
  have h5 : p 0 4 := Classical.byContradiction (fun t => c6152 h t _x24 _x12 _x27)
  have h6 : ¬ p 4 7 := fun t => c6233 h t _x9 _x14 _x3 _x24 _x12 _x27
  have h7 : p 0 7 := Classical.byContradiction (fun t => c1321 h t _x3 _x9 _x12 _x24 h6)
  have h8 : p 1 7 := Classical.byContradiction (fun t => c2501 h t _x9 h2 h0 _x24 h6)
  have h9 : ¬ p 2 5 := fun t => c6225 h t h8 h3 h2 h4 _x3 h5 _x24 _x27
  have h10 : p 0 6 := Classical.byContradiction (fun t => c463 h t _x3 h2 h9 h1 _x12)
  have h11 : p 3 4 := Classical.byContradiction (fun t => c2075 h _x9 h1 h9 h0 _x24 t)
  have h12 : p 3 6 := Classical.byContradiction (fun t => c6226 h t h9 h8 _x9 h3 h4 h1 _x3 _x24 _x27)
  have h13 : ¬ p 1 4 := fun t => c1364 h h7 h10 h12 h11 t h8
  have h14 : ¬ p 2 7 := fun t => c1820 h h7 h10 h12 h11 h4 t
  exact c2463 h _x12 h13 h6 h14 h9 h0
theorem c6235 (_x16 : ¬ p 2 5) (_x13 : ¬ p 1 7) (_x14 : p 2 3) (_x3 : ¬ p 0 3) (_x24 : ¬ p 4 6) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : p 1 3 := Classical.byContradiction (fun t => c6234 h t _x14 _x3 _x24 _x12 _x27)
  have h1 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h2 : ¬ p 1 2 := fun t => c6200 h t _x3 _x24 _x12 _x27
  have h3 : ¬ p 3 5 := fun t => c6224 h t _x14 _x3 _x24 _x12 _x27
  have h4 : p 0 2 := Classical.byContradiction (fun t => c419 h _x3 t h2 _x12 h1 h3)
  have h5 : p 4 7 := Classical.byContradiction (fun t => c2429 h _x13 h2 _x16 h1 _x24 t)
  have h6 : p 3 4 := Classical.byContradiction (fun t => c2065 h _x12 h2 _x16 h3 t _x24)
  have h7 : ¬ p 3 7 := fun t => c5619 h h5 t h0 h1 h4
  have h8 : ¬ p 0 5 := fun t => c1636 h t h4 _x14 h6 h5 _x27
  exact c1409 h h8 _x3 h7 _x13 _x12 h1
theorem c6236 (_x7 : p 0 7) (_x14 : p 2 3) (_x3 : ¬ p 0 3) (_x24 : ¬ p 4 6) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : p 1 3 := Classical.byContradiction (fun t => c6234 h t _x14 _x3 _x24 _x12 _x27)
  have h1 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h2 : ¬ p 1 2 := fun t => c6200 h t _x3 _x24 _x12 _x27
  have h3 : ¬ p 3 5 := fun t => c6224 h t _x14 _x3 _x24 _x12 _x27
  have h4 : p 0 2 := Classical.byContradiction (fun t => c419 h _x3 t h2 _x12 h1 h3)
  have h5 : p 2 4 := Classical.byContradiction (fun t => c6216 h t _x3 _x24 _x12 _x27)
  have h6 : p 0 4 := Classical.byContradiction (fun t => c6152 h t _x24 _x12 _x27)
  have h7 : ¬ p 1 7 := fun t => c356 h _x7 h6 h5 _x14 h0 t
  have h8 : ¬ p 1 5 := fun t => c542 h _x7 h4 _x14 h0 t _x27
  have h9 : p 2 5 := Classical.byContradiction (fun t => c6235 h t h7 _x14 _x3 _x24 _x12 _x27)
  have h10 : ¬ p 3 4 := fun t => c1726 h _x7 h6 t _x14 h9 _x27
  have h11 : ¬ p 0 1 := fun t => c494 h _x7 t h0 _x14 h9 _x27
  exact c1091 h _x3 h11 h8 h1 _x24 h10
theorem c6237 (_x14 : p 2 3) (_x3 : ¬ p 0 3) (_x24 : ¬ p 4 6) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 1 2 := fun t => c6200 h t _x3 _x24 _x12 _x27
  have h1 : p 0 4 := Classical.byContradiction (fun t => c6152 h t _x24 _x12 _x27)
  have h2 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h3 : ¬ p 3 5 := fun t => c6224 h t _x14 _x3 _x24 _x12 _x27
  have h4 : p 0 2 := Classical.byContradiction (fun t => c419 h _x3 t h0 _x12 h2 h3)
  have h5 : p 1 3 := Classical.byContradiction (fun t => c6234 h t _x14 _x3 _x24 _x12 _x27)
  have h6 : ¬ p 0 7 := fun t => c6236 h t _x14 _x3 _x24 _x12 _x27
  have h7 : p 4 7 := Classical.byContradiction (fun t => c1973 h h6 _x3 h3 h2 _x24 t)
  have h8 : p 1 7 := Classical.byContradiction (fun t => c1397 h h6 _x3 h3 h2 _x12 t)
  exact c304 h h1 h4 _x14 h5 h8 h7
theorem c6238 (_x13 : p 1 7) (_x9 : p 1 3) (_x7 : ¬ p 0 7) (_x3 : ¬ p 0 3) (_x24 : ¬ p 4 6) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h1 : ¬ p 1 2 := fun t => c6200 h t _x3 _x24 _x12 _x27
  have h2 : ¬ p 2 3 := fun t => c6237 h t _x3 _x24 _x12 _x27
  have h3 : p 0 5 := Classical.byContradiction (fun t => c455 h t _x3 h2 h1 _x12 h0)
  have h4 : p 2 4 := Classical.byContradiction (fun t => c6216 h t _x3 _x24 _x12 _x27)
  have h5 : p 0 4 := Classical.byContradiction (fun t => c6152 h t _x24 _x12 _x27)
  have h6 : ¬ p 3 4 := fun t => c1272 h h3 h5 t _x9 _x13 _x27
  have h7 : p 0 2 := Classical.byContradiction (fun t => c179 h _x3 t h1 _x12 _x24 h6)
  have h8 : p 1 5 := Classical.byContradiction (fun t => c2043 h t h1 h2 h6 _x24 h0)
  have h9 : ¬ p 1 4 := fun t => c856 h h3 h7 h4 t _x13 _x27
  have h10 : ¬ p 4 7 := fun t => c860 h h3 h7 h4 t _x13 h8
  exact c333 h _x7 _x3 h2 h1 h9 h10
theorem c6239 (_x13 : ¬ p 1 7) (_x7 : ¬ p 0 7) (_x14 : ¬ p 2 3) (_x15 : p 2 4) (_x8 : ¬ p 1 2) (_x3 : ¬ p 0 3) (_x4 : p 0 4) (_x24 : ¬ p 4 6) (_x12 : ¬ p 1 6) (_x26 : ¬ p 5 6) : False := by
  have h0 : p 0 5 := Classical.byContradiction (fun t => c455 h t _x3 _x14 _x8 _x12 _x26)
  have h1 : p 2 6 := Classical.byContradiction (fun t => c649 h _x7 _x3 _x14 t _x12 _x13)
  have h2 : p 3 4 := Classical.byContradiction (fun t => c1325 h _x7 _x3 t _x24 _x12 _x13)
  have h3 : p 3 5 := Classical.byContradiction (fun t => c1397 h _x7 _x3 t _x26 _x12 _x13)
  have h4 : ¬ p 3 6 := fun t => c1604 h h0 _x4 _x15 h1 t h3
  have h5 : ¬ p 0 6 := fun t => c1628 h t h0 h3 h2 _x15 h1
  exact c671 h _x7 h5 h4 _x14 _x8 _x13
theorem c6240 (_x6 : ¬ p 0 6) (_x20 : p 3 5) (_x13 : p 1 7) (_x7 : ¬ p 0 7) (_x5 : p 0 5) (_x14 : ¬ p 2 3) (_x8 : ¬ p 1 2) (_x3 : ¬ p 0 3) (_x4 : p 0 4) (_x24 : ¬ p 4 6) (_x12 : ¬ p 1 6) : False := by
  have h0 : p 1 4 := Classical.byContradiction (fun t => c213 h _x6 _x3 _x14 _x8 t _x24)
  have h1 : p 3 7 := Classical.byContradiction (fun t => c661 h _x7 _x6 _x12 _x8 _x14 t)
  exact c1268 h _x5 _x4 h0 _x13 h1 _x20
theorem c6241 (_x20 : p 3 5) (_x19 : p 3 4) (_x7 : ¬ p 0 7) (_x3 : ¬ p 0 3) (_x24 : ¬ p 4 6) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h1 : p 0 4 := Classical.byContradiction (fun t => c6152 h t _x24 _x12 _x27)
  have h2 : ¬ p 1 2 := fun t => c6200 h t _x3 _x24 _x12 _x27
  have h3 : p 2 4 := Classical.byContradiction (fun t => c6216 h t _x3 _x24 _x12 _x27)
  have h4 : ¬ p 2 3 := fun t => c6237 h t _x3 _x24 _x12 _x27
  have h5 : p 1 7 := Classical.byContradiction (fun t => c6239 h t _x7 h4 h3 h2 _x3 h1 _x24 _x12 h0)
  have h6 : ¬ p 1 3 := fun t => c6238 h h5 t _x7 _x3 _x24 _x12 _x27
  have h7 : p 4 7 := Classical.byContradiction (fun t => c1321 h _x7 _x3 h6 _x12 _x24 t)
  have h8 : p 0 5 := Classical.byContradiction (fun t => c455 h t _x3 h4 h2 _x12 h0)
  have h9 : ¬ p 0 1 := fun t => c1222 h h1 t h5 _x27 _x20 _x19
  have h10 : p 2 5 := Classical.byContradiction (fun t => c405 h _x3 h9 _x12 h0 t h4)
  have h11 : p 0 6 := Classical.byContradiction (fun t => c6240 h t _x20 h5 _x7 h8 h4 h2 _x3 h1 _x24 _x12)
  have h12 : ¬ p 3 6 := fun t => c2012 h h11 h1 h7 _x27 _x20 t
  have h13 : ¬ p 2 6 := fun t => c1610 h h11 h1 _x19 _x20 h10 t
  have h14 : p 2 7 := Classical.byContradiction (fun t => c653 h _x7 _x3 h12 _x12 h2 t)
  have h15 : p 3 7 := Classical.byContradiction (fun t => c609 h _x7 h9 _x12 h13 h4 t)
  exact c1724 h h8 h1 h3 h14 h15 _x20
theorem c6242 (_x20 : ¬ p 3 5) (_x13 : p 1 7) (_x3 : ¬ p 0 3) (_x24 : ¬ p 4 6) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h1 : ¬ p 1 2 := fun t => c6200 h t _x3 _x24 _x12 _x27
  have h2 : ¬ p 2 3 := fun t => c6237 h t _x3 _x24 _x12 _x27
  have h3 : p 0 5 := Classical.byContradiction (fun t => c455 h t _x3 h2 h1 _x12 h0)
  have h4 : p 2 4 := Classical.byContradiction (fun t => c6216 h t _x3 _x24 _x12 _x27)
  have h5 : p 0 2 := Classical.byContradiction (fun t => c419 h _x3 t h1 _x12 h0 _x20)
  have h6 : p 1 4 := Classical.byContradiction (fun t => c2047 h t h1 h2 _x20 h0 _x24)
  exact c856 h h3 h5 h4 h6 _x13 _x27
theorem c6243 (_x7 : ¬ p 0 7) (_x3 : ¬ p 0 3) (_x24 : ¬ p 4 6) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h1 : ¬ p 1 2 := fun t => c6200 h t _x3 _x24 _x12 _x27
  have h2 : ¬ p 2 3 := fun t => c6237 h t _x3 _x24 _x12 _x27
  have h3 : p 0 5 := Classical.byContradiction (fun t => c455 h t _x3 h2 h1 _x12 h0)
  have h4 : p 2 4 := Classical.byContradiction (fun t => c6216 h t _x3 _x24 _x12 _x27)
  have h5 : p 0 4 := Classical.byContradiction (fun t => c6152 h t _x24 _x12 _x27)
  have h6 : p 1 7 := Classical.byContradiction (fun t => c6239 h t _x7 h2 h4 h1 _x3 h5 _x24 _x12 h0)
  have h7 : ¬ p 1 3 := fun t => c6238 h h6 t _x7 _x3 _x24 _x12 _x27
  have h8 : p 4 7 := Classical.byContradiction (fun t => c1321 h _x7 _x3 h7 _x12 _x24 t)
  have h9 : p 3 5 := Classical.byContradiction (fun t => c6242 h t h6 _x3 _x24 _x12 _x27)
  have h10 : ¬ p 3 4 := fun t => c6241 h h9 t _x7 _x3 _x24 _x12 _x27
  have h11 : p 0 2 := Classical.byContradiction (fun t => c179 h _x3 t h1 _x12 _x24 h10)
  have h12 : p 1 5 := Classical.byContradiction (fun t => c2043 h t h1 h2 h10 _x24 h0)
  exact c860 h h3 h11 h4 h8 h6 h12
theorem c6244 (_x19 : ¬ p 3 4) (_x13 : p 1 7) (_x7 : p 0 7) (_x14 : ¬ p 2 3) (_x15 : p 2 4) (_x8 : ¬ p 1 2) (_x3 : ¬ p 0 3) (_x24 : ¬ p 4 6) (_x12 : ¬ p 1 6) (_x26 : ¬ p 5 6) : False := by
  have h0 : p 0 2 := Classical.byContradiction (fun t => c179 h _x3 t _x8 _x12 _x24 _x19)
  have h1 : p 4 5 := Classical.byContradiction (fun t => c2041 h _x12 _x8 _x14 _x19 t _x26)
  have h2 : p 1 5 := Classical.byContradiction (fun t => c2043 h t _x8 _x14 _x19 _x24 _x26)
  exact c858 h _x7 h0 _x15 h1 h2 _x13
theorem c6245 (_x13 : p 1 7) (_x3 : ¬ p 0 3) (_x24 : ¬ p 4 6) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 7 := Classical.byContradiction (fun t => c6243 h t _x3 _x24 _x12 _x27)
  have h1 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h2 : ¬ p 1 2 := fun t => c6200 h t _x3 _x24 _x12 _x27
  have h3 : ¬ p 2 3 := fun t => c6237 h t _x3 _x24 _x12 _x27
  have h4 : p 0 5 := Classical.byContradiction (fun t => c455 h t _x3 h3 h2 _x12 h1)
  have h5 : p 2 4 := Classical.byContradiction (fun t => c6216 h t _x3 _x24 _x12 _x27)
  have h6 : p 0 4 := Classical.byContradiction (fun t => c6152 h t _x24 _x12 _x27)
  have h7 : p 3 5 := Classical.byContradiction (fun t => c6242 h t _x13 _x3 _x24 _x12 _x27)
  have h8 : p 3 4 := Classical.byContradiction (fun t => c6244 h t _x13 h0 h3 h5 h2 _x3 _x24 _x12 h1)
  have h9 : ¬ p 0 2 := fun t => c1646 h h0 t h5 h8 h7 _x27
  have h10 : ¬ p 1 3 := fun t => c1272 h h4 h6 h8 t _x13 _x27
  have h11 : ¬ p 1 5 := fun t => c1274 h h0 h6 h8 h7 t _x13
  have h12 : ¬ p 2 7 := fun t => c1748 h h0 h4 h7 h8 h5 t
  have h13 : ¬ p 0 1 := fun t => c1222 h h6 t _x13 _x27 h7 h8
  have h14 : ¬ p 4 7 := fun t => c6221 h h11 h9 t h10 h7 h5 h2 _x3 _x27
  exact c927 h h9 h13 _x12 _x24 h14 h12
theorem c6246 (_x2 : ¬ p 0 2) (_x19 : p 3 4) (_x13 : ¬ p 1 7) (_x7 : p 0 7) (_x14 : ¬ p 2 3) (_x15 : p 2 4) (_x8 : ¬ p 1 2) (_x3 : ¬ p 0 3) (_x4 : p 0 4) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h1 : p 0 5 := Classical.byContradiction (fun t => c455 h t _x3 _x14 _x8 _x12 h0)
  have h2 : p 3 5 := Classical.byContradiction (fun t => c419 h _x3 _x2 _x8 _x12 h0 t)
  have h3 : ¬ p 2 7 := fun t => c1748 h _x7 h1 h2 _x19 _x15 t
  have h4 : p 0 6 := Classical.byContradiction (fun t => c651 h t _x3 _x14 h3 _x13 _x12)
  have h5 : p 3 6 := Classical.byContradiction (fun t => c641 h _x3 _x2 h3 _x13 _x12 t)
  have h6 : ¬ p 2 6 := fun t => c1628 h h4 h1 h2 _x19 _x15 t
  have h7 : ¬ p 4 7 := fun t => c2012 h h4 _x4 t _x27 h2 h5
  have h8 : ¬ p 4 5 := fun t => c2030 h _x7 h4 h5 _x19 t _x27
  exact c2437 h _x13 _x8 h6 h0 h8 h7
theorem c6247 (_x19 : p 3 4) (_x3 : ¬ p 0 3) (_x24 : ¬ p 4 6) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 1 7 := fun t => c6245 h t _x3 _x24 _x12 _x27
  have h1 : p 0 7 := Classical.byContradiction (fun t => c6243 h t _x3 _x24 _x12 _x27)
  have h2 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h3 : ¬ p 1 2 := fun t => c6200 h t _x3 _x24 _x12 _x27
  have h4 : ¬ p 2 3 := fun t => c6237 h t _x3 _x24 _x12 _x27
  have h5 : p 0 5 := Classical.byContradiction (fun t => c455 h t _x3 h4 h3 _x12 h2)
  have h6 : p 2 4 := Classical.byContradiction (fun t => c6216 h t _x3 _x24 _x12 _x27)
  have h7 : p 0 4 := Classical.byContradiction (fun t => c6152 h t _x24 _x12 _x27)
  have h8 : p 0 2 := Classical.byContradiction (fun t => c6246 h t _x19 h0 h1 h4 h6 h3 _x3 h7 _x12 _x27)
  have h9 : ¬ p 3 7 := fun t => c1648 h h5 h8 h6 _x19 t _x27
  have h10 : ¬ p 3 5 := fun t => c1646 h h1 h8 h6 _x19 t _x27
  have h11 : p 2 5 := Classical.byContradiction (fun t => c2421 h h0 _x12 h2 t h4 h9)
  have h12 : p 4 5 := Classical.byContradiction (fun t => c2563 h h0 _x12 _x24 t h10 h9)
  have h13 : p 2 7 := Classical.byContradiction (fun t => c2369 h _x12 h3 t h9 h10 h2)
  have h14 : p 2 6 := Classical.byContradiction (fun t => c2365 h h0 h3 t h2 h10 h9)
  have h15 : p 1 4 := Classical.byContradiction (fun t => c2533 h h0 t _x24 h2 h10 h9)
  have h16 : ¬ p 0 6 := fun t => c1958 h h1 t h14 h6 h12 _x27
  have h17 : ¬ p 1 5 := fun t => c882 h h1 h7 h15 t h11 h13
  exact c453 h h16 _x3 h4 h3 h17 h2
theorem c6248 (_x3 : ¬ p 0 3) (_x24 : ¬ p 4 6) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h1 : ¬ p 1 2 := fun t => c6200 h t _x3 _x24 _x12 _x27
  have h2 : p 2 4 := Classical.byContradiction (fun t => c6216 h t _x3 _x24 _x12 _x27)
  have h3 : ¬ p 2 3 := fun t => c6237 h t _x3 _x24 _x12 _x27
  have h4 : p 0 7 := Classical.byContradiction (fun t => c6243 h t _x3 _x24 _x12 _x27)
  have h5 : ¬ p 1 7 := fun t => c6245 h t _x3 _x24 _x12 _x27
  have h6 : ¬ p 3 4 := fun t => c6247 h t _x3 _x24 _x12 _x27
  have h7 : p 2 7 := Classical.byContradiction (fun t => c2351 h h5 _x12 _x24 h6 h3 t)
  have h8 : p 4 5 := Classical.byContradiction (fun t => c2041 h _x12 h1 h3 h6 t h0)
  have h9 : p 1 5 := Classical.byContradiction (fun t => c2043 h t h1 h3 h6 _x24 h0)
  have h10 : ¬ p 0 1 := fun t => c822 h h4 t h9 h8 h2 h7
  have h11 : p 2 6 := Classical.byContradiction (fun t => c131 h _x3 h10 h1 t _x24 h6)
  have h12 : p 0 6 := Classical.byContradiction (fun t => c121 h t h10 h1 h3 h6 _x24)
  exact c1958 h h4 h12 h11 h2 h8 _x27
end A5.SixCert
