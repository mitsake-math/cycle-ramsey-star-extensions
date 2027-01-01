import A5Cert43
namespace A5.SixCert
variable {p : I → I → Prop} (h : NoHex p)
include h
theorem c8887 (_x12 : ¬ p 1 6) (_x10 : p 1 4) (_x25 : ¬ p 4 7) (_x6 : ¬ p 0 6) (_x17 : ¬ p 2 6) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 2 4 := fun t => c8810 h t
  have h2 : p 3 5 := Classical.byContradiction (fun t => c8886 h t _x10 _x25 _x6 _x17 _x19 _x22)
  have h3 : p 0 5 := Classical.byContradiction (fun t => c1955 h _x6 t h0 _x25 h1 _x17)
  have h4 : p 1 5 := Classical.byContradiction (fun t => c8885 h t _x17 _x22 _x19)
  have h5 : ¬ p 0 7 := fun t => c1288 h t h3 h4 _x10 _x19 _x22
  have h6 : p 4 5 := Classical.byContradiction (fun t => c1957 h h5 _x6 _x17 h1 t h0)
  have h7 : p 1 2 := Classical.byContradiction (fun t => c973 h h5 _x6 _x12 t h1 _x25)
  have h8 : p 0 1 := Classical.byContradiction (fun t => c921 h h5 t _x12 _x17 h1 _x25)
  have h9 : ¬ p 0 2 := fun t => c54 h h3 t h7 _x10 _x19 h2
  have h10 : ¬ p 1 7 := fun t => c1214 h h3 h8 t _x22 _x19 h6
  exact c943 h _x6 h9 h1 _x25 h10 _x12
theorem c8888 (_x10 : p 1 4) (_x25 : ¬ p 4 7) (_x6 : ¬ p 0 6) (_x17 : ¬ p 2 6) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 2 4 := fun t => c8810 h t
  have h2 : p 0 5 := Classical.byContradiction (fun t => c1955 h _x6 t h0 _x25 h1 _x17)
  have h3 : p 1 5 := Classical.byContradiction (fun t => c8885 h t _x17 _x22 _x19)
  have h4 : ¬ p 0 7 := fun t => c1288 h t h2 h3 _x10 _x19 _x22
  have h5 : p 4 5 := Classical.byContradiction (fun t => c1957 h h4 _x6 _x17 h1 t h0)
  have h6 : p 3 5 := Classical.byContradiction (fun t => c8886 h t _x10 _x25 _x6 _x17 _x19 _x22)
  have h7 : p 1 6 := Classical.byContradiction (fun t => c8887 h t _x10 _x25 _x6 _x17 _x19 _x22)
  have h8 : ¬ p 0 3 := fun t => c8862 h t h7 h2 _x25 _x10 _x6 _x19
  have h9 : p 3 6 := Classical.byContradiction (fun t => c1785 h h4 h8 t _x17 h1 _x25)
  have h10 : ¬ p 0 4 := fun t => c1148 h h2 t _x10 h7 h9 h6
  have h11 : ¬ p 0 1 := fun t => c1094 h h2 t h7 h9 _x19 h5
  have h12 : p 5 6 := Classical.byContradiction (fun t => c1921 h h4 h10 h1 _x17 t h0)
  have h13 : p 1 7 := Classical.byContradiction (fun t => c933 h _x6 h11 t _x25 h1 _x17)
  exact c2526 h h13 _x10 h5 h12 h9 _x22
theorem c8889 (_x7 : ¬ p 0 7) (_x23 : p 4 5) (_x25 : ¬ p 4 7) (_x6 : ¬ p 0 6) (_x17 : ¬ p 2 6) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 2 4 := fun t => c8810 h t
  have h2 : ¬ p 1 4 := fun t => c8888 h t _x25 _x6 _x17 _x19 _x22
  have h3 : p 0 5 := Classical.byContradiction (fun t => c1955 h _x6 t h0 _x25 h1 _x17)
  have h4 : p 1 5 := Classical.byContradiction (fun t => c8885 h t _x17 _x22 _x19)
  have h5 : p 1 2 := Classical.byContradiction (fun t => c977 h _x7 _x6 _x17 t h2 _x25)
  have h6 : p 1 7 := Classical.byContradiction (fun t => c979 h _x7 _x6 _x17 h1 h2 t)
  have h7 : ¬ p 2 7 := fun t => c2198 h h4 h5 t _x22 _x19 _x23
  have h8 : ¬ p 0 1 := fun t => c1214 h h3 t h6 _x22 _x19 _x23
  exact c919 h _x6 h8 h2 _x25 h7 _x17
theorem c8890 (_x23 : p 4 5) (_x12 : p 1 6) (_x25 : ¬ p 4 7) (_x6 : ¬ p 0 6) (_x17 : ¬ p 2 6) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 2 4 := fun t => c8810 h t
  have h2 : ¬ p 1 4 := fun t => c8888 h t _x25 _x6 _x17 _x19 _x22
  have h3 : p 0 5 := Classical.byContradiction (fun t => c1955 h _x6 t h0 _x25 h1 _x17)
  have h4 : p 1 5 := Classical.byContradiction (fun t => c8885 h t _x17 _x22 _x19)
  have h5 : p 0 7 := Classical.byContradiction (fun t => c8889 h t _x23 _x25 _x6 _x17 _x19 _x22)
  have h6 : ¬ p 3 6 := fun t => c1414 h h5 h3 h4 _x12 t _x22
  have h7 : ¬ p 0 1 := fun t => c1206 h h5 t h4 _x23 _x19 _x22
  have h8 : p 1 7 := Classical.byContradiction (fun t => c933 h _x6 h7 t _x25 h1 _x17)
  have h9 : p 2 7 := Classical.byContradiction (fun t => c919 h _x6 h7 h2 _x25 t _x17)
  have h10 : p 2 3 := Classical.byContradiction (fun t => c145 h _x6 h7 h2 h1 t h6)
  exact c2280 h h8 h4 _x23 _x19 h10 h9
theorem c8891 (_x1 : ¬ p 0 1) (_x13 : p 1 7) (_x21 : ¬ p 3 6) (_x7 : p 0 7) (_x12 : p 1 6) (_x20 : p 3 5) (_x10 : ¬ p 1 4) (_x25 : ¬ p 4 7) (_x6 : ¬ p 0 6) (_x17 : ¬ p 2 6) : False := by
  have h0 : ¬ p 2 4 := fun t => c8810 h t
  have h1 : ¬ p 5 7 := fun t => c7412 h t
  have h2 : p 0 3 := Classical.byContradiction (fun t => c147 h t _x1 _x10 h0 _x17 _x21)
  have h3 : p 5 6 := Classical.byContradiction (fun t => c1443 h _x6 _x1 _x10 _x25 h1 t)
  exact c1398 h _x7 h2 _x20 h3 _x12 _x13
theorem c8892 (_x13 : p 1 7) (_x12 : p 1 6) (_x20 : p 3 5) (_x25 : ¬ p 4 7) (_x6 : ¬ p 0 6) (_x17 : ¬ p 2 6) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 2 4 := fun t => c8810 h t
  have h2 : p 1 5 := Classical.byContradiction (fun t => c8885 h t _x17 _x22 _x19)
  have h3 : p 0 5 := Classical.byContradiction (fun t => c1955 h _x6 t h0 _x25 h1 _x17)
  have h4 : ¬ p 4 5 := fun t => c8890 h t _x12 _x25 _x6 _x17 _x19 _x22
  have h5 : p 0 7 := Classical.byContradiction (fun t => c1957 h t _x6 _x17 h1 h4 h0)
  have h6 : ¬ p 3 6 := fun t => c1414 h h5 h3 h2 _x12 t _x22
  have h7 : ¬ p 1 4 := fun t => c8888 h t _x25 _x6 _x17 _x19 _x22
  have h8 : ¬ p 0 4 := fun t => c1276 h h3 t _x19 _x22 _x13 h2
  have h9 : p 2 5 := Classical.byContradiction (fun t => c1939 h _x6 h8 _x25 h0 t _x17)
  have h10 : p 2 7 := Classical.byContradiction (fun t => c1927 h _x6 h8 h4 h0 t _x17)
  have h11 : p 0 1 := Classical.byContradiction (fun t => c8891 h t _x13 h6 h5 _x12 _x20 h7 _x25 _x6 _x17)
  have h12 : ¬ p 0 3 := fun t => c508 h t h11 h2 h9 h10 _x22
  have h13 : ¬ p 1 3 := fun t => c498 h h5 h11 t _x20 h9 h10
  exact c209 h _x6 h12 h13 h7 h1 _x17
theorem c8893 (_x12 : p 1 6) (_x20 : p 3 5) (_x25 : ¬ p 4 7) (_x6 : ¬ p 0 6) (_x17 : ¬ p 2 6) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 2 4 := fun t => c8810 h t
  have h2 : ¬ p 1 4 := fun t => c8888 h t _x25 _x6 _x17 _x19 _x22
  have h3 : p 0 5 := Classical.byContradiction (fun t => c1955 h _x6 t h0 _x25 h1 _x17)
  have h4 : p 1 5 := Classical.byContradiction (fun t => c8885 h t _x17 _x22 _x19)
  have h5 : ¬ p 4 5 := fun t => c8890 h t _x12 _x25 _x6 _x17 _x19 _x22
  have h6 : p 0 7 := Classical.byContradiction (fun t => c1957 h t _x6 _x17 h1 h5 h0)
  have h7 : ¬ p 3 6 := fun t => c1414 h h6 h3 h4 _x12 t _x22
  have h8 : ¬ p 1 7 := fun t => c8892 h t _x12 _x20 _x25 _x6 _x17 _x19 _x22
  have h9 : p 5 6 := Classical.byContradiction (fun t => c2449 h h8 h2 h1 _x17 t h0)
  have h10 : p 1 3 := Classical.byContradiction (fun t => c2313 h h8 t h7 _x17 h1 _x25)
  exact c1422 h h6 h3 h9 _x12 h10 _x22
theorem c8894 (_x9 : ¬ p 1 3) (_x8 : ¬ p 1 2) (_x19 : ¬ p 3 4) (_x16 : ¬ p 2 5) (_x25 : ¬ p 4 7) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  exact c2195 h _x9 _x8 _x16 h0 _x25 _x19
theorem c8897 (_x18 : ¬ p 2 7) (_x1 : ¬ p 0 1) (_x9 : ¬ p 1 3) (_x2 : ¬ p 0 2) (_x20 : ¬ p 3 5) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  exact c499 h _x2 _x1 _x9 _x20 h0 _x18
theorem c8898 (_x1 : ¬ p 0 1) (_x9 : ¬ p 1 3) (_x22 : ¬ p 3 7) (_x2 : ¬ p 0 2) (_x16 : ¬ p 2 5) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  exact c503 h _x2 _x1 _x9 _x22 h0 _x16
theorem c8900 (_x1 : ¬ p 0 1) (_x9 : ¬ p 1 3) (_x23 : ¬ p 4 5) (_x22 : ¬ p 3 7) (_x4 : ¬ p 0 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  exact c1187 h _x4 _x1 _x9 _x22 h0 _x23
theorem c8901 (_x26 : ¬ p 5 6) (_x1 : ¬ p 0 1) (_x22 : ¬ p 3 7) (_x6 : ¬ p 0 6) (_x9 : ¬ p 1 3) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  exact c1371 h _x6 _x1 _x9 _x22 h0 _x26
theorem c8902 (_x16 : ¬ p 2 5) (_x9 : ¬ p 1 3) (_x7 : ¬ p 0 7) (_x3 : ¬ p 0 3) (_x8 : ¬ p 1 2) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  exact c565 h _x7 _x3 _x9 _x8 _x16 h0
theorem c8903 (_x9 : ¬ p 1 3) (_x18 : ¬ p 2 7) (_x5 : ¬ p 0 5) (_x3 : ¬ p 0 3) (_x8 : ¬ p 1 2) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  exact c567 h _x5 _x3 _x9 _x8 _x18 h0
theorem c8904 (_x9 : ¬ p 1 3) (_x5 : ¬ p 0 5) (_x2 : ¬ p 0 2) (_x22 : ¬ p 3 7) (_x8 : ¬ p 1 2) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  exact c531 h _x5 _x2 _x8 _x9 _x22 h0
theorem c8905 (_x9 : ¬ p 1 3) (_x8 : ¬ p 1 2) (_x7 : ¬ p 0 7) (_x2 : ¬ p 0 2) (_x20 : ¬ p 3 5) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  exact c529 h _x7 _x2 _x8 _x9 _x20 h0
theorem c8906 (_x9 : ¬ p 1 3) (_x17 : ¬ p 2 6) (_x8 : ¬ p 1 2) (_x26 : ¬ p 5 6) (_x22 : ¬ p 3 7) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  exact c2367 h _x9 _x8 _x17 _x26 h0 _x22
theorem c8908 (_x9 : ¬ p 1 3) (_x8 : ¬ p 1 2) (_x20 : ¬ p 3 5) (_x25 : ¬ p 4 7) : False := by
  have h0 : ¬ p 2 4 := fun t => c8810 h t
  have h1 : ¬ p 5 7 := fun t => c7412 h t
  exact c2183 h _x9 _x8 h0 _x25 h1 _x20
theorem c8909 (_x5 : ¬ p 0 5) (_x1 : ¬ p 0 1) (_x9 : ¬ p 1 3) (_x19 : ¬ p 3 4) (_x25 : ¬ p 4 7) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  exact c1179 h _x5 _x1 _x9 _x19 _x25 h0
theorem c8911 (_x9 : ¬ p 1 3) (_x26 : ¬ p 5 6) (_x8 : ¬ p 1 2) (_x23 : ¬ p 4 5) (_x21 : ¬ p 3 6) : False := by
  have h0 : ¬ p 2 4 := fun t => c8810 h t
  exact c2059 h _x9 _x8 h0 _x23 _x26 _x21
theorem c8912 (_x22 : ¬ p 3 7) (_x23 : ¬ p 4 5) (_x9 : ¬ p 1 3) (_x8 : ¬ p 1 2) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 2 4 := fun t => c8810 h t
  exact c2179 h _x9 _x8 h1 _x23 h0 _x22
theorem c8913 (_x1 : ¬ p 0 1) (_x9 : ¬ p 1 3) (_x23 : ¬ p 4 5) (_x19 : ¬ p 3 4) (_x7 : ¬ p 0 7) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  exact c1177 h _x7 _x1 _x9 _x19 _x23 h0
theorem c8914 (_x9 : ¬ p 1 3) (_x12 : ¬ p 1 6) (_x24 : ¬ p 4 6) (_x22 : ¬ p 3 7) (_x23 : ¬ p 4 5) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  exact c2517 h _x12 _x9 _x22 h0 _x23 _x24
theorem c8915 (_x9 : ¬ p 1 3) (_x24 : ¬ p 4 6) (_x26 : ¬ p 5 6) (_x22 : ¬ p 3 7) (_x10 : ¬ p 1 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  exact c2519 h _x10 _x9 _x22 h0 _x26 _x24
theorem c8916 (_x9 : ¬ p 1 3) (_x13 : ¬ p 1 7) (_x21 : ¬ p 3 6) (_x24 : ¬ p 4 6) (_x23 : ¬ p 4 5) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  exact c2505 h _x13 _x9 _x21 _x24 _x23 h0
theorem c8917 (_x24 : ¬ p 4 6) (_x9 : ¬ p 1 3) (_x21 : ¬ p 3 6) (_x25 : ¬ p 4 7) (_x11 : ¬ p 1 5) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  exact c2507 h _x11 _x9 _x21 _x24 _x25 h0
theorem c8918 (_x26 : ¬ p 5 6) (_x9 : ¬ p 1 3) (_x21 : ¬ p 3 6) (_x25 : ¬ p 4 7) (_x10 : ¬ p 1 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  exact c2511 h _x10 _x9 _x21 _x26 h0 _x25
theorem c8919 (_x24 : ¬ p 4 6) (_x9 : ¬ p 1 3) (_x12 : ¬ p 1 6) (_x25 : ¬ p 4 7) (_x20 : ¬ p 3 5) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  exact c2503 h _x12 _x9 _x20 h0 _x25 _x24
theorem c8920 (_x9 : ¬ p 1 3) (_x24 : ¬ p 4 6) (_x19 : ¬ p 3 4) (_x13 : ¬ p 1 7) (_x26 : ¬ p 5 6) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  exact c2497 h _x13 _x9 _x19 _x24 _x26 h0
theorem c8921 (_x25 : ¬ p 4 7) (_x9 : ¬ p 1 3) (_x12 : ¬ p 1 6) (_x19 : ¬ p 3 4) (_x26 : ¬ p 5 6) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  exact c2499 h _x12 _x9 _x19 _x25 h0 _x26
theorem c8922 (_x9 : ¬ p 1 3) (_x14 : ¬ p 2 3) (_x16 : ¬ p 2 5) (_x7 : ¬ p 0 7) (_x1 : ¬ p 0 1) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  exact c493 h _x7 _x1 _x9 _x14 _x16 h0
theorem c8923 (_x9 : ¬ p 1 3) (_x1 : ¬ p 0 1) (_x5 : ¬ p 0 5) (_x14 : ¬ p 2 3) (_x18 : ¬ p 2 7) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  exact c495 h _x5 _x1 _x9 _x14 _x18 h0
theorem c8924 (_x20 : ¬ p 3 5) (_x9 : ¬ p 1 3) (_x18 : ¬ p 2 7) (_x10 : ¬ p 1 4) : False := by
  have h0 : ¬ p 2 4 := fun t => c8810 h t
  have h1 : ¬ p 5 7 := fun t => c7412 h t
  exact c2235 h _x10 _x9 _x20 h1 _x18 h0
theorem c8925 (_x9 : ¬ p 1 3) (_x18 : ¬ p 2 7) (_x20 : ¬ p 3 5) (_x17 : ¬ p 2 6) (_x12 : ¬ p 1 6) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  exact c2383 h _x12 _x9 _x20 h0 _x18 _x17
theorem c8926 (_x26 : ¬ p 5 6) (_x9 : ¬ p 1 3) (_x3 : ¬ p 0 3) (_x13 : ¬ p 1 7) (_x6 : ¬ p 0 6) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  exact c1395 h _x6 _x3 _x9 _x13 h0 _x26
theorem c8928 (_x21 : ¬ p 3 6) (_x9 : ¬ p 1 3) (_x11 : ¬ p 1 5) (_x7 : ¬ p 0 7) (_x6 : ¬ p 0 6) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  exact c1433 h _x7 _x6 _x21 _x9 _x11 h0
theorem c8929 (_x17 : ¬ p 2 6) (_x9 : ¬ p 1 3) (_x22 : ¬ p 3 7) (_x12 : ¬ p 1 6) (_x16 : ¬ p 2 5) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  exact c2395 h _x12 _x9 _x22 h0 _x16 _x17
theorem c8930 (_x16 : ¬ p 2 5) (_x9 : ¬ p 1 3) (_x22 : ¬ p 3 7) (_x10 : ¬ p 1 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 2 4 := fun t => c8810 h t
  exact c2243 h _x10 _x9 _x22 h0 _x16 h1
theorem c8931 (_x25 : ¬ p 4 7) (_x14 : ¬ p 2 3) (_x19 : ¬ p 3 4) (_x26 : ¬ p 5 6) (_x17 : ¬ p 2 6) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  exact c2571 h _x17 _x14 _x19 _x25 h0 _x26
theorem c8932 (_x14 : ¬ p 2 3) (_x20 : ¬ p 3 5) (_x25 : ¬ p 4 7) (_x24 : ¬ p 4 6) (_x17 : ¬ p 2 6) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  exact c2575 h _x17 _x14 _x20 h0 _x25 _x24
theorem c8933 (_x23 : ¬ p 4 5) (_x17 : ¬ p 2 6) (_x24 : ¬ p 4 6) (_x22 : ¬ p 3 7) (_x14 : ¬ p 2 3) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  exact c2589 h _x17 _x14 _x22 h0 _x23 _x24
theorem c8934 (_x22 : ¬ p 3 7) (_x19 : ¬ p 3 4) (_x17 : ¬ p 2 6) (_x26 : ¬ p 5 6) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 2 4 := fun t => c8810 h t
  exact c2595 h _x17 h1 _x19 _x22 h0 _x26
theorem c8935 (_x21 : ¬ p 3 6) (_x17 : ¬ p 2 6) (_x22 : ¬ p 3 7) (_x23 : ¬ p 4 5) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 2 4 := fun t => c8810 h t
  exact c2599 h _x17 h1 _x23 h0 _x22 _x21
theorem c8936 (_x21 : ¬ p 3 6) (_x20 : ¬ p 3 5) (_x25 : ¬ p 4 7) (_x17 : ¬ p 2 6) : False := by
  have h0 : ¬ p 2 4 := fun t => c8810 h t
  have h1 : ¬ p 5 7 := fun t => c7412 h t
  exact c2611 h _x17 h0 _x25 h1 _x20 _x21
theorem c8937 (_x16 : ¬ p 2 5) (_x17 : ¬ p 2 6) (_x24 : ¬ p 4 6) (_x22 : ¬ p 3 7) (_x19 : ¬ p 3 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  exact c2625 h _x17 _x16 h0 _x22 _x19 _x24
theorem c8938 (_x21 : ¬ p 3 6) (_x25 : ¬ p 4 7) (_x16 : ¬ p 2 5) (_x19 : ¬ p 3 4) (_x17 : ¬ p 2 6) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  exact c2627 h _x17 _x16 h0 _x25 _x19 _x21
theorem c8939 (_x12 : ¬ p 1 6) (_x2 : ¬ p 0 2) (_x11 : ¬ p 1 5) (_x17 : ¬ p 2 6) (_x7 : ¬ p 0 7) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  exact c1017 h _x7 _x2 _x17 _x12 _x11 h0
theorem c8940 (_x13 : ¬ p 1 7) (_x12 : ¬ p 1 6) (_x17 : ¬ p 2 6) (_x2 : ¬ p 0 2) (_x5 : ¬ p 0 5) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  exact c1019 h _x5 _x2 _x17 _x12 _x13 h0
theorem c8941 (_x5 : ¬ p 0 5) (_x17 : ¬ p 2 6) (_x2 : ¬ p 0 2) (_x22 : ¬ p 3 7) (_x21 : ¬ p 3 6) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  exact c1835 h _x5 _x2 _x17 _x21 _x22 h0
theorem c8942 (_x22 : ¬ p 3 7) (_x17 : ¬ p 2 6) (_x2 : ¬ p 0 2) (_x3 : ¬ p 0 3) (_x26 : ¬ p 5 6) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  exact c1839 h _x3 _x2 _x17 _x26 h0 _x22
theorem c8943 (_x23 : ¬ p 4 5) (_x24 : ¬ p 4 6) (_x17 : ¬ p 2 6) (_x7 : ¬ p 0 7) (_x2 : ¬ p 0 2) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  exact c1905 h _x7 _x2 _x17 _x24 _x23 h0
theorem c8944 (_x5 : ¬ p 0 5) (_x24 : ¬ p 4 6) (_x17 : ¬ p 2 6) (_x25 : ¬ p 4 7) (_x2 : ¬ p 0 2) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  exact c1907 h _x5 _x2 _x17 _x24 _x25 h0
theorem c8945 (_x26 : ¬ p 5 6) (_x2 : ¬ p 0 2) (_x17 : ¬ p 2 6) (_x25 : ¬ p 4 7) (_x4 : ¬ p 0 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  exact c1911 h _x4 _x2 _x17 _x26 h0 _x25
theorem c8946 (_x1 : ¬ p 0 1) (_x18 : ¬ p 2 7) (_x12 : ¬ p 1 6) (_x5 : ¬ p 0 5) (_x17 : ¬ p 2 6) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  exact c995 h _x5 _x1 _x12 _x17 _x18 h0
theorem c8947 (_x8 : ¬ p 1 2) (_x7 : ¬ p 0 7) (_x11 : ¬ p 1 5) (_x6 : ¬ p 0 6) (_x17 : ¬ p 2 6) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  exact c1049 h _x7 _x6 _x17 _x8 _x11 h0
theorem c8948 (_x14 : ¬ p 2 3) (_x20 : ¬ p 3 5) (_x6 : ¬ p 0 6) (_x7 : ¬ p 0 7) (_x17 : ¬ p 2 6) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  exact c1885 h _x7 _x6 _x17 _x14 _x20 h0
theorem c8949 (_x7 : ¬ p 0 7) (_x23 : ¬ p 4 5) (_x17 : ¬ p 2 6) (_x6 : ¬ p 0 6) : False := by
  have h0 : ¬ p 2 4 := fun t => c8810 h t
  have h1 : ¬ p 5 7 := fun t => c7412 h t
  exact c1957 h _x7 _x6 _x17 h0 _x23 h1
theorem c8951 (_x1 : ¬ p 0 1) (_x12 : ¬ p 1 6) (_x7 : ¬ p 0 7) (_x16 : ¬ p 2 5) (_x17 : ¬ p 2 6) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  exact c993 h _x7 _x1 _x12 _x17 _x16 h0
theorem c8952 (_x14 : ¬ p 2 3) (_x26 : ¬ p 5 6) (_x7 : ¬ p 0 7) (_x3 : ¬ p 0 3) (_x17 : ¬ p 2 6) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  exact c1849 h _x7 _x3 _x14 _x17 _x26 h0
theorem c8953 (_x16 : ¬ p 2 5) (_x21 : ¬ p 3 6) (_x17 : ¬ p 2 6) (_x3 : ¬ p 0 3) (_x7 : ¬ p 0 7) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  exact c1857 h _x7 _x3 _x21 _x17 _x16 h0
theorem c8954 (_x4 : ¬ p 0 4) (_x26 : ¬ p 5 6) (_x17 : ¬ p 2 6) (_x7 : ¬ p 0 7) : False := by
  have h0 : ¬ p 2 4 := fun t => c8810 h t
  have h1 : ¬ p 5 7 := fun t => c7412 h t
  exact c1921 h _x7 _x4 h0 _x17 _x26 h1
theorem c8955 (_x5 : ¬ p 0 5) (_x26 : ¬ p 5 6) (_x25 : ¬ p 4 7) (_x7 : ¬ p 0 7) (_x17 : ¬ p 2 6) : False := by
  have h0 : ¬ p 2 4 := fun t => c8810 h t
  exact c1949 h _x7 _x5 _x26 _x17 h0 _x25
theorem c8956 (_x21 : ¬ p 3 6) (_x17 : ¬ p 2 6) (_x8 : ¬ p 1 2) (_x22 : ¬ p 3 7) (_x11 : ¬ p 1 5) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  exact c2363 h _x11 _x8 _x17 _x21 _x22 h0
theorem c8957 (_x8 : ¬ p 1 2) (_x24 : ¬ p 4 6) (_x13 : ¬ p 1 7) (_x17 : ¬ p 2 6) (_x23 : ¬ p 4 5) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  exact c2433 h _x13 _x8 _x17 _x24 _x23 h0
theorem c8958 (_x8 : ¬ p 1 2) (_x24 : ¬ p 4 6) (_x11 : ¬ p 1 5) (_x25 : ¬ p 4 7) (_x17 : ¬ p 2 6) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  exact c2435 h _x11 _x8 _x17 _x24 _x25 h0
theorem c8959 (_x26 : ¬ p 5 6) (_x8 : ¬ p 1 2) (_x25 : ¬ p 4 7) (_x10 : ¬ p 1 4) (_x17 : ¬ p 2 6) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  exact c2439 h _x10 _x8 _x17 _x26 h0 _x25
theorem c8960 (_x26 : ¬ p 5 6) (_x5 : ¬ p 0 5) (_x1 : ¬ p 0 1) (_x17 : ¬ p 2 6) (_x10 : ¬ p 1 4) : False := by
  have h0 : ¬ p 2 4 := fun t => c8810 h t
  exact c687 h _x5 _x1 _x10 h0 _x17 _x26
theorem c8962 (_x1 : ¬ p 0 1) (_x26 : ¬ p 5 6) (_x17 : ¬ p 2 6) (_x11 : ¬ p 1 5) (_x4 : ¬ p 0 4) : False := by
  have h0 : ¬ p 2 4 := fun t => c8810 h t
  exact c705 h _x4 _x1 _x11 _x26 _x17 h0
theorem c8963 (_x13 : ¬ p 1 7) (_x14 : ¬ p 2 3) (_x20 : ¬ p 3 5) (_x12 : ¬ p 1 6) (_x17 : ¬ p 2 6) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  exact c2413 h _x13 _x12 _x17 _x14 _x20 h0
theorem c8964 (_x13 : ¬ p 1 7) (_x23 : ¬ p 4 5) (_x17 : ¬ p 2 6) (_x12 : ¬ p 1 6) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 2 4 := fun t => c8810 h t
  exact c2485 h _x13 _x12 _x17 h1 _x23 h0
theorem c8965 (_x13 : ¬ p 1 7) (_x26 : ¬ p 5 6) (_x9 : ¬ p 1 3) (_x17 : ¬ p 2 6) (_x14 : ¬ p 2 3) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  exact c2377 h _x13 _x9 _x14 _x17 _x26 h0
theorem c8966 (_x16 : ¬ p 2 5) (_x13 : ¬ p 1 7) (_x17 : ¬ p 2 6) (_x9 : ¬ p 1 3) (_x21 : ¬ p 3 6) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  exact c2385 h _x13 _x9 _x21 _x17 _x16 h0
theorem c8967 (_x26 : ¬ p 5 6) (_x13 : ¬ p 1 7) (_x17 : ¬ p 2 6) (_x10 : ¬ p 1 4) : False := by
  have h0 : ¬ p 2 4 := fun t => c8810 h t
  have h1 : ¬ p 5 7 := fun t => c7412 h t
  exact c2449 h _x13 _x10 h0 _x17 _x26 h1
theorem c8968 (_x24 : ¬ p 4 6) (_x16 : ¬ p 2 5) (_x13 : ¬ p 1 7) (_x10 : ¬ p 1 4) (_x17 : ¬ p 2 6) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  exact c2457 h _x13 _x10 _x24 _x17 _x16 h0
theorem c8969 (_x26 : ¬ p 5 6) (_x13 : ¬ p 1 7) (_x11 : ¬ p 1 5) (_x25 : ¬ p 4 7) (_x17 : ¬ p 2 6) : False := by
  have h0 : ¬ p 2 4 := fun t => c8810 h t
  exact c2477 h _x13 _x11 _x26 _x17 h0 _x25
theorem c8970 (_x13 : ¬ p 1 7) (_x8 : ¬ p 1 2) (_x5 : ¬ p 0 5) (_x17 : ¬ p 2 6) (_x6 : ¬ p 0 6) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  exact c1041 h _x6 _x5 h0 _x13 _x8 _x17
theorem c8971 (_x13 : ¬ p 1 7) (_x1 : ¬ p 0 1) (_x17 : ¬ p 2 6) (_x2 : ¬ p 0 2) (_x26 : ¬ p 5 6) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  exact c1007 h _x2 _x1 _x13 h0 _x26 _x17
theorem c8972 (_x20 : ¬ p 3 5) (_x26 : ¬ p 5 6) (_x9 : ¬ p 1 3) (_x10 : ¬ p 1 4) (_x17 : ¬ p 2 6) : False := by
  have h0 : ¬ p 2 4 := fun t => c8810 h t
  exact c2115 h _x10 _x9 _x20 _x26 _x17 h0
theorem c8973 (_x1 : ¬ p 0 1) (_x18 : ¬ p 2 7) (_x17 : ¬ p 2 6) (_x11 : ¬ p 1 5) (_x6 : ¬ p 0 6) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  exact c991 h _x6 _x1 _x11 h0 _x18 _x17
theorem c8975 (_x23 : ¬ p 4 5) (_x1 : ¬ p 0 1) (_x11 : ¬ p 1 5) (_x17 : ¬ p 2 6) (_x6 : ¬ p 0 6) : False := by
  have h0 : ¬ p 2 4 := fun t => c8810 h t
  exact c701 h _x6 _x1 _x11 _x23 h0 _x17
theorem c8976 (_x12 : ¬ p 1 6) (_x25 : ¬ p 4 7) (_x11 : ¬ p 1 5) (_x17 : ¬ p 2 6) : False := by
  have h0 : ¬ p 2 4 := fun t => c8810 h t
  have h1 : ¬ p 5 7 := fun t => c7412 h t
  exact c2483 h _x12 _x11 h1 _x25 h0 _x17
theorem c8977 (_x12 : ¬ p 1 6) (_x16 : ¬ p 2 5) (_x17 : ¬ p 2 6) (_x10 : ¬ p 1 4) (_x25 : ¬ p 4 7) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  exact c2467 h _x12 _x10 _x25 h0 _x16 _x17
theorem c8980 (_x14 : ¬ p 2 3) (_x26 : ¬ p 5 6) (_x24 : ¬ p 4 6) (_x19 : ¬ p 3 4) (_x18 : ¬ p 2 7) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  exact c2569 h _x18 _x14 _x19 _x24 _x26 h0
theorem c8981 (_x24 : ¬ p 4 6) (_x14 : ¬ p 2 3) (_x18 : ¬ p 2 7) (_x23 : ¬ p 4 5) (_x21 : ¬ p 3 6) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  exact c2577 h _x18 _x14 _x21 _x24 _x23 h0
theorem c8982 (_x19 : ¬ p 3 4) (_x18 : ¬ p 2 7) (_x26 : ¬ p 5 6) (_x21 : ¬ p 3 6) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 2 4 := fun t => c8810 h t
  exact c2593 h _x18 h1 _x19 _x21 _x26 h0
theorem c8984 (_x20 : ¬ p 3 5) (_x18 : ¬ p 2 7) (_x21 : ¬ p 3 6) (_x24 : ¬ p 4 6) : False := by
  have h0 : ¬ p 2 4 := fun t => c8810 h t
  have h1 : ¬ p 5 7 := fun t => c7412 h t
  exact c2601 h _x18 h0 _x24 _x21 _x20 h1
theorem c8985 (_x22 : ¬ p 3 7) (_x18 : ¬ p 2 7) (_x20 : ¬ p 3 5) (_x26 : ¬ p 5 6) (_x24 : ¬ p 4 6) : False := by
  have h0 : ¬ p 2 4 := fun t => c8810 h t
  exact c2605 h _x18 h0 _x24 _x26 _x20 _x22
theorem c8986 (_x21 : ¬ p 3 6) (_x18 : ¬ p 2 7) (_x17 : ¬ p 2 6) (_x19 : ¬ p 3 4) (_x23 : ¬ p 4 5) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  exact c2629 h _x18 _x17 _x21 _x19 _x23 h0
theorem c8987 (_x20 : ¬ p 3 5) (_x18 : ¬ p 2 7) (_x17 : ¬ p 2 6) (_x19 : ¬ p 3 4) (_x24 : ¬ p 4 6) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  exact c2633 h _x18 _x17 _x24 _x19 _x20 h0
theorem c8989 (_x18 : ¬ p 2 7) (_x19 : ¬ p 3 4) (_x14 : ¬ p 2 3) (_x11 : ¬ p 1 5) (_x10 : ¬ p 1 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  exact c2255 h _x11 _x10 _x19 _x14 _x18 h0
theorem c8990 (_x5 : ¬ p 0 5) (_x19 : ¬ p 3 4) (_x3 : ¬ p 0 3) (_x18 : ¬ p 2 7) : False := by
  have h0 : ¬ p 2 4 := fun t => c8810 h t
  have h1 : ¬ p 5 7 := fun t => c7412 h t
  exact c1695 h _x5 _x3 _x19 h0 _x18 h1
theorem c8991 (_x18 : ¬ p 2 7) (_x19 : ¬ p 3 4) (_x9 : ¬ p 1 3) (_x11 : ¬ p 1 5) : False := by
  have h0 : ¬ p 2 4 := fun t => c8810 h t
  have h1 : ¬ p 5 7 := fun t => c7412 h t
  exact c2223 h _x11 _x9 _x19 h0 _x18 h1
theorem c8992 (_x18 : ¬ p 2 7) (_x5 : ¬ p 0 5) (_x21 : ¬ p 3 6) (_x17 : ¬ p 2 6) (_x3 : ¬ p 0 3) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  exact c1859 h _x5 _x3 _x21 _x17 _x18 h0
theorem c8993 (_x24 : ¬ p 4 6) (_x26 : ¬ p 5 6) (_x18 : ¬ p 2 7) (_x7 : ¬ p 0 7) (_x5 : ¬ p 0 5) : False := by
  have h0 : ¬ p 2 4 := fun t => c8810 h t
  exact c1951 h _x7 _x5 _x26 _x24 h0 _x18
theorem c8994 (_x24 : ¬ p 4 6) (_x4 : ¬ p 0 4) (_x18 : ¬ p 2 7) (_x17 : ¬ p 2 6) (_x5 : ¬ p 0 5) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  exact c1931 h _x5 _x4 _x24 _x17 _x18 h0
theorem c8995 (_x24 : ¬ p 4 6) (_x18 : ¬ p 2 7) (_x11 : ¬ p 1 5) (_x10 : ¬ p 1 4) (_x17 : ¬ p 2 6) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  exact c2459 h _x11 _x10 _x24 _x17 _x18 h0
theorem c8996 (_x24 : ¬ p 4 6) (_x26 : ¬ p 5 6) (_x18 : ¬ p 2 7) (_x13 : ¬ p 1 7) (_x11 : ¬ p 1 5) : False := by
  have h0 : ¬ p 2 4 := fun t => c8810 h t
  exact c2479 h _x13 _x11 _x26 _x24 h0 _x18
theorem c8997 (_x22 : ¬ p 3 7) (_x9 : ¬ p 1 3) (_x23 : ¬ p 4 5) (_x11 : ¬ p 1 5) (_x18 : ¬ p 2 7) : False := by
  have h0 : ¬ p 2 4 := fun t => c8810 h t
  exact c2237 h _x11 _x9 _x22 _x18 h0 _x23
theorem c8998 (_x22 : ¬ p 3 7) (_x18 : ¬ p 2 7) (_x20 : ¬ p 3 5) (_x11 : ¬ p 1 5) (_x10 : ¬ p 1 4) : False := by
  have h0 : ¬ p 2 4 := fun t => c8810 h t
  exact c2251 h _x11 _x10 h0 _x18 _x22 _x20
theorem c8999 (_x13 : ¬ p 1 7) (_x4 : ¬ p 0 4) (_x11 : ¬ p 1 5) (_x18 : ¬ p 2 7) (_x5 : ¬ p 0 5) : False := by
  have h0 : ¬ p 2 4 := fun t => c8810 h t
  exact c891 h _x5 _x4 h0 _x18 _x13 _x11
theorem c9000 (_x1 : ¬ p 0 1) (_x18 : ¬ p 2 7) (_x23 : ¬ p 4 5) (_x7 : ¬ p 0 7) (_x11 : ¬ p 1 5) : False := by
  have h0 : ¬ p 2 4 := fun t => c8810 h t
  exact c821 h _x7 _x1 _x11 _x23 h0 _x18
theorem c9001 (_x26 : ¬ p 5 6) (_x7 : ¬ p 0 7) (_x12 : ¬ p 1 6) (_x2 : ¬ p 0 2) (_x8 : ¬ p 1 2) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  exact c1009 h _x7 _x2 _x8 _x12 _x26 h0
theorem c9002 (_x26 : ¬ p 5 6) (_x8 : ¬ p 1 2) (_x6 : ¬ p 0 6) (_x2 : ¬ p 0 2) (_x13 : ¬ p 1 7) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  exact c1011 h _x6 _x2 _x8 _x13 h0 _x26
theorem c9003 (_x8 : ¬ p 1 2) (_x2 : ¬ p 0 2) (_x4 : ¬ p 0 4) (_x11 : ¬ p 1 5) (_x25 : ¬ p 4 7) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  exact c847 h _x4 _x2 _x8 _x11 h0 _x25
theorem c9004 (_x4 : ¬ p 0 4) (_x8 : ¬ p 1 2) (_x2 : ¬ p 0 2) (_x23 : ¬ p 4 5) (_x13 : ¬ p 1 7) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  exact c851 h _x4 _x2 _x8 _x13 h0 _x23
theorem c9005 (_x22 : ¬ p 3 7) (_x8 : ¬ p 1 2) (_x2 : ¬ p 0 2) (_x11 : ¬ p 1 5) (_x3 : ¬ p 0 3) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  exact c535 h _x3 _x2 _x8 _x11 h0 _x22
theorem c9006 (_x13 : ¬ p 1 7) (_x8 : ¬ p 1 2) (_x20 : ¬ p 3 5) (_x2 : ¬ p 0 2) (_x3 : ¬ p 0 3) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  exact c539 h _x3 _x2 _x8 _x13 h0 _x20
theorem c9007 (_x20 : ¬ p 3 5) (_x4 : ¬ p 0 4) (_x19 : ¬ p 3 4) (_x2 : ¬ p 0 2) (_x18 : ¬ p 2 7) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  exact c1677 h _x4 _x2 _x18 h0 _x20 _x19
theorem c9008 (_x23 : ¬ p 4 5) (_x2 : ¬ p 0 2) (_x3 : ¬ p 0 3) (_x19 : ¬ p 3 4) (_x18 : ¬ p 2 7) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  exact c1679 h _x3 _x2 _x18 h0 _x23 _x19
theorem c9009 (_x18 : ¬ p 2 7) (_x21 : ¬ p 3 6) (_x20 : ¬ p 3 5) (_x6 : ¬ p 0 6) (_x2 : ¬ p 0 2) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  exact c1845 h _x6 _x2 _x18 h0 _x20 _x21
theorem c9010 (_x26 : ¬ p 5 6) (_x18 : ¬ p 2 7) (_x2 : ¬ p 0 2) (_x21 : ¬ p 3 6) (_x3 : ¬ p 0 3) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  exact c1847 h _x3 _x2 _x18 h0 _x26 _x21
theorem c9011 (_x24 : ¬ p 4 6) (_x18 : ¬ p 2 7) (_x23 : ¬ p 4 5) (_x6 : ¬ p 0 6) (_x2 : ¬ p 0 2) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  exact c1917 h _x6 _x2 _x18 h0 _x23 _x24
theorem c9012 (_x24 : ¬ p 4 6) (_x26 : ¬ p 5 6) (_x4 : ¬ p 0 4) (_x2 : ¬ p 0 2) (_x18 : ¬ p 2 7) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  exact c1919 h _x4 _x2 _x18 h0 _x26 _x24
theorem c9013 (_x18 : ¬ p 2 7) (_x2 : ¬ p 0 2) (_x11 : ¬ p 1 5) (_x6 : ¬ p 0 6) (_x12 : ¬ p 1 6) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  exact c1027 h _x6 _x2 _x18 h0 _x11 _x12
theorem c9014 (_x9 : ¬ p 1 3) (_x18 : ¬ p 2 7) (_x11 : ¬ p 1 5) (_x2 : ¬ p 0 2) (_x3 : ¬ p 0 3) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  exact c563 h _x3 _x2 _x18 h0 _x11 _x9
theorem c9015 (_x13 : ¬ p 1 7) (_x14 : ¬ p 2 3) (_x2 : ¬ p 0 2) (_x1 : ¬ p 0 1) (_x20 : ¬ p 3 5) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  exact c527 h _x2 _x1 _x13 h0 _x20 _x14
theorem c9016 (_x1 : ¬ p 0 1) (_x18 : ¬ p 2 7) (_x26 : ¬ p 5 6) (_x2 : ¬ p 0 2) (_x12 : ¬ p 1 6) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  exact c999 h _x2 _x1 _x12 _x26 h0 _x18
theorem c9017 (_x1 : ¬ p 0 1) (_x18 : ¬ p 2 7) (_x2 : ¬ p 0 2) (_x23 : ¬ p 4 5) (_x10 : ¬ p 1 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  exact c811 h _x2 _x1 _x10 _x23 h0 _x18
theorem c9018 (_x23 : ¬ p 4 5) (_x2 : ¬ p 0 2) (_x11 : ¬ p 1 5) (_x6 : ¬ p 0 6) (_x12 : ¬ p 1 6) : False := by
  have h0 : ¬ p 2 4 := fun t => c8810 h t
  exact c737 h _x6 _x2 h0 _x23 _x11 _x12
theorem c9019 (_x9 : ¬ p 1 3) (_x3 : ¬ p 0 3) (_x11 : ¬ p 1 5) (_x2 : ¬ p 0 2) (_x23 : ¬ p 4 5) : False := by
  have h0 : ¬ p 2 4 := fun t => c8810 h t
  exact c75 h _x3 _x2 h0 _x23 _x11 _x9
theorem c9020 (_x19 : ¬ p 3 4) (_x5 : ¬ p 0 5) (_x11 : ¬ p 1 5) (_x9 : ¬ p 1 3) (_x2 : ¬ p 0 2) : False := by
  have h0 : ¬ p 2 4 := fun t => c8810 h t
  exact c73 h _x5 _x2 h0 _x19 _x9 _x11
theorem c9021 (_x24 : ¬ p 4 6) (_x18 : ¬ p 2 7) (_x6 : ¬ p 0 6) (_x13 : ¬ p 1 7) (_x1 : ¬ p 0 1) : False := by
  have h0 : ¬ p 2 4 := fun t => c8810 h t
  exact c929 h _x6 _x1 _x13 _x18 h0 _x24
theorem c9022 (_x24 : ¬ p 4 6) (_x9 : ¬ p 1 3) (_x2 : ¬ p 0 2) (_x12 : ¬ p 1 6) (_x3 : ¬ p 0 3) : False := by
  have h0 : ¬ p 2 4 := fun t => c8810 h t
  exact c195 h _x3 _x2 h0 _x24 _x12 _x9
theorem c9023 (_x24 : ¬ p 4 6) (_x22 : ¬ p 3 7) (_x9 : ¬ p 1 3) (_x12 : ¬ p 1 6) (_x18 : ¬ p 2 7) : False := by
  have h0 : ¬ p 2 4 := fun t => c8810 h t
  exact c2319 h _x12 _x9 _x22 _x18 h0 _x24
theorem c9024 (_x1 : ¬ p 0 1) (_x18 : ¬ p 2 7) (_x7 : ¬ p 0 7) (_x24 : ¬ p 4 6) (_x12 : ¬ p 1 6) : False := by
  have h0 : ¬ p 2 4 := fun t => c8810 h t
  exact c925 h _x7 _x1 _x12 _x24 h0 _x18
theorem c9025 (_x9 : ¬ p 1 3) (_x24 : ¬ p 4 6) (_x1 : ¬ p 0 1) (_x2 : ¬ p 0 2) (_x21 : ¬ p 3 6) : False := by
  have h0 : ¬ p 2 4 := fun t => c8810 h t
  exact c143 h _x2 _x1 _x9 _x21 _x24 h0
theorem c9026 (_x24 : ¬ p 4 6) (_x21 : ¬ p 3 6) (_x7 : ¬ p 0 7) (_x22 : ¬ p 3 7) (_x2 : ¬ p 0 2) : False := by
  have h0 : ¬ p 2 4 := fun t => c8810 h t
  exact c1757 h _x7 _x2 h0 _x24 _x21 _x22
theorem c9027 (_x16 : ¬ p 2 5) (_x24 : ¬ p 4 6) (_x5 : ¬ p 0 5) (_x21 : ¬ p 3 6) (_x3 : ¬ p 0 3) : False := by
  have h0 : ¬ p 2 4 := fun t => c8810 h t
  exact c1593 h _x5 _x3 _x21 _x24 h0 _x16
theorem c9028 (_x1 : ¬ p 0 1) (_x12 : ¬ p 1 6) (_x24 : ¬ p 4 6) (_x5 : ¬ p 0 5) (_x16 : ¬ p 2 5) : False := by
  have h0 : ¬ p 2 4 := fun t => c8810 h t
  exact c713 h _x5 _x1 _x12 _x24 h0 _x16
theorem c9029 (_x13 : ¬ p 1 7) (_x14 : ¬ p 2 3) (_x12 : ¬ p 1 6) (_x24 : ¬ p 4 6) (_x22 : ¬ p 3 7) : False := by
  have h0 : ¬ p 2 4 := fun t => c8810 h t
  exact c2349 h _x13 _x12 _x24 h0 _x14 _x22
theorem c9030 (_x22 : ¬ p 3 7) (_x18 : ¬ p 2 7) (_x3 : ¬ p 0 3) (_x6 : ¬ p 0 6) (_x24 : ¬ p 4 6) : False := by
  have h0 : ¬ p 2 4 := fun t => c8810 h t
  exact c1791 h _x6 _x3 _x22 _x18 h0 _x24
theorem c9031 (_x21 : ¬ p 3 6) (_x4 : ¬ p 0 4) (_x24 : ¬ p 4 6) (_x5 : ¬ p 0 5) (_x22 : ¬ p 3 7) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  exact c2003 h _x5 _x4 _x24 _x21 _x22 h0
theorem c9032 (_x22 : ¬ p 3 7) (_x25 : ¬ p 4 7) (_x17 : ¬ p 2 6) (_x26 : ¬ p 5 6) (_x20 : ¬ p 3 5) : False := by
  have h0 : ¬ p 2 4 := fun t => c8810 h t
  exact c2607 h _x17 h0 _x25 _x22 _x20 _x26
theorem c9033 (_x22 : ¬ p 3 7) (_x16 : ¬ p 2 5) (_x25 : ¬ p 4 7) (_x21 : ¬ p 3 6) (_x26 : ¬ p 5 6) : False := by
  have h0 : ¬ p 2 4 := fun t => c8810 h t
  exact c2609 h _x16 h0 _x25 _x22 _x21 _x26
theorem c9034 (_x22 : ¬ p 3 7) (_x4 : ¬ p 0 4) (_x8 : ¬ p 1 2) (_x13 : ¬ p 1 7) (_x3 : ¬ p 0 3) : False := by
  have h0 : ¬ p 2 4 := fun t => c8810 h t
  exact c345 h _x4 _x3 _x22 _x13 _x8 h0
theorem c9035 (_x22 : ¬ p 3 7) (_x25 : ¬ p 4 7) (_x17 : ¬ p 2 6) (_x3 : ¬ p 0 3) (_x6 : ¬ p 0 6) : False := by
  have h0 : ¬ p 2 4 := fun t => c8810 h t
  exact c1795 h _x6 _x3 _x22 _x25 h0 _x17
theorem c9036 (_x19 : ¬ p 3 4) (_x13 : ¬ p 1 7) (_x17 : ¬ p 2 6) (_x22 : ¬ p 3 7) (_x12 : ¬ p 1 6) : False := by
  have h0 : ¬ p 2 4 := fun t => c8810 h t
  exact c2343 h _x13 _x12 _x17 h0 _x19 _x22
theorem c9037 (_x22 : ¬ p 3 7) (_x5 : ¬ p 0 5) (_x18 : ¬ p 2 7) (_x3 : ¬ p 0 3) (_x23 : ¬ p 4 5) : False := by
  have h0 : ¬ p 2 4 := fun t => c8810 h t
  exact c1709 h _x5 _x3 _x22 _x18 h0 _x23
theorem c9038 (_x22 : ¬ p 3 7) (_x25 : ¬ p 4 7) (_x17 : ¬ p 2 6) (_x12 : ¬ p 1 6) (_x9 : ¬ p 1 3) : False := by
  have h0 : ¬ p 2 4 := fun t => c8810 h t
  exact c2323 h _x12 _x9 _x22 _x25 h0 _x17
theorem c9039 (_x14 : ¬ p 2 3) (_x26 : ¬ p 5 6) (_x21 : ¬ p 3 6) (_x25 : ¬ p 4 7) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 2 4 := fun t => c8810 h t
  exact c2583 h h1 _x14 _x21 _x26 h0 _x25
theorem c9040 (_x22 : ¬ p 3 7) (_x14 : ¬ p 2 3) (_x26 : ¬ p 5 6) (_x24 : ¬ p 4 6) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 2 4 := fun t => c8810 h t
  exact c2591 h h1 _x14 _x22 h0 _x26 _x24
theorem c9041 (_x26 : ¬ p 5 6) (_x2 : ¬ p 0 2) (_x11 : ¬ p 1 5) (_x6 : ¬ p 0 6) (_x10 : ¬ p 1 4) : False := by
  have h0 : ¬ p 2 4 := fun t => c8810 h t
  exact c733 h _x6 _x2 h0 _x10 _x11 _x26
theorem c9042 (_x26 : ¬ p 5 6) (_x2 : ¬ p 0 2) (_x10 : ¬ p 1 4) (_x12 : ¬ p 1 6) (_x5 : ¬ p 0 5) : False := by
  have h0 : ¬ p 2 4 := fun t => c8810 h t
  exact c735 h _x5 _x2 h0 _x10 _x12 _x26
theorem c9043 (_x2 : ¬ p 0 2) (_x7 : ¬ p 0 7) (_x11 : ¬ p 1 5) (_x10 : ¬ p 1 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 2 4 := fun t => c8810 h t
  exact c853 h _x7 _x2 h1 _x10 _x11 h0
theorem c9044 (_x13 : ¬ p 1 7) (_x2 : ¬ p 0 2) (_x5 : ¬ p 0 5) (_x10 : ¬ p 1 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 2 4 := fun t => c8810 h t
  exact c855 h _x5 _x2 h1 _x10 _x13 h0
theorem c9045 (_x19 : ¬ p 3 4) (_x26 : ¬ p 5 6) (_x20 : ¬ p 3 5) (_x2 : ¬ p 0 2) (_x6 : ¬ p 0 6) : False := by
  have h0 : ¬ p 2 4 := fun t => c8810 h t
  exact c1525 h _x6 _x2 h0 _x19 _x20 _x26
theorem c9046 (_x26 : ¬ p 5 6) (_x19 : ¬ p 3 4) (_x5 : ¬ p 0 5) (_x21 : ¬ p 3 6) (_x2 : ¬ p 0 2) : False := by
  have h0 : ¬ p 2 4 := fun t => c8810 h t
  exact c1527 h _x5 _x2 h0 _x19 _x21 _x26
theorem c9047 (_x26 : ¬ p 5 6) (_x3 : ¬ p 0 3) (_x21 : ¬ p 3 6) (_x23 : ¬ p 4 5) (_x2 : ¬ p 0 2) : False := by
  have h0 : ¬ p 2 4 := fun t => c8810 h t
  exact c1531 h _x3 _x2 h0 _x23 _x26 _x21
theorem c9048 (_x24 : ¬ p 4 6) (_x26 : ¬ p 5 6) (_x2 : ¬ p 0 2) (_x20 : ¬ p 3 5) (_x3 : ¬ p 0 3) : False := by
  have h0 : ¬ p 2 4 := fun t => c8810 h t
  exact c1535 h _x3 _x2 h0 _x24 _x26 _x20
theorem c9049 (_x19 : ¬ p 3 4) (_x2 : ¬ p 0 2) (_x20 : ¬ p 3 5) (_x7 : ¬ p 0 7) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 2 4 := fun t => c8810 h t
  exact c1645 h _x7 _x2 h1 _x19 _x20 h0
theorem c9050 (_x19 : ¬ p 3 4) (_x2 : ¬ p 0 2) (_x22 : ¬ p 3 7) (_x5 : ¬ p 0 5) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 2 4 := fun t => c8810 h t
  exact c1647 h _x5 _x2 h1 _x19 _x22 h0
theorem c9051 (_x22 : ¬ p 3 7) (_x2 : ¬ p 0 2) (_x23 : ¬ p 4 5) (_x3 : ¬ p 0 3) : False := by
  have h0 : ¬ p 2 4 := fun t => c8810 h t
  have h1 : ¬ p 5 7 := fun t => c7412 h t
  exact c1651 h _x3 _x2 h0 _x23 h1 _x22
theorem c9052 (_x2 : ¬ p 0 2) (_x3 : ¬ p 0 3) (_x20 : ¬ p 3 5) (_x25 : ¬ p 4 7) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 2 4 := fun t => c8810 h t
  exact c1655 h _x3 _x2 h1 _x25 h0 _x20
theorem c9053 (_x26 : ¬ p 5 6) (_x24 : ¬ p 4 6) (_x2 : ¬ p 0 2) (_x7 : ¬ p 0 7) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 2 4 := fun t => c8810 h t
  exact c1897 h _x7 _x2 h1 _x24 _x26 h0
theorem c9054 (_x26 : ¬ p 5 6) (_x2 : ¬ p 0 2) (_x25 : ¬ p 4 7) (_x6 : ¬ p 0 6) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 2 4 := fun t => c8810 h t
  exact c1899 h _x6 _x2 h1 _x25 h0 _x26
theorem c9056 (_x26 : ¬ p 5 6) (_x8 : ¬ p 1 2) (_x4 : ¬ p 0 4) (_x12 : ¬ p 1 6) (_x5 : ¬ p 0 5) : False := by
  have h0 : ¬ p 2 4 := fun t => c8810 h t
  exact c767 h _x5 _x4 h0 _x8 _x12 _x26
theorem c9057 (_x8 : ¬ p 1 2) (_x4 : ¬ p 0 4) (_x11 : ¬ p 1 5) (_x7 : ¬ p 0 7) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 2 4 := fun t => c8810 h t
  exact c885 h _x7 _x4 h1 _x8 _x11 h0
theorem c9058 (_x4 : ¬ p 0 4) (_x8 : ¬ p 1 2) (_x5 : ¬ p 0 5) (_x13 : ¬ p 1 7) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 2 4 := fun t => c8810 h t
  exact c887 h _x5 _x4 h1 _x8 _x13 h0
theorem c9059 (_x14 : ¬ p 2 3) (_x4 : ¬ p 0 4) (_x6 : ¬ p 0 6) (_x20 : ¬ p 3 5) (_x26 : ¬ p 5 6) : False := by
  have h0 : ¬ p 2 4 := fun t => c8810 h t
  exact c1597 h _x6 _x4 h0 _x14 _x20 _x26
theorem c9061 (_x4 : ¬ p 0 4) (_x14 : ¬ p 2 3) (_x20 : ¬ p 3 5) (_x7 : ¬ p 0 7) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 2 4 := fun t => c8810 h t
  exact c1717 h _x7 _x4 h1 _x14 _x20 h0
theorem c9062 (_x14 : ¬ p 2 3) (_x4 : ¬ p 0 4) (_x22 : ¬ p 3 7) (_x5 : ¬ p 0 5) : False := by
  have h0 : ¬ p 2 4 := fun t => c8810 h t
  have h1 : ¬ p 5 7 := fun t => c7412 h t
  exact c1719 h _x5 _x4 h0 _x14 _x22 h1
theorem c9063 (_x26 : ¬ p 5 6) (_x18 : ¬ p 2 7) (_x4 : ¬ p 0 4) (_x6 : ¬ p 0 6) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 2 4 := fun t => c8810 h t
  exact c1923 h _x6 _x4 h1 _x18 h0 _x26
theorem c9064 (_x1 : ¬ p 0 1) (_x26 : ¬ p 5 6) (_x8 : ¬ p 1 2) (_x5 : ¬ p 0 5) (_x24 : ¬ p 4 6) : False := by
  have h0 : ¬ p 2 4 := fun t => c8810 h t
  exact c675 h _x5 _x1 _x8 h0 _x24 _x26
theorem c9065 (_x8 : ¬ p 1 2) (_x1 : ¬ p 0 1) (_x5 : ¬ p 0 5) (_x25 : ¬ p 4 7) : False := by
  have h0 : ¬ p 2 4 := fun t => c8810 h t
  have h1 : ¬ p 5 7 := fun t => c7412 h t
  exact c795 h _x5 _x1 _x8 h0 _x25 h1
theorem c9066 (_x18 : ¬ p 2 7) (_x1 : ¬ p 0 1) (_x5 : ¬ p 0 5) (_x10 : ¬ p 1 4) : False := by
  have h0 : ¬ p 2 4 := fun t => c8810 h t
  have h1 : ¬ p 5 7 := fun t => c7412 h t
  exact c807 h _x5 _x1 _x10 h0 _x18 h1
theorem c9067 (_x24 : ¬ p 4 6) (_x26 : ¬ p 5 6) (_x3 : ¬ p 0 3) (_x5 : ¬ p 0 5) (_x14 : ¬ p 2 3) : False := by
  have h0 : ¬ p 2 4 := fun t => c8810 h t
  exact c1563 h _x5 _x3 _x14 h0 _x24 _x26
theorem c9068 (_x19 : ¬ p 3 4) (_x26 : ¬ p 5 6) (_x17 : ¬ p 2 6) (_x5 : ¬ p 0 5) (_x3 : ¬ p 0 3) : False := by
  have h0 : ¬ p 2 4 := fun t => c8810 h t
  exact c1575 h _x5 _x3 _x19 h0 _x17 _x26
theorem c9069 (_x5 : ¬ p 0 5) (_x14 : ¬ p 2 3) (_x3 : ¬ p 0 3) (_x25 : ¬ p 4 7) : False := by
  have h0 : ¬ p 2 4 := fun t => c8810 h t
  have h1 : ¬ p 5 7 := fun t => c7412 h t
  exact c1683 h _x5 _x3 _x14 h0 _x25 h1
theorem c9070 (_x1 : ¬ p 0 1) (_x26 : ¬ p 5 6) (_x8 : ¬ p 1 2) (_x23 : ¬ p 4 5) (_x6 : ¬ p 0 6) : False := by
  have h0 : ¬ p 2 4 := fun t => c8810 h t
  exact c673 h _x6 _x1 _x8 h0 _x23 _x26
theorem c9071 (_x26 : ¬ p 5 6) (_x14 : ¬ p 2 3) (_x3 : ¬ p 0 3) (_x23 : ¬ p 4 5) (_x6 : ¬ p 0 6) : False := by
  have h0 : ¬ p 2 4 := fun t => c8810 h t
  exact c1561 h _x6 _x3 _x14 h0 _x23 _x26
theorem c9072 (_x1 : ¬ p 0 1) (_x8 : ¬ p 1 2) (_x7 : ¬ p 0 7) (_x23 : ¬ p 4 5) : False := by
  have h0 : ¬ p 2 4 := fun t => c8810 h t
  have h1 : ¬ p 5 7 := fun t => c7412 h t
  exact c793 h _x7 _x1 _x8 h0 _x23 h1
theorem c9073 (_x14 : ¬ p 2 3) (_x7 : ¬ p 0 7) (_x3 : ¬ p 0 3) (_x23 : ¬ p 4 5) : False := by
  have h0 : ¬ p 2 4 := fun t => c8810 h t
  have h1 : ¬ p 5 7 := fun t => c7412 h t
  exact c1681 h _x7 _x3 _x14 h0 _x23 h1
theorem c9074 (_x19 : ¬ p 3 4) (_x12 : ¬ p 1 6) (_x26 : ¬ p 5 6) (_x8 : ¬ p 1 2) (_x20 : ¬ p 3 5) : False := by
  have h0 : ¬ p 2 4 := fun t => c8810 h t
  exact c2053 h _x12 _x8 h0 _x19 _x20 _x26
theorem c9075 (_x21 : ¬ p 3 6) (_x26 : ¬ p 5 6) (_x8 : ¬ p 1 2) (_x19 : ¬ p 3 4) (_x11 : ¬ p 1 5) : False := by
  have h0 : ¬ p 2 4 := fun t => c8810 h t
  exact c2055 h _x11 _x8 h0 _x19 _x21 _x26
theorem c9076 (_x19 : ¬ p 3 4) (_x20 : ¬ p 3 5) (_x8 : ¬ p 1 2) (_x13 : ¬ p 1 7) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 2 4 := fun t => c8810 h t
  exact c2173 h _x13 _x8 h1 _x19 _x20 h0
theorem c9077 (_x22 : ¬ p 3 7) (_x19 : ¬ p 3 4) (_x11 : ¬ p 1 5) (_x8 : ¬ p 1 2) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 2 4 := fun t => c8810 h t
  exact c2175 h _x11 _x8 h1 _x19 _x22 h0
theorem c9078 (_x22 : ¬ p 3 7) (_x25 : ¬ p 4 7) (_x20 : ¬ p 3 5) (_x8 : ¬ p 1 2) (_x11 : ¬ p 1 5) : False := by
  have h0 : ¬ p 2 4 := fun t => c8810 h t
  exact c2181 h _x11 _x8 h0 _x25 _x22 _x20
theorem c9079 (_x13 : ¬ p 1 7) (_x24 : ¬ p 4 6) (_x8 : ¬ p 1 2) (_x26 : ¬ p 5 6) : False := by
  have h0 : ¬ p 2 4 := fun t => c8810 h t
  have h1 : ¬ p 5 7 := fun t => c7412 h t
  exact c2425 h _x13 _x8 h0 _x24 _x26 h1
theorem c9080 (_x8 : ¬ p 1 2) (_x26 : ¬ p 5 6) (_x12 : ¬ p 1 6) (_x25 : ¬ p 4 7) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 2 4 := fun t => c8810 h t
  exact c2427 h _x12 _x8 h1 _x25 h0 _x26
theorem c9083 (_x14 : ¬ p 2 3) (_x26 : ¬ p 5 6) (_x21 : ¬ p 3 6) (_x11 : ¬ p 1 5) (_x10 : ¬ p 1 4) : False := by
  have h0 : ¬ p 2 4 := fun t => c8810 h t
  exact c2127 h _x11 _x10 h0 _x14 _x21 _x26
theorem c9084 (_x13 : ¬ p 1 7) (_x14 : ¬ p 2 3) (_x20 : ¬ p 3 5) (_x10 : ¬ p 1 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 2 4 := fun t => c8810 h t
  exact c2245 h _x13 _x10 h1 _x14 _x20 h0
theorem c9085 (_x14 : ¬ p 2 3) (_x22 : ¬ p 3 7) (_x10 : ¬ p 1 4) (_x11 : ¬ p 1 5) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 2 4 := fun t => c8810 h t
  exact c2247 h _x11 _x10 h1 _x14 _x22 h0
theorem c9086 (_x26 : ¬ p 5 6) (_x18 : ¬ p 2 7) (_x12 : ¬ p 1 6) (_x10 : ¬ p 1 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 2 4 := fun t => c8810 h t
  exact c2451 h _x12 _x10 h1 _x18 h0 _x26
theorem c9087 (_x14 : ¬ p 2 3) (_x9 : ¬ p 1 3) (_x26 : ¬ p 5 6) (_x11 : ¬ p 1 5) (_x24 : ¬ p 4 6) : False := by
  have h0 : ¬ p 2 4 := fun t => c8810 h t
  exact c2091 h _x11 _x9 _x14 h0 _x24 _x26
theorem c9088 (_x19 : ¬ p 3 4) (_x9 : ¬ p 1 3) (_x17 : ¬ p 2 6) (_x11 : ¬ p 1 5) (_x26 : ¬ p 5 6) : False := by
  have h0 : ¬ p 2 4 := fun t => c8810 h t
  exact c2103 h _x11 _x9 _x19 h0 _x17 _x26
theorem c9089 (_x9 : ¬ p 1 3) (_x14 : ¬ p 2 3) (_x11 : ¬ p 1 5) (_x25 : ¬ p 4 7) : False := by
  have h0 : ¬ p 2 4 := fun t => c8810 h t
  have h1 : ¬ p 5 7 := fun t => c7412 h t
  exact c2211 h _x11 _x9 _x14 h0 _x25 h1
theorem c9091 (_x14 : ¬ p 2 3) (_x13 : ¬ p 1 7) (_x23 : ¬ p 4 5) (_x9 : ¬ p 1 3) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 2 4 := fun t => c8810 h t
  exact c2209 h _x13 _x9 _x14 h1 _x23 h0
theorem c9092 (_x24 : ¬ p 4 6) (_x16 : ¬ p 2 5) (_x13 : ¬ p 1 7) (_x12 : ¬ p 1 6) : False := by
  have h0 : ¬ p 2 4 := fun t => c8810 h t
  have h1 : ¬ p 5 7 := fun t => c7412 h t
  exact c2489 h _x13 _x12 _x24 h0 _x16 h1
theorem c9093 (_x1 : ¬ p 0 1) (_x2 : ¬ p 0 2) (_x11 : ¬ p 1 5) (_x25 : ¬ p 4 7) : False := by
  have h0 : ¬ p 2 4 := fun t => c8810 h t
  have h1 : ¬ p 5 7 := fun t => c7412 h t
  exact c827 h _x2 _x1 _x11 h1 _x25 h0
theorem c9094 (_x23 : ¬ p 4 5) (_x26 : ¬ p 5 6) (_x6 : ¬ p 0 6) (_x7 : ¬ p 0 7) (_x18 : ¬ p 2 7) : False := by
  have h0 : ¬ p 2 4 := fun t => c8810 h t
  exact c1967 h _x7 _x6 _x26 _x23 h0 _x18
theorem c9095 (_x18 : ¬ p 2 7) (_x13 : ¬ p 1 7) (_x26 : ¬ p 5 6) (_x12 : ¬ p 1 6) (_x23 : ¬ p 4 5) : False := by
  have h0 : ¬ p 2 4 := fun t => c8810 h t
  exact c2495 h _x13 _x12 _x26 _x23 h0 _x18
theorem c9096 (_x24 : ¬ p 4 6) (_x18 : ¬ p 2 7) (_x6 : ¬ p 0 6) (_x5 : ¬ p 0 5) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 2 4 := fun t => c8810 h t
  exact c1953 h _x6 _x5 h0 _x18 h1 _x24
theorem c9097 (_x1 : ¬ p 0 1) (_x13 : ¬ p 1 7) (_x2 : ¬ p 0 2) (_x23 : ¬ p 4 5) : False := by
  have h0 : ¬ p 2 4 := fun t => c8810 h t
  have h1 : ¬ p 5 7 := fun t => c7412 h t
  exact c839 h _x2 _x1 _x13 h1 _x23 h0
theorem c9098 (_x24 : ¬ p 4 6) (_x1 : ¬ p 0 1) (_x11 : ¬ p 1 5) (_x2 : ¬ p 0 2) (_x26 : ¬ p 5 6) : False := by
  have h0 : ¬ p 2 4 := fun t => c8810 h t
  exact c707 h _x2 _x1 _x11 _x26 _x24 h0
theorem c9099 (_x24 : ¬ p 4 6) (_x18 : ¬ p 2 7) (_x12 : ¬ p 1 6) (_x11 : ¬ p 1 5) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 2 4 := fun t => c8810 h t
  exact c2481 h _x12 _x11 h0 _x18 h1 _x24
theorem c9100 (_x4 : ¬ p 0 4) (_x9 : ¬ p 1 3) (_x17 : ¬ p 2 6) (_x12 : ¬ p 1 6) (_x3 : ¬ p 0 3) : False := by
  have h0 : ¬ p 2 4 := fun t => c8810 h t
  exact c211 h _x4 _x3 _x9 _x12 _x17 h0
theorem c9101 (_x9 : ¬ p 1 3) (_x13 : ¬ p 1 7) (_x4 : ¬ p 0 4) (_x18 : ¬ p 2 7) (_x3 : ¬ p 0 3) : False := by
  have h0 : ¬ p 2 4 := fun t => c8810 h t
  exact c331 h _x4 _x3 _x9 _x13 _x18 h0
theorem c9102 (_x18 : ¬ p 2 7) (_x20 : ¬ p 3 5) (_x19 : ¬ p 3 4) (_x13 : ¬ p 1 7) (_x11 : ¬ p 1 5) : False := by
  have h0 : ¬ p 2 4 := fun t => c8810 h t
  exact c2275 h _x13 _x11 _x20 _x19 h0 _x18
theorem c9103 (_x9 : ¬ p 1 3) (_x3 : ¬ p 0 3) (_x10 : ¬ p 1 4) (_x17 : ¬ p 2 6) (_x6 : ¬ p 0 6) : False := by
  have h0 : ¬ p 2 4 := fun t => c8810 h t
  exact c209 h _x6 _x3 _x9 _x10 h0 _x17
theorem c9104 (_x9 : ¬ p 1 3) (_x19 : ¬ p 3 4) (_x6 : ¬ p 0 6) (_x1 : ¬ p 0 1) (_x17 : ¬ p 2 6) : False := by
  have h0 : ¬ p 2 4 := fun t => c8810 h t
  exact c137 h _x6 _x1 _x9 _x19 h0 _x17
end A5.SixCert
