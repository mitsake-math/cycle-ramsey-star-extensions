import A5Cert33
namespace A5.SixCert
variable {p : I → I → Prop} (h : NoHex p)
include h
theorem c6852 (_x16 : p 2 5) (_x25 : ¬ p 4 7) (_x22 : ¬ p 3 7) (_x15 : p 2 4) (_x24 : p 4 6) (_x18 : ¬ p 2 7) (_x1 : ¬ p 0 1) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 3 := fun t => c6851 h t _x25 _x15 _x24 _x18 _x1 _x23 _x27
  have h1 : ¬ p 1 3 := fun t => c6850 h t _x24 _x18 _x1 _x23 _x27
  have h2 : p 0 7 := Classical.byContradiction (fun t => c6847 h t _x24 _x18 _x1 _x23 _x27)
  have h3 : p 3 5 := Classical.byContradiction (fun t => c6831 h t _x23 _x27)
  have h4 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h5 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h6 : ¬ p 1 7 := fun t => c2490 h t h4 _x24 _x15 _x16 _x27
  have h7 : ¬ p 0 6 := fun t => c1962 h h2 t _x24 _x15 _x16 _x27
  have h8 : p 2 6 := Classical.byContradiction (fun t => c647 h h7 h0 h1 h6 _x18 t)
  have h9 : p 1 5 := Classical.byContradiction (fun t => c1407 h h7 h0 _x22 h6 t h5)
  have h10 : ¬ p 0 2 := fun t => c1906 h h2 t h8 _x24 _x23 _x27
  have h11 : ¬ p 3 4 := fun t => c2156 h h4 h9 h3 t _x15 h8
  exact c259 h h10 _x1 h1 h11 _x25 _x18
theorem c6853 (_x25 : ¬ p 4 7) (_x22 : ¬ p 3 7) (_x15 : p 2 4) (_x24 : p 4 6) (_x18 : ¬ p 2 7) (_x1 : ¬ p 0 1) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 1 3 := fun t => c6850 h t _x24 _x18 _x1 _x23 _x27
  have h1 : p 0 7 := Classical.byContradiction (fun t => c6847 h t _x24 _x18 _x1 _x23 _x27)
  have h2 : p 3 5 := Classical.byContradiction (fun t => c6831 h t _x23 _x27)
  have h3 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h4 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h5 : ¬ p 0 3 := fun t => c6851 h t _x25 _x15 _x24 _x18 _x1 _x23 _x27
  have h6 : ¬ p 2 5 := fun t => c6852 h t _x25 _x22 _x15 _x24 _x18 _x1 _x23 _x27
  have h7 : p 0 5 := Classical.byContradiction (fun t => c501 h t _x1 h0 _x22 _x18 h6)
  have h8 : p 0 6 := Classical.byContradiction (fun t => c1863 h t h5 _x22 _x18 h6 h4)
  have h9 : p 1 5 := Classical.byContradiction (fun t => c507 h h5 _x1 t h6 _x18 _x22)
  have h10 : ¬ p 1 2 := fun t => c792 h h8 h7 _x23 _x15 t h3
  have h11 : ¬ p 1 7 := fun t => c1490 h h1 h7 _x23 _x24 h3 t
  have h12 : ¬ p 2 3 := fun t => c1626 h h8 h7 h2 t _x15 _x24
  have h13 : ¬ p 0 4 := fun t => c1474 h h1 t _x24 h3 h9 _x27
  exact c335 h h13 h5 h12 h10 h11 _x25
theorem c6854 (_x16 : ¬ p 2 5) (_x3 : ¬ p 0 3) (_x25 : p 4 7) (_x22 : ¬ p 3 7) (_x9 : ¬ p 1 3) (_x7 : p 0 7) (_x24 : p 4 6) (_x18 : ¬ p 2 7) (_x1 : ¬ p 0 1) (_x12 : p 1 6) : False := by
  have h0 : p 0 5 := Classical.byContradiction (fun t => c501 h t _x1 _x9 _x22 _x18 _x16)
  have h1 : p 1 5 := Classical.byContradiction (fun t => c507 h _x3 _x1 t _x16 _x18 _x22)
  exact c1486 h _x7 h0 h1 _x12 _x24 _x25
theorem c6855 (_x3 : ¬ p 0 3) (_x25 : p 4 7) (_x22 : ¬ p 3 7) (_x15 : p 2 4) (_x9 : ¬ p 1 3) (_x7 : p 0 7) (_x24 : p 4 6) (_x18 : ¬ p 2 7) (_x1 : ¬ p 0 1) (_x20 : p 3 5) (_x27 : p 5 7) : False := by
  have h0 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h1 : p 2 5 := Classical.byContradiction (fun t => c6854 h t _x3 _x25 _x22 _x9 _x7 _x24 _x18 _x1 h0)
  have h2 : ¬ p 1 7 := fun t => c2490 h t h0 _x24 _x15 h1 _x27
  have h3 : ¬ p 0 6 := fun t => c1962 h _x7 t _x24 _x15 h1 _x27
  have h4 : ¬ p 1 2 := fun t => c2432 h h0 t h1 _x27 _x25 _x24
  have h5 : p 2 6 := Classical.byContradiction (fun t => c647 h h3 _x3 _x9 h2 _x18 t)
  have h6 : p 3 6 := Classical.byContradiction (fun t => c603 h h3 _x1 h4 _x18 _x22 t)
  exact c2612 h h5 _x15 _x25 _x27 _x20 h6
theorem c6856 (_x22 : ¬ p 3 7) (_x15 : p 2 4) (_x24 : p 4 6) (_x18 : ¬ p 2 7) (_x1 : ¬ p 0 1) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 1 3 := fun t => c6850 h t _x24 _x18 _x1 _x23 _x27
  have h1 : p 0 7 := Classical.byContradiction (fun t => c6847 h t _x24 _x18 _x1 _x23 _x27)
  have h2 : p 3 5 := Classical.byContradiction (fun t => c6831 h t _x23 _x27)
  have h3 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h4 : p 4 7 := Classical.byContradiction (fun t => c6853 h t _x22 _x15 _x24 _x18 _x1 _x23 _x27)
  have h5 : p 0 3 := Classical.byContradiction (fun t => c6855 h t h4 _x22 _x15 h0 h1 _x24 _x18 _x1 h2 _x27)
  have h6 : ¬ p 0 2 := fun t => c5541 h h5 t
  have h7 : ¬ p 3 6 := fun t => c1978 h h1 h5 t _x24 _x23 _x27
  have h8 : ¬ p 2 5 := fun t => c1702 h h1 h5 h2 t _x15 h4
  exact c383 h h6 _x1 h0 h7 h3 h8
theorem c6857 (_x15 : p 2 4) (_x24 : p 4 6) (_x18 : ¬ p 2 7) (_x1 : ¬ p 0 1) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 1 3 := fun t => c6850 h t _x24 _x18 _x1 _x23 _x27
  have h1 : p 0 7 := Classical.byContradiction (fun t => c6847 h t _x24 _x18 _x1 _x23 _x27)
  have h2 : p 3 5 := Classical.byContradiction (fun t => c6831 h t _x23 _x27)
  have h3 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h4 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h5 : p 3 7 := Classical.byContradiction (fun t => c6856 h t _x15 _x24 _x18 _x1 _x23 _x27)
  have h6 : ¬ p 1 7 := fun t => c2564 h t h3 _x24 _x23 h2 h5
  have h7 : ¬ p 0 2 := fun t => c1650 h h1 t _x15 _x23 h2 h5
  have h8 : ¬ p 0 6 := fun t => c2036 h h1 t _x24 _x23 h2 h5
  have h9 : p 2 5 := Classical.byContradiction (fun t => c1001 h h8 _x1 h6 _x18 t h4)
  have h10 : p 3 6 := Classical.byContradiction (fun t => c639 h h8 h7 _x18 h6 h0 t)
  exact c2604 h h9 _x15 _x24 h10 h5 _x27
theorem c6858 (_x21 : p 3 6) (_x13 : ¬ p 1 7) (_x15 : ¬ p 2 4) (_x9 : ¬ p 1 3) (_x7 : p 0 7) (_x24 : p 4 6) (_x18 : ¬ p 2 7) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : p 3 5 := Classical.byContradiction (fun t => c6831 h t _x23 _x27)
  have h1 : ¬ p 0 4 := fun t => c2002 h _x7 t _x24 _x21 h0 _x27
  have h2 : ¬ p 0 3 := fun t => c1978 h _x7 t _x21 _x24 _x23 _x27
  exact c331 h h1 h2 _x9 _x13 _x18 _x15
theorem c6859 (_x22 : p 3 7) (_x15 : ¬ p 2 4) (_x9 : ¬ p 1 3) (_x7 : p 0 7) (_x24 : p 4 6) (_x18 : ¬ p 2 7) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : p 3 5 := Classical.byContradiction (fun t => c6831 h t _x23 _x27)
  have h1 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h2 : ¬ p 1 7 := fun t => c2564 h t h1 _x24 _x23 h0 _x22
  have h3 : ¬ p 0 6 := fun t => c2036 h _x7 t _x24 _x23 h0 _x22
  have h4 : ¬ p 3 6 := fun t => c6858 h t h2 _x15 _x9 _x7 _x24 _x18 _x23 _x27
  have h5 : p 0 2 := Classical.byContradiction (fun t => c639 h h3 t _x18 h2 _x9 h4)
  have h6 : ¬ p 0 3 := fun t => c5541 h t h5
  have h7 : ¬ p 2 6 := fun t => c1906 h _x7 h5 t _x24 _x23 _x27
  exact c647 h h3 h6 _x9 h2 _x18 h7
theorem c6860 (_x24 : p 4 6) (_x18 : ¬ p 2 7) (_x1 : ¬ p 0 1) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : p 3 5 := Classical.byContradiction (fun t => c6831 h t _x23 _x27)
  have h1 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h2 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h3 : p 0 7 := Classical.byContradiction (fun t => c6847 h t _x24 _x18 _x1 _x23 _x27)
  have h4 : ¬ p 1 3 := fun t => c6850 h t _x24 _x18 _x1 _x23 _x27
  have h5 : ¬ p 2 4 := fun t => c6857 h t _x24 _x18 _x1 _x23 _x27
  have h6 : ¬ p 3 7 := fun t => c6859 h t h5 h4 h3 _x24 _x18 _x23 _x27
  have h7 : p 0 4 := Classical.byContradiction (fun t => c261 h t _x1 h4 h6 _x18 h5)
  have h8 : ¬ p 1 5 := fun t => c1474 h h3 h7 _x24 h1 t _x27
  have h9 : ¬ p 3 6 := fun t => c2002 h h3 h7 _x24 t h0 _x27
  have h10 : p 2 6 := Classical.byContradiction (fun t => c2393 h h8 h4 h6 _x18 t h2)
  have h11 : p 1 2 := Classical.byContradiction (fun t => c2371 h h8 t _x18 h6 h9 h2)
  have h12 : p 1 7 := Classical.byContradiction (fun t => c4384 h _x18 h3 t h9 h4 h2 _x27 h10 h5 h7)
  exact c968 h h3 h7 _x24 h10 h11 h12
theorem c6861 (_x21 : ¬ p 3 6) (_x4 : p 0 4) (_x15 : ¬ p 2 4) (_x9 : ¬ p 1 3) (_x18 : ¬ p 2 7) (_x1 : ¬ p 0 1) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 6 := fun t => c6860 h t _x18 _x1 _x23 _x27
  have h1 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h2 : p 0 2 := Classical.byContradiction (fun t => c143 h t _x1 _x9 _x21 h0 _x15)
  have h3 : p 1 7 := Classical.byContradiction (fun t => c2317 h t _x9 _x21 h0 _x15 _x18)
  have h4 : ¬ p 0 3 := fun t => c5541 h t h2
  have h5 : ¬ p 0 6 := fun t => c1472 h t _x4 _x23 _x27 h3 h1
  have h6 : ¬ p 1 2 := fun t => c852 h _x4 h2 t h3 _x27 _x23
  exact c205 h h5 h4 _x9 h6 _x15 h0
theorem c6862 (_x13 : p 1 7) (_x21 : p 3 6) (_x4 : p 0 4) (_x22 : ¬ p 3 7) (_x9 : ¬ p 1 3) (_x24 : ¬ p 4 6) (_x1 : ¬ p 0 1) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : p 3 5 := Classical.byContradiction (fun t => c6831 h t _x23 _x27)
  have h1 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h2 : ¬ p 0 6 := fun t => c1472 h t _x4 _x23 _x27 _x13 h1
  have h3 : ¬ p 4 7 := fun t => c2560 h _x13 h1 _x21 h0 _x23 t
  exact c1299 h h2 _x1 _x9 _x22 h3 _x24
theorem c6863 (_x22 : ¬ p 3 7) (_x15 : ¬ p 2 4) (_x9 : ¬ p 1 3) (_x7 : p 0 7) (_x18 : ¬ p 2 7) (_x1 : ¬ p 0 1) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 6 := fun t => c6860 h t _x18 _x1 _x23 _x27
  have h1 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h2 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h3 : p 0 4 := Classical.byContradiction (fun t => c261 h t _x1 _x9 _x22 _x18 _x15)
  have h4 : p 3 6 := Classical.byContradiction (fun t => c6861 h t h3 _x15 _x9 _x18 _x1 _x23 _x27)
  have h5 : ¬ p 1 7 := fun t => c6862 h t h4 h3 _x22 _x9 h0 _x1 _x23 _x27
  have h6 : p 0 6 := Classical.byContradiction (fun t => c929 h t _x1 h5 _x18 _x15 h0)
  have h7 : p 1 5 := Classical.byContradiction (fun t => c2479 h h5 t h2 h0 _x15 _x18)
  have h8 : ¬ p 1 4 := fun t => c1502 h _x7 h6 h1 t _x23 _x27
  have h9 : ¬ p 0 3 := fun t => c1402 h _x7 t h4 h1 h7 _x27
  exact c267 h h9 _x1 h8 _x15 _x18 _x22
theorem c6864 (_x13 : ¬ p 1 7) (_x22 : p 3 7) (_x15 : ¬ p 2 4) (_x7 : p 0 7) (_x24 : ¬ p 4 6) (_x18 : ¬ p 2 7) (_x1 : ¬ p 0 1) (_x20 : p 3 5) (_x27 : p 5 7) : False := by
  have h0 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h1 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h2 : p 0 6 := Classical.byContradiction (fun t => c929 h t _x1 _x13 _x18 _x15 _x24)
  have h3 : p 1 5 := Classical.byContradiction (fun t => c2479 h _x13 t h1 _x24 _x15 _x18)
  exact c1432 h _x7 h2 h0 h3 _x20 _x22
theorem c6865 (_x21 : p 3 6) (_x13 : p 1 7) (_x9 : ¬ p 1 3) (_x7 : p 0 7) (_x24 : ¬ p 4 6) (_x1 : ¬ p 0 1) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : p 3 5 := Classical.byContradiction (fun t => c6831 h t _x23 _x27)
  have h1 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h2 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h3 : ¬ p 3 4 := fun t => c2558 h _x13 h1 _x21 t _x23 _x27
  have h4 : ¬ p 0 5 := fun t => c1418 h _x7 t h0 _x21 h1 _x13
  exact c1059 h h4 _x1 _x9 h3 _x24 h2
theorem c6866 (_x15 : ¬ p 2 4) (_x9 : ¬ p 1 3) (_x7 : p 0 7) (_x18 : ¬ p 2 7) (_x1 : ¬ p 0 1) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 6 := fun t => c6860 h t _x18 _x1 _x23 _x27
  have h1 : p 3 5 := Classical.byContradiction (fun t => c6831 h t _x23 _x27)
  have h2 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h3 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h4 : p 3 7 := Classical.byContradiction (fun t => c6863 h t _x15 _x9 _x7 _x18 _x1 _x23 _x27)
  have h5 : p 1 7 := Classical.byContradiction (fun t => c6864 h t h4 _x15 _x7 h0 _x18 _x1 h1 _x27)
  have h6 : ¬ p 3 6 := fun t => c6865 h t h5 _x9 _x7 h0 _x1 _x23 _x27
  have h7 : p 0 2 := Classical.byContradiction (fun t => c143 h t _x1 _x9 h6 h0 _x15)
  have h8 : ¬ p 0 4 := fun t => c6861 h h6 t _x15 _x9 _x18 _x1 _x23 _x27
  have h9 : ¬ p 0 3 := fun t => c5541 h t h7
  have h10 : p 2 6 := Classical.byContradiction (fun t => c141 h h8 _x1 _x9 h6 t _x15)
  have h11 : p 2 5 := Classical.byContradiction (fun t => c1595 h h8 h9 h6 h3 t _x15)
  exact c2416 h h5 h2 h10 h11 h1 h4
theorem c6867 (_x13 : p 1 7) (_x22 : p 3 7) (_x15 : p 2 4) (_x9 : ¬ p 1 3) (_x7 : p 0 7) (_x24 : ¬ p 4 6) (_x1 : ¬ p 0 1) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : p 3 5 := Classical.byContradiction (fun t => c6831 h t _x23 _x27)
  have h1 : ¬ p 0 2 := fun t => c1650 h _x7 t _x15 _x23 h0 _x22
  have h2 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h3 : ¬ p 1 2 := fun t => c2178 h _x13 t _x15 _x23 h0 _x22
  have h4 : ¬ p 3 6 := fun t => c6865 h t _x13 _x9 _x7 _x24 _x1 _x23 _x27
  have h5 : p 0 4 := Classical.byContradiction (fun t => c171 h t h1 h3 _x9 h4 _x24)
  have h6 : p 2 5 := Classical.byContradiction (fun t => c383 h h1 _x1 _x9 h4 h2 t)
  exact c1722 h _x7 h5 _x15 h6 h0 _x22
theorem c6868 (_x21 : ¬ p 3 6) (_x13 : ¬ p 1 7) (_x2 : ¬ p 0 2) (_x22 : p 3 7) (_x15 : p 2 4) (_x9 : ¬ p 1 3) (_x7 : p 0 7) (_x24 : ¬ p 4 6) (_x18 : ¬ p 2 7) (_x1 : ¬ p 0 1) (_x20 : p 3 5) (_x27 : p 5 7) : False := by
  have h0 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h1 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h2 : p 2 5 := Classical.byContradiction (fun t => c383 h _x2 _x1 _x9 _x21 h1 t)
  have h3 : p 0 6 := Classical.byContradiction (fun t => c639 h t _x2 _x18 _x13 _x9 _x21)
  have h4 : ¬ p 1 2 := fun t => c1046 h _x7 h3 h0 t h2 _x27
  have h5 : ¬ p 0 4 := fun t => c1722 h _x7 t _x15 h2 _x20 _x22
  exact c171 h h5 _x2 h4 _x9 _x21 _x24
theorem c6869 (_x22 : p 3 7) (_x9 : ¬ p 1 3) (_x7 : p 0 7) (_x18 : ¬ p 2 7) (_x1 : ¬ p 0 1) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : p 2 4 := Classical.byContradiction (fun t => c6866 h t _x9 _x7 _x18 _x1 _x23 _x27)
  have h1 : ¬ p 4 6 := fun t => c6860 h t _x18 _x1 _x23 _x27
  have h2 : p 3 5 := Classical.byContradiction (fun t => c6831 h t _x23 _x27)
  have h3 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h4 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h5 : ¬ p 0 2 := fun t => c1650 h _x7 t h0 _x23 h2 _x22
  have h6 : ¬ p 1 7 := fun t => c6867 h t _x22 h0 _x9 _x7 h1 _x1 _x23 _x27
  have h7 : p 3 6 := Classical.byContradiction (fun t => c6868 h t h6 h5 _x22 h0 _x9 _x7 h1 _x18 _x1 h2 _x27)
  have h8 : ¬ p 1 2 := fun t => c2058 h h3 t h0 _x23 h2 h7
  have h9 : ¬ p 2 6 := fun t => c2600 h t h0 _x23 _x27 _x22 h7
  have h10 : ¬ p 1 4 := fun t => c2528 h h3 t _x23 _x27 _x22 h7
  have h11 : p 0 5 := Classical.byContradiction (fun t => c723 h t h5 h8 h10 h1 h4)
  have h12 : p 3 4 := Classical.byContradiction (fun t => c139 h h5 _x1 _x9 t h1 h9)
  have h13 : p 2 5 := Classical.byContradiction (fun t => c695 h h5 _x1 h10 h1 h4 t)
  exact c1744 h _x7 h11 h13 h0 h12 _x22
theorem c6870 (_x10 : ¬ p 1 4) (_x2 : ¬ p 0 2) (_x8 : ¬ p 1 2) (_x13 : ¬ p 1 7) (_x22 : ¬ p 3 7) (_x15 : p 2 4) (_x9 : ¬ p 1 3) (_x24 : ¬ p 4 6) (_x18 : ¬ p 2 7) (_x1 : ¬ p 0 1) (_x20 : p 3 5) (_x26 : ¬ p 5 6) : False := by
  have h0 : p 3 4 := Classical.byContradiction (fun t => c271 h _x2 _x1 _x10 t _x22 _x18)
  have h1 : p 2 6 := Classical.byContradiction (fun t => c2321 h _x10 _x9 _x22 _x18 t _x24)
  have h2 : p 0 6 := Classical.byContradiction (fun t => c951 h t _x2 _x18 _x13 _x10 _x24)
  have h3 : p 0 5 := Classical.byContradiction (fun t => c723 h t _x2 _x8 _x10 _x24 _x26)
  exact c1628 h h2 h3 _x20 h0 _x15 h1
theorem c6871 (_x10 : p 1 4) (_x21 : p 3 6) (_x22 : ¬ p 3 7) (_x9 : ¬ p 1 3) (_x7 : p 0 7) (_x24 : ¬ p 4 6) (_x1 : ¬ p 0 1) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : p 3 5 := Classical.byContradiction (fun t => c6831 h t _x23 _x27)
  have h1 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h2 : ¬ p 0 6 := fun t => c1502 h _x7 t h1 _x10 _x23 _x27
  have h3 : ¬ p 4 7 := fun t => c2540 h h1 _x10 t _x27 h0 _x21
  exact c1299 h h2 _x1 _x9 _x22 h3 _x24
theorem c6872 (_x21 : p 3 6) (_x13 : ¬ p 1 7) (_x9 : ¬ p 1 3) (_x7 : p 0 7) (_x18 : ¬ p 2 7) (_x1 : ¬ p 0 1) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 3 7 := fun t => c6869 h t _x9 _x7 _x18 _x1 _x23 _x27
  have h1 : p 2 4 := Classical.byContradiction (fun t => c6866 h t _x9 _x7 _x18 _x1 _x23 _x27)
  have h2 : ¬ p 4 6 := fun t => c6860 h t _x18 _x1 _x23 _x27
  have h3 : p 3 5 := Classical.byContradiction (fun t => c6831 h t _x23 _x27)
  have h4 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h5 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h6 : ¬ p 1 2 := fun t => c2058 h h4 t h1 _x23 h3 _x21
  have h7 : ¬ p 1 4 := fun t => c6871 h t _x21 h0 _x9 _x7 h2 _x1 _x23 _x27
  have h8 : p 2 6 := Classical.byContradiction (fun t => c2321 h h7 _x9 h0 _x18 t h2)
  have h9 : p 0 2 := Classical.byContradiction (fun t => c6870 h h7 t h6 _x13 h0 h1 _x9 h2 _x18 _x1 h3 h5)
  exact c1834 h _x7 h9 h8 _x21 h3 _x27
theorem c6873 (_x13 : ¬ p 1 7) (_x9 : ¬ p 1 3) (_x7 : p 0 7) (_x18 : ¬ p 2 7) (_x1 : ¬ p 0 1) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 3 7 := fun t => c6869 h t _x9 _x7 _x18 _x1 _x23 _x27
  have h1 : p 2 4 := Classical.byContradiction (fun t => c6866 h t _x9 _x7 _x18 _x1 _x23 _x27)
  have h2 : ¬ p 4 6 := fun t => c6860 h t _x18 _x1 _x23 _x27
  have h3 : p 3 5 := Classical.byContradiction (fun t => c6831 h t _x23 _x27)
  have h4 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h5 : ¬ p 3 6 := fun t => c6872 h t _x13 _x9 _x7 _x18 _x1 _x23 _x27
  have h6 : p 0 4 := Classical.byContradiction (fun t => c1315 h t _x1 _x13 h0 h5 h2)
  have h7 : ¬ p 2 3 := fun t => c1718 h _x7 h6 h1 t h3 _x27
  have h8 : p 1 4 := Classical.byContradiction (fun t => c2335 h _x13 t h2 h5 h7 _x18)
  have h9 : p 0 6 := Classical.byContradiction (fun t => c617 h t _x1 _x13 _x18 h7 h5)
  exact c1502 h _x7 h9 h4 h8 _x23 _x27
theorem c6874 (_x9 : ¬ p 1 3) (_x7 : p 0 7) (_x18 : ¬ p 2 7) (_x1 : ¬ p 0 1) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 6 := fun t => c6860 h t _x18 _x1 _x23 _x27
  have h1 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h2 : p 2 4 := Classical.byContradiction (fun t => c6866 h t _x9 _x7 _x18 _x1 _x23 _x27)
  have h3 : ¬ p 3 7 := fun t => c6869 h t _x9 _x7 _x18 _x1 _x23 _x27
  have h4 : p 1 7 := Classical.byContradiction (fun t => c6873 h t _x9 _x7 _x18 _x1 _x23 _x27)
  have h5 : ¬ p 2 6 := fun t => c2486 h h4 h1 t h2 _x23 _x27
  have h6 : p 1 4 := Classical.byContradiction (fun t => c2321 h t _x9 h3 _x18 h5 h0)
  have h7 : p 0 6 := Classical.byContradiction (fun t => c607 h t _x1 _x9 h3 _x18 h5)
  exact c1502 h _x7 h7 h1 h6 _x23 _x27
theorem c6875 (_x4 : ¬ p 0 4) (_x22 : ¬ p 3 7) (_x15 : p 2 4) (_x7 : p 0 7) (_x18 : ¬ p 2 7) (_x1 : ¬ p 0 1) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : p 1 3 := Classical.byContradiction (fun t => c6874 h t _x7 _x18 _x1 _x23 _x27)
  have h1 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h2 : p 3 5 := Classical.byContradiction (fun t => c6831 h t _x23 _x27)
  have h3 : ¬ p 2 6 := fun t => c2114 h h1 h0 h2 _x23 _x15 t
  have h4 : ¬ p 0 6 := fun t => c1430 h _x7 t h1 h0 h2 _x27
  have h5 : ¬ p 4 6 := fun t => c6860 h t _x18 _x1 _x23 _x27
  have h6 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h7 : p 0 3 := Classical.byContradiction (fun t => c1793 h _x4 t _x22 _x18 h3 h5)
  have h8 : p 3 4 := Classical.byContradiction (fun t => c1803 h h4 _x4 t _x22 _x18 h3)
  have h9 : ¬ p 0 2 := fun t => c5541 h h7 t
  have h10 : ¬ p 1 4 := fun t => c1226 h _x7 h7 h0 t _x23 _x27
  have h11 : ¬ p 2 5 := fun t => c1694 h _x7 h7 h8 _x15 t _x27
  exact c695 h h9 _x1 h10 h5 h6 h11
theorem c6876 (_x22 : ¬ p 3 7) (_x15 : p 2 4) (_x7 : p 0 7) (_x18 : ¬ p 2 7) (_x1 : ¬ p 0 1) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : p 1 3 := Classical.byContradiction (fun t => c6874 h t _x7 _x18 _x1 _x23 _x27)
  have h1 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h2 : p 3 5 := Classical.byContradiction (fun t => c6831 h t _x23 _x27)
  have h3 : ¬ p 2 6 := fun t => c2114 h h1 h0 h2 _x23 _x15 t
  have h4 : ¬ p 4 6 := fun t => c6860 h t _x18 _x1 _x23 _x27
  have h5 : p 0 4 := Classical.byContradiction (fun t => c6875 h t _x22 _x15 _x7 _x18 _x1 _x23 _x27)
  have h6 : ¬ p 2 3 := fun t => c1718 h _x7 h5 _x15 t h2 _x27
  have h7 : ¬ p 1 4 := fun t => c1262 h _x7 h5 t h0 h2 _x27
  have h8 : ¬ p 1 7 := fun t => c1280 h _x7 h5 _x23 h2 h0 t
  exact c2333 h h8 h7 h4 h3 h6 _x22
theorem c6877 (_x13 : ¬ p 1 7) (_x22 : p 3 7) (_x17 : ¬ p 2 6) (_x15 : p 2 4) (_x6 : ¬ p 0 6) (_x7 : p 0 7) (_x24 : ¬ p 4 6) (_x18 : ¬ p 2 7) (_x1 : ¬ p 0 1) (_x20 : p 3 5) (_x26 : ¬ p 5 6) : False := by
  have h0 : p 2 5 := Classical.byContradiction (fun t => c1001 h _x6 _x1 _x13 _x18 t _x26)
  have h1 : p 0 4 := Classical.byContradiction (fun t => c931 h t _x1 _x13 _x18 _x17 _x24)
  exact c1722 h _x7 h1 _x15 h0 _x20 _x22
theorem c6878 (_x15 : p 2 4) (_x7 : p 0 7) (_x18 : ¬ p 2 7) (_x1 : ¬ p 0 1) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : p 3 5 := Classical.byContradiction (fun t => c6831 h t _x23 _x27)
  have h1 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h2 : p 1 3 := Classical.byContradiction (fun t => c6874 h t _x7 _x18 _x1 _x23 _x27)
  have h3 : ¬ p 0 6 := fun t => c1430 h _x7 t h1 h2 h0 _x27
  have h4 : ¬ p 4 6 := fun t => c6860 h t _x18 _x1 _x23 _x27
  have h5 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h6 : ¬ p 2 6 := fun t => c2114 h h1 h2 h0 _x23 _x15 t
  have h7 : p 3 7 := Classical.byContradiction (fun t => c6876 h t _x15 _x7 _x18 _x1 _x23 _x27)
  have h8 : ¬ p 1 2 := fun t => c2180 h h2 t _x15 _x23 _x27 h7
  have h9 : p 4 7 := Classical.byContradiction (fun t => c915 h h3 _x1 h8 _x18 t h4)
  have h10 : p 1 7 := Classical.byContradiction (fun t => c6877 h t h7 h6 _x15 h3 _x7 h4 _x18 _x1 h0 h5)
  have h11 : ¬ p 0 4 := fun t => c1280 h _x7 t _x23 h0 h2 h10
  have h12 : ¬ p 2 5 := fun t => c2230 h h10 h2 h0 t _x15 h9
  exact c679 h h11 _x1 h8 h12 h5 h4
theorem c6879 (_x16 : ¬ p 2 5) (_x11 : p 1 5) (_x22 : p 3 7) (_x7 : p 0 7) (_x18 : ¬ p 2 7) (_x1 : ¬ p 0 1) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : p 3 5 := Classical.byContradiction (fun t => c6831 h t _x23 _x27)
  have h1 : p 1 3 := Classical.byContradiction (fun t => c6874 h t _x7 _x18 _x1 _x23 _x27)
  have h2 : ¬ p 4 6 := fun t => c6860 h t _x18 _x1 _x23 _x27
  have h3 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h4 : ¬ p 0 6 := fun t => c1430 h _x7 t h3 h1 h0 _x27
  have h5 : ¬ p 2 4 := fun t => c6878 h t _x7 _x18 _x1 _x23 _x27
  have h6 : p 1 7 := Classical.byContradiction (fun t => c929 h h4 _x1 t _x18 h5 h2)
  have h7 : ¬ p 0 4 := fun t => c1280 h _x7 t _x23 h0 h1 h6
  have h8 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h9 : p 1 4 := Classical.byContradiction (fun t => c685 h h4 _x1 t h5 _x16 h8)
  have h10 : p 4 7 := Classical.byContradiction (fun t => c1935 h h4 h7 t _x18 _x16 h8)
  have h11 : ¬ p 0 3 := fun t => c1250 h _x7 t h0 _x23 h9 h6
  have h12 : ¬ p 0 5 := fun t => c1294 h _x7 t _x23 h9 h1 _x22
  exact c5578 h _x11 _x27 h11 h0 h7 h9 h5 h12 h10 h1 h8
theorem c6880 (_x25 : p 4 7) (_x16 : p 2 5) (_x11 : p 1 5) (_x22 : p 3 7) (_x13 : p 1 7) (_x15 : ¬ p 2 4) (_x9 : p 1 3) (_x7 : p 0 7) (_x24 : ¬ p 4 6) (_x1 : ¬ p 0 1) (_x20 : p 3 5) (_x23 : p 4 5) (_x12 : p 1 6) : False := by
  have h0 : ¬ p 1 2 := fun t => c2192 h _x9 t _x16 _x23 _x25 _x22
  have h1 : ¬ p 3 6 := fun t => c2560 h _x13 _x12 t _x20 _x23 _x25
  have h2 : ¬ p 0 3 := fun t => c1230 h _x7 t _x9 _x11 _x23 _x25
  exact c127 h h2 _x1 h0 _x15 _x24 h1
theorem c6881 (_x17 : ¬ p 2 6) (_x22 : p 3 7) (_x7 : p 0 7) (_x18 : ¬ p 2 7) (_x1 : ¬ p 0 1) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : p 3 5 := Classical.byContradiction (fun t => c6831 h t _x23 _x27)
  have h1 : p 1 3 := Classical.byContradiction (fun t => c6874 h t _x7 _x18 _x1 _x23 _x27)
  have h2 : ¬ p 4 6 := fun t => c6860 h t _x18 _x1 _x23 _x27
  have h3 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h4 : ¬ p 0 6 := fun t => c1430 h _x7 t h3 h1 h0 _x27
  have h5 : ¬ p 2 4 := fun t => c6878 h t _x7 _x18 _x1 _x23 _x27
  have h6 : p 1 7 := Classical.byContradiction (fun t => c929 h h4 _x1 t _x18 h5 h2)
  have h7 : ¬ p 0 4 := fun t => c1280 h _x7 t _x23 h0 h1 h6
  have h8 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h9 : p 1 5 := Classical.byContradiction (fun t => c705 h h7 _x1 t h8 _x17 h5)
  have h10 : p 2 5 := Classical.byContradiction (fun t => c6879 h t h9 _x22 _x7 _x18 _x1 _x23 _x27)
  have h11 : ¬ p 4 7 := fun t => c6880 h t h10 h9 _x22 h6 h5 h1 _x7 h2 _x1 h0 _x23 h3
  have h12 : p 1 2 := Classical.byContradiction (fun t => c915 h h4 _x1 t _x18 h11 h2)
  have h13 : p 0 5 := Classical.byContradiction (fun t => c1937 h t h7 h11 _x18 _x17 h8)
  exact c594 h _x7 h13 h10 h12 h1 _x22
theorem c6882 (_x22 : p 3 7) (_x7 : p 0 7) (_x18 : ¬ p 2 7) (_x1 : ¬ p 0 1) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 2 4 := fun t => c6878 h t _x7 _x18 _x1 _x23 _x27
  have h1 : p 3 5 := Classical.byContradiction (fun t => c6831 h t _x23 _x27)
  have h2 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h3 : p 1 3 := Classical.byContradiction (fun t => c6874 h t _x7 _x18 _x1 _x23 _x27)
  have h4 : ¬ p 0 6 := fun t => c1430 h _x7 t h2 h3 h1 _x27
  have h5 : ¬ p 4 6 := fun t => c6860 h t _x18 _x1 _x23 _x27
  have h6 : p 2 6 := Classical.byContradiction (fun t => c6881 h t _x22 _x7 _x18 _x1 _x23 _x27)
  have h7 : ¬ p 2 5 := fun t => c2396 h h2 h3 _x22 _x27 t h6
  have h8 : p 1 5 := Classical.byContradiction (fun t => c697 h h4 _x1 t h7 h0 h5)
  exact c6879 h h7 h8 _x22 _x7 _x18 _x1 _x23 _x27
theorem c6883 (_x7 : p 0 7) (_x18 : ¬ p 2 7) (_x1 : ¬ p 0 1) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 6 := fun t => c6860 h t _x18 _x1 _x23 _x27
  have h1 : p 3 5 := Classical.byContradiction (fun t => c6831 h t _x23 _x27)
  have h2 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h3 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h4 : p 1 3 := Classical.byContradiction (fun t => c6874 h t _x7 _x18 _x1 _x23 _x27)
  have h5 : ¬ p 0 6 := fun t => c1430 h _x7 t h2 h4 h1 _x27
  have h6 : ¬ p 2 4 := fun t => c6878 h t _x7 _x18 _x1 _x23 _x27
  have h7 : p 1 7 := Classical.byContradiction (fun t => c929 h h5 _x1 t _x18 h6 h0)
  have h8 : ¬ p 0 4 := fun t => c1280 h _x7 t _x23 h1 h4 h7
  have h9 : ¬ p 3 7 := fun t => c6882 h t _x7 _x18 _x1 _x23 _x27
  have h10 : p 0 3 := Classical.byContradiction (fun t => c1791 h h5 t h9 _x18 h6 h0)
  have h11 : p 3 6 := Classical.byContradiction (fun t => c1799 h h5 h8 h6 _x18 h9 t)
  have h12 : ¬ p 0 2 := fun t => c5541 h h10 t
  have h13 : ¬ p 1 5 := fun t => c1402 h _x7 h10 h11 h2 t _x27
  exact c707 h h12 _x1 h13 h3 h0 h6
theorem c6884 (_x6 : ¬ p 0 6) (_x22 : ¬ p 3 7) (_x15 : ¬ p 2 4) (_x7 : ¬ p 0 7) (_x24 : ¬ p 4 6) (_x18 : ¬ p 2 7) (_x1 : ¬ p 0 1) (_x20 : p 3 5) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h1 : p 0 5 := Classical.byContradiction (fun t => c1951 h _x7 t h0 _x24 _x15 _x18)
  have h2 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h3 : p 2 3 := Classical.byContradiction (fun t => c1821 h _x7 _x6 _x24 _x15 t _x22)
  have h4 : p 1 7 := Classical.byContradiction (fun t => c929 h _x6 _x1 t _x18 _x15 _x24)
  have h5 : p 0 3 := Classical.byContradiction (fun t => c1791 h _x6 t _x22 _x18 _x15 _x24)
  have h6 : ¬ p 2 6 := fun t => c2414 h h4 h2 t h3 _x20 _x27
  have h7 : ¬ p 1 2 := fun t => c576 h h1 h5 h3 t h4 _x27
  have h8 : ¬ p 3 6 := fun t => c1404 h h1 h5 t h2 h4 _x27
  exact c601 h _x7 _x1 h7 h6 h8 _x22
theorem c6885 (_x22 : ¬ p 3 7) (_x15 : ¬ p 2 4) (_x9 : p 1 3) (_x18 : ¬ p 2 7) (_x1 : ¬ p 0 1) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h1 : ¬ p 0 7 := fun t => c6883 h t _x18 _x1 _x23 _x27
  have h2 : ¬ p 4 6 := fun t => c6860 h t _x18 _x1 _x23 _x27
  have h3 : p 0 5 := Classical.byContradiction (fun t => c1951 h h1 t h0 h2 _x15 _x18)
  have h4 : p 3 5 := Classical.byContradiction (fun t => c6831 h t _x23 _x27)
  have h5 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h6 : p 0 6 := Classical.byContradiction (fun t => c6884 h t _x22 _x15 h1 h2 _x18 _x1 h4 _x27)
  have h7 : ¬ p 0 4 := fun t => c1160 h h6 t _x23 h4 _x9 h5
  have h8 : ¬ p 3 4 := fun t => c1176 h h6 h3 _x23 t _x9 h5
  have h9 : p 2 5 := Classical.byContradiction (fun t => c1933 h h1 h7 h2 h0 t _x18)
  have h10 : p 1 2 := Classical.byContradiction (fun t => c245 h h1 _x1 t _x15 h8 _x22)
  have h11 : ¬ p 0 2 := fun t => c434 h h6 t h9 h4 _x9 h5
  have h12 : ¬ p 3 6 := fun t => c474 h h6 h3 h9 h10 _x9 t
  exact c1757 h h1 h11 _x15 h2 h12 _x22
theorem c6886 (_x3 : p 0 3) (_x15 : ¬ p 2 4) (_x9 : p 1 3) (_x18 : ¬ p 2 7) (_x1 : ¬ p 0 1) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 6 := fun t => c6860 h t _x18 _x1 _x23 _x27
  have h1 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h2 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h3 : ¬ p 0 7 := fun t => c6883 h t _x18 _x1 _x23 _x27
  have h4 : p 0 5 := Classical.byContradiction (fun t => c1951 h h3 t h2 h0 _x15 _x18)
  have h5 : p 3 7 := Classical.byContradiction (fun t => c6885 h t _x15 _x9 _x18 _x1 _x23 _x27)
  have h6 : ¬ p 0 6 := fun t => c1428 h t h4 _x27 h5 _x9 h1
  have h7 : p 1 7 := Classical.byContradiction (fun t => c929 h h6 _x1 t _x18 _x15 h0)
  have h8 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h9 : ¬ p 4 7 := fun t => c1234 h h4 _x3 _x9 h7 t _x23
  exact c6810 h h9 _x3 h8 h5 h0 _x1 _x9 h3 _x15 _x27
theorem c6887 (_x15 : ¬ p 2 4) (_x9 : p 1 3) (_x18 : ¬ p 2 7) (_x1 : ¬ p 0 1) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 7 := fun t => c6883 h t _x18 _x1 _x23 _x27
  have h1 : ¬ p 4 6 := fun t => c6860 h t _x18 _x1 _x23 _x27
  have h2 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h3 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h4 : p 0 5 := Classical.byContradiction (fun t => c1951 h h0 t h3 h1 _x15 _x18)
  have h5 : p 3 7 := Classical.byContradiction (fun t => c6885 h t _x15 _x9 _x18 _x1 _x23 _x27)
  have h6 : ¬ p 0 6 := fun t => c1428 h t h4 _x27 h5 _x9 h2
  have h7 : ¬ p 0 3 := fun t => c6886 h t _x15 _x9 _x18 _x1 _x23 _x27
  have h8 : p 3 6 := Classical.byContradiction (fun t => c1789 h h0 h7 t h1 _x15 _x18)
  have h9 : ¬ p 1 4 := fun t => c2528 h h2 t _x23 _x27 h5 h8
  have h10 : p 2 6 := Classical.byContradiction (fun t => c917 h h0 _x1 h9 h1 t _x18)
  have h11 : p 2 5 := Classical.byContradiction (fun t => c685 h h6 _x1 h9 _x15 t h3)
  exact c2396 h h2 _x9 h5 _x27 h11 h10
theorem c6888 (_x22 : p 3 7) (_x9 : p 1 3) (_x18 : ¬ p 2 7) (_x1 : ¬ p 0 1) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 7 := fun t => c6883 h t _x18 _x1 _x23 _x27
  have h1 : ¬ p 4 6 := fun t => c6860 h t _x18 _x1 _x23 _x27
  have h2 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h3 : p 3 5 := Classical.byContradiction (fun t => c6831 h t _x23 _x27)
  have h4 : p 2 4 := Classical.byContradiction (fun t => c6887 h t _x9 _x18 _x1 _x23 _x27)
  have h5 : ¬ p 2 6 := fun t => c2114 h h2 _x9 h3 _x23 h4 t
  have h6 : p 1 4 := Classical.byContradiction (fun t => c917 h h0 _x1 t h1 h5 _x18)
  have h7 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h8 : ¬ p 1 2 := fun t => c2180 h _x9 t h4 _x23 _x27 _x22
  have h9 : ¬ p 0 3 := fun t => c6711 h h0 _x18 t _x1 h1 _x22 h5 h4 _x23 _x27
  have h10 : ¬ p 2 5 := fun t => c2244 h h6 _x9 _x22 _x27 t h4
  have h11 : ¬ p 3 6 := fun t => c2528 h h2 h6 _x23 _x27 _x22 t
  exact c367 h h9 _x1 h8 h10 h7 h11
theorem c6889 (_x3 : ¬ p 0 3) (_x25 : ¬ p 4 7) (_x8 : p 1 2) (_x22 : ¬ p 3 7) (_x17 : ¬ p 2 6) (_x15 : p 2 4) (_x9 : p 1 3) (_x24 : ¬ p 4 6) (_x18 : ¬ p 2 7) (_x20 : p 3 5) (_x26 : ¬ p 5 6) : False := by
  have h0 : p 0 5 := Classical.byContradiction (fun t => c1987 h t _x3 _x22 _x25 _x24 _x26)
  have h1 : p 0 4 := Classical.byContradiction (fun t => c1793 h t _x3 _x22 _x18 _x17 _x24)
  exact c114 h h0 h1 _x15 _x8 _x9 _x20
theorem c6890 (_x21 : ¬ p 3 6) (_x22 : ¬ p 3 7) (_x17 : ¬ p 2 6) (_x15 : p 2 4) (_x9 : p 1 3) (_x7 : ¬ p 0 7) (_x24 : ¬ p 4 6) (_x18 : ¬ p 2 7) (_x1 : ¬ p 0 1) (_x20 : p 3 5) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h1 : p 1 5 := Classical.byContradiction (fun t => c989 h _x7 _x1 t h0 _x17 _x18)
  have h2 : p 1 2 := Classical.byContradiction (fun t => c601 h _x7 _x1 t _x17 _x21 _x22)
  have h3 : ¬ p 4 7 := fun t => c2184 h _x9 h2 _x15 t _x27 _x20
  have h4 : p 0 3 := Classical.byContradiction (fun t => c6889 h t h3 h2 _x22 _x17 _x15 _x9 _x24 _x18 _x20 h0)
  have h5 : ¬ p 0 2 := fun t => c5541 h h4 t
  have h6 : ¬ p 0 4 := fun t => c106 h t h4 _x20 h1 h2 _x15
  exact c1771 h h6 h5 _x18 _x22 _x21 _x24
theorem c6891 (_x9 : p 1 3) (_x18 : ¬ p 2 7) (_x1 : ¬ p 0 1) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 7 := fun t => c6883 h t _x18 _x1 _x23 _x27
  have h1 : ¬ p 4 6 := fun t => c6860 h t _x18 _x1 _x23 _x27
  have h2 : p 3 5 := Classical.byContradiction (fun t => c6831 h t _x23 _x27)
  have h3 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h4 : p 2 4 := Classical.byContradiction (fun t => c6887 h t _x9 _x18 _x1 _x23 _x27)
  have h5 : ¬ p 2 6 := fun t => c2114 h h3 _x9 h2 _x23 h4 t
  have h6 : p 1 4 := Classical.byContradiction (fun t => c917 h h0 _x1 t h1 h5 _x18)
  have h7 : ¬ p 3 7 := fun t => c6888 h t _x9 _x18 _x1 _x23 _x27
  have h8 : p 3 6 := Classical.byContradiction (fun t => c6890 h t h7 h5 h4 _x9 h0 h1 _x18 _x1 h2 _x27)
  have h9 : ¬ p 1 2 := fun t => c2058 h h3 t h4 _x23 h2 h8
  have h10 : ¬ p 4 7 := fun t => c2540 h h3 h6 t _x27 h2 h8
  exact c913 h h0 _x1 h9 h5 h1 h10
theorem c6892 (_x17 : ¬ p 2 6) (_x8 : ¬ p 1 2) (_x21 : p 3 6) (_x7 : ¬ p 0 7) (_x24 : ¬ p 4 6) (_x18 : ¬ p 2 7) (_x1 : ¬ p 0 1) (_x20 : p 3 5) (_x27 : p 5 7) : False := by
  have h0 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h1 : p 1 4 := Classical.byContradiction (fun t => c917 h _x7 _x1 t _x24 _x17 _x18)
  have h2 : p 4 7 := Classical.byContradiction (fun t => c913 h _x7 _x1 _x8 _x17 _x24 t)
  exact c2540 h h0 h1 h2 _x27 _x20 _x21
theorem c6893 (_x21 : p 3 6) (_x22 : ¬ p 3 7) (_x15 : p 2 4) (_x18 : ¬ p 2 7) (_x1 : ¬ p 0 1) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 1 3 := fun t => c6891 h t _x18 _x1 _x23 _x27
  have h1 : ¬ p 0 7 := fun t => c6883 h t _x18 _x1 _x23 _x27
  have h2 : ¬ p 4 6 := fun t => c6860 h t _x18 _x1 _x23 _x27
  have h3 : p 3 5 := Classical.byContradiction (fun t => c6831 h t _x23 _x27)
  have h4 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h5 : ¬ p 1 2 := fun t => c2058 h h4 t _x15 _x23 h3 _x21
  have h6 : p 2 6 := Classical.byContradiction (fun t => c6892 h t h5 _x21 h1 h2 _x18 _x1 h3 _x27)
  have h7 : p 0 2 := Classical.byContradiction (fun t => c6843 h _x21 h6 t _x15 h0 h1 _x18 _x23 _x27)
  have h8 : ¬ p 4 7 := fun t => c2612 h h6 _x15 t _x27 h3 _x21
  have h9 : ¬ p 0 6 := fun t => c1530 h t h7 _x15 _x23 h3 _x21
  exact c1299 h h9 _x1 h0 _x22 h8 h2
theorem c6894 (_x22 : ¬ p 3 7) (_x15 : p 2 4) (_x18 : ¬ p 2 7) (_x1 : ¬ p 0 1) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 1 3 := fun t => c6891 h t _x18 _x1 _x23 _x27
  have h1 : ¬ p 0 7 := fun t => c6883 h t _x18 _x1 _x23 _x27
  have h2 : ¬ p 4 6 := fun t => c6860 h t _x18 _x1 _x23 _x27
  have h3 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h4 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h5 : ¬ p 3 6 := fun t => c6893 h t _x22 _x15 _x18 _x1 _x23 _x27
  have h6 : p 4 7 := Classical.byContradiction (fun t => c1297 h h1 _x1 h0 h5 h2 t)
  have h7 : p 2 6 := Classical.byContradiction (fun t => c605 h h1 _x1 h0 h5 t _x18)
  have h8 : p 1 5 := Classical.byContradiction (fun t => c1373 h h1 _x1 t h4 h5 _x22)
  exact c2484 h h3 h8 _x27 h6 _x15 h7
theorem c6895 (_x21 : ¬ p 3 6) (_x15 : p 2 4) (_x18 : ¬ p 2 7) (_x1 : ¬ p 0 1) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : p 3 7 := Classical.byContradiction (fun t => c6894 h t _x15 _x18 _x1 _x23 _x27)
  have h1 : ¬ p 1 3 := fun t => c6891 h t _x18 _x1 _x23 _x27
  have h2 : ¬ p 0 7 := fun t => c6883 h t _x18 _x1 _x23 _x27
  have h3 : ¬ p 4 6 := fun t => c6860 h t _x18 _x1 _x23 _x27
  have h4 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h5 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h6 : p 4 7 := Classical.byContradiction (fun t => c1297 h h2 _x1 h1 _x21 h3 t)
  have h7 : p 2 6 := Classical.byContradiction (fun t => c605 h h2 _x1 h1 _x21 t _x18)
  have h8 : ¬ p 1 5 := fun t => c2484 h h4 t _x27 h6 _x15 h7
  have h9 : ¬ p 1 7 := fun t => c2486 h t h4 h7 _x15 _x23 _x27
  have h10 : p 0 4 := Classical.byContradiction (fun t => c1477 h h2 t h3 h5 h8 h9)
  have h11 : p 0 3 := Classical.byContradiction (fun t => c1405 h h2 t _x21 h5 h8 h9)
  have h12 : p 2 5 := Classical.byContradiction (fun t => c2389 h h9 h1 _x21 h5 t _x18)
  exact c1716 h h10 h11 h0 _x27 h12 _x15
theorem c6896 (_x15 : p 2 4) (_x18 : ¬ p 2 7) (_x1 : ¬ p 0 1) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 7 := fun t => c6883 h t _x18 _x1 _x23 _x27
  have h1 : ¬ p 4 6 := fun t => c6860 h t _x18 _x1 _x23 _x27
  have h2 : p 3 5 := Classical.byContradiction (fun t => c6831 h t _x23 _x27)
  have h3 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h4 : p 3 7 := Classical.byContradiction (fun t => c6894 h t _x15 _x18 _x1 _x23 _x27)
  have h5 : p 3 6 := Classical.byContradiction (fun t => c6895 h t _x15 _x18 _x1 _x23 _x27)
  have h6 : ¬ p 1 2 := fun t => c2058 h h3 t _x15 _x23 h2 h5
  have h7 : ¬ p 2 6 := fun t => c2600 h t _x15 _x23 _x27 h4 h5
  exact c6892 h h7 h6 h5 h0 h1 _x18 _x1 h2 _x27
theorem c6897 (_x13 : ¬ p 1 7) (_x18 : ¬ p 2 7) (_x1 : ¬ p 0 1) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 1 3 := fun t => c6891 h t _x18 _x1 _x23 _x27
  have h1 : ¬ p 0 7 := fun t => c6883 h t _x18 _x1 _x23 _x27
  have h2 : ¬ p 2 4 := fun t => c6896 h t _x18 _x1 _x23 _x27
  have h3 : p 3 4 := Classical.byContradiction (fun t => c257 h h1 _x1 h0 t h2 _x18)
  have h4 : ¬ p 4 6 := fun t => c6860 h t _x18 _x1 _x23 _x27
  have h5 : p 3 5 := Classical.byContradiction (fun t => c6831 h t _x23 _x27)
  have h6 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h7 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h8 : p 0 6 := Classical.byContradiction (fun t => c929 h t _x1 _x13 _x18 h2 h4)
  have h9 : p 1 5 := Classical.byContradiction (fun t => c2479 h _x13 t h7 h4 h2 _x18)
  have h10 : ¬ p 0 4 := fun t => c1154 h h8 t h3 h5 h9 h6
  have h11 : ¬ p 0 3 := fun t => c1122 h h8 t h3 _x23 h9 h6
  exact c331 h h10 h11 h0 _x13 _x18 h2
theorem c6898 (_x18 : ¬ p 2 7) (_x1 : ¬ p 0 1) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h1 : ¬ p 4 6 := fun t => c6860 h t _x18 _x1 _x23 _x27
  have h2 : ¬ p 0 7 := fun t => c6883 h t _x18 _x1 _x23 _x27
  have h3 : ¬ p 1 3 := fun t => c6891 h t _x18 _x1 _x23 _x27
  have h4 : ¬ p 2 4 := fun t => c6896 h t _x18 _x1 _x23 _x27
  have h5 : p 3 4 := Classical.byContradiction (fun t => c257 h h2 _x1 h3 t h4 _x18)
  have h6 : p 1 7 := Classical.byContradiction (fun t => c6897 h t _x18 _x1 _x23 _x27)
  have h7 : ¬ p 3 6 := fun t => c2558 h h6 h0 t h5 _x23 _x27
  have h8 : p 0 2 := Classical.byContradiction (fun t => c143 h t _x1 h3 h7 h1 h4)
  have h9 : p 0 3 := Classical.byContradiction (fun t => c1789 h h2 t h7 h1 h4 _x18)
  exact c5541 h h9 h8
theorem c6899 (_x13 : p 1 7) (_x9 : ¬ p 1 3) (_x21 : ¬ p 3 6) (_x24 : ¬ p 4 6) (_x15 : ¬ p 2 4) (_x1 : ¬ p 0 1) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : p 0 2 := Classical.byContradiction (fun t => c143 h t _x1 _x9 _x21 _x24 _x15)
  have h1 : ¬ p 0 3 := fun t => c5541 h t h0
  have h2 : p 1 2 := Classical.byContradiction (fun t => c127 h h1 _x1 t _x15 _x24 _x21)
  have h3 : p 2 7 := Classical.byContradiction (fun t => c6898 h t _x1 _x23 _x27)
  have h4 : p 3 5 := Classical.byContradiction (fun t => c6831 h t _x23 _x27)
  have h5 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h6 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h7 : ¬ p 0 4 := fun t => c852 h t h0 h2 _x13 _x27 _x23
  have h8 : p 1 5 := Classical.byContradiction (fun t => c1111 h h7 h1 _x9 t h6 _x24)
  have h9 : p 2 6 := Classical.byContradiction (fun t => c141 h h7 _x1 _x9 _x21 t _x15)
  have h10 : ¬ p 0 6 := fun t => c1028 h t h0 h3 _x27 h8 h5
  have h11 : ¬ p 0 7 := fun t => c1018 h t h0 h9 h5 h8 _x27
  have h12 : ¬ p 3 7 := fun t => c2404 h h5 h8 h4 t h3 h9
  have h13 : ¬ p 2 3 := fun t => c2414 h _x13 h5 h9 t h4 _x27
  exact c1821 h h11 h10 _x24 _x15 h13 h12
theorem c6900 (_x7 : ¬ p 0 7) (_x25 : p 4 7) (_x13 : ¬ p 1 7) (_x8 : p 1 2) (_x2 : p 0 2) (_x9 : ¬ p 1 3) (_x21 : ¬ p 3 6) (_x24 : ¬ p 4 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 3 := fun t => c5541 h t _x2
  have h1 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h2 : p 0 4 := Classical.byContradiction (fun t => c1351 h _x7 t _x24 _x21 _x9 _x13)
  have h3 : p 1 5 := Classical.byContradiction (fun t => c1405 h _x7 h0 _x21 h1 t _x13)
  exact c848 h h2 _x2 _x8 h3 _x27 _x25
theorem c6901 (_x9 : ¬ p 1 3) (_x21 : ¬ p 3 6) (_x24 : ¬ p 4 6) (_x15 : ¬ p 2 4) (_x1 : ¬ p 0 1) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : p 3 5 := Classical.byContradiction (fun t => c6831 h t _x23 _x27)
  have h1 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h2 : p 0 2 := Classical.byContradiction (fun t => c143 h t _x1 _x9 _x21 _x24 _x15)
  have h3 : ¬ p 0 3 := fun t => c5541 h t h2
  have h4 : p 1 2 := Classical.byContradiction (fun t => c127 h h3 _x1 t _x15 _x24 _x21)
  have h5 : ¬ p 1 7 := fun t => c6899 h t _x9 _x21 _x24 _x15 _x1 _x23 _x27
  have h6 : p 4 7 := Classical.byContradiction (fun t => c1319 h h3 _x1 h5 t _x24 _x21)
  have h7 : p 0 7 := Classical.byContradiction (fun t => c6900 h t h6 h5 h4 h2 _x9 _x21 _x24 _x27)
  have h8 : ¬ p 1 4 := fun t => c842 h h7 h2 h4 t _x23 _x27
  have h9 : ¬ p 1 5 := fun t => c846 h h7 h2 h4 t _x23 h6
  have h10 : ¬ p 2 3 := fun t => c1638 h h7 h2 t h0 _x23 h6
  exact c2127 h h9 h8 _x15 h10 _x21 h1
theorem c6902 (_x3 : ¬ p 0 3) (_x21 : ¬ p 3 6) (_x24 : ¬ p 4 6) (_x15 : ¬ p 2 4) (_x1 : ¬ p 0 1) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : p 3 5 := Classical.byContradiction (fun t => c6831 h t _x23 _x27)
  have h1 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h2 : p 2 7 := Classical.byContradiction (fun t => c6898 h t _x1 _x23 _x27)
  have h3 : p 1 3 := Classical.byContradiction (fun t => c6901 h t _x21 _x24 _x15 _x1 _x23 _x27)
  have h4 : ¬ p 2 6 := fun t => c2384 h h1 h3 h0 _x27 h2 t
  have h5 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h6 : p 1 2 := Classical.byContradiction (fun t => c127 h _x3 _x1 t _x15 _x24 _x21)
  have h7 : p 1 4 := Classical.byContradiction (fun t => c147 h _x3 _x1 t _x15 h4 _x21)
  have h8 : ¬ p 4 7 := fun t => c2204 h h3 h6 h2 t _x23 h0
  have h9 : ¬ p 3 7 := fun t => c2200 h h7 h6 h2 t h0 _x23
  have h10 : p 2 5 := Classical.byContradiction (fun t => c2609 h t _x15 h8 h9 _x21 h5)
  have h11 : p 0 2 := Classical.byContradiction (fun t => c1767 h _x3 t h4 _x24 h8 h9)
  have h12 : p 0 6 := Classical.byContradiction (fun t => c1795 h t _x3 h9 h8 _x15 h4)
  exact c434 h h12 h11 h10 h0 h3 h1
theorem c6903 (_x8 : p 1 2) (_x11 : p 1 5) (_x3 : p 0 3) (_x9 : p 1 3) (_x15 : ¬ p 2 4) (_x18 : p 2 7) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : p 3 5 := Classical.byContradiction (fun t => c6831 h t _x23 _x27)
  have h1 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h2 : ¬ p 2 6 := fun t => c2384 h h1 _x9 h0 _x27 _x18 t
  have h3 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h4 : ¬ p 4 7 := fun t => c2204 h _x9 _x8 _x18 t _x23 h0
  have h5 : ¬ p 0 5 := fun t => c568 h t _x3 _x9 _x8 _x18 _x27
  have h6 : ¬ p 0 7 := fun t => c582 h t _x3 h0 _x11 _x8 _x18
  exact c1949 h h6 h5 h3 h2 _x15 h4
theorem c6904 (_x25 : ¬ p 4 7) (_x8 : ¬ p 1 2) (_x11 : p 1 5) (_x3 : p 0 3) (_x17 : ¬ p 2 6) (_x9 : p 1 3) (_x24 : ¬ p 4 6) (_x18 : p 2 7) (_x1 : ¬ p 0 1) (_x20 : p 3 5) (_x23 : p 4 5) (_x26 : ¬ p 5 6) : False := by
  have h0 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h1 : p 0 7 := Classical.byContradiction (fun t => c913 h t _x1 _x8 _x17 _x24 _x25)
  have h2 : p 1 7 := Classical.byContradiction (fun t => c935 h h0 _x1 t _x25 _x24 _x17)
  have h3 : ¬ p 0 4 := fun t => c1280 h h1 t _x23 _x20 _x9 h2
  have h4 : ¬ p 2 5 := fun t => c570 h h1 _x3 _x9 _x11 t _x18
  exact c679 h h3 _x1 _x8 h4 _x26 _x24
theorem c6905 (_x21 : ¬ p 3 6) (_x24 : ¬ p 4 6) (_x15 : ¬ p 2 4) (_x1 : ¬ p 0 1) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : p 2 7 := Classical.byContradiction (fun t => c6898 h t _x1 _x23 _x27)
  have h1 : p 3 5 := Classical.byContradiction (fun t => c6831 h t _x23 _x27)
  have h2 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h3 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h4 : p 1 3 := Classical.byContradiction (fun t => c6901 h t _x21 _x24 _x15 _x1 _x23 _x27)
  have h5 : ¬ p 2 6 := fun t => c2384 h h2 h4 h1 _x27 h0 t
  have h6 : p 0 3 := Classical.byContradiction (fun t => c6902 h t _x21 _x24 _x15 _x1 _x23 _x27)
  have h7 : ¬ p 0 2 := fun t => c5541 h h6 t
  have h8 : p 1 5 := Classical.byContradiction (fun t => c707 h h7 _x1 t h3 _x24 _x15)
  have h9 : ¬ p 1 2 := fun t => c6903 h t h8 h6 h4 _x15 h0 _x23 _x27
  have h10 : p 0 5 := Classical.byContradiction (fun t => c675 h t _x1 h9 _x15 _x24 h3)
  have h11 : p 4 7 := Classical.byContradiction (fun t => c6904 h t h9 h8 h6 h5 h4 _x24 h0 _x1 h1 _x23 h3)
  have h12 : ¬ p 1 7 := fun t => c1234 h h10 h6 h4 t h11 _x23
  have h13 : ¬ p 0 7 := fun t => c1230 h t h6 h4 h8 _x23 h11
  have h14 : ¬ p 0 4 := fun t => c1232 h t h6 h4 h8 _x27 h11
  exact c967 h h13 h14 _x24 h5 h9 h12
theorem c6906 (_x3 : p 0 3) (_x17 : ¬ p 2 6) (_x24 : ¬ p 4 6) (_x15 : ¬ p 2 4) (_x1 : ¬ p 0 1) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h1 : p 2 7 := Classical.byContradiction (fun t => c6898 h t _x1 _x23 _x27)
  have h2 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h3 : p 3 5 := Classical.byContradiction (fun t => c6831 h t _x23 _x27)
  have h4 : p 3 6 := Classical.byContradiction (fun t => c6905 h t _x24 _x15 _x1 _x23 _x27)
  have h5 : ¬ p 1 2 := fun t => c2374 h h2 t h1 _x27 h3 h4
  have h6 : p 0 5 := Classical.byContradiction (fun t => c675 h t _x1 h5 _x15 _x24 h0)
  have h7 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h8 : ¬ p 1 7 := fun t => c1404 h h6 _x3 h4 h2 t _x27
  have h9 : ¬ p 1 4 := fun t => c1134 h h6 _x3 h4 h2 t _x23
  have h10 : p 1 5 := Classical.byContradiction (fun t => c707 h h7 _x1 t h0 _x24 _x15)
  have h11 : p 0 7 := Classical.byContradiction (fun t => c949 h t h7 _x17 _x24 h9 h8)
  exact c1402 h h11 _x3 h4 h2 h10 _x27
theorem c6907 (_x9 : p 1 3) (_x24 : ¬ p 4 6) (_x15 : ¬ p 2 4) (_x1 : ¬ p 0 1) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h1 : p 2 7 := Classical.byContradiction (fun t => c6898 h t _x1 _x23 _x27)
  have h2 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h3 : p 3 5 := Classical.byContradiction (fun t => c6831 h t _x23 _x27)
  have h4 : p 3 6 := Classical.byContradiction (fun t => c6905 h t _x24 _x15 _x1 _x23 _x27)
  have h5 : ¬ p 1 2 := fun t => c2374 h h2 t h1 _x27 h3 h4
  have h6 : p 0 5 := Classical.byContradiction (fun t => c675 h t _x1 h5 _x15 _x24 h0)
  have h7 : ¬ p 2 6 := fun t => c2384 h h2 _x9 h3 _x27 h1 t
  have h8 : ¬ p 0 3 := fun t => c6906 h t h7 _x24 _x15 _x1 _x23 _x27
  have h9 : p 3 4 := Classical.byContradiction (fun t => c131 h h8 _x1 h5 h7 _x24 t)
  have h10 : ¬ p 0 6 := fun t => c1176 h t h6 _x23 h9 _x9 h2
  have h11 : ¬ p 1 7 := fun t => c2558 h t h2 h4 h9 _x23 _x27
  have h12 : p 3 7 := Classical.byContradiction (fun t => c657 h h10 h8 t h11 h5 h7)
  have h13 : p 0 7 := Classical.byContradiction (fun t => c983 h t h10 _x24 _x15 h5 h11)
  have h14 : ¬ p 1 4 := fun t => c1294 h h13 h6 _x23 t _x9 h12
  have h15 : ¬ p 2 3 := fun t => c1752 h h13 h6 _x23 h9 t h1
  exact c153 h h8 _x1 h14 _x24 h7 h15
theorem c6908 (_x17 : ¬ p 2 6) (_x2 : ¬ p 0 2) (_x3 : ¬ p 0 3) (_x9 : ¬ p 1 3) (_x5 : p 0 5) (_x8 : ¬ p 1 2) (_x21 : p 3 6) (_x24 : ¬ p 4 6) (_x20 : p 3 5) (_x12 : p 1 6) : False := by
  have h0 : p 0 4 := Classical.byContradiction (fun t => c207 h t _x3 _x9 _x8 _x17 _x24)
  have h1 : p 1 4 := Classical.byContradiction (fun t => c203 h _x3 _x2 _x17 _x24 t _x9)
  exact c1148 h _x5 h0 h1 _x12 _x21 _x20
theorem c6909 (_x3 : ¬ p 0 3) (_x24 : ¬ p 4 6) (_x15 : ¬ p 2 4) (_x1 : ¬ p 0 1) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 1 3 := fun t => c6907 h t _x24 _x15 _x1 _x23 _x27
  have h1 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h2 : p 2 7 := Classical.byContradiction (fun t => c6898 h t _x1 _x23 _x27)
  have h3 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h4 : p 3 5 := Classical.byContradiction (fun t => c6831 h t _x23 _x27)
  have h5 : p 3 6 := Classical.byContradiction (fun t => c6905 h t _x24 _x15 _x1 _x23 _x27)
  have h6 : ¬ p 1 2 := fun t => c2374 h h3 t h2 _x27 h4 h5
  have h7 : p 0 5 := Classical.byContradiction (fun t => c675 h t _x1 h6 _x15 _x24 h1)
  have h8 : p 0 6 := Classical.byContradiction (fun t => c205 h t _x3 h0 h6 _x15 _x24)
  have h9 : ¬ p 0 2 := fun t => c1846 h h8 t h2 _x27 h4 h5
  have h10 : p 1 5 := Classical.byContradiction (fun t => c707 h h9 _x1 t h1 _x24 _x15)
  have h11 : p 2 6 := Classical.byContradiction (fun t => c6908 h t h9 _x3 h0 h7 h6 h5 _x24 h4 h3)
  have h12 : ¬ p 3 7 := fun t => c2404 h h3 h10 h4 t h2 h11
  have h13 : ¬ p 4 7 := fun t => c2476 h h3 h10 _x23 t h2 h11
  exact c247 h _x3 _x1 h6 _x15 h13 h12
theorem c6910 (_x24 : ¬ p 4 6) (_x15 : ¬ p 2 4) (_x1 : ¬ p 0 1) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : p 2 7 := Classical.byContradiction (fun t => c6898 h t _x1 _x23 _x27)
  have h1 : p 3 5 := Classical.byContradiction (fun t => c6831 h t _x23 _x27)
  have h2 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h3 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h4 : p 3 6 := Classical.byContradiction (fun t => c6905 h t _x24 _x15 _x1 _x23 _x27)
  have h5 : ¬ p 1 2 := fun t => c2374 h h2 t h0 _x27 h1 h4
  have h6 : p 0 5 := Classical.byContradiction (fun t => c675 h t _x1 h5 _x15 _x24 h3)
  have h7 : p 0 3 := Classical.byContradiction (fun t => c6909 h t _x24 _x15 _x1 _x23 _x27)
  have h8 : ¬ p 2 6 := fun t => c1860 h h6 h7 h4 t h0 _x27
  exact c6906 h h7 h8 _x24 _x15 _x1 _x23 _x27
theorem c6911 (_x5 : p 0 5) (_x3 : p 0 3) (_x21 : p 3 6) (_x15 : ¬ p 2 4) (_x1 : ¬ p 0 1) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : p 4 6 := Classical.byContradiction (fun t => c6910 h t _x15 _x1 _x23 _x27)
  have h1 : ¬ p 0 7 := fun t => c1978 h t _x3 _x21 h0 _x23 _x27
  have h2 : p 2 7 := Classical.byContradiction (fun t => c6898 h t _x1 _x23 _x27)
  have h3 : ¬ p 2 3 := fun t => c2578 h h2 t _x21 h0 _x23 _x27
  have h4 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h5 : ¬ p 1 3 := fun t => c1114 h _x5 _x3 t h4 h0 _x23
  have h6 : ¬ p 4 7 := fun t => c1980 h _x5 _x3 _x21 h0 t _x27
  exact c253 h h1 _x1 h5 h3 _x15 h6
theorem c6912 (_x17 : ¬ p 2 6) (_x5 : ¬ p 0 5) (_x7 : ¬ p 0 7) (_x21 : p 3 6) (_x8 : ¬ p 1 2) (_x24 : p 4 6) (_x15 : ¬ p 2 4) (_x1 : ¬ p 0 1) (_x20 : p 3 5) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h1 : p 1 4 := Classical.byContradiction (fun t => c687 h _x5 _x1 t _x15 _x17 h0)
  have h2 : p 1 7 := Classical.byContradiction (fun t => c1039 h _x7 _x5 h0 _x17 _x8 t)
  exact c2530 h h2 h1 _x24 _x21 _x20 _x27
theorem c6913 (_x3 : p 0 3) (_x21 : p 3 6) (_x15 : ¬ p 2 4) (_x1 : ¬ p 0 1) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : p 2 7 := Classical.byContradiction (fun t => c6898 h t _x1 _x23 _x27)
  have h1 : p 4 6 := Classical.byContradiction (fun t => c6910 h t _x15 _x1 _x23 _x27)
  have h2 : ¬ p 2 3 := fun t => c2578 h h0 t _x21 h1 _x23 _x27
  have h3 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h4 : ¬ p 1 2 := fun t => c2446 h h3 t h0 _x27 _x23 h1
  have h5 : p 3 5 := Classical.byContradiction (fun t => c6831 h t _x23 _x27)
  have h6 : ¬ p 0 7 := fun t => c1978 h t _x3 _x21 h1 _x23 _x27
  have h7 : ¬ p 0 5 := fun t => c6911 h t _x3 _x21 _x15 _x1 _x23 _x27
  have h8 : p 2 6 := Classical.byContradiction (fun t => c6912 h t h7 h6 _x21 h4 h1 _x15 _x1 h5 _x27)
  have h9 : ¬ p 3 7 := fun t => c2636 h h0 h8 h1 _x23 h5 t
  have h10 : ¬ p 1 4 := fun t => c2456 h h3 t _x23 _x27 h0 h8
  exact c265 h h6 _x1 h10 _x15 h2 h9
theorem c6914 (_x17 : p 2 6) (_x3 : ¬ p 0 3) (_x21 : p 3 6) (_x8 : ¬ p 1 2) (_x24 : p 4 6) (_x15 : ¬ p 2 4) (_x18 : p 2 7) (_x1 : ¬ p 0 1) (_x20 : p 3 5) (_x23 : p 4 5) : False := by
  have h0 : ¬ p 3 7 := fun t => c2636 h _x18 _x17 _x24 _x23 _x20 t
  have h1 : ¬ p 4 7 := fun t => c2632 h _x18 _x17 _x21 _x20 _x23 t
  exact c247 h _x3 _x1 _x8 _x15 h1 h0
theorem c6915 (_x5 : ¬ p 0 5) (_x11 : p 1 5) (_x17 : ¬ p 2 6) (_x3 : ¬ p 0 3) (_x21 : p 3 6) (_x8 : ¬ p 1 2) (_x24 : p 4 6) (_x15 : ¬ p 2 4) (_x1 : ¬ p 0 1) (_x20 : p 3 5) (_x27 : p 5 7) : False := by
  have h0 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h1 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h2 : p 0 7 := Classical.byContradiction (fun t => c6912 h _x17 _x5 t _x21 _x8 _x24 _x15 _x1 _x20 _x27)
  have h3 : p 1 4 := Classical.byContradiction (fun t => c687 h _x5 _x1 t _x15 _x17 h1)
  have h4 : p 1 3 := Classical.byContradiction (fun t => c447 h _x5 _x3 t _x8 _x17 h1)
  have h5 : ¬ p 0 6 := fun t => c1430 h h2 t h0 h4 _x20 _x27
  have h6 : ¬ p 3 7 := fun t => c2532 h _x11 h3 _x24 _x21 t _x27
  have h7 : ¬ p 1 7 := fun t => c2530 h t h3 _x24 _x21 _x20 _x27
  exact c657 h h5 _x3 h6 h7 _x8 _x17
theorem c6916 (_x7 : p 0 7) (_x5 : p 0 5) (_x11 : p 1 5) (_x14 : ¬ p 2 3) (_x21 : p 3 6) (_x24 : p 4 6) (_x15 : ¬ p 2 4) (_x1 : ¬ p 0 1) (_x20 : p 3 5) (_x27 : p 5 7) : False := by
  have h0 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h1 : ¬ p 1 7 := fun t => c1418 h _x7 _x5 _x20 _x21 h0 t
  have h2 : ¬ p 3 7 := fun t => c1414 h _x7 _x5 _x11 h0 _x21 t
  have h3 : ¬ p 0 4 := fun t => c2002 h _x7 t _x24 _x21 _x20 _x27
  exact c281 h h3 _x1 h1 h2 _x14 _x15
theorem c6917 (_x22 : ¬ p 3 7) (_x7 : ¬ p 0 7) (_x11 : p 1 5) (_x3 : ¬ p 0 3) (_x21 : p 3 6) (_x8 : ¬ p 1 2) (_x15 : ¬ p 2 4) (_x1 : ¬ p 0 1) (_x27 : p 5 7) : False := by
  have h0 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h1 : p 4 7 := Classical.byContradiction (fun t => c247 h _x3 _x1 _x8 _x15 t _x22)
  have h2 : p 3 4 := Classical.byContradiction (fun t => c245 h _x7 _x1 _x8 _x15 t _x22)
  exact c2556 h h0 _x11 _x27 h1 h2 _x21
theorem c6918 (_x21 : p 3 6) (_x15 : ¬ p 2 4) (_x1 : ¬ p 0 1) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : p 2 7 := Classical.byContradiction (fun t => c6898 h t _x1 _x23 _x27)
  have h1 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h2 : p 4 6 := Classical.byContradiction (fun t => c6910 h t _x15 _x1 _x23 _x27)
  have h3 : ¬ p 1 2 := fun t => c2446 h h1 t h0 _x27 _x23 h2
  have h4 : p 3 5 := Classical.byContradiction (fun t => c6831 h t _x23 _x27)
  have h5 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h6 : ¬ p 2 3 := fun t => c2578 h h0 t _x21 h2 _x23 _x27
  have h7 : ¬ p 0 3 := fun t => c6913 h t _x21 _x15 _x1 _x23 _x27
  have h8 : ¬ p 2 6 := fun t => c6914 h t h7 _x21 h3 h2 _x15 h0 _x1 h4 _x23
  have h9 : p 1 5 := Classical.byContradiction (fun t => c393 h h7 _x1 t h5 h8 h6)
  have h10 : p 0 5 := Classical.byContradiction (fun t => c6915 h t h9 h8 h7 _x21 h3 h2 _x15 _x1 h4 _x27)
  have h11 : ¬ p 0 7 := fun t => c6916 h t h10 h9 h6 _x21 h2 _x15 _x1 h4 _x27
  have h12 : p 3 7 := Classical.byContradiction (fun t => c6917 h t h11 h9 h7 _x21 h3 _x15 _x1 _x27)
  have h13 : ¬ p 1 3 := fun t => c2518 h h1 t h12 _x27 _x23 h2
  have h14 : ¬ p 4 7 := fun t => c2548 h h1 h9 _x23 t h12 _x21
  exact c253 h h11 _x1 h13 h6 _x15 h14
theorem c6919 (_x7 : ¬ p 0 7) (_x13 : ¬ p 1 7) (_x3 : ¬ p 0 3) (_x21 : ¬ p 3 6) (_x8 : ¬ p 1 2) (_x24 : p 4 6) (_x15 : ¬ p 2 4) (_x18 : p 2 7) (_x20 : p 3 5) (_x27 : p 5 7) : False := by
  have h0 : p 2 6 := Classical.byContradiction (fun t => c655 h _x7 _x3 _x21 t _x8 _x13)
  have h1 : p 3 4 := Classical.byContradiction (fun t => c343 h _x7 _x3 t _x15 _x8 _x13)
  exact c2634 h _x18 h0 _x24 h1 _x20 _x27
theorem c6920 (_x5 : p 0 5) (_x3 : ¬ p 0 3) (_x15 : ¬ p 2 4) (_x1 : ¬ p 0 1) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : p 2 7 := Classical.byContradiction (fun t => c6898 h t _x1 _x23 _x27)
  have h1 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h2 : p 4 6 := Classical.byContradiction (fun t => c6910 h t _x15 _x1 _x23 _x27)
  have h3 : ¬ p 1 2 := fun t => c2446 h h1 t h0 _x27 _x23 h2
  have h4 : ¬ p 3 6 := fun t => c6918 h t _x15 _x1 _x23 _x27
  have h5 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h6 : p 2 5 := Classical.byContradiction (fun t => c367 h _x3 _x1 h3 t h5 h4)
  have h7 : p 3 5 := Classical.byContradiction (fun t => c6831 h t _x23 _x27)
  have h8 : ¬ p 1 7 := fun t => c2492 h t h1 h2 _x23 h6 h0
  have h9 : p 0 7 := Classical.byContradiction (fun t => c6919 h t h8 _x3 h4 h3 h2 _x15 h0 h7 _x27)
  have h10 : ¬ p 0 6 := fun t => c1964 h h9 t h2 _x23 h6 h0
  have h11 : p 3 4 := Classical.byContradiction (fun t => c125 h h10 _x1 h3 _x15 t h4)
  have h12 : ¬ p 2 6 := fun t => c1946 h h9 _x5 _x23 h2 t h0
  have h13 : p 3 7 := Classical.byContradiction (fun t => c657 h h10 _x3 t h8 h3 h12)
  have h14 : ¬ p 1 3 := fun t => c2518 h h1 t h13 _x27 _x23 h2
  have h15 : ¬ p 0 4 := fun t => c1732 h _x5 t h11 h13 h0 h6
  exact c141 h h15 _x1 h14 h4 h12 _x15
theorem c6921 (_x3 : ¬ p 0 3) (_x15 : ¬ p 2 4) (_x1 : ¬ p 0 1) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 3 6 := fun t => c6918 h t _x15 _x1 _x23 _x27
  have h1 : p 2 7 := Classical.byContradiction (fun t => c6898 h t _x1 _x23 _x27)
  have h2 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h3 : p 4 6 := Classical.byContradiction (fun t => c6910 h t _x15 _x1 _x23 _x27)
  have h4 : ¬ p 1 2 := fun t => c2446 h h2 t h1 _x27 _x23 h3
  have h5 : p 3 5 := Classical.byContradiction (fun t => c6831 h t _x23 _x27)
  have h6 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h7 : p 2 5 := Classical.byContradiction (fun t => c367 h _x3 _x1 h4 t h6 h0)
  have h8 : ¬ p 1 7 := fun t => c2492 h t h2 h3 _x23 h7 h1
  have h9 : p 0 7 := Classical.byContradiction (fun t => c6919 h t h8 _x3 h0 h4 h3 _x15 h1 h5 _x27)
  have h10 : ¬ p 0 6 := fun t => c1964 h h9 t h3 _x23 h7 h1
  have h11 : p 3 4 := Classical.byContradiction (fun t => c125 h h10 _x1 h4 _x15 t h0)
  have h12 : ¬ p 0 5 := fun t => c6920 h t _x3 _x15 _x1 _x23 _x27
  have h13 : ¬ p 2 6 := fun t => c2634 h h1 t h3 h11 h5 _x27
  have h14 : ¬ p 0 4 := fun t => c1730 h h9 t h11 h5 h7 h1
  have h15 : p 1 5 := Classical.byContradiction (fun t => c467 h h12 _x3 h0 h13 h4 t)
  have h16 : p 1 4 := Classical.byContradiction (fun t => c687 h h12 _x1 t _x15 h13 h6)
  have h17 : p 1 3 := Classical.byContradiction (fun t => c447 h h12 _x3 t h4 h13 h6)
  have h18 : p 4 7 := Classical.byContradiction (fun t => c933 h h10 _x1 h8 t _x15 h13)
  exact c5578 h h15 _x27 _x3 h5 h14 h16 _x15 h12 h18 h17 h6
theorem c6922 (_x19 : p 3 4) (_x7 : p 0 7) (_x15 : ¬ p 2 4) (_x1 : ¬ p 0 1) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : p 0 3 := Classical.byContradiction (fun t => c6921 h t _x15 _x1 _x23 _x27)
  have h1 : ¬ p 0 2 := fun t => c5541 h h0 t
  have h2 : ¬ p 3 6 := fun t => c6918 h t _x15 _x1 _x23 _x27
  have h3 : p 2 7 := Classical.byContradiction (fun t => c6898 h t _x1 _x23 _x27)
  have h4 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h5 : p 4 6 := Classical.byContradiction (fun t => c6910 h t _x15 _x1 _x23 _x27)
  have h6 : ¬ p 1 2 := fun t => c2446 h h4 t h3 _x27 _x23 h5
  have h7 : p 3 5 := Classical.byContradiction (fun t => c6831 h t _x23 _x27)
  have h8 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h9 : ¬ p 0 6 := fun t => c2034 h _x7 t h5 _x19 h7 _x27
  have h10 : ¬ p 1 7 := fun t => c2562 h t h4 h5 _x19 h7 _x27
  have h11 : ¬ p 2 5 := fun t => c1698 h _x7 h0 _x19 _x23 t h3
  have h12 : p 3 7 := Classical.byContradiction (fun t => c627 h h9 h1 h6 h10 t h2)
  have h13 : p 1 3 := Classical.byContradiction (fun t => c383 h h1 _x1 t h2 h8 h11)
  exact c2518 h h4 h13 h12 _x27 _x23 h5
theorem c6923 (_x7 : p 0 7) (_x15 : ¬ p 2 4) (_x1 : ¬ p 0 1) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : p 0 3 := Classical.byContradiction (fun t => c6921 h t _x15 _x1 _x23 _x27)
  have h1 : ¬ p 0 2 := fun t => c5541 h h0 t
  have h2 : ¬ p 3 6 := fun t => c6918 h t _x15 _x1 _x23 _x27
  have h3 : p 2 7 := Classical.byContradiction (fun t => c6898 h t _x1 _x23 _x27)
  have h4 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h5 : p 4 6 := Classical.byContradiction (fun t => c6910 h t _x15 _x1 _x23 _x27)
  have h6 : ¬ p 1 2 := fun t => c2446 h h4 t h3 _x27 _x23 h5
  have h7 : p 3 5 := Classical.byContradiction (fun t => c6831 h t _x23 _x27)
  have h8 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h9 : ¬ p 3 4 := fun t => c6922 h t _x7 _x15 _x1 _x23 _x27
  have h10 : p 0 5 := Classical.byContradiction (fun t => c1527 h t h1 _x15 h9 h2 h8)
  have h11 : p 0 6 := Classical.byContradiction (fun t => c125 h t _x1 h6 _x15 h9 h2)
  have h12 : ¬ p 1 3 := fun t => c1114 h h10 h0 t h4 h5 _x23
  have h13 : ¬ p 1 7 := fun t => c1490 h _x7 h10 _x23 h5 h4 t
  have h14 : ¬ p 2 6 := fun t => c1946 h _x7 h10 _x23 h5 t h3
  have h15 : ¬ p 4 7 := fun t => c1976 h h11 h0 h7 _x27 t h5
  exact c2313 h h13 h12 h2 h14 _x15 h15
theorem c6924 (_x19 : ¬ p 3 4) (_x7 : ¬ p 0 7) (_x3 : p 0 3) (_x21 : ¬ p 3 6) (_x8 : ¬ p 1 2) (_x15 : ¬ p 2 4) (_x1 : ¬ p 0 1) (_x27 : p 5 7) : False := by
  have h0 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h1 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h2 : p 3 7 := Classical.byContradiction (fun t => c245 h _x7 _x1 _x8 _x15 _x19 t)
  have h3 : p 0 6 := Classical.byContradiction (fun t => c125 h t _x1 _x8 _x15 _x19 _x21)
  have h4 : p 1 5 := Classical.byContradiction (fun t => c2055 h t _x8 _x15 _x19 _x21 h1)
  exact c1412 h h3 _x3 h2 _x27 h4 h0
theorem c6925 (_x15 : ¬ p 2 4) (_x1 : ¬ p 0 1) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : p 2 7 := Classical.byContradiction (fun t => c6898 h t _x1 _x23 _x27)
  have h1 : p 3 5 := Classical.byContradiction (fun t => c6831 h t _x23 _x27)
  have h2 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h3 : p 4 6 := Classical.byContradiction (fun t => c6910 h t _x15 _x1 _x23 _x27)
  have h4 : ¬ p 1 2 := fun t => c2446 h h2 t h0 _x27 _x23 h3
  have h5 : ¬ p 3 6 := fun t => c6918 h t _x15 _x1 _x23 _x27
  have h6 : p 0 3 := Classical.byContradiction (fun t => c6921 h t _x15 _x1 _x23 _x27)
  have h7 : ¬ p 0 2 := fun t => c5541 h h6 t
  have h8 : ¬ p 0 7 := fun t => c6923 h t _x15 _x1 _x23 _x27
  have h9 : p 3 4 := Classical.byContradiction (fun t => c6924 h t h8 h6 h5 h4 _x15 _x1 _x27)
  have h10 : ¬ p 2 6 := fun t => c2634 h h0 t h3 h9 h1 _x27
  have h11 : ¬ p 1 7 := fun t => c2562 h t h2 h3 h9 h1 _x27
  have h12 : p 3 7 := Classical.byContradiction (fun t => c601 h h8 _x1 h4 h10 h5 t)
  have h13 : p 1 3 := Classical.byContradiction (fun t => c637 h h8 h7 h10 h5 t h11)
  exact c2518 h h2 h13 h12 _x27 _x23 h3
theorem c6926 (_x3 : p 0 3) (_x24 : p 4 6) (_x1 : ¬ p 0 1) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : p 2 7 := Classical.byContradiction (fun t => c6898 h t _x1 _x23 _x27)
  have h1 : p 2 4 := Classical.byContradiction (fun t => c6925 h t _x1 _x23 _x27)
  have h2 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h3 : ¬ p 1 5 := fun t => c2482 h h2 t _x27 h0 h1 _x24
  have h4 : p 3 5 := Classical.byContradiction (fun t => c6831 h t _x23 _x27)
  have h5 : ¬ p 3 6 := fun t => c2602 h h0 h1 _x24 t h4 _x27
  have h6 : ¬ p 1 2 := fun t => c2446 h h2 t h0 _x27 _x23 _x24
  have h7 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h8 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h9 : ¬ p 0 4 := fun t => c1708 h t _x3 h4 _x27 h0 h1
  have h10 : ¬ p 0 7 := fun t => c1706 h t _x3 h4 _x23 h1 h0
  have h11 : p 2 3 := Classical.byContradiction (fun t => c395 h h8 _x1 h3 h7 h5 t)
  have h12 : p 3 4 := Classical.byContradiction (fun t => c1089 h h9 _x1 h3 h7 h5 t)
  have h13 : p 3 7 := Classical.byContradiction (fun t => c1373 h h10 _x1 h3 h7 h5 t)
  have h14 : ¬ p 1 7 := fun t => c2350 h t h2 _x24 h1 h11 h13
  have h15 : ¬ p 2 6 := fun t => c2590 h t h11 h13 _x27 _x23 _x24
  have h16 : ¬ p 0 5 := fun t => c1696 h t _x3 h12 h1 h0 _x27
  exact c1039 h h10 h16 h7 h15 h6 h14
theorem c6927 (_x24 : p 4 6) (_x1 : ¬ p 0 1) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : p 2 4 := Classical.byContradiction (fun t => c6925 h t _x1 _x23 _x27)
  have h1 : p 2 7 := Classical.byContradiction (fun t => c6898 h t _x1 _x23 _x27)
  have h2 : p 3 5 := Classical.byContradiction (fun t => c6831 h t _x23 _x27)
  have h3 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h4 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h5 : ¬ p 1 2 := fun t => c2446 h h3 t h1 _x27 _x23 _x24
  have h6 : ¬ p 3 6 := fun t => c2602 h h1 h0 _x24 t h2 _x27
  have h7 : ¬ p 1 5 := fun t => c2482 h h3 t _x27 h1 h0 _x24
  have h8 : ¬ p 0 3 := fun t => c6926 h t _x24 _x1 _x23 _x27
  have h9 : p 2 5 := Classical.byContradiction (fun t => c367 h h8 _x1 h5 t h4 h6)
  have h10 : p 0 2 := Classical.byContradiction (fun t => c415 h h8 t h5 h7 h4 h6)
  have h11 : ¬ p 1 7 := fun t => c2490 h t h3 _x24 h0 h9 _x27
  have h12 : ¬ p 0 6 := fun t => c1918 h t h10 h1 _x27 _x23 _x24
  have h13 : p 0 7 := Classical.byContradiction (fun t => c1405 h t h8 h6 h4 h7 h11)
  have h14 : p 3 7 := Classical.byContradiction (fun t => c1407 h h12 h8 t h11 h7 h4)
  exact c1650 h h13 h10 h0 _x23 h2 h14
theorem c6929 (_x2 : ¬ p 0 2) (_x16 : p 2 5) (_x8 : ¬ p 1 2) (_x7 : p 0 7) (_x3 : ¬ p 0 3) (_x21 : ¬ p 3 6) (_x24 : ¬ p 4 6) (_x15 : p 2 4) (_x18 : p 2 7) (_x20 : p 3 5) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h1 : p 1 4 := Classical.byContradiction (fun t => c175 h _x3 _x2 _x8 t _x24 _x21)
  have h2 : p 1 5 := Classical.byContradiction (fun t => c415 h _x3 _x2 _x8 t h0 _x21)
  have h3 : ¬ p 1 3 := fun t => c2236 h h1 t _x20 _x27 _x18 _x15
  have h4 : ¬ p 0 4 := fun t => c882 h _x7 t h1 h2 _x16 _x18
  exact c171 h h4 _x2 _x8 h3 _x21 _x24
theorem c6930 (_x8 : ¬ p 1 2) (_x7 : p 0 7) (_x3 : ¬ p 0 3) (_x21 : ¬ p 3 6) (_x24 : ¬ p 4 6) (_x15 : p 2 4) (_x18 : p 2 7) (_x1 : ¬ p 0 1) (_x20 : p 3 5) (_x27 : p 5 7) : False := by
  have h0 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h1 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h2 : p 2 5 := Classical.byContradiction (fun t => c367 h _x3 _x1 _x8 t h1 _x21)
  have h3 : p 0 2 := Classical.byContradiction (fun t => c6929 h t h2 _x8 _x7 _x3 _x21 _x24 _x15 _x18 _x20 _x27)
  have h4 : ¬ p 3 4 := fun t => c1646 h _x7 h3 _x15 t _x20 _x27
  have h5 : p 2 6 := Classical.byContradiction (fun t => c131 h _x3 _x1 _x8 t _x24 h4)
  have h6 : p 1 5 := Classical.byContradiction (fun t => c1091 h _x3 _x1 t h1 _x24 h4)
  exact c1018 h _x7 h3 h5 h0 h6 _x27
theorem c6931 (_x2 : p 0 2) (_x7 : p 0 7) (_x3 : ¬ p 0 3) (_x21 : ¬ p 3 6) (_x1 : ¬ p 0 1) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : p 3 5 := Classical.byContradiction (fun t => c6831 h t _x23 _x27)
  have h1 : p 2 7 := Classical.byContradiction (fun t => c6898 h t _x1 _x23 _x27)
  have h2 : p 2 4 := Classical.byContradiction (fun t => c6925 h t _x1 _x23 _x27)
  have h3 : ¬ p 4 6 := fun t => c6927 h t _x1 _x23 _x27
  have h4 : p 1 2 := Classical.byContradiction (fun t => c6930 h t _x7 _x3 _x21 h3 h2 h1 _x1 h0 _x27)
  have h5 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h6 : ¬ p 1 3 := fun t => c530 h _x7 _x2 h4 t h0 _x27
  have h7 : ¬ p 3 4 := fun t => c1646 h _x7 _x2 h2 t h0 _x27
  have h8 : p 0 5 := Classical.byContradiction (fun t => c1059 h t _x1 h6 h7 h3 h5)
  have h9 : p 1 5 := Classical.byContradiction (fun t => c1091 h _x3 _x1 t h5 h3 h7)
  have h10 : ¬ p 1 7 := fun t => c912 h _x7 h8 _x23 h2 h4 t
  have h11 : ¬ p 4 7 := fun t => c846 h _x7 _x2 h4 h9 _x23 t
  exact c1319 h _x3 _x1 h10 h11 h3 _x21
theorem c6932 (_x9 : ¬ p 1 3) (_x19 : ¬ p 3 4) (_x11 : p 1 5) (_x2 : ¬ p 0 2) (_x7 : p 0 7) (_x24 : ¬ p 4 6) (_x18 : p 2 7) (_x1 : ¬ p 0 1) (_x27 : p 5 7) : False := by
  have h0 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h1 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h2 : p 2 6 := Classical.byContradiction (fun t => c139 h _x2 _x1 _x9 _x19 _x24 t)
  have h3 : p 0 5 := Classical.byContradiction (fun t => c1059 h t _x1 _x9 _x19 _x24 h1)
  exact c1030 h _x7 h3 _x11 h0 h2 _x18
theorem c6933 (_x9 : p 1 3) (_x11 : p 1 5) (_x2 : ¬ p 0 2) (_x3 : ¬ p 0 3) (_x21 : ¬ p 3 6) (_x1 : ¬ p 0 1) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : p 2 4 := Classical.byContradiction (fun t => c6925 h t _x1 _x23 _x27)
  have h1 : p 2 7 := Classical.byContradiction (fun t => c6898 h t _x1 _x23 _x27)
  have h2 : p 3 5 := Classical.byContradiction (fun t => c6831 h t _x23 _x27)
  have h3 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h4 : ¬ p 2 6 := fun t => c2384 h h3 _x9 h2 _x27 h1 t
  have h5 : ¬ p 1 7 := fun t => c2234 h t _x9 h2 _x23 h0 h1
  exact c3168 h h5 _x11 _x23 h4 _x3 _x2 _x21 _x9 h0 _x1
theorem c6934 (_x11 : p 1 5) (_x7 : p 0 7) (_x3 : ¬ p 0 3) (_x21 : ¬ p 3 6) (_x1 : ¬ p 0 1) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 2 := fun t => c6931 h t _x7 _x3 _x21 _x1 _x23 _x27
  have h1 : p 3 5 := Classical.byContradiction (fun t => c6831 h t _x23 _x27)
  have h2 : p 2 7 := Classical.byContradiction (fun t => c6898 h t _x1 _x23 _x27)
  have h3 : p 2 4 := Classical.byContradiction (fun t => c6925 h t _x1 _x23 _x27)
  have h4 : ¬ p 4 6 := fun t => c6927 h t _x1 _x23 _x27
  have h5 : p 1 2 := Classical.byContradiction (fun t => c6930 h t _x7 _x3 _x21 h4 h3 h2 _x1 h1 _x27)
  have h6 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h7 : ¬ p 1 3 := fun t => c6933 h t _x11 h0 _x3 _x21 _x1 _x23 _x27
  have h8 : p 3 4 := Classical.byContradiction (fun t => c6932 h h7 t _x11 h0 _x7 h4 h2 _x1 _x27)
  have h9 : ¬ p 0 5 := fun t => c1748 h _x7 t h1 h8 h3 h2
  have h10 : ¬ p 1 4 := fun t => c2206 h t h5 h2 _x27 h1 h8
  exact c1107 h h9 _x3 h7 h10 h4 h6
theorem c6935 (_x7 : p 0 7) (_x3 : ¬ p 0 3) (_x21 : ¬ p 3 6) (_x1 : ¬ p 0 1) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 6 := fun t => c6927 h t _x1 _x23 _x27
  have h1 : p 2 4 := Classical.byContradiction (fun t => c6925 h t _x1 _x23 _x27)
  have h2 : p 2 7 := Classical.byContradiction (fun t => c6898 h t _x1 _x23 _x27)
  have h3 : p 3 5 := Classical.byContradiction (fun t => c6831 h t _x23 _x27)
  have h4 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h5 : p 1 2 := Classical.byContradiction (fun t => c6930 h t _x7 _x3 _x21 h0 h1 h2 _x1 h3 _x27)
  have h6 : ¬ p 1 5 := fun t => c6934 h t _x7 _x3 _x21 _x1 _x23 _x27
  have h7 : p 3 4 := Classical.byContradiction (fun t => c1091 h _x3 _x1 h6 h4 h0 t)
  have h8 : ¬ p 0 5 := fun t => c1748 h _x7 t h3 h7 h1 h2
  have h9 : ¬ p 1 3 := fun t => c2208 h t h5 h2 _x27 _x23 h7
  have h10 : ¬ p 1 4 := fun t => c2206 h t h5 h2 _x27 h3 h7
  exact c1107 h h8 _x3 h9 h10 h0 h4
theorem c6936 (_x11 : ¬ p 1 5) (_x3 : ¬ p 0 3) (_x21 : ¬ p 3 6) (_x1 : ¬ p 0 1) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 7 := fun t => c6935 h t _x3 _x21 _x1 _x23 _x27
  have h1 : ¬ p 4 6 := fun t => c6927 h t _x1 _x23 _x27
  have h2 : p 2 4 := Classical.byContradiction (fun t => c6925 h t _x1 _x23 _x27)
  have h3 : p 2 7 := Classical.byContradiction (fun t => c6898 h t _x1 _x23 _x27)
  have h4 : p 3 5 := Classical.byContradiction (fun t => c6831 h t _x23 _x27)
  have h5 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h6 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h7 : p 3 4 := Classical.byContradiction (fun t => c1091 h _x3 _x1 _x11 h6 h1 t)
  have h8 : p 3 7 := Classical.byContradiction (fun t => c1373 h h0 _x1 _x11 h6 _x21 t)
  have h9 : p 1 7 := Classical.byContradiction (fun t => c1405 h h0 _x3 _x21 h6 _x11 t)
  have h10 : ¬ p 2 6 := fun t => c2344 h h9 h5 t h2 h7 h8
  have h11 : ¬ p 1 3 := fun t => c2234 h h9 t h4 _x23 h2 h3
  have h12 : ¬ p 1 2 := fun t => c2178 h h9 t h2 _x23 h4 h8
  have h13 : p 2 3 := Classical.byContradiction (fun t => c393 h _x3 _x1 _x11 h6 h10 t)
  have h14 : p 0 5 := Classical.byContradiction (fun t => c467 h t _x3 _x21 h10 h12 _x11)
  have h15 : p 0 4 := Classical.byContradiction (fun t => c207 h t _x3 h11 h12 h10 h1)
  exact c1720 h h14 h15 h2 h13 h8 _x27
theorem c6937 (_x19 : p 3 4) (_x11 : p 1 5) (_x7 : ¬ p 0 7) (_x3 : ¬ p 0 3) (_x21 : ¬ p 3 6) (_x24 : ¬ p 4 6) (_x15 : p 2 4) (_x18 : p 2 7) (_x1 : ¬ p 0 1) (_x20 : p 3 5) (_x12 : p 1 6) : False := by
  have h0 : ¬ p 1 7 := fun t => c2276 h t _x11 _x20 _x19 _x15 _x18
  have h1 : ¬ p 2 6 := fun t => c2156 h _x12 _x11 _x20 _x19 _x15 t
  have h2 : p 4 7 := Classical.byContradiction (fun t => c1319 h _x3 _x1 h0 t _x24 _x21)
  have h3 : p 1 2 := Classical.byContradiction (fun t => c655 h _x7 _x3 _x21 h1 t h0)
  exact c2202 h _x11 h3 _x18 h2 _x19 _x20
theorem c6938 (_x13 : ¬ p 1 7) (_x17 : ¬ p 2 6) (_x8 : p 1 2) (_x11 : p 1 5) (_x7 : ¬ p 0 7) (_x3 : ¬ p 0 3) (_x21 : ¬ p 3 6) (_x24 : ¬ p 4 6) (_x15 : p 2 4) (_x18 : p 2 7) (_x1 : ¬ p 0 1) (_x20 : p 3 5) (_x27 : p 5 7) : False := by
  have h0 : p 4 7 := Classical.byContradiction (fun t => c1319 h _x3 _x1 _x13 t _x24 _x21)
  have h1 : p 1 4 := Classical.byContradiction (fun t => c1333 h _x7 _x3 _x21 _x24 t _x13)
  have h2 : ¬ p 3 7 := fun t => c2182 h _x11 _x8 _x15 h0 t _x20
  have h3 : ¬ p 2 3 := fun t => c2266 h _x11 h1 h0 _x18 t _x20
  have h4 : ¬ p 0 4 := fun t => c3131 h _x17 _x13 h1 _x11 _x21 _x3 _x1 h2 t _x27
  exact c1805 h _x7 h4 _x24 _x17 h3 h2
theorem c6939 (_x17 : ¬ p 2 6) (_x8 : p 1 2) (_x3 : ¬ p 0 3) (_x21 : ¬ p 3 6) (_x1 : ¬ p 0 1) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h1 : p 3 5 := Classical.byContradiction (fun t => c6831 h t _x23 _x27)
  have h2 : p 2 7 := Classical.byContradiction (fun t => c6898 h t _x1 _x23 _x27)
  have h3 : p 2 4 := Classical.byContradiction (fun t => c6925 h t _x1 _x23 _x27)
  have h4 : ¬ p 4 6 := fun t => c6927 h t _x1 _x23 _x27
  have h5 : ¬ p 0 7 := fun t => c6935 h t _x3 _x21 _x1 _x23 _x27
  have h6 : p 1 5 := Classical.byContradiction (fun t => c6936 h t _x3 _x21 _x1 _x23 _x27)
  have h7 : ¬ p 3 4 := fun t => c6937 h t h6 h5 _x3 _x21 h4 h3 h2 _x1 h1 h0
  have h8 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h9 : p 1 7 := Classical.byContradiction (fun t => c6938 h t _x17 _x8 h6 h5 _x3 _x21 h4 h3 h2 _x1 h1 _x27)
  have h10 : ¬ p 1 3 := fun t => c2234 h h9 t h1 _x23 h3 h2
  have h11 : p 4 7 := Classical.byContradiction (fun t => c1297 h h5 _x1 h10 _x21 h4 t)
  have h12 : p 0 2 := Classical.byContradiction (fun t => c139 h t _x1 h10 h7 h4 _x17)
  have h13 : p 0 5 := Classical.byContradiction (fun t => c1059 h t _x1 h10 h7 h4 h8)
  exact c860 h h13 h12 h3 h11 h9 h6
theorem c6940 (_x17 : p 2 6) (_x3 : ¬ p 0 3) (_x21 : ¬ p 3 6) (_x1 : ¬ p 0 1) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : p 1 5 := Classical.byContradiction (fun t => c6936 h t _x3 _x21 _x1 _x23 _x27)
  have h1 : ¬ p 4 6 := fun t => c6927 h t _x1 _x23 _x27
  have h2 : p 2 4 := Classical.byContradiction (fun t => c6925 h t _x1 _x23 _x27)
  have h3 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h4 : ¬ p 1 7 := fun t => c2486 h t h3 _x17 h2 _x23 _x27
  have h5 : ¬ p 4 7 := fun t => c2484 h h3 h0 _x27 t h2 _x17
  exact c1319 h _x3 _x1 h4 h5 h1 _x21
theorem c6941 (_x3 : ¬ p 0 3) (_x21 : ¬ p 3 6) (_x1 : ¬ p 0 1) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 6 := fun t => c6927 h t _x1 _x23 _x27
  have h1 : p 2 4 := Classical.byContradiction (fun t => c6925 h t _x1 _x23 _x27)
  have h2 : p 2 7 := Classical.byContradiction (fun t => c6898 h t _x1 _x23 _x27)
  have h3 : p 3 5 := Classical.byContradiction (fun t => c6831 h t _x23 _x27)
  have h4 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h5 : ¬ p 0 7 := fun t => c6935 h t _x3 _x21 _x1 _x23 _x27
  have h6 : p 1 5 := Classical.byContradiction (fun t => c6936 h t _x3 _x21 _x1 _x23 _x27)
  have h7 : ¬ p 3 4 := fun t => c6937 h t h6 h5 _x3 _x21 h0 h1 h2 _x1 h3 h4
  have h8 : ¬ p 2 6 := fun t => c6940 h t _x3 _x21 _x1 _x23 _x27
  have h9 : p 1 2 := Classical.byContradiction (fun t => c131 h _x3 _x1 t h8 h0 h7)
  exact c6939 h h8 h9 _x3 _x21 _x1 _x23 _x27
theorem c6942 (_x19 : ¬ p 3 4) (_x17 : ¬ p 2 6) (_x8 : p 1 2) (_x7 : ¬ p 0 7) (_x4 : ¬ p 0 4) (_x2 : ¬ p 0 2) (_x21 : ¬ p 3 6) (_x24 : ¬ p 4 6) (_x1 : ¬ p 0 1) (_x23 : p 4 5) (_x26 : ¬ p 5 6) : False := by
  have h0 : p 2 5 := Classical.byContradiction (fun t => c1545 h _x4 _x2 t _x26 _x21 _x19)
  have h1 : p 1 3 := Classical.byContradiction (fun t => c139 h _x2 _x1 t _x19 _x24 _x17)
  have h2 : p 4 7 := Classical.byContradiction (fun t => c1761 h _x7 _x2 _x17 _x21 _x19 t)
  have h3 : p 3 7 := Classical.byContradiction (fun t => c1765 h _x7 _x2 _x17 _x24 _x19 t)
  exact c2192 h h1 _x8 h0 _x23 h2 h3
theorem c6943 (_x17 : ¬ p 2 6) (_x8 : p 1 2) (_x11 : p 1 5) (_x7 : ¬ p 0 7) (_x4 : ¬ p 0 4) (_x2 : ¬ p 0 2) (_x21 : ¬ p 3 6) (_x24 : ¬ p 4 6) (_x15 : p 2 4) (_x18 : p 2 7) (_x1 : ¬ p 0 1) (_x20 : p 3 5) (_x23 : p 4 5) (_x26 : ¬ p 5 6) : False := by
  have h0 : p 3 4 := Classical.byContradiction (fun t => c6942 h t _x17 _x8 _x7 _x4 _x2 _x21 _x24 _x1 _x23 _x26)
  have h1 : ¬ p 1 7 := fun t => c2276 h t _x11 _x20 h0 _x15 _x18
  have h2 : ¬ p 4 7 := fun t => c2202 h _x11 _x8 _x18 t h0 _x20
  exact c935 h _x2 _x1 h1 h2 _x24 _x17
theorem c6944 (_x17 : p 2 6) (_x11 : p 1 5) (_x21 : ¬ p 3 6) (_x1 : ¬ p 0 1) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : p 0 3 := Classical.byContradiction (fun t => c6941 h t _x21 _x1 _x23 _x27)
  have h1 : p 2 4 := Classical.byContradiction (fun t => c6925 h t _x1 _x23 _x27)
  have h2 : p 3 5 := Classical.byContradiction (fun t => c6831 h t _x23 _x27)
  have h3 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h4 : ¬ p 1 7 := fun t => c2486 h t h3 _x17 h1 _x23 _x27
  have h5 : ¬ p 3 4 := fun t => c2156 h h3 _x11 h2 t h1 _x17
  have h6 : ¬ p 0 6 := fun t => c1586 h t h0 h2 _x23 h1 _x17
  have h7 : ¬ p 4 7 := fun t => c2484 h h3 _x11 _x27 t h1 _x17
  exact c1317 h h6 _x1 h4 h7 h5 _x21
theorem c6945 (_x17 : ¬ p 2 6) (_x11 : p 1 5) (_x26 : ¬ p 5 6) (_x7 : ¬ p 0 7) (_x4 : ¬ p 0 4) (_x2 : ¬ p 0 2) (_x21 : ¬ p 3 6) (_x24 : ¬ p 4 6) (_x15 : p 2 4) (_x18 : p 2 7) (_x1 : ¬ p 0 1) (_x20 : p 3 5) (_x23 : p 4 5) : False := by
  have h0 : ¬ p 1 2 := fun t => c6943 h _x17 t _x11 _x7 _x4 _x2 _x21 _x24 _x15 _x18 _x1 _x20 _x23 _x26
  have h1 : p 3 4 := Classical.byContradiction (fun t => c129 h _x4 _x1 h0 _x17 _x21 t)
  have h2 : p 1 7 := Classical.byContradiction (fun t => c967 h _x7 _x4 _x24 _x17 h0 t)
  exact c2276 h h2 _x11 _x20 h1 _x15 _x18
theorem c6946 (_x11 : p 1 5) (_x21 : ¬ p 3 6) (_x1 : ¬ p 0 1) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : p 2 4 := Classical.byContradiction (fun t => c6925 h t _x1 _x23 _x27)
  have h1 : p 2 7 := Classical.byContradiction (fun t => c6898 h t _x1 _x23 _x27)
  have h2 : p 3 5 := Classical.byContradiction (fun t => c6831 h t _x23 _x27)
  have h3 : p 0 3 := Classical.byContradiction (fun t => c6941 h t _x21 _x1 _x23 _x27)
  have h4 : ¬ p 0 7 := fun t => c1706 h t h3 h2 _x23 h0 h1
  have h5 : ¬ p 0 4 := fun t => c1708 h t h3 h2 _x27 h1 h0
  have h6 : ¬ p 0 2 := fun t => c5541 h h3 t
  have h7 : ¬ p 4 6 := fun t => c6927 h t _x1 _x23 _x27
  have h8 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h9 : ¬ p 2 6 := fun t => c6944 h t _x11 _x21 _x1 _x23 _x27
  exact c6945 h h9 _x11 h8 h4 h5 h6 _x21 h7 h0 h1 _x1 h2 _x23
theorem c6947 (_x21 : ¬ p 3 6) (_x1 : ¬ p 0 1) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 6 := fun t => c6927 h t _x1 _x23 _x27
  have h1 : p 2 4 := Classical.byContradiction (fun t => c6925 h t _x1 _x23 _x27)
  have h2 : p 2 7 := Classical.byContradiction (fun t => c6898 h t _x1 _x23 _x27)
  have h3 : p 3 5 := Classical.byContradiction (fun t => c6831 h t _x23 _x27)
  have h4 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h5 : p 0 3 := Classical.byContradiction (fun t => c6941 h t _x21 _x1 _x23 _x27)
  have h6 : ¬ p 0 2 := fun t => c5541 h h5 t
  have h7 : ¬ p 0 4 := fun t => c1708 h t h5 h3 _x27 h2 h1
  have h8 : ¬ p 0 7 := fun t => c1706 h t h5 h3 _x23 h1 h2
  have h9 : ¬ p 1 5 := fun t => c6946 h t _x21 _x1 _x23 _x27
  have h10 : p 4 7 := Classical.byContradiction (fun t => c1445 h h8 _x1 h9 h4 h0 t)
  have h11 : p 2 3 := Classical.byContradiction (fun t => c395 h h6 _x1 h9 h4 _x21 t)
  have h12 : p 1 2 := Classical.byContradiction (fun t => c727 h h7 h6 t h9 h4 h0)
  have h13 : p 1 7 := Classical.byContradiction (fun t => c1477 h h8 h7 h0 h4 h9 t)
  exact c2166 h h13 h12 h11 h3 _x23 h10
theorem c6948 (_x4 : ¬ p 0 4) (_x2 : ¬ p 0 2) (_x7 : ¬ p 0 7) (_x8 : ¬ p 1 2) (_x21 : p 3 6) (_x24 : ¬ p 4 6) (_x15 : p 2 4) (_x18 : p 2 7) (_x1 : ¬ p 0 1) (_x20 : p 3 5) (_x27 : p 5 7) : False := by
  have h0 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h1 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h2 : p 1 5 := Classical.byContradiction (fun t => c727 h _x4 _x2 _x8 t h1 _x24)
  have h3 : p 2 5 := Classical.byContradiction (fun t => c679 h _x4 _x1 _x8 t h1 _x24)
  have h4 : ¬ p 2 3 := fun t => c2410 h h0 h2 _x27 _x18 t _x21
  have h5 : ¬ p 1 7 := fun t => c2420 h t h0 _x21 _x20 h3 _x18
  have h6 : ¬ p 3 4 := fun t => c2152 h h0 h2 h3 _x15 t _x21
  exact c359 h _x7 _x4 h6 h4 _x8 h5
theorem c6949 (_x19 : ¬ p 3 4) (_x13 : ¬ p 1 7) (_x14 : ¬ p 2 3) (_x3 : ¬ p 0 3) (_x2 : ¬ p 0 2) (_x7 : ¬ p 0 7) (_x21 : p 3 6) (_x24 : ¬ p 4 6) (_x15 : p 2 4) (_x20 : p 3 5) (_x27 : p 5 7) : False := by
  have h0 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h1 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h2 : p 2 5 := Classical.byContradiction (fun t => c1547 h _x3 _x2 t h1 _x24 _x19)
  have h3 : p 1 4 := Classical.byContradiction (fun t => c305 h _x7 _x2 _x14 _x19 t _x13)
  exact c2130 h h0 h3 _x15 h2 _x20 _x21
theorem c6950 (_x19 : p 3 4) (_x11 : p 1 5) (_x4 : p 0 4) (_x1 : ¬ p 0 1) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : p 3 6 := Classical.byContradiction (fun t => c6947 h t _x1 _x23 _x27)
  have h1 : p 2 7 := Classical.byContradiction (fun t => c6898 h t _x1 _x23 _x27)
  have h2 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h3 : ¬ p 2 3 := fun t => c2410 h h2 _x11 _x27 h1 t h0
  have h4 : p 2 4 := Classical.byContradiction (fun t => c6925 h t _x1 _x23 _x27)
  have h5 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h6 : ¬ p 1 3 := fun t => c2224 h _x11 t _x19 h4 h1 _x27
  have h7 : ¬ p 2 6 := fun t => c2630 h h1 t h0 _x19 _x23 _x27
  have h8 : ¬ p 0 5 := fun t => c1156 h t _x4 _x19 h0 h2 _x11
  exact c375 h h8 _x1 h6 h3 h7 h5
theorem c6951 (_x11 : p 1 5) (_x2 : ¬ p 0 2) (_x7 : ¬ p 0 7) (_x1 : ¬ p 0 1) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : p 2 7 := Classical.byContradiction (fun t => c6898 h t _x1 _x23 _x27)
  have h1 : p 3 5 := Classical.byContradiction (fun t => c6831 h t _x23 _x27)
  have h2 : p 2 4 := Classical.byContradiction (fun t => c6925 h t _x1 _x23 _x27)
  have h3 : ¬ p 4 6 := fun t => c6927 h t _x1 _x23 _x27
  have h4 : p 3 6 := Classical.byContradiction (fun t => c6947 h t _x1 _x23 _x27)
  have h5 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h6 : ¬ p 1 2 := fun t => c2058 h h5 t h2 _x23 h1 h4
  have h7 : p 0 4 := Classical.byContradiction (fun t => c6948 h t _x2 _x7 h6 h4 h3 h2 h0 _x1 h1 _x27)
  have h8 : ¬ p 0 3 := fun t => c1708 h h7 t h1 _x27 h0 h2
  have h9 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h10 : ¬ p 2 3 := fun t => c2410 h h5 _x11 _x27 h0 t h4
  have h11 : ¬ p 3 4 := fun t => c6950 h t _x11 h7 _x1 _x23 _x27
  have h12 : p 2 5 := Classical.byContradiction (fun t => c1547 h h8 _x2 t h9 h3 h11)
  have h13 : p 1 7 := Classical.byContradiction (fun t => c6949 h h11 t h10 h8 _x2 _x7 h4 h3 h2 h1 _x27)
  exact c2420 h h13 h5 h4 h1 h12 h0
theorem c6952 (_x2 : ¬ p 0 2) (_x7 : ¬ p 0 7) (_x1 : ¬ p 0 1) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h1 : p 2 4 := Classical.byContradiction (fun t => c6925 h t _x1 _x23 _x27)
  have h2 : p 3 5 := Classical.byContradiction (fun t => c6831 h t _x23 _x27)
  have h3 : p 3 6 := Classical.byContradiction (fun t => c6947 h t _x1 _x23 _x27)
  have h4 : ¬ p 1 2 := fun t => c2058 h h0 t h1 _x23 h2 h3
  have h5 : ¬ p 4 6 := fun t => c6927 h t _x1 _x23 _x27
  have h6 : p 2 7 := Classical.byContradiction (fun t => c6898 h t _x1 _x23 _x27)
  have h7 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h8 : p 0 4 := Classical.byContradiction (fun t => c6948 h t _x2 _x7 h4 h3 h5 h1 h6 _x1 h2 _x27)
  have h9 : ¬ p 0 3 := fun t => c1708 h h8 t h2 _x27 h6 h1
  have h10 : ¬ p 1 5 := fun t => c6951 h t _x2 _x7 _x1 _x23 _x27
  have h11 : p 3 4 := Classical.byContradiction (fun t => c1091 h h9 _x1 h10 h7 h5 t)
  have h12 : ¬ p 1 7 := fun t => c2348 h t h0 h3 h11 h1 h6
  have h13 : ¬ p 2 6 := fun t => c2630 h h6 t h3 h11 _x23 _x27
  exact c1021 h _x7 _x2 h13 h7 h10 h12
theorem c6953 (_x4 : p 0 4) (_x2 : p 0 2) (_x1 : ¬ p 0 1) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 3 := fun t => c5541 h t _x2
  have h1 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h2 : p 2 4 := Classical.byContradiction (fun t => c6925 h t _x1 _x23 _x27)
  have h3 : p 3 5 := Classical.byContradiction (fun t => c6831 h t _x23 _x27)
  have h4 : p 3 6 := Classical.byContradiction (fun t => c6947 h t _x1 _x23 _x27)
  have h5 : ¬ p 1 2 := fun t => c2058 h h1 t h2 _x23 h3 h4
  have h6 : ¬ p 4 6 := fun t => c6927 h t _x1 _x23 _x27
  have h7 : p 2 7 := Classical.byContradiction (fun t => c6898 h t _x1 _x23 _x27)
  have h8 : ¬ p 3 4 := fun t => c1678 h _x4 _x2 h7 _x27 h3 t
  have h9 : ¬ p 2 6 := fun t => c1552 h _x4 _x2 t h4 h3 _x23
  exact c131 h h0 _x1 h5 h9 h6 h8
theorem c6954 (_x7 : ¬ p 0 7) (_x1 : ¬ p 0 1) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h1 : p 2 4 := Classical.byContradiction (fun t => c6925 h t _x1 _x23 _x27)
  have h2 : p 3 5 := Classical.byContradiction (fun t => c6831 h t _x23 _x27)
  have h3 : p 3 6 := Classical.byContradiction (fun t => c6947 h t _x1 _x23 _x27)
  have h4 : ¬ p 1 2 := fun t => c2058 h h0 t h1 _x23 h2 h3
  have h5 : ¬ p 4 6 := fun t => c6927 h t _x1 _x23 _x27
  have h6 : p 2 7 := Classical.byContradiction (fun t => c6898 h t _x1 _x23 _x27)
  have h7 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h8 : p 0 2 := Classical.byContradiction (fun t => c6952 h t _x7 _x1 _x23 _x27)
  have h9 : ¬ p 0 3 := fun t => c5541 h t h8
  have h10 : ¬ p 0 6 := fun t => c1530 h t h8 h1 _x23 h2 h3
  have h11 : ¬ p 0 4 := fun t => c6953 h t h8 _x1 _x23 _x27
  have h12 : p 2 5 := Classical.byContradiction (fun t => c679 h h11 _x1 h4 t h7 h5)
  have h13 : ¬ p 1 7 := fun t => c2420 h t h0 h3 h2 h12 h6
  have h14 : ¬ p 1 4 := fun t => c2130 h h0 t h1 h12 h2 h3
  have h15 : p 1 5 := Classical.byContradiction (fun t => c1477 h _x7 h11 h5 h7 t h13)
  have h16 : p 2 3 := Classical.byContradiction (fun t => c213 h h10 h9 t h4 h14 h5)
  exact c2410 h h0 h15 _x27 h6 h16 h3
theorem c6955 (_x2 : p 0 2) (_x3 : ¬ p 0 3) (_x7 : p 0 7) (_x8 : ¬ p 1 2) (_x21 : p 3 6) (_x24 : ¬ p 4 6) (_x15 : p 2 4) (_x1 : ¬ p 0 1) (_x20 : p 3 5) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 3 4 := fun t => c1646 h _x7 _x2 _x15 t _x20 _x27
  have h1 : ¬ p 2 6 := fun t => c1834 h _x7 _x2 t _x21 _x20 _x27
  exact c131 h _x3 _x1 _x8 h1 _x24 h0
theorem c6956 (_x19 : ¬ p 3 4) (_x1 : ¬ p 0 1) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : p 3 5 := Classical.byContradiction (fun t => c6831 h t _x23 _x27)
  have h1 : p 2 4 := Classical.byContradiction (fun t => c6925 h t _x1 _x23 _x27)
  have h2 : ¬ p 4 6 := fun t => c6927 h t _x1 _x23 _x27
  have h3 : p 3 6 := Classical.byContradiction (fun t => c6947 h t _x1 _x23 _x27)
  have h4 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h5 : ¬ p 1 2 := fun t => c2058 h h4 t h1 _x23 h0 h3
  have h6 : p 0 7 := Classical.byContradiction (fun t => c6954 h t _x1 _x23 _x27)
  have h7 : p 2 7 := Classical.byContradiction (fun t => c6898 h t _x1 _x23 _x27)
  have h8 : ¬ p 0 3 := fun t => c1706 h h6 t h0 _x23 h1 h7
  have h9 : ¬ p 0 2 := fun t => c6955 h t h8 h6 h5 h3 h2 h1 _x1 h0 _x27
  have h10 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h11 : p 1 5 := Classical.byContradiction (fun t => c1091 h h8 _x1 t h10 h2 _x19)
  have h12 : p 2 6 := Classical.byContradiction (fun t => c131 h h8 _x1 h5 t h2 _x19)
  have h13 : p 1 3 := Classical.byContradiction (fun t => c6932 h t _x19 h11 h9 h6 h2 h7 _x1 _x27)
  exact c2114 h h4 h13 h0 _x23 h1 h12
theorem c6957 (_x1 : ¬ p 0 1) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : p 3 5 := Classical.byContradiction (fun t => c6831 h t _x23 _x27)
  have h1 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h2 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h3 : p 2 7 := Classical.byContradiction (fun t => c6898 h t _x1 _x23 _x27)
  have h4 : p 2 4 := Classical.byContradiction (fun t => c6925 h t _x1 _x23 _x27)
  have h5 : ¬ p 4 6 := fun t => c6927 h t _x1 _x23 _x27
  have h6 : p 3 6 := Classical.byContradiction (fun t => c6947 h t _x1 _x23 _x27)
  have h7 : ¬ p 1 2 := fun t => c2058 h h1 t h4 _x23 h0 h6
  have h8 : p 0 7 := Classical.byContradiction (fun t => c6954 h t _x1 _x23 _x27)
  have h9 : ¬ p 0 3 := fun t => c1706 h h8 t h0 _x23 h4 h3
  have h10 : ¬ p 0 2 := fun t => c6955 h t h9 h8 h7 h6 h5 h4 _x1 h0 _x27
  have h11 : p 3 4 := Classical.byContradiction (fun t => c6956 h t _x1 _x23 _x27)
  have h12 : ¬ p 0 5 := fun t => c1748 h h8 t h0 h11 h4 h3
  have h13 : ¬ p 1 7 := fun t => c2348 h t h1 h6 h11 h4 h3
  have h14 : p 4 7 := Classical.byContradiction (fun t => c1459 h h12 _x1 h13 t h5 h2)
  have h15 : p 1 4 := Classical.byContradiction (fun t => c723 h h12 h10 h7 t h5 h2)
  exact c2540 h h1 h15 h14 _x27 h0 h6
theorem c6958 (_x10 : p 1 4) (_x3 : ¬ p 0 3) (_x2 : ¬ p 0 2) (_x18 : p 2 7) (_x7 : p 0 7) (_x24 : ¬ p 4 6) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : p 0 1 := Classical.byContradiction (fun t => c6957 h t _x23 _x27)
  have h1 : p 3 5 := Classical.byContradiction (fun t => c6831 h t _x23 _x27)
  have h2 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h3 : ¬ p 3 4 := fun t => c1190 h _x7 h0 _x10 t h1 _x27
  have h4 : ¬ p 2 5 := fun t => c810 h _x7 h0 _x10 _x23 t _x18
  exact c1547 h _x3 _x2 h4 h2 _x24 h3
theorem c6959 (_x3 : ¬ p 0 3) (_x2 : ¬ p 0 2) (_x18 : p 2 7) (_x7 : p 0 7) (_x24 : ¬ p 4 6) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : p 0 1 := Classical.byContradiction (fun t => c6957 h t _x23 _x27)
  have h1 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h2 : p 3 5 := Classical.byContradiction (fun t => c6831 h t _x23 _x27)
  have h3 : ¬ p 3 6 := fun t => c1378 h _x7 h0 h1 t h2 _x27
  have h4 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h5 : ¬ p 1 4 := fun t => c6958 h t _x3 _x2 _x18 _x7 _x24 _x23 _x27
  have h6 : p 1 2 := Classical.byContradiction (fun t => c175 h _x3 _x2 t h5 _x24 h3)
  have h7 : ¬ p 2 3 := fun t => c482 h _x7 h0 h6 t h2 _x27
  have h8 : ¬ p 2 4 := fun t => c794 h _x7 h0 h6 t _x23 _x27
  have h9 : p 0 5 := Classical.byContradiction (fun t => c1563 h t _x3 h7 h8 _x24 h4)
  have h10 : ¬ p 2 6 := fun t => c996 h h9 h0 h1 t _x18 _x27
  have h11 : ¬ p 1 3 := fun t => c598 h _x7 h9 h2 t h6 _x18
  have h12 : ¬ p 0 6 := fun t => c1044 h t h9 _x27 _x18 h6 h1
  exact c209 h h12 _x3 h11 h5 h8 h10
theorem c6960 (_x9 : ¬ p 1 3) (_x10 : ¬ p 1 4) (_x2 : ¬ p 0 2) (_x18 : p 2 7) (_x7 : p 0 7) (_x24 : ¬ p 4 6) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : p 0 1 := Classical.byContradiction (fun t => c6957 h t _x23 _x27)
  have h1 : p 3 5 := Classical.byContradiction (fun t => c6831 h t _x23 _x27)
  have h2 : p 0 3 := Classical.byContradiction (fun t => c6959 h t _x2 _x18 _x7 _x24 _x23 _x27)
  have h3 : ¬ p 1 2 := fun t => c492 h h2 h0 t _x18 _x27 h1
  have h4 : ¬ p 2 4 := fun t => c1706 h _x7 h2 h1 _x23 t _x18
  have h5 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h6 : ¬ p 3 6 := fun t => c1378 h _x7 h0 h5 t h1 _x27
  have h7 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h8 : p 0 6 := Classical.byContradiction (fun t => c189 h t _x2 h4 _x10 _x9 h6)
  have h9 : p 0 4 := Classical.byContradiction (fun t => c171 h t _x2 h3 _x9 h6 _x24)
  have h10 : p 2 5 := Classical.byContradiction (fun t => c2123 h _x10 _x9 h6 h7 t h4)
  have h11 : ¬ p 3 7 := fun t => c1712 h h9 h2 t _x18 h10 _x23
  have h12 : p 1 5 := Classical.byContradiction (fun t => c4593 h h7 t h6 _x27 _x10 _x9 h11 h4 h9 h2)
  exact c1048 h _x7 h8 h5 h12 h10 _x18
theorem c6961 (_x10 : ¬ p 1 4) (_x2 : ¬ p 0 2) (_x18 : p 2 7) (_x7 : p 0 7) (_x24 : ¬ p 4 6) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : p 0 1 := Classical.byContradiction (fun t => c6957 h t _x23 _x27)
  have h1 : p 3 5 := Classical.byContradiction (fun t => c6831 h t _x23 _x27)
  have h2 : p 0 3 := Classical.byContradiction (fun t => c6959 h t _x2 _x18 _x7 _x24 _x23 _x27)
  have h3 : ¬ p 1 2 := fun t => c492 h h2 h0 t _x18 _x27 h1
  have h4 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h5 : ¬ p 3 6 := fun t => c1378 h _x7 h0 h4 t h1 _x27
  have h6 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h7 : p 1 3 := Classical.byContradiction (fun t => c6960 h t _x10 _x2 _x18 _x7 _x24 _x23 _x27)
  have h8 : ¬ p 2 5 := fun t => c498 h _x7 h0 h7 h1 t _x18
  have h9 : ¬ p 3 4 := fun t => c1178 h _x7 h0 h7 t _x23 _x27
  exact c2073 h _x10 h3 h8 h6 h5 h9
theorem c6962 (_x2 : ¬ p 0 2) (_x18 : p 2 7) (_x7 : p 0 7) (_x24 : ¬ p 4 6) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : p 0 1 := Classical.byContradiction (fun t => c6957 h t _x23 _x27)
  have h1 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h2 : p 3 5 := Classical.byContradiction (fun t => c6831 h t _x23 _x27)
  have h3 : ¬ p 3 6 := fun t => c1378 h _x7 h0 h1 t h2 _x27
  have h4 : p 0 3 := Classical.byContradiction (fun t => c6959 h t _x2 _x18 _x7 _x24 _x23 _x27)
  have h5 : ¬ p 2 4 := fun t => c1706 h _x7 h4 h2 _x23 t _x18
  have h6 : ¬ p 1 2 := fun t => c492 h h4 h0 t _x18 _x27 h2
  have h7 : p 1 4 := Classical.byContradiction (fun t => c6961 h t _x2 _x18 _x7 _x24 _x23 _x27)
  have h8 : ¬ p 3 7 := fun t => c1194 h _x7 h0 h7 _x23 h2 t
  have h9 : ¬ p 1 7 := fun t => c1250 h _x7 h4 h2 _x23 h7 t
  exact c2285 h h9 h6 h5 _x24 h3 h8
theorem c6963 (_x8 : ¬ p 1 2) (_x17 : ¬ p 2 6) (_x2 : p 0 2) (_x18 : p 2 7) (_x7 : p 0 7) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : p 0 1 := Classical.byContradiction (fun t => c6957 h t _x23 _x27)
  have h1 : ¬ p 1 4 := fun t => c812 h _x2 h0 t _x23 _x27 _x18
  have h2 : ¬ p 0 3 := fun t => c5541 h t _x2
  have h3 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h4 : p 3 5 := Classical.byContradiction (fun t => c6831 h t _x23 _x27)
  have h5 : ¬ p 3 6 := fun t => c1378 h _x7 h0 h3 t h4 _x27
  have h6 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h7 : p 0 4 := Classical.byContradiction (fun t => c227 h t h2 h5 _x17 _x8 h1)
  have h8 : ¬ p 3 4 := fun t => c1678 h h7 _x2 _x18 _x27 h4 t
  have h9 : ¬ p 3 7 := fun t => c1672 h h7 _x2 _x18 t h4 _x23
  have h10 : ¬ p 2 3 := fun t => c1736 h _x7 h7 _x23 h4 t _x18
  have h11 : p 1 5 := Classical.byContradiction (fun t => c2135 h t h1 h8 h10 _x17 h6)
  have h12 : p 4 7 := Classical.byContradiction (fun t => c2291 h h1 _x8 _x17 h5 h9 t)
  exact c824 h _x2 h0 h11 _x23 h12 _x18
theorem c6964 (_x18 : p 2 7) (_x7 : p 0 7) (_x24 : ¬ p 4 6) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : p 0 1 := Classical.byContradiction (fun t => c6957 h t _x23 _x27)
  have h1 : p 3 5 := Classical.byContradiction (fun t => c6831 h t _x23 _x27)
  have h2 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h3 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h4 : p 0 2 := Classical.byContradiction (fun t => c6962 h t _x18 _x7 _x24 _x23 _x27)
  have h5 : ¬ p 0 3 := fun t => c5541 h t h4
  have h6 : ¬ p 1 4 := fun t => c812 h h4 h0 t _x23 _x27 _x18
  have h7 : ¬ p 1 3 := fun t => c500 h h4 h0 t h1 _x27 _x18
  have h8 : p 0 5 := Classical.byContradiction (fun t => c1107 h t h5 h7 h6 _x24 h3)
  have h9 : ¬ p 2 6 := fun t => c996 h h8 h0 h2 t _x18 _x27
  have h10 : p 1 2 := Classical.byContradiction (fun t => c6963 h t h9 h4 _x18 _x7 _x23 _x27)
  have h11 : ¬ p 2 3 := fun t => c482 h _x7 h0 h10 t h1 _x27
  have h12 : ¬ p 0 4 := fun t => c804 h t h0 h10 _x18 _x27 _x23
  have h13 : ¬ p 3 7 := fun t => c490 h h8 h0 h10 _x18 t h1
  have h14 : ¬ p 4 7 := fun t => c802 h h8 h0 h10 _x18 t _x23
  have h15 : ¬ p 0 6 := fun t => c1044 h t h8 _x27 _x18 h10 h2
  exact c1811 h h15 h12 h14 h13 h11 h9
theorem c6965 (_x8 : p 1 2) (_x2 : p 0 2) (_x18 : ¬ p 2 7) (_x7 : p 0 7) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : p 0 1 := Classical.byContradiction (fun t => c6957 h t _x23 _x27)
  have h1 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h2 : p 3 5 := Classical.byContradiction (fun t => c6831 h t _x23 _x27)
  have h3 : ¬ p 3 6 := fun t => c1378 h _x7 h0 h1 t h2 _x27
  have h4 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h5 : ¬ p 2 3 := fun t => c482 h _x7 h0 _x8 t h2 _x27
  have h6 : ¬ p 2 4 := fun t => c794 h _x7 h0 _x8 t _x23 _x27
  have h7 : ¬ p 1 3 := fun t => c530 h _x7 _x2 _x8 t h2 _x27
  have h8 : ¬ p 1 4 := fun t => c842 h _x7 _x2 _x8 t _x23 _x27
  have h9 : p 1 5 := Classical.byContradiction (fun t => c2127 h t h8 h6 h5 h3 h4)
  have h10 : ¬ p 4 7 := fun t => c846 h _x7 _x2 _x8 h9 _x23 t
  have h11 : ¬ p 2 6 := fun t => c1018 h _x7 _x2 t h1 h9 _x27
  exact c2315 h h8 h7 h3 h11 _x18 h10
theorem c6966 (_x4 : p 0 4) (_x15 : ¬ p 2 4) (_x22 : p 3 7) (_x7 : p 0 7) (_x24 : ¬ p 4 6) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 2 7 := fun t => c6964 h t _x7 _x24 _x23 _x27
  have h1 : p 0 1 := Classical.byContradiction (fun t => c6957 h t _x23 _x27)
  have h2 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h3 : p 3 5 := Classical.byContradiction (fun t => c6831 h t _x23 _x27)
  have h4 : ¬ p 3 6 := fun t => c1378 h _x7 h1 h2 t h3 _x27
  have h5 : ¬ p 1 3 := fun t => c1188 h _x4 h1 t _x22 _x27 _x23
  have h6 : ¬ p 1 7 := fun t => c1216 h _x4 h1 t _x22 h3 _x23
  exact c2317 h h6 h5 h4 _x24 _x15 h0
theorem c6967 (_x10 : ¬ p 1 4) (_x2 : p 0 2) (_x7 : p 0 7) (_x24 : ¬ p 4 6) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 2 7 := fun t => c6964 h t _x7 _x24 _x23 _x27
  have h1 : ¬ p 1 2 := fun t => c6965 h t _x2 h0 _x7 _x23 _x27
  have h2 : ¬ p 0 3 := fun t => c5541 h t _x2
  have h3 : p 0 1 := Classical.byContradiction (fun t => c6957 h t _x23 _x27)
  have h4 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h5 : p 3 5 := Classical.byContradiction (fun t => c6831 h t _x23 _x27)
  have h6 : ¬ p 3 6 := fun t => c1378 h _x7 h3 h4 t h5 _x27
  have h7 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h8 : p 3 7 := Classical.byContradiction (fun t => c2299 h _x10 h1 h0 t h6 _x24)
  have h9 : ¬ p 2 4 := fun t => c1650 h _x7 _x2 t _x23 h5 h8
  have h10 : ¬ p 0 4 := fun t => c6966 h t h9 h8 _x7 _x24 _x23 _x27
  have h11 : p 2 5 := Classical.byContradiction (fun t => c1595 h h10 h2 h6 h7 t h9)
  have h12 : p 2 6 := Classical.byContradiction (fun t => c227 h h10 h2 h6 t h1 _x10)
  exact c994 h _x7 h3 h4 h12 h11 _x27
theorem c6968 (_x2 : p 0 2) (_x7 : p 0 7) (_x24 : ¬ p 4 6) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 2 7 := fun t => c6964 h t _x7 _x24 _x23 _x27
  have h1 : p 0 1 := Classical.byContradiction (fun t => c6957 h t _x23 _x27)
  have h2 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h3 : p 3 5 := Classical.byContradiction (fun t => c6831 h t _x23 _x27)
  have h4 : ¬ p 3 6 := fun t => c1378 h _x7 h1 h2 t h3 _x27
  have h5 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h6 : ¬ p 0 3 := fun t => c5541 h t _x2
  have h7 : ¬ p 1 2 := fun t => c6965 h t _x2 h0 _x7 _x23 _x27
  have h8 : p 1 4 := Classical.byContradiction (fun t => c6967 h t _x2 _x7 _x24 _x23 _x27)
  have h9 : ¬ p 3 7 := fun t => c1194 h _x7 h1 h8 _x23 h3 t
  have h10 : ¬ p 2 3 := fun t => c36 h _x2 h1 h8 _x23 h3 t
  have h11 : ¬ p 0 6 := fun t => c1502 h _x7 t h2 h8 _x23 _x27
  have h12 : p 1 5 := Classical.byContradiction (fun t => c2371 h t h7 h0 h9 h4 h5)
  have h13 : p 2 4 := Classical.byContradiction (fun t => c1791 h h11 h6 h9 h0 t _x24)
  have h14 : p 4 7 := Classical.byContradiction (fun t => c1779 h h11 h6 h10 h0 t _x24)
  exact c828 h _x2 h1 h12 _x27 h14 h13
theorem c6969 (_x10 : p 1 4) (_x7 : p 0 7) (_x24 : ¬ p 4 6) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 2 := fun t => c6968 h t _x7 _x24 _x23 _x27
  have h1 : ¬ p 2 7 := fun t => c6964 h t _x7 _x24 _x23 _x27
  have h2 : p 0 1 := Classical.byContradiction (fun t => c6957 h t _x23 _x27)
  have h3 : p 3 5 := Classical.byContradiction (fun t => c6831 h t _x23 _x27)
  have h4 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h5 : ¬ p 3 7 := fun t => c1194 h _x7 h2 _x10 _x23 h3 t
  have h6 : ¬ p 3 4 := fun t => c1190 h _x7 h2 _x10 t h3 _x27
  have h7 : ¬ p 0 6 := fun t => c1502 h _x7 t h4 _x10 _x23 _x27
  exact c1769 h h7 h0 h1 h5 h6 _x24
theorem c6970 (_x6 : ¬ p 0 6) (_x5 : p 0 5) (_x8 : ¬ p 1 2) (_x10 : ¬ p 1 4) (_x2 : ¬ p 0 2) (_x18 : ¬ p 2 7) (_x21 : ¬ p 3 6) (_x24 : ¬ p 4 6) (_x1 : p 0 1) (_x23 : p 4 5) : False := by
  have h0 : p 3 7 := Classical.byContradiction (fun t => c2299 h _x10 _x8 _x18 t _x21 _x24)
  have h1 : p 1 7 := Classical.byContradiction (fun t => c951 h _x6 _x2 _x18 t _x10 _x24)
  have h2 : p 3 4 := Classical.byContradiction (fun t => c173 h _x6 _x2 _x8 _x10 t _x21)
  exact c1214 h _x5 _x1 h1 h0 h2 _x23
theorem c6971 (_x8 : ¬ p 1 2) (_x7 : p 0 7) (_x24 : ¬ p 4 6) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 1 4 := fun t => c6969 h t _x7 _x24 _x23 _x27
  have h1 : ¬ p 0 2 := fun t => c6968 h t _x7 _x24 _x23 _x27
  have h2 : ¬ p 2 7 := fun t => c6964 h t _x7 _x24 _x23 _x27
  have h3 : p 0 1 := Classical.byContradiction (fun t => c6957 h t _x23 _x27)
  have h4 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h5 : p 3 5 := Classical.byContradiction (fun t => c6831 h t _x23 _x27)
  have h6 : ¬ p 3 6 := fun t => c1378 h _x7 h3 h4 t h5 _x27
  have h7 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h8 : p 0 3 := Classical.byContradiction (fun t => c175 h t h1 _x8 h0 _x24 h6)
  have h9 : p 3 7 := Classical.byContradiction (fun t => c2299 h h0 _x8 h2 t h6 _x24)
  have h10 : p 0 5 := Classical.byContradiction (fun t => c723 h t h1 _x8 h0 _x24 h7)
  have h11 : p 0 6 := Classical.byContradiction (fun t => c6970 h t h10 _x8 h0 h1 h2 h6 _x24 h3 _x23)
  have h12 : ¬ p 1 3 := fun t => c1428 h h11 h10 _x27 h9 t h4
  have h13 : ¬ p 1 7 := fun t => c1400 h h11 h8 h5 _x27 t h4
  have h14 : p 4 7 := Classical.byContradiction (fun t => c2303 h h12 _x8 h2 t _x24 h6)
  have h15 : p 2 4 := Classical.byContradiction (fun t => c2317 h h13 h12 h6 _x24 t h2)
  have h16 : p 2 5 := Classical.byContradiction (fun t => c2389 h h13 h12 h6 h7 t h2)
  exact c1714 h h10 h8 h9 h14 h15 h16
theorem c6972 (_x22 : p 3 7) (_x7 : p 0 7) (_x24 : ¬ p 4 6) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : p 0 1 := Classical.byContradiction (fun t => c6957 h t _x23 _x27)
  have h1 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h2 : p 3 5 := Classical.byContradiction (fun t => c6831 h t _x23 _x27)
  have h3 : ¬ p 3 6 := fun t => c1378 h _x7 h0 h1 t h2 _x27
  have h4 : p 1 2 := Classical.byContradiction (fun t => c6971 h t _x7 _x24 _x23 _x27)
  have h5 : ¬ p 2 4 := fun t => c794 h _x7 h0 h4 t _x23 _x27
  have h6 : ¬ p 1 4 := fun t => c6969 h t _x7 _x24 _x23 _x27
  have h7 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h8 : ¬ p 2 3 := fun t => c482 h _x7 h0 h4 t h2 _x27
  have h9 : p 1 5 := Classical.byContradiction (fun t => c2127 h t h6 h5 h8 h3 h7)
  have h10 : ¬ p 0 2 := fun t => c6968 h t _x7 _x24 _x23 _x27
  have h11 : ¬ p 2 5 := fun t => c486 h _x7 h0 h4 t h2 _x22
  have h12 : ¬ p 0 4 := fun t => c6966 h t h5 _x22 _x7 _x24 _x23 _x27
  have h13 : ¬ p 3 4 := fun t => c1206 h _x7 h0 h9 _x23 t _x22
  exact c1545 h h12 h10 h11 h7 h3 h13
theorem c6973 (_x7 : p 0 7) (_x24 : ¬ p 4 6) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : p 0 1 := Classical.byContradiction (fun t => c6957 h t _x23 _x27)
  have h1 : p 3 5 := Classical.byContradiction (fun t => c6831 h t _x23 _x27)
  have h2 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h3 : ¬ p 3 6 := fun t => c1378 h _x7 h0 h2 t h1 _x27
  have h4 : ¬ p 2 7 := fun t => c6964 h t _x7 _x24 _x23 _x27
  have h5 : ¬ p 0 2 := fun t => c6968 h t _x7 _x24 _x23 _x27
  have h6 : ¬ p 1 4 := fun t => c6969 h t _x7 _x24 _x23 _x27
  have h7 : p 1 2 := Classical.byContradiction (fun t => c6971 h t _x7 _x24 _x23 _x27)
  have h8 : ¬ p 2 3 := fun t => c482 h _x7 h0 h7 t h1 _x27
  have h9 : p 1 7 := Classical.byContradiction (fun t => c2335 h t h6 _x24 h3 h8 h4)
  have h10 : ¬ p 3 7 := fun t => c6972 h t _x7 _x24 _x23 _x27
  have h11 : p 0 4 := Classical.byContradiction (fun t => c1771 h t h5 h4 h10 h3 _x24)
  have h12 : ¬ p 1 3 := fun t => c1280 h _x7 h11 _x23 h1 t h9
  have h13 : ¬ p 0 6 := fun t => c1472 h t h11 _x23 _x27 h9 h2
  exact c181 h h13 h5 h8 h12 h6 _x24
theorem c6974 (_x4 : p 0 4) (_x16 : p 2 5) (_x8 : p 1 2) (_x24 : ¬ p 4 6) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 7 := fun t => c6973 h t _x24 _x23 _x27
  have h1 : p 0 1 := Classical.byContradiction (fun t => c6957 h t _x23 _x27)
  have h2 : p 3 5 := Classical.byContradiction (fun t => c6831 h t _x23 _x27)
  have h3 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h4 : ¬ p 2 7 := fun t => c804 h _x4 h1 _x8 t _x27 _x23
  have h5 : ¬ p 2 3 := fun t => c4 h _x4 h1 _x8 t h2 _x23
  have h6 : ¬ p 0 6 := fun t => c776 h t _x4 _x23 _x16 _x8 h3
  have h7 : ¬ p 3 4 := fun t => c10 h _x4 h1 _x8 _x16 h2 t
  exact c1823 h h0 h6 _x24 h7 h5 h4
theorem c6975 (_x14 : ¬ p 2 3) (_x4 : ¬ p 0 4) (_x3 : ¬ p 0 3) (_x21 : ¬ p 3 6) (_x22 : ¬ p 3 7) (_x2 : ¬ p 0 2) (_x24 : ¬ p 4 6) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 7 := fun t => c6973 h t _x24 _x23 _x27
  have h1 : p 2 4 := Classical.byContradiction (fun t => c1757 h h0 _x2 t _x24 _x21 _x22)
  have h2 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h3 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h4 : p 2 6 := Classical.byContradiction (fun t => c1805 h h0 _x4 _x24 t _x14 _x22)
  have h5 : p 4 7 := Classical.byContradiction (fun t => c1753 h h0 _x2 _x14 _x21 _x24 t)
  have h6 : ¬ p 1 7 := fun t => c2486 h t h2 h4 h1 _x23 _x27
  have h7 : ¬ p 1 5 := fun t => c2484 h h2 t _x27 h5 h1 h4
  exact c1405 h h0 _x3 _x21 h3 h7 h6
theorem c6976 (_x13 : ¬ p 1 7) (_x18 : p 2 7) (_x4 : ¬ p 0 4) (_x15 : p 2 4) (_x21 : ¬ p 3 6) (_x8 : p 1 2) (_x24 : ¬ p 4 6) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : p 0 1 := Classical.byContradiction (fun t => c6957 h t _x23 _x27)
  have h1 : p 3 5 := Classical.byContradiction (fun t => c6831 h t _x23 _x27)
  have h2 : ¬ p 0 3 := fun t => c8 h t h0 _x8 _x15 _x23 h1
  have h3 : ¬ p 0 7 := fun t => c6973 h t _x24 _x23 _x27
  have h4 : p 1 4 := Classical.byContradiction (fun t => c6719 h _x8 t _x21 _x18 _x13 h0 h2 _x15 _x23 _x27)
  have h5 : p 1 3 := Classical.byContradiction (fun t => c1351 h h3 _x4 _x24 _x21 t _x13)
  exact c2236 h h4 h5 h1 _x27 _x18 _x15
theorem c6977 (_x21 : ¬ p 3 6) (_x8 : p 1 2) (_x22 : ¬ p 3 7) (_x2 : ¬ p 0 2) (_x24 : ¬ p 4 6) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 7 := fun t => c6973 h t _x24 _x23 _x27
  have h1 : p 0 1 := Classical.byContradiction (fun t => c6957 h t _x23 _x27)
  have h2 : p 3 5 := Classical.byContradiction (fun t => c6831 h t _x23 _x27)
  have h3 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h4 : p 2 4 := Classical.byContradiction (fun t => c1757 h h0 _x2 t _x24 _x21 _x22)
  have h5 : p 2 5 := Classical.byContradiction (fun t => c1829 h h0 _x2 t h3 _x21 _x22)
  have h6 : ¬ p 0 3 := fun t => c8 h t h1 _x8 h4 _x23 h2
  have h7 : ¬ p 0 4 := fun t => c6974 h t h5 _x8 _x24 _x23 _x27
  have h8 : p 2 7 := Classical.byContradiction (fun t => c1771 h h7 _x2 t _x22 _x21 _x24)
  have h9 : p 2 3 := Classical.byContradiction (fun t => c6975 h t h7 h6 _x21 _x22 _x2 _x24 _x23 _x27)
  have h10 : p 1 7 := Classical.byContradiction (fun t => c6976 h t h8 h7 h4 _x21 _x8 _x24 _x23 _x27)
  have h11 : ¬ p 0 5 := fun t => c518 h t h1 h10 h8 h9 h2
  have h12 : ¬ p 4 7 := fun t => c2166 h h10 _x8 h9 h2 _x23 t
  exact c1987 h h11 h6 _x22 h12 _x24 h3
theorem c6978 (_x8 : p 1 2) (_x22 : ¬ p 3 7) (_x2 : ¬ p 0 2) (_x24 : ¬ p 4 6) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 7 := fun t => c6973 h t _x24 _x23 _x27
  have h1 : p 0 1 := Classical.byContradiction (fun t => c6957 h t _x23 _x27)
  have h2 : p 3 5 := Classical.byContradiction (fun t => c6831 h t _x23 _x27)
  have h3 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h4 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h5 : p 3 6 := Classical.byContradiction (fun t => c6977 h t _x8 _x22 _x2 _x24 _x23 _x27)
  have h6 : ¬ p 2 4 := fun t => c2058 h h3 _x8 t _x23 h2 h5
  have h7 : ¬ p 2 7 := fun t => c2374 h h3 _x8 t _x27 h2 h5
  have h8 : ¬ p 0 4 := fun t => c1096 h t h1 h3 h5 h2 _x23
  have h9 : p 0 5 := Classical.byContradiction (fun t => c1951 h h0 t h4 _x24 h6 h7)
  have h10 : p 2 5 := Classical.byContradiction (fun t => c1933 h h0 h8 _x24 h4 t h7)
  have h11 : ¬ p 3 4 := fun t => c1094 h h9 h1 h3 h5 t _x23
  have h12 : ¬ p 0 6 := fun t => c366 h t h1 _x8 h10 h2 h5
  exact c1769 h h12 _x2 h7 _x22 h11 _x24
theorem c6979 (_x18 : ¬ p 2 7) (_x15 : ¬ p 2 4) (_x16 : p 2 5) (_x21 : p 3 6) (_x22 : ¬ p 3 7) (_x2 : ¬ p 0 2) (_x24 : ¬ p 4 6) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 7 := fun t => c6973 h t _x24 _x23 _x27
  have h1 : p 0 1 := Classical.byContradiction (fun t => c6957 h t _x23 _x27)
  have h2 : p 3 5 := Classical.byContradiction (fun t => c6831 h t _x23 _x27)
  have h3 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h4 : ¬ p 0 4 := fun t => c1096 h t h1 h3 _x21 h2 _x23
  have h5 : ¬ p 1 2 := fun t => c6978 h t _x22 _x2 _x24 _x23 _x27
  have h6 : p 1 3 := Classical.byContradiction (fun t => c353 h h0 h4 _x15 h5 t _x22)
  have h7 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h8 : p 0 5 := Classical.byContradiction (fun t => c1951 h h0 t h7 _x24 _x15 _x18)
  have h9 : ¬ p 3 4 := fun t => c1094 h h8 h1 h3 _x21 t _x23
  have h10 : ¬ p 2 3 := fun t => c402 h h8 h1 h3 _x21 t _x16
  have h11 : p 1 7 := Classical.byContradiction (fun t => c297 h h4 _x2 h5 t _x22 h9)
  exact c6085 h h9 _x18 h6 h10 h11 _x21 _x2 _x22 _x24 _x27
theorem c6980 (_x15 : ¬ p 2 4) (_x16 : p 2 5) (_x21 : p 3 6) (_x22 : ¬ p 3 7) (_x2 : ¬ p 0 2) (_x24 : ¬ p 4 6) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h1 : ¬ p 1 2 := fun t => c6978 h t _x22 _x2 _x24 _x23 _x27
  have h2 : p 0 1 := Classical.byContradiction (fun t => c6957 h t _x23 _x27)
  have h3 : p 3 5 := Classical.byContradiction (fun t => c6831 h t _x23 _x27)
  have h4 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h5 : ¬ p 0 4 := fun t => c1096 h t h2 h4 _x21 h3 _x23
  have h6 : p 1 5 := Classical.byContradiction (fun t => c727 h h5 _x2 h1 t h0 _x24)
  have h7 : ¬ p 0 7 := fun t => c6973 h t _x24 _x23 _x27
  have h8 : p 1 3 := Classical.byContradiction (fun t => c353 h h7 h5 _x15 h1 t _x22)
  have h9 : p 2 7 := Classical.byContradiction (fun t => c6979 h t _x15 _x16 _x21 _x22 _x2 _x24 _x23 _x27)
  have h10 : ¬ p 2 3 := fun t => c2410 h h4 h6 _x27 h9 t _x21
  have h11 : ¬ p 2 6 := fun t => c2384 h h4 h8 h3 _x27 h9 t
  exact c1805 h h7 h5 _x24 h11 h10 _x22
theorem c6981 (_x16 : p 2 5) (_x21 : p 3 6) (_x22 : ¬ p 3 7) (_x2 : ¬ p 0 2) (_x24 : ¬ p 4 6) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h1 : ¬ p 1 2 := fun t => c6978 h t _x22 _x2 _x24 _x23 _x27
  have h2 : p 0 1 := Classical.byContradiction (fun t => c6957 h t _x23 _x27)
  have h3 : p 3 5 := Classical.byContradiction (fun t => c6831 h t _x23 _x27)
  have h4 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h5 : ¬ p 0 4 := fun t => c1096 h t h2 h4 _x21 h3 _x23
  have h6 : p 1 5 := Classical.byContradiction (fun t => c727 h h5 _x2 h1 t h0 _x24)
  have h7 : ¬ p 0 7 := fun t => c6973 h t _x24 _x23 _x27
  have h8 : p 2 4 := Classical.byContradiction (fun t => c6980 h t _x16 _x21 _x22 _x2 _x24 _x23 _x27)
  have h9 : ¬ p 2 3 := fun t => c2158 h h4 h6 _x23 h8 t _x21
  have h10 : ¬ p 1 4 := fun t => c2130 h h4 t h8 _x16 h3 _x21
  exact c349 h h7 h5 h10 h1 h9 _x22
theorem c6982 (_x21 : p 3 6) (_x22 : ¬ p 3 7) (_x2 : ¬ p 0 2) (_x24 : ¬ p 4 6) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 1 2 := fun t => c6978 h t _x22 _x2 _x24 _x23 _x27
  have h1 : ¬ p 0 7 := fun t => c6973 h t _x24 _x23 _x27
  have h2 : p 0 1 := Classical.byContradiction (fun t => c6957 h t _x23 _x27)
  have h3 : p 3 5 := Classical.byContradiction (fun t => c6831 h t _x23 _x27)
  have h4 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h5 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h6 : ¬ p 0 4 := fun t => c1096 h t h2 h4 _x21 h3 _x23
  have h7 : p 1 5 := Classical.byContradiction (fun t => c727 h h6 _x2 h0 t h5 _x24)
  have h8 : ¬ p 2 5 := fun t => c6981 h t _x21 _x22 _x2 _x24 _x23 _x27
  have h9 : p 4 7 := Classical.byContradiction (fun t => c1901 h h1 _x2 h8 h5 _x24 t)
  have h10 : p 2 7 := Classical.byContradiction (fun t => c1933 h h1 h6 _x24 h5 h8 t)
  have h11 : ¬ p 1 7 := fun t => c2560 h t h4 _x21 h3 _x23 h9
  have h12 : ¬ p 3 4 := fun t => c2556 h h4 h7 _x27 h9 t _x21
  have h13 : ¬ p 2 3 := fun t => c2410 h h4 h7 _x27 h10 t _x21
  exact c359 h h1 h6 h12 h13 h0 h11
theorem c6983 (_x4 : ¬ p 0 4) (_x22 : ¬ p 3 7) (_x2 : ¬ p 0 2) (_x24 : ¬ p 4 6) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 7 := fun t => c6973 h t _x24 _x23 _x27
  have h1 : ¬ p 3 6 := fun t => c6982 h t _x22 _x2 _x24 _x23 _x27
  have h2 : p 2 4 := Classical.byContradiction (fun t => c1757 h h0 _x2 t _x24 h1 _x22)
  have h3 : ¬ p 1 2 := fun t => c6978 h t _x22 _x2 _x24 _x23 _x27
  have h4 : p 3 5 := Classical.byContradiction (fun t => c6831 h t _x23 _x27)
  have h5 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h6 : p 2 7 := Classical.byContradiction (fun t => c1771 h _x4 _x2 t _x22 h1 _x24)
  have h7 : p 1 3 := Classical.byContradiction (fun t => c171 h _x4 _x2 h3 t h1 _x24)
  have h8 : ¬ p 2 6 := fun t => c2384 h h5 h7 h4 _x27 h6 t
  have h9 : ¬ p 1 7 := fun t => c2234 h t h7 h4 _x23 h2 h6
  exact c967 h h0 _x4 _x24 h8 h3 h9
theorem c6984 (_x22 : ¬ p 3 7) (_x2 : ¬ p 0 2) (_x24 : ¬ p 4 6) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 7 := fun t => c6973 h t _x24 _x23 _x27
  have h1 : p 0 1 := Classical.byContradiction (fun t => c6957 h t _x23 _x27)
  have h2 : p 3 5 := Classical.byContradiction (fun t => c6831 h t _x23 _x27)
  have h3 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h4 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h5 : ¬ p 3 6 := fun t => c6982 h t _x22 _x2 _x24 _x23 _x27
  have h6 : p 2 4 := Classical.byContradiction (fun t => c1757 h h0 _x2 t _x24 h5 _x22)
  have h7 : p 2 5 := Classical.byContradiction (fun t => c1829 h h0 _x2 t h4 h5 _x22)
  have h8 : p 0 4 := Classical.byContradiction (fun t => c6983 h t _x22 _x2 _x24 _x23 _x27)
  have h9 : ¬ p 1 7 := fun t => c838 h h8 h1 t _x27 h7 h6
  have h10 : ¬ p 2 6 := fun t => c712 h h8 h1 h3 t h7 _x23
  have h11 : ¬ p 1 3 := fun t => c22 h h8 h1 t h2 h7 h6
  exact c637 h h0 _x2 h10 h5 h11 h9
theorem c6985 (_x4 : p 0 4) (_x21 : ¬ p 3 6) (_x22 : p 3 7) (_x2 : ¬ p 0 2) (_x7 : ¬ p 0 7) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : p 0 1 := Classical.byContradiction (fun t => c6957 h t _x23 _x27)
  have h1 : p 3 5 := Classical.byContradiction (fun t => c6831 h t _x23 _x27)
  have h2 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h3 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h4 : ¬ p 1 3 := fun t => c1188 h _x4 h0 t _x22 _x27 _x23
  have h5 : ¬ p 1 7 := fun t => c1216 h _x4 h0 t _x22 h1 _x23
  have h6 : p 2 6 := Classical.byContradiction (fun t => c637 h _x7 _x2 t _x21 h4 h5)
  have h7 : p 0 5 := Classical.byContradiction (fun t => c1423 h _x7 t h3 _x21 h4 h5)
  have h8 : ¬ p 2 5 := fun t => c712 h _x4 h0 h2 h6 t _x23
  have h9 : ¬ p 2 7 := fun t => c996 h h7 h0 h2 h6 t _x27
  exact c2389 h h5 h4 _x21 h3 h8 h9
theorem c6986 (_x17 : p 2 6) (_x9 : p 1 3) (_x4 : ¬ p 0 4) (_x22 : p 3 7) (_x7 : ¬ p 0 7) (_x24 : ¬ p 4 6) (_x20 : p 3 5) (_x27 : p 5 7) : False := by
  have h0 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h1 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h2 : ¬ p 2 5 := fun t => c2396 h h0 _x9 _x22 _x27 t _x17
  have h3 : ¬ p 2 7 := fun t => c2384 h h0 _x9 _x20 _x27 t _x17
  exact c1933 h _x7 _x4 _x24 h1 h2 h3
theorem c6987 (_x13 : ¬ p 1 7) (_x21 : ¬ p 3 6) (_x2 : ¬ p 0 2) (_x24 : ¬ p 4 6) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 7 := fun t => c6973 h t _x24 _x23 _x27
  have h1 : p 3 7 := Classical.byContradiction (fun t => c6984 h t _x2 _x24 _x23 _x27)
  have h2 : ¬ p 0 4 := fun t => c6985 h t _x21 h1 _x2 h0 _x23 _x27
  have h3 : p 0 1 := Classical.byContradiction (fun t => c6957 h t _x23 _x27)
  have h4 : p 3 5 := Classical.byContradiction (fun t => c6831 h t _x23 _x27)
  have h5 : p 1 3 := Classical.byContradiction (fun t => c1351 h h0 h2 _x24 _x21 t _x13)
  have h6 : ¬ p 2 6 := fun t => c6986 h t h5 h2 h1 h0 _x24 h4 _x27
  have h7 : p 1 2 := Classical.byContradiction (fun t => c967 h h0 h2 _x24 h6 t _x13)
  have h8 : p 1 4 := Classical.byContradiction (fun t => c949 h h0 _x2 h6 _x24 t _x13)
  have h9 : ¬ p 2 4 := fun t => c2180 h h5 h7 t _x23 _x27 h1
  have h10 : ¬ p 0 3 := fun t => c1196 h t h3 h8 _x23 _x27 h1
  have h11 : ¬ p 2 7 := fun t => c2200 h h8 h7 t h1 h4 _x23
  exact c1789 h h0 h10 _x21 _x24 h9 h11
theorem c6988 (_x18 : ¬ p 2 7) (_x9 : p 1 3) (_x13 : p 1 7) (_x4 : ¬ p 0 4) (_x21 : ¬ p 3 6) (_x24 : ¬ p 4 6) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 7 := fun t => c6973 h t _x24 _x23 _x27
  have h1 : p 0 1 := Classical.byContradiction (fun t => c6957 h t _x23 _x27)
  have h2 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h3 : p 2 3 := Classical.byContradiction (fun t => c1807 h h0 _x4 _x24 _x21 t _x18)
  have h4 : p 2 5 := Classical.byContradiction (fun t => c1933 h h0 _x4 _x24 h2 t _x18)
  have h5 : ¬ p 0 3 := fun t => c526 h t h1 _x13 _x27 h4 h3
  have h6 : ¬ p 2 4 := fun t => c2210 h _x13 _x9 h3 t _x23 _x27
  exact c1789 h h0 h5 _x21 _x24 h6 _x18
theorem c6989 (_x3 : ¬ p 0 3) (_x15 : ¬ p 2 4) (_x18 : p 2 7) (_x17 : ¬ p 2 6) (_x9 : p 1 3) (_x4 : ¬ p 0 4) (_x21 : ¬ p 3 6) (_x22 : p 3 7) (_x2 : ¬ p 0 2) (_x7 : ¬ p 0 7) (_x24 : ¬ p 4 6) (_x20 : p 3 5) (_x23 : p 4 5) (_x26 : ¬ p 5 6) : False := by
  have h0 : p 4 7 := Classical.byContradiction (fun t => c1785 h _x7 _x3 _x21 _x17 _x15 t)
  have h1 : p 2 5 := Classical.byContradiction (fun t => c1595 h _x4 _x3 _x21 _x26 t _x15)
  have h2 : ¬ p 1 2 := fun t => c2204 h _x9 t _x18 h0 _x23 _x20
  have h3 : ¬ p 1 4 := fun t => c2240 h t _x9 _x22 _x18 h1 _x23
  exact c175 h _x3 _x2 h2 h3 _x24 _x21
theorem c6990 (_x9 : p 1 3) (_x21 : ¬ p 3 6) (_x2 : ¬ p 0 2) (_x24 : ¬ p 4 6) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : p 1 7 := Classical.byContradiction (fun t => c6987 h t _x21 _x2 _x24 _x23 _x27)
  have h1 : ¬ p 0 7 := fun t => c6973 h t _x24 _x23 _x27
  have h2 : p 3 7 := Classical.byContradiction (fun t => c6984 h t _x2 _x24 _x23 _x27)
  have h3 : ¬ p 0 4 := fun t => c6985 h t _x21 h2 _x2 h1 _x23 _x27
  have h4 : p 0 1 := Classical.byContradiction (fun t => c6957 h t _x23 _x27)
  have h5 : p 3 5 := Classical.byContradiction (fun t => c6831 h t _x23 _x27)
  have h6 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h7 : ¬ p 2 6 := fun t => c6986 h t _x9 h3 h2 h1 _x24 h5 _x27
  have h8 : p 2 7 := Classical.byContradiction (fun t => c6988 h t _x9 h0 h3 _x21 _x24 _x23 _x27)
  have h9 : ¬ p 2 4 := fun t => c2234 h h0 _x9 h5 _x23 t h8
  have h10 : p 0 3 := Classical.byContradiction (fun t => c6989 h t h9 h8 h7 _x9 h3 _x21 h2 _x2 h1 _x24 h5 _x23 h6)
  have h11 : ¬ p 4 7 := fun t => c1220 h h10 h4 h0 t _x23 h5
  have h12 : ¬ p 2 5 := fun t => c520 h h10 h4 h0 h8 t h5
  exact c1901 h h1 _x2 h12 h6 _x24 h11
theorem c6991 (_x18 : p 2 7) (_x8 : p 1 2) (_x9 : ¬ p 1 3) (_x4 : ¬ p 0 4) (_x21 : ¬ p 3 6) (_x22 : p 3 7) (_x1 : p 0 1) (_x20 : p 3 5) (_x23 : p 4 5) (_x26 : ¬ p 5 6) : False := by
  have h0 : ¬ p 0 5 := fun t => c490 h t _x1 _x8 _x18 _x22 _x20
  have h1 : ¬ p 1 4 := fun t => c2200 h t _x8 _x18 _x22 _x20 _x23
  exact c1143 h h0 _x4 h1 _x9 _x21 _x26
theorem c6992 (_x21 : ¬ p 3 6) (_x2 : ¬ p 0 2) (_x24 : ¬ p 4 6) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : p 3 7 := Classical.byContradiction (fun t => c6984 h t _x2 _x24 _x23 _x27)
  have h1 : ¬ p 0 7 := fun t => c6973 h t _x24 _x23 _x27
  have h2 : p 0 1 := Classical.byContradiction (fun t => c6957 h t _x23 _x27)
  have h3 : p 3 5 := Classical.byContradiction (fun t => c6831 h t _x23 _x27)
  have h4 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h5 : ¬ p 0 4 := fun t => c6985 h t _x21 h0 _x2 h1 _x23 _x27
  have h6 : p 1 7 := Classical.byContradiction (fun t => c6987 h t _x21 _x2 _x24 _x23 _x27)
  have h7 : ¬ p 1 3 := fun t => c6990 h t _x21 _x2 _x24 _x23 _x27
  have h8 : p 1 2 := Classical.byContradiction (fun t => c171 h h5 _x2 t h7 _x21 _x24)
  have h9 : ¬ p 2 4 := fun t => c2178 h h6 h8 t _x23 h3 h0
  have h10 : ¬ p 2 7 := fun t => c6991 h t h8 h7 h5 _x21 h0 h2 h3 _x23 h4
  have h11 : p 2 3 := Classical.byContradiction (fun t => c1807 h h1 h5 _x24 _x21 t h10)
  have h12 : p 2 5 := Classical.byContradiction (fun t => c1933 h h1 h5 _x24 h4 t h10)
  have h13 : p 0 3 := Classical.byContradiction (fun t => c1789 h h1 t _x21 _x24 h9 h10)
  exact c526 h h13 h2 h6 _x27 h12 h11
theorem c6993 (_x2 : ¬ p 0 2) (_x24 : ¬ p 4 6) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 7 := fun t => c6973 h t _x24 _x23 _x27
  have h1 : p 0 1 := Classical.byContradiction (fun t => c6957 h t _x23 _x27)
  have h2 : p 3 5 := Classical.byContradiction (fun t => c6831 h t _x23 _x27)
  have h3 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h4 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h5 : p 3 7 := Classical.byContradiction (fun t => c6984 h t _x2 _x24 _x23 _x27)
  have h6 : p 3 6 := Classical.byContradiction (fun t => c6992 h t _x2 _x24 _x23 _x27)
  have h7 : ¬ p 0 5 := fun t => c1380 h t h1 h3 h6 h5 _x27
  have h8 : ¬ p 1 4 := fun t => c2528 h h3 t _x23 _x27 h5 h6
  have h9 : p 1 7 := Classical.byContradiction (fun t => c1495 h h0 h7 h4 _x24 h8 t)
  have h10 : p 1 2 := Classical.byContradiction (fun t => c723 h h7 _x2 t h8 _x24 h4)
  have h11 : ¬ p 4 7 := fun t => c2560 h h9 h3 h6 h2 _x23 t
  have h12 : ¬ p 2 6 := fun t => c2362 h h9 h10 t h6 h2 _x27
  have h13 : ¬ p 2 4 := fun t => c2178 h h9 h10 t _x23 h2 h5
  exact c1949 h h0 h7 h4 h12 h13 h11
theorem c6994 (_x21 : p 3 6) (_x22 : p 3 7) (_x24 : ¬ p 4 6) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : p 0 2 := Classical.byContradiction (fun t => c6993 h t _x24 _x23 _x27)
  have h1 : ¬ p 0 7 := fun t => c6973 h t _x24 _x23 _x27
  have h2 : p 0 1 := Classical.byContradiction (fun t => c6957 h t _x23 _x27)
  have h3 : p 3 5 := Classical.byContradiction (fun t => c6831 h t _x23 _x27)
  have h4 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h5 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h6 : ¬ p 2 7 := fun t => c616 h h0 h2 h4 _x21 _x22 t
  have h7 : ¬ p 2 5 := fun t => c404 h h0 h2 h4 _x21 h3 t
  have h8 : ¬ p 0 4 := fun t => c1096 h t h2 h4 _x21 h3 _x23
  exact c1933 h h1 h8 _x24 h5 h7 h6
theorem c6995 (_x14 : p 2 3) (_x4 : ¬ p 0 4) (_x21 : ¬ p 3 6) (_x22 : p 3 7) (_x2 : p 0 2) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 3 := fun t => c5541 h t _x2
  have h1 : p 0 1 := Classical.byContradiction (fun t => c6957 h t _x23 _x27)
  have h2 : p 3 5 := Classical.byContradiction (fun t => c6831 h t _x23 _x27)
  have h3 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h4 : ¬ p 1 4 := fun t => c36 h _x2 h1 t _x23 h2 _x14
  have h5 : ¬ p 1 5 := fun t => c516 h _x2 h1 t _x27 _x22 _x14
  exact c1139 h _x4 h0 _x21 h3 h5 h4
theorem c6996 (_x4 : ¬ p 0 4) (_x22 : p 3 7) (_x24 : ¬ p 4 6) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 3 6 := fun t => c6994 h t _x22 _x24 _x23 _x27
  have h1 : p 0 2 := Classical.byContradiction (fun t => c6993 h t _x24 _x23 _x27)
  have h2 : ¬ p 0 3 := fun t => c5541 h t h1
  have h3 : ¬ p 0 7 := fun t => c6973 h t _x24 _x23 _x27
  have h4 : p 0 1 := Classical.byContradiction (fun t => c6957 h t _x23 _x27)
  have h5 : p 3 5 := Classical.byContradiction (fun t => c6831 h t _x23 _x27)
  have h6 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h7 : ¬ p 2 3 := fun t => c6995 h t _x4 h0 _x22 h1 _x23 _x27
  have h8 : p 2 5 := Classical.byContradiction (fun t => c1567 h _x4 h2 h7 t h6 _x24)
  have h9 : ¬ p 1 3 := fun t => c504 h h1 h4 t _x22 _x27 h8
  have h10 : ¬ p 1 7 := fun t => c524 h h1 h4 t _x22 h5 h8
  exact c1351 h h3 _x4 _x24 h0 h9 h10
theorem c6997 (_x22 : p 3 7) (_x24 : ¬ p 4 6) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : p 0 2 := Classical.byContradiction (fun t => c6993 h t _x24 _x23 _x27)
  have h1 : p 0 1 := Classical.byContradiction (fun t => c6957 h t _x23 _x27)
  have h2 : p 3 5 := Classical.byContradiction (fun t => c6831 h t _x23 _x27)
  have h3 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h4 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h5 : ¬ p 3 6 := fun t => c6994 h t _x22 _x24 _x23 _x27
  have h6 : p 0 4 := Classical.byContradiction (fun t => c6996 h t _x22 _x24 _x23 _x27)
  have h7 : ¬ p 2 7 := fun t => c1672 h h6 h0 t _x22 h2 _x23
  have h8 : ¬ p 1 3 := fun t => c1188 h h6 h1 t _x22 _x27 _x23
  have h9 : ¬ p 2 3 := fun t => c1644 h h6 h0 t _x22 _x27 _x23
  have h10 : ¬ p 1 7 := fun t => c1216 h h6 h1 t _x22 h2 _x23
  have h11 : p 2 5 := Classical.byContradiction (fun t => c2389 h h10 h8 h5 h4 t h7)
  have h12 : ¬ p 4 7 := fun t => c1660 h h6 h0 h11 h2 _x22 t
  have h13 : ¬ p 2 6 := fun t => c712 h h6 h1 h3 t h11 _x23
  exact c2305 h h10 h8 h9 h13 _x24 h12
theorem c6998 (_x16 : p 2 5) (_x14 : ¬ p 2 3) (_x4 : p 0 4) (_x21 : ¬ p 3 6) (_x24 : ¬ p 4 6) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : p 0 2 := Classical.byContradiction (fun t => c6993 h t _x24 _x23 _x27)
  have h1 : ¬ p 0 3 := fun t => c5541 h t h0
  have h2 : ¬ p 0 7 := fun t => c6973 h t _x24 _x23 _x27
  have h3 : p 0 1 := Classical.byContradiction (fun t => c6957 h t _x23 _x27)
  have h4 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h5 : ¬ p 1 2 := fun t => c6974 h _x4 _x16 t _x24 _x23 _x27
  have h6 : ¬ p 2 6 := fun t => c712 h _x4 h3 h4 t _x16 _x23
  have h7 : p 4 7 := Classical.byContradiction (fun t => c1777 h h2 h1 _x14 h6 _x24 t)
  have h8 : p 1 7 := Classical.byContradiction (fun t => c655 h h2 h1 _x21 h6 h5 t)
  exact c836 h h0 h3 h8 h7 _x23 _x16
theorem c6999 (_x14 : ¬ p 2 3) (_x4 : p 0 4) (_x21 : ¬ p 3 6) (_x24 : ¬ p 4 6) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 3 7 := fun t => c6997 h t _x24 _x23 _x27
  have h1 : p 0 2 := Classical.byContradiction (fun t => c6993 h t _x24 _x23 _x27)
  have h2 : ¬ p 0 3 := fun t => c5541 h t h1
  have h3 : ¬ p 0 7 := fun t => c6973 h t _x24 _x23 _x27
  have h4 : p 0 1 := Classical.byContradiction (fun t => c6957 h t _x23 _x27)
  have h5 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h6 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h7 : ¬ p 2 5 := fun t => c6998 h t _x14 _x4 _x21 _x24 _x23 _x27
  have h8 : p 4 7 := Classical.byContradiction (fun t => c2587 h h7 _x14 h0 t _x24 h6)
  have h9 : p 2 7 := Classical.byContradiction (fun t => c1861 h h3 h2 _x21 h6 h7 t)
  have h10 : p 0 6 := Classical.byContradiction (fun t => c1893 h h3 t h6 h7 _x14 h0)
  have h11 : ¬ p 2 6 := fun t => c924 h _x4 h4 h5 t h9 h8
  have h12 : ¬ p 1 2 := fun t => c804 h _x4 h4 t h9 _x27 _x23
  have h13 : ¬ p 1 7 := fun t => c1472 h h10 _x4 _x23 _x27 t h5
  exact c655 h h3 h2 _x21 h11 h12 h13
theorem c7000 (_x14 : p 2 3) (_x21 : ¬ p 3 6) (_x24 : ¬ p 4 6) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : p 0 2 := Classical.byContradiction (fun t => c6993 h t _x24 _x23 _x27)
  have h1 : ¬ p 0 3 := fun t => c5541 h t h0
  have h2 : ¬ p 0 7 := fun t => c6973 h t _x24 _x23 _x27
  have h3 : p 0 1 := Classical.byContradiction (fun t => c6957 h t _x23 _x27)
  have h4 : p 3 5 := Classical.byContradiction (fun t => c6831 h t _x23 _x27)
  have h5 : ¬ p 1 4 := fun t => c36 h h0 h3 t _x23 h4 _x14
  have h6 : ¬ p 1 7 := fun t => c528 h h0 h3 t _x27 h4 _x14
  exact c1333 h h2 h1 _x21 _x24 h5 h6
theorem c7001 (_x21 : ¬ p 3 6) (_x24 : ¬ p 4 6) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 3 7 := fun t => c6997 h t _x24 _x23 _x27
  have h1 : ¬ p 0 7 := fun t => c6973 h t _x24 _x23 _x27
  have h2 : p 0 1 := Classical.byContradiction (fun t => c6957 h t _x23 _x27)
  have h3 : p 3 5 := Classical.byContradiction (fun t => c6831 h t _x23 _x27)
  have h4 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h5 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h6 : ¬ p 2 3 := fun t => c7000 h t _x21 _x24 _x23 _x27
  have h7 : ¬ p 0 4 := fun t => c6999 h h6 t _x21 _x24 _x23 _x27
  have h8 : p 2 6 := Classical.byContradiction (fun t => c1805 h h1 h7 _x24 t h6 h0)
  have h9 : p 2 7 := Classical.byContradiction (fun t => c1807 h h1 h7 _x24 _x21 h6 t)
  have h10 : ¬ p 1 4 := fun t => c2456 h h4 t _x23 _x27 h9 h8
  have h11 : ¬ p 0 5 := fun t => c996 h t h2 h4 h8 h9 _x27
  have h12 : ¬ p 1 3 := fun t => c2384 h h4 t h3 _x27 h9 h8
  exact c1143 h h11 h7 h10 h12 _x21 h5
theorem c7002 (_x24 : ¬ p 4 6) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : p 0 1 := Classical.byContradiction (fun t => c6957 h t _x23 _x27)
  have h1 : p 3 5 := Classical.byContradiction (fun t => c6831 h t _x23 _x27)
  have h2 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h3 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h4 : ¬ p 0 7 := fun t => c6973 h t _x24 _x23 _x27
  have h5 : p 0 2 := Classical.byContradiction (fun t => c6993 h t _x24 _x23 _x27)
  have h6 : ¬ p 0 3 := fun t => c5541 h t h5
  have h7 : p 3 6 := Classical.byContradiction (fun t => c7001 h t _x24 _x23 _x27)
  have h8 : ¬ p 2 5 := fun t => c404 h h5 h0 h2 h7 h1 t
  have h9 : ¬ p 0 4 := fun t => c1096 h t h0 h2 h7 h1 _x23
  have h10 : p 2 7 := Classical.byContradiction (fun t => c1933 h h4 h9 _x24 h3 h8 t)
  have h11 : ¬ p 1 2 := fun t => c2374 h h2 t h10 _x27 h1 h7
  have h12 : ¬ p 1 3 := fun t => c500 h h5 h0 t h1 _x27 h10
  have h13 : ¬ p 0 6 := fun t => c1846 h t h5 h10 _x27 h1 h7
  exact c445 h h13 h6 h12 h11 h8 h3
theorem c7003 (_x9 : ¬ p 1 3) (_x14 : ¬ p 2 3) (_x15 : ¬ p 2 4) (_x8 : ¬ p 1 2) (_x4 : ¬ p 0 4) (_x7 : ¬ p 0 7) (_x24 : p 4 6) (_x20 : p 3 5) (_x23 : p 4 5) (_x12 : p 1 6) : False := by
  have h0 : p 3 7 := Classical.byContradiction (fun t => c353 h _x7 _x4 _x15 _x8 _x9 t)
  have h1 : p 1 7 := Classical.byContradiction (fun t => c355 h _x7 _x4 _x15 _x14 _x9 t)
  exact c2564 h h1 _x12 _x24 _x23 _x20 h0
theorem c7004 (_x18 : p 2 7) (_x21 : p 3 6) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : p 0 1 := Classical.byContradiction (fun t => c6957 h t _x23 _x27)
  have h1 : p 3 5 := Classical.byContradiction (fun t => c6831 h t _x23 _x27)
  have h2 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h3 : ¬ p 0 4 := fun t => c1096 h t h0 h2 _x21 h1 _x23
  have h4 : p 4 6 := Classical.byContradiction (fun t => c7002 h t _x23 _x27)
  have h5 : ¬ p 0 7 := fun t => c1450 h t h0 h2 h4 _x23 _x27
  have h6 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h7 : ¬ p 1 2 := fun t => c2374 h h2 t _x18 _x27 h1 _x21
  have h8 : ¬ p 2 4 := fun t => c2602 h _x18 t h4 _x21 h1 _x27
  have h9 : ¬ p 2 3 := fun t => c2578 h _x18 t _x21 h4 _x23 _x27
  have h10 : p 1 3 := Classical.byContradiction (fun t => c7003 h t h9 h8 h7 h3 h5 h4 h1 _x23 h2)
  have h11 : ¬ p 4 7 := fun t => c2504 h h2 h10 h1 _x27 t h4
  have h12 : ¬ p 2 6 := fun t => c2384 h h2 h10 h1 _x27 _x18 t
  have h13 : ¬ p 0 5 := fun t => c1066 h t h0 h10 _x21 h4 _x23
  exact c1949 h h5 h13 h6 h12 h8 h11
theorem c7005 (_x9 : p 1 3) (_x21 : p 3 6) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 2 7 := fun t => c7004 h t _x21 _x23 _x27
  have h1 : p 0 1 := Classical.byContradiction (fun t => c6957 h t _x23 _x27)
  have h2 : p 3 5 := Classical.byContradiction (fun t => c6831 h t _x23 _x27)
  have h3 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h4 : ¬ p 0 4 := fun t => c1096 h t h1 h3 _x21 h2 _x23
  have h5 : p 4 6 := Classical.byContradiction (fun t => c7002 h t _x23 _x27)
  have h6 : ¬ p 0 3 := fun t => c1100 h t h1 h3 h5 _x23 h2
  have h7 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h8 : ¬ p 4 7 := fun t => c2504 h h3 _x9 h2 _x27 t h5
  have h9 : ¬ p 3 7 := fun t => c2518 h h3 _x9 t _x27 _x23 h5
  have h10 : ¬ p 0 6 := fun t => c1062 h t h1 _x9 h2 _x23 h5
  have h11 : ¬ p 1 7 := fun t => c2506 h t _x9 _x21 h5 _x23 _x27
  have h12 : ¬ p 0 5 := fun t => c1066 h t h1 _x9 _x21 h5 _x23
  have h13 : p 1 5 := Classical.byContradiction (fun t => c1479 h h10 h4 h8 h11 t h7)
  have h14 : p 2 5 := Classical.byContradiction (fun t => c1935 h h10 h4 h8 h0 t h7)
  have h15 : p 2 6 := Classical.byContradiction (fun t => c1865 h h12 h6 h9 h0 t h7)
  have h16 : ¬ p 0 2 := fun t => c716 h t h1 h3 h5 _x23 h14
  have h17 : ¬ p 1 2 := fun t => c2072 h _x9 t h14 _x23 h5 _x21
  have h18 : ¬ p 3 4 := fun t => c2108 h h13 _x9 t h5 h15 h14
  exact c299 h h6 h16 h17 h11 h8 h18
theorem c7006 (_x8 : ¬ p 1 2) (_x21 : p 3 6) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 1 3 := fun t => c7005 h t _x21 _x23 _x27
  have h1 : ¬ p 2 7 := fun t => c7004 h t _x21 _x23 _x27
  have h2 : p 0 1 := Classical.byContradiction (fun t => c6957 h t _x23 _x27)
  have h3 : p 3 5 := Classical.byContradiction (fun t => c6831 h t _x23 _x27)
  have h4 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h5 : ¬ p 0 4 := fun t => c1096 h t h2 h4 _x21 h3 _x23
  have h6 : p 4 6 := Classical.byContradiction (fun t => c7002 h t _x23 _x27)
  have h7 : ¬ p 0 3 := fun t => c1100 h t h2 h4 h6 _x23 h3
  have h8 : ¬ p 0 7 := fun t => c1450 h t h2 h4 h6 _x23 _x27
  have h9 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h10 : p 3 4 := Classical.byContradiction (fun t => c357 h h8 h5 t h0 _x8 h1)
  have h11 : p 4 7 := Classical.byContradiction (fun t => c327 h h5 h7 h0 _x8 h1 t)
  have h12 : ¬ p 0 5 := fun t => c1094 h t h2 h4 _x21 h10 _x23
  have h13 : ¬ p 1 5 := fun t => c2556 h h4 t _x27 h11 h10 _x21
  have h14 : p 2 3 := Classical.byContradiction (fun t => c591 h h8 h12 h13 h0 t h1)
  have h15 : p 2 6 := Classical.byContradiction (fun t => c447 h h12 h7 h0 _x8 t h9)
  have h16 : p 3 7 := Classical.byContradiction (fun t => c587 h h12 h7 t h1 _x8 h13)
  exact c2590 h h15 h14 h16 _x27 _x23 h6
theorem c7007 (_x21 : p 3 6) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : p 3 5 := Classical.byContradiction (fun t => c6831 h t _x23 _x27)
  have h1 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h2 : p 0 1 := Classical.byContradiction (fun t => c6957 h t _x23 _x27)
  have h3 : p 4 6 := Classical.byContradiction (fun t => c7002 h t _x23 _x27)
  have h4 : ¬ p 0 3 := fun t => c1100 h t h2 h1 h3 _x23 h0
  have h5 : ¬ p 0 7 := fun t => c1450 h t h2 h1 h3 _x23 _x27
  have h6 : ¬ p 0 4 := fun t => c1096 h t h2 h1 _x21 h0 _x23
  have h7 : ¬ p 2 7 := fun t => c7004 h t _x21 _x23 _x27
  have h8 : ¬ p 1 3 := fun t => c7005 h t _x21 _x23 _x27
  have h9 : p 1 2 := Classical.byContradiction (fun t => c7006 h t _x21 _x23 _x27)
  have h10 : ¬ p 2 3 := fun t => c2046 h h1 h9 t h0 _x23 h3
  have h11 : ¬ p 2 4 := fun t => c2058 h h1 h9 t _x23 h0 _x21
  have h12 : p 1 4 := Classical.byContradiction (fun t => c351 h h5 h6 t h8 h10 h7)
  have h13 : p 1 7 := Classical.byContradiction (fun t => c331 h h6 h4 h8 t h7 h11)
  exact c2530 h h13 h12 h3 _x21 h0 _x27
theorem c7008 (_x8 : p 1 2) (_x18 : ¬ p 2 7) (_x4 : ¬ p 0 4) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : p 3 5 := Classical.byContradiction (fun t => c6831 h t _x23 _x27)
  have h1 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h2 : p 0 1 := Classical.byContradiction (fun t => c6957 h t _x23 _x27)
  have h3 : p 4 6 := Classical.byContradiction (fun t => c7002 h t _x23 _x27)
  have h4 : ¬ p 0 3 := fun t => c1100 h t h2 h1 h3 _x23 h0
  have h5 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h6 : ¬ p 3 6 := fun t => c7007 h t _x23 _x27
  have h7 : ¬ p 0 7 := fun t => c1450 h t h2 h1 h3 _x23 _x27
  have h8 : p 2 5 := Classical.byContradiction (fun t => c1861 h h7 h4 h6 h5 t _x18)
  have h9 : ¬ p 2 3 := fun t => c2046 h h1 _x8 t h0 _x23 h3
  have h10 : ¬ p 0 6 := fun t => c678 h t h2 _x8 h8 _x23 h3
  have h11 : ¬ p 4 7 := fun t => c2432 h h1 _x8 h8 _x27 t h3
  exact c1809 h h10 _x4 h11 _x18 h9 h6
theorem c7009 (_x9 : ¬ p 1 3) (_x11 : p 1 5) (_x8 : ¬ p 1 2) (_x18 : ¬ p 2 7) (_x4 : ¬ p 0 4) (_x21 : ¬ p 3 6) (_x7 : ¬ p 0 7) (_x24 : p 4 6) (_x1 : p 0 1) (_x20 : p 3 5) : False := by
  have h0 : p 0 6 := Classical.byContradiction (fun t => c669 h _x7 t _x21 _x9 _x8 _x18)
  have h1 : p 3 4 := Classical.byContradiction (fun t => c357 h _x7 _x4 t _x9 _x8 _x18)
  exact c1082 h h0 _x1 _x11 _x20 h1 _x24
theorem c7010 (_x18 : ¬ p 2 7) (_x4 : ¬ p 0 4) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 3 6 := fun t => c7007 h t _x23 _x27
  have h1 : p 3 5 := Classical.byContradiction (fun t => c6831 h t _x23 _x27)
  have h2 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h3 : p 0 1 := Classical.byContradiction (fun t => c6957 h t _x23 _x27)
  have h4 : p 4 6 := Classical.byContradiction (fun t => c7002 h t _x23 _x27)
  have h5 : ¬ p 0 3 := fun t => c1100 h t h3 h2 h4 _x23 h1
  have h6 : ¬ p 0 7 := fun t => c1450 h t h3 h2 h4 _x23 _x27
  have h7 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h8 : p 2 5 := Classical.byContradiction (fun t => c1861 h h6 h5 h0 h7 t _x18)
  have h9 : ¬ p 0 2 := fun t => c716 h t h3 h2 h4 _x23 h8
  have h10 : ¬ p 1 2 := fun t => c7008 h t _x18 _x4 _x23 _x27
  have h11 : p 1 5 := Classical.byContradiction (fun t => c415 h h5 h9 h10 t h7 h0)
  have h12 : p 1 3 := Classical.byContradiction (fun t => c7009 h t h11 h10 _x18 _x4 h0 h6 h4 h3 h1)
  have h13 : ¬ p 4 7 := fun t => c2504 h h2 h12 h1 _x27 t h4
  have h14 : ¬ p 3 7 := fun t => c2518 h h2 h12 t _x27 _x23 h4
  have h15 : ¬ p 0 6 := fun t => c1062 h t h3 h12 h1 _x23 h4
  have h16 : ¬ p 2 4 := fun t => c2110 h h2 h12 h1 h8 t h4
  exact c1759 h h15 h9 h16 h13 h14 h0
theorem c7011 (_x9 : p 1 3) (_x4 : ¬ p 0 4) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : p 2 7 := Classical.byContradiction (fun t => c7010 h t _x4 _x23 _x27)
  have h1 : ¬ p 3 6 := fun t => c7007 h t _x23 _x27
  have h2 : p 4 6 := Classical.byContradiction (fun t => c7002 h t _x23 _x27)
  have h3 : p 0 1 := Classical.byContradiction (fun t => c6957 h t _x23 _x27)
  have h4 : p 3 5 := Classical.byContradiction (fun t => c6831 h t _x23 _x27)
  have h5 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h6 : ¬ p 4 7 := fun t => c2504 h h5 _x9 h4 _x27 t h2
  have h7 : ¬ p 3 7 := fun t => c2518 h h5 _x9 t _x27 _x23 h2
  have h8 : ¬ p 0 2 := fun t => c500 h t h3 _x9 h4 _x27 h0
  have h9 : ¬ p 2 6 := fun t => c2384 h h5 _x9 h4 _x27 h0 t
  exact c1763 h _x4 h8 h9 h1 h7 h6
theorem c7012 (_x6 : ¬ p 0 6) (_x4 : ¬ p 0 4) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 1 3 := fun t => c7011 h t _x4 _x23 _x27
  have h1 : p 4 6 := Classical.byContradiction (fun t => c7002 h t _x23 _x27)
  have h2 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h3 : p 2 7 := Classical.byContradiction (fun t => c7010 h t _x4 _x23 _x27)
  have h4 : ¬ p 1 2 := fun t => c2446 h h2 t h3 _x27 _x23 h1
  have h5 : ¬ p 3 6 := fun t => c7007 h t _x23 _x27
  have h6 : p 3 5 := Classical.byContradiction (fun t => c6831 h t _x23 _x27)
  have h7 : p 0 1 := Classical.byContradiction (fun t => c6957 h t _x23 _x27)
  have h8 : ¬ p 0 3 := fun t => c1100 h t h7 h2 h1 _x23 h6
  have h9 : ¬ p 0 7 := fun t => c1450 h t h7 h2 h1 _x23 _x27
  have h10 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h11 : p 2 4 := Classical.byContradiction (fun t => c233 h _x6 _x4 t h4 h0 h5)
  have h12 : p 2 5 := Classical.byContradiction (fun t => c445 h _x6 h8 h0 h4 t h10)
  have h13 : ¬ p 1 5 := fun t => c2482 h h2 t _x27 h3 h11 h1
  have h14 : ¬ p 1 7 := fun t => c2490 h t h2 h1 h11 h12 _x27
  exact c1405 h h9 h8 h5 h10 h13 h14
theorem c7013 (_x4 : ¬ p 0 4) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 3 6 := fun t => c7007 h t _x23 _x27
  have h1 : p 3 5 := Classical.byContradiction (fun t => c6831 h t _x23 _x27)
  have h2 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h3 : p 0 1 := Classical.byContradiction (fun t => c6957 h t _x23 _x27)
  have h4 : p 4 6 := Classical.byContradiction (fun t => c7002 h t _x23 _x27)
  have h5 : ¬ p 0 3 := fun t => c1100 h t h3 h2 h4 _x23 h1
  have h6 : ¬ p 0 7 := fun t => c1450 h t h3 h2 h4 _x23 _x27
  have h7 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h8 : p 2 7 := Classical.byContradiction (fun t => c7010 h t _x4 _x23 _x27)
  have h9 : ¬ p 1 2 := fun t => c2446 h h2 t h8 _x27 _x23 h4
  have h10 : p 0 6 := Classical.byContradiction (fun t => c7012 h t _x4 _x23 _x27)
  have h11 : ¬ p 0 2 := fun t => c1918 h h10 t h8 _x27 _x23 h4
  have h12 : ¬ p 1 7 := fun t => c1462 h h10 h3 t _x27 _x23 h4
  have h13 : p 1 5 := Classical.byContradiction (fun t => c415 h h5 h11 h9 t h7 h0)
  have h14 : p 2 4 := Classical.byContradiction (fun t => c6919 h h6 h12 h5 h0 h9 h4 t h8 h1 _x27)
  exact c2482 h h2 h13 _x27 h8 h14 h4
theorem c7015 (_x13 : ¬ p 1 7) (_x18 : p 2 7) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : p 0 1 := Classical.byContradiction (fun t => c6957 h t _x23 _x27)
  have h1 : p 0 4 := Classical.byContradiction (fun t => c7013 h t _x23 _x27)
  have h2 : ¬ p 1 2 := fun t => c804 h h1 h0 t _x18 _x27 _x23
  have h3 : ¬ p 3 6 := fun t => c7007 h t _x23 _x27
  have h4 : p 3 5 := Classical.byContradiction (fun t => c6831 h t _x23 _x27)
  have h5 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h6 : p 4 6 := Classical.byContradiction (fun t => c7002 h t _x23 _x27)
  have h7 : ¬ p 0 3 := fun t => c1100 h t h0 h5 h6 _x23 h4
  have h8 : ¬ p 0 7 := fun t => c1450 h t h0 h5 h6 _x23 _x27
  have h9 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h10 : p 2 4 := Classical.byContradiction (fun t => c6919 h h8 _x13 h7 h3 h2 h6 t _x18 h4 _x27)
  have h11 : p 1 5 := Classical.byContradiction (fun t => c1405 h h8 h7 h3 h9 t _x13)
  exact c826 h h1 h0 h11 _x27 _x18 h10
theorem c7016 (_x18 : p 2 7) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : p 0 4 := Classical.byContradiction (fun t => c7013 h t _x23 _x27)
  have h1 : ¬ p 3 6 := fun t => c7007 h t _x23 _x27
  have h2 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h3 : p 0 1 := Classical.byContradiction (fun t => c6957 h t _x23 _x27)
  have h4 : p 4 6 := Classical.byContradiction (fun t => c7002 h t _x23 _x27)
  have h5 : ¬ p 0 7 := fun t => c1450 h t h3 h2 h4 _x23 _x27
  have h6 : p 3 5 := Classical.byContradiction (fun t => c6831 h t _x23 _x27)
  have h7 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h8 : p 1 7 := Classical.byContradiction (fun t => c7015 h t _x18 _x23 _x27)
  have h9 : ¬ p 3 7 := fun t => c2564 h h8 h2 h4 _x23 h6 t
  have h10 : ¬ p 2 5 := fun t => c2492 h h8 h2 h4 _x23 t _x18
  have h11 : ¬ p 0 2 := fun t => c954 h h0 t _x18 h8 h2 h4
  exact c1829 h h5 h11 h10 h7 h1 h9
theorem c7017 (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h1 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h2 : p 3 5 := Classical.byContradiction (fun t => c6831 h t _x23 _x27)
  have h3 : p 0 1 := Classical.byContradiction (fun t => c6957 h t _x23 _x27)
  have h4 : p 4 6 := Classical.byContradiction (fun t => c7002 h t _x23 _x27)
  have h5 : ¬ p 0 7 := fun t => c1450 h t h3 h0 h4 _x23 _x27
  have h6 : ¬ p 0 3 := fun t => c1100 h t h3 h0 h4 _x23 h2
  have h7 : ¬ p 3 6 := fun t => c7007 h t _x23 _x27
  have h8 : p 0 4 := Classical.byContradiction (fun t => c7013 h t _x23 _x27)
  have h9 : ¬ p 2 7 := fun t => c7016 h t _x23 _x27
  have h10 : p 2 5 := Classical.byContradiction (fun t => c1861 h h5 h6 h7 h1 t h9)
  have h11 : ¬ p 0 2 := fun t => c716 h t h3 h0 h4 _x23 h10
  have h12 : ¬ p 3 7 := fun t => c6985 h h8 h7 t h11 h5 _x23 _x27
  have h13 : p 0 5 := Classical.byContradiction (fun t => c1843 h t h11 h9 h12 h7 h1)
  have h14 : ¬ p 3 4 := fun t => c1098 h h13 h3 h0 h4 t h2
  have h15 : ¬ p 2 4 := fun t => c714 h h13 h3 h0 h4 t h10
  have h16 : ¬ p 1 3 := fun t => c1162 h h13 h8 h4 h0 t h2
  have h17 : ¬ p 1 7 := fun t => c1476 h h13 h8 h4 h0 t _x27
  exact c313 h h5 h11 h15 h14 h16 h17
theorem c7018 (_x22 : ¬ p 3 7) (_x16 : p 2 5) (_x2 : ¬ p 0 2) (_x20 : p 3 5) (_x13 : ¬ p 1 7) (_x7 : ¬ p 0 7) (_x18 : ¬ p 2 7) (_x4 : p 0 4) (_x21 : ¬ p 3 6) (_x24 : p 4 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h1 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h2 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h3 : p 2 4 := Classical.byContradiction (fun t => c2597 h _x18 t h0 h2 _x21 _x22)
  have h4 : p 0 5 := Classical.byContradiction (fun t => c1843 h t _x2 _x18 _x22 _x21 h2)
  have h5 : p 1 4 := Classical.byContradiction (fun t => c2525 h _x13 t h0 h2 _x21 _x22)
  have h6 : ¬ p 1 3 := fun t => c2110 h h1 t _x20 _x16 h3 _x24
  have h7 : ¬ p 1 2 := fun t => c778 h h4 _x4 _x24 h1 t _x16
  have h8 : ¬ p 0 6 := fun t => c788 h t h4 _x16 h3 h5 h1
  exact c669 h _x7 h8 _x21 h6 h7 _x18
theorem c7019 (_x15 : p 2 4) (_x16 : p 2 5) (_x2 : ¬ p 0 2) (_x20 : p 3 5) (_x13 : ¬ p 1 7) (_x7 : ¬ p 0 7) (_x18 : ¬ p 2 7) (_x4 : p 0 4) (_x21 : ¬ p 3 6) (_x24 : p 4 6) (_x27 : p 5 7) : False := by
  have h0 : p 3 7 := Classical.byContradiction (fun t => c7018 h t _x16 _x2 _x20 _x13 _x7 _x18 _x4 _x21 _x24 _x27)
  have h1 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h2 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h3 : ¬ p 1 3 := fun t => c2110 h h1 t _x20 _x16 _x15 _x24
  have h4 : ¬ p 0 3 := fun t => c1716 h _x4 t h0 _x27 _x16 _x15
  have h5 : p 0 6 := Classical.byContradiction (fun t => c639 h t _x2 _x18 _x13 h3 _x21)
  have h6 : p 1 5 := Classical.byContradiction (fun t => c1405 h _x7 h4 _x21 h2 t _x13)
  exact c770 h h5 _x4 _x15 _x16 h6 h1
theorem c7020 (_x16 : p 2 5) (_x2 : ¬ p 0 2) (_x20 : p 3 5) (_x13 : ¬ p 1 7) (_x7 : ¬ p 0 7) (_x18 : ¬ p 2 7) (_x4 : p 0 4) (_x21 : ¬ p 3 6) (_x24 : p 4 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h1 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h2 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h3 : p 3 7 := Classical.byContradiction (fun t => c7018 h t _x16 _x2 _x20 _x13 _x7 _x18 _x4 _x21 _x24 _x27)
  have h4 : ¬ p 2 4 := fun t => c7019 h t _x16 _x2 _x20 _x13 _x7 _x18 _x4 _x21 _x24 _x27
  have h5 : p 0 6 := Classical.byContradiction (fun t => c1967 h _x7 t h2 h0 h4 _x18)
  have h6 : p 0 3 := Classical.byContradiction (fun t => c1531 h t _x2 h4 h0 h2 _x21)
  have h7 : p 1 5 := Classical.byContradiction (fun t => c857 h _x7 _x2 h4 h0 t _x13)
  exact c1412 h h5 h6 h3 _x27 h7 h1
theorem c7021 (_x2 : ¬ p 0 2) (_x20 : p 3 5) (_x13 : ¬ p 1 7) (_x7 : ¬ p 0 7) (_x18 : ¬ p 2 7) (_x4 : p 0 4) (_x21 : ¬ p 3 6) (_x24 : p 4 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h1 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h2 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h3 : ¬ p 2 5 := fun t => c7020 h t _x2 _x20 _x13 _x7 _x18 _x4 _x21 _x24 _x27
  have h4 : p 0 3 := Classical.byContradiction (fun t => c1861 h _x7 t _x21 h2 h3 _x18)
  have h5 : p 1 3 := Classical.byContradiction (fun t => c2389 h _x13 t _x21 h2 h3 _x18)
  have h6 : ¬ p 1 5 := fun t => c1128 h _x4 h4 _x20 t h1 _x24
  have h7 : ¬ p 4 7 := fun t => c2504 h h1 h5 _x20 _x27 t _x24
  have h8 : p 2 4 := Classical.byContradiction (fun t => c857 h _x7 _x2 t h0 h6 _x13)
  have h9 : p 2 3 := Classical.byContradiction (fun t => c2407 h _x13 h6 h2 _x21 t _x18)
  have h10 : p 0 1 := Classical.byContradiction (fun t => c823 h _x2 t h6 h0 h7 _x18)
  exact c166 h h4 h10 h1 _x24 h8 h9
theorem c7022 (_x2 : p 0 2) (_x13 : ¬ p 1 7) (_x7 : ¬ p 0 7) (_x18 : ¬ p 2 7) (_x4 : p 0 4) (_x21 : ¬ p 3 6) (_x24 : p 4 6) (_x27 : p 5 7) : False := by
  have h0 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h1 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h2 : ¬ p 0 3 := fun t => c5541 h t _x2
  have h3 : p 2 5 := Classical.byContradiction (fun t => c1861 h _x7 h2 _x21 h1 t _x18)
  have h4 : p 1 5 := Classical.byContradiction (fun t => c1405 h _x7 h2 _x21 h1 t _x13)
  exact c744 h _x4 _x2 h3 h4 h0 _x24
theorem c7023 (_x3 : ¬ p 0 3) (_x20 : ¬ p 3 5) (_x2 : ¬ p 0 2) (_x13 : ¬ p 1 7) (_x7 : ¬ p 0 7) (_x18 : ¬ p 2 7) (_x21 : ¬ p 3 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h1 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h2 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h3 : p 2 4 := Classical.byContradiction (fun t => c1531 h _x3 _x2 t h0 h2 _x21)
  have h4 : p 2 6 := Classical.byContradiction (fun t => c1853 h _x7 _x3 _x20 h2 t _x18)
  have h5 : p 1 5 := Classical.byContradiction (fun t => c559 h _x3 _x2 _x18 _x13 t _x20)
  have h6 : p 4 7 := Classical.byContradiction (fun t => c1981 h _x7 _x3 _x21 h2 h0 t)
  exact c2484 h h1 h5 _x27 h6 h3 h4
theorem c7024 (_x15 : p 2 4) (_x11 : p 1 5) (_x16 : p 2 5) (_x3 : p 0 3) (_x20 : ¬ p 3 5) (_x2 : ¬ p 0 2) (_x18 : ¬ p 2 7) (_x4 : p 0 4) (_x27 : p 5 7) : False := by
  have h0 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h1 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h2 : ¬ p 3 7 := fun t => c1716 h _x4 _x3 t _x27 _x16 _x15
  have h3 : ¬ p 0 6 := fun t => c770 h t _x4 _x15 _x16 _x11 h0
  exact c1841 h h3 _x2 _x18 h2 _x20 h1
theorem c7025 (_x11 : p 1 5) (_x16 : p 2 5) (_x3 : p 0 3) (_x20 : ¬ p 3 5) (_x2 : ¬ p 0 2) (_x7 : ¬ p 0 7) (_x18 : ¬ p 2 7) (_x4 : p 0 4) (_x21 : ¬ p 3 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h1 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h2 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h3 : ¬ p 2 4 := fun t => c7024 h t _x11 _x16 _x3 _x20 _x2 _x18 _x4 _x27
  have h4 : p 0 6 := Classical.byContradiction (fun t => c1967 h _x7 t h2 h0 h3 _x18)
  have h5 : p 3 7 := Classical.byContradiction (fun t => c2597 h _x18 h3 h0 h2 _x21 t)
  exact c1412 h h4 _x3 h5 _x27 _x11 h1
theorem c7026 (_x16 : p 2 5) (_x13 : ¬ p 1 7) (_x7 : ¬ p 0 7) (_x18 : ¬ p 2 7) (_x4 : p 0 4) (_x21 : ¬ p 3 6) (_x24 : p 4 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 2 := fun t => c7022 h t _x13 _x7 _x18 _x4 _x21 _x24 _x27
  have h1 : ¬ p 3 5 := fun t => c7021 h h0 t _x13 _x7 _x18 _x4 _x21 _x24 _x27
  have h2 : p 0 3 := Classical.byContradiction (fun t => c7023 h t h1 h0 _x13 _x7 _x18 _x21 _x27)
  have h3 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h4 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h5 : ¬ p 1 5 := fun t => c7025 h t _x16 h2 h1 h0 _x7 _x18 _x4 _x21 _x27
  have h6 : p 2 4 := Classical.byContradiction (fun t => c857 h _x7 h0 t h3 h5 _x13)
  have h7 : p 2 3 := Classical.byContradiction (fun t => c545 h _x7 h0 t h1 h5 _x13)
  have h8 : ¬ p 3 7 := fun t => c1716 h _x4 h2 t _x27 _x16 h6
  have h9 : ¬ p 0 1 := fun t => c166 h h2 t h4 _x24 h6 h7
  exact c511 h h0 h9 h5 h1 h8 _x18
theorem c7027 (_x13 : ¬ p 1 7) (_x7 : ¬ p 0 7) (_x18 : ¬ p 2 7) (_x4 : p 0 4) (_x21 : ¬ p 3 6) (_x24 : p 4 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h1 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h2 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h3 : ¬ p 0 2 := fun t => c7022 h t _x13 _x7 _x18 _x4 _x21 _x24 _x27
  have h4 : ¬ p 3 5 := fun t => c7021 h h3 t _x13 _x7 _x18 _x4 _x21 _x24 _x27
  have h5 : p 0 3 := Classical.byContradiction (fun t => c7023 h t h4 h3 _x13 _x7 _x18 _x21 _x27)
  have h6 : ¬ p 2 5 := fun t => c7026 h t _x13 _x7 _x18 _x4 _x21 _x24 _x27
  have h7 : p 1 3 := Classical.byContradiction (fun t => c553 h _x7 h3 h6 h4 t _x13)
  have h8 : p 0 6 := Classical.byContradiction (fun t => c1891 h _x7 t _x21 h4 h6 _x18)
  have h9 : p 3 7 := Classical.byContradiction (fun t => c1829 h _x7 h3 h6 h2 _x21 t)
  have h10 : ¬ p 4 7 := fun t => c1356 h h8 _x4 t h9 h7 h1
  have h11 : ¬ p 1 5 := fun t => c1412 h h8 h5 h9 _x27 t h1
  have h12 : p 2 6 := Classical.byContradiction (fun t => c2631 h _x18 t _x21 h4 h0 h10)
  have h13 : p 2 4 := Classical.byContradiction (fun t => c857 h _x7 h3 t h0 h11 _x13)
  exact c212 h _x4 h5 h7 h1 h12 h13
theorem c7028 (_x2 : ¬ p 0 2) (_x7 : ¬ p 0 7) (_x18 : ¬ p 2 7) (_x4 : p 0 4) (_x21 : ¬ p 3 6) (_x24 : p 4 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h1 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h2 : p 1 7 := Classical.byContradiction (fun t => c7027 h t _x7 _x18 _x4 _x21 _x24 _x27)
  have h3 : ¬ p 0 5 := fun t => c1476 h t _x4 _x24 h1 h2 _x27
  have h4 : p 2 3 := Classical.byContradiction (fun t => c1879 h _x7 h3 h0 _x21 t _x18)
  have h5 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h6 : p 3 7 := Classical.byContradiction (fun t => c1843 h h3 _x2 _x18 t _x21 h0)
  have h7 : ¬ p 0 3 := fun t => c1338 h _x4 t h6 h2 h1 _x24
  have h8 : ¬ p 2 4 := fun t => c2350 h h2 h1 _x24 t h4 h6
  exact c1531 h h7 _x2 h8 h5 h0 _x21
theorem c7029 (_x7 : ¬ p 0 7) (_x18 : ¬ p 2 7) (_x4 : p 0 4) (_x21 : ¬ p 3 6) (_x24 : p 4 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h1 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h2 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h3 : p 1 7 := Classical.byContradiction (fun t => c7027 h t _x7 _x18 _x4 _x21 _x24 _x27)
  have h4 : ¬ p 0 5 := fun t => c1476 h t _x4 _x24 h1 h3 _x27
  have h5 : p 2 3 := Classical.byContradiction (fun t => c1879 h _x7 h4 h2 _x21 t _x18)
  have h6 : p 0 2 := Classical.byContradiction (fun t => c7028 h t _x7 _x18 _x4 _x21 _x24 _x27)
  have h7 : ¬ p 0 3 := fun t => c5541 h t h6
  have h8 : p 2 5 := Classical.byContradiction (fun t => c1861 h _x7 h7 _x21 h2 t _x18)
  have h9 : p 4 7 := Classical.byContradiction (fun t => c1981 h _x7 h7 _x21 h2 h0 t)
  have h10 : ¬ p 1 5 := fun t => c744 h _x4 h6 h8 t h1 _x24
  have h11 : ¬ p 2 4 := fun t => c2490 h h3 h1 _x24 t h8 _x27
  have h12 : ¬ p 1 4 := fun t => c868 h _x4 h6 h8 _x27 h3 t
  have h13 : ¬ p 2 6 := fun t => c948 h _x4 h6 t h1 h3 h9
  have h14 : ¬ p 3 5 := fun t => c1640 h _x4 h6 h5 t _x27 h9
  exact c2131 h h10 h12 h11 h13 _x21 h14
theorem c7030 (_x2 : p 0 2) (_x13 : p 1 7) (_x18 : ¬ p 2 7) (_x4 : p 0 4) (_x21 : ¬ p 3 6) (_x24 : p 4 6) (_x27 : p 5 7) : False := by
  have h0 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h1 : ¬ p 0 5 := fun t => c1476 h t _x4 _x24 h0 _x13 _x27
  have h2 : p 0 7 := Classical.byContradiction (fun t => c7029 h t _x18 _x4 _x21 _x24 _x27)
  have h3 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h4 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h5 : ¬ p 0 3 := fun t => c5541 h t _x2
  have h6 : ¬ p 2 4 := fun t => c942 h h2 _x2 t _x24 h0 _x13
  have h7 : p 3 7 := Classical.byContradiction (fun t => c2597 h _x18 h6 h3 h4 _x21 t)
  have h8 : p 2 6 := Classical.byContradiction (fun t => c1589 h h1 h5 _x21 t h6 h3)
  have h9 : ¬ p 1 3 := fun t => c1350 h h2 _x4 _x24 h0 t h7
  have h10 : ¬ p 2 5 := fun t => c1930 h h2 _x4 _x24 h8 t _x27
  have h11 : ¬ p 1 4 := fun t => c950 h h2 _x2 h8 _x24 t _x13
  exact c89 h h1 h5 h9 h11 h6 h10
theorem c7031 (_x13 : p 1 7) (_x18 : ¬ p 2 7) (_x4 : p 0 4) (_x21 : ¬ p 3 6) (_x24 : p 4 6) (_x27 : p 5 7) : False := by
  have h0 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h1 : p 0 7 := Classical.byContradiction (fun t => c7029 h t _x18 _x4 _x21 _x24 _x27)
  have h2 : ¬ p 1 5 := fun t => c1474 h h1 _x4 _x24 h0 t _x27
  have h3 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h4 : ¬ p 0 5 := fun t => c1476 h t _x4 _x24 h0 _x13 _x27
  have h5 : ¬ p 0 2 := fun t => c7030 h t _x13 _x18 _x4 _x21 _x24 _x27
  have h6 : p 3 7 := Classical.byContradiction (fun t => c1843 h h4 h5 _x18 t _x21 h3)
  have h7 : ¬ p 1 3 := fun t => c1350 h h1 _x4 _x24 h0 t h6
  have h8 : p 1 2 := Classical.byContradiction (fun t => c411 h h4 h5 t h7 _x21 h3)
  have h9 : p 2 6 := Classical.byContradiction (fun t => c441 h h4 h5 t _x21 h7 h2)
  exact c968 h h1 _x4 _x24 h9 h8 _x13
theorem c7032 (_x5 : ¬ p 0 5) (_x2 : ¬ p 0 2) (_x18 : ¬ p 2 7) (_x4 : p 0 4) (_x21 : ¬ p 3 6) (_x24 : p 4 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h1 : ¬ p 1 7 := fun t => c7031 h t _x18 _x4 _x21 _x24 _x27
  have h2 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h3 : p 0 7 := Classical.byContradiction (fun t => c7029 h t _x18 _x4 _x21 _x24 _x27)
  have h4 : ¬ p 1 5 := fun t => c1474 h h3 _x4 _x24 h2 t _x27
  have h5 : p 0 6 := Classical.byContradiction (fun t => c1023 h t _x2 _x18 h1 h4 h0)
  have h6 : p 2 3 := Classical.byContradiction (fun t => c2407 h h1 h4 h0 _x21 t _x18)
  have h7 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h8 : p 1 4 := Classical.byContradiction (fun t => c869 h _x5 _x2 _x18 h1 t h7)
  have h9 : p 3 7 := Classical.byContradiction (fun t => c1843 h _x5 _x2 _x18 t _x21 h0)
  have h10 : ¬ p 1 2 := fun t => c350 h h3 _x4 h8 t h6 h9
  have h11 : ¬ p 1 3 := fun t => c1350 h h3 _x4 _x24 h2 t h9
  have h12 : ¬ p 2 6 := fun t => c1806 h h3 _x4 _x24 t h6 h9
  have h13 : ¬ p 3 4 := fun t => c1360 h h3 h5 h2 h8 t h9
  exact c2087 h h11 h10 h12 h0 h7 h13
theorem c7033 (_x17 : ¬ p 2 6) (_x5 : p 0 5) (_x6 : p 0 6) (_x13 : ¬ p 1 7) (_x11 : ¬ p 1 5) (_x7 : p 0 7) (_x18 : ¬ p 2 7) (_x4 : p 0 4) (_x21 : ¬ p 3 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h1 : p 2 3 := Classical.byContradiction (fun t => c2407 h _x13 _x11 h0 _x21 t _x18)
  have h2 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h3 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h4 : p 3 5 := Classical.byContradiction (fun t => c2401 h _x13 _x11 t _x21 _x17 _x18)
  have h5 : p 1 4 := Classical.byContradiction (fun t => c2453 h _x13 t h2 h0 _x17 _x18)
  have h6 : ¬ p 2 4 := fun t => c1718 h _x7 _x4 t h1 h4 _x27
  have h7 : ¬ p 4 7 := fun t => c1500 h _x6 _x5 _x27 t h5 h3
  exact c2477 h _x13 _x11 h0 _x17 h6 h7
theorem c7034 (_x2 : ¬ p 0 2) (_x18 : ¬ p 2 7) (_x4 : p 0 4) (_x21 : ¬ p 3 6) (_x24 : p 4 6) (_x27 : p 5 7) : False := by
  have h0 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h1 : p 0 7 := Classical.byContradiction (fun t => c7029 h t _x18 _x4 _x21 _x24 _x27)
  have h2 : ¬ p 1 5 := fun t => c1474 h h1 _x4 _x24 h0 t _x27
  have h3 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h4 : ¬ p 1 7 := fun t => c7031 h t _x18 _x4 _x21 _x24 _x27
  have h5 : p 2 3 := Classical.byContradiction (fun t => c2407 h h4 h2 h3 _x21 t _x18)
  have h6 : p 0 6 := Classical.byContradiction (fun t => c1023 h t _x2 _x18 h4 h2 h3)
  have h7 : p 0 5 := Classical.byContradiction (fun t => c7032 h t _x2 _x18 _x4 _x21 _x24 _x27)
  have h8 : p 2 6 := Classical.byContradiction (fun t => c7033 h t h7 h6 h4 h2 h1 _x18 _x4 _x21 _x27)
  have h9 : ¬ p 2 5 := fun t => c1930 h h1 _x4 _x24 h8 t _x27
  have h10 : ¬ p 3 7 := fun t => c1806 h h1 _x4 _x24 h8 h5 t
  have h11 : ¬ p 3 5 := fun t => c1886 h h1 h6 h8 h5 t _x27
  have h12 : p 1 3 := Classical.byContradiction (fun t => c2389 h h4 t _x21 h3 h9 _x18)
  have h13 : p 0 1 := Classical.byContradiction (fun t => c511 h _x2 t h2 h11 h10 _x18)
  exact c136 h _x4 h13 h12 h5 h8 _x24
theorem c7035 (_x18 : ¬ p 2 7) (_x4 : p 0 4) (_x21 : ¬ p 3 6) (_x24 : p 4 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h1 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h2 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h3 : p 0 7 := Classical.byContradiction (fun t => c7029 h t _x18 _x4 _x21 _x24 _x27)
  have h4 : ¬ p 1 5 := fun t => c1474 h h3 _x4 _x24 h1 t _x27
  have h5 : ¬ p 1 7 := fun t => c7031 h t _x18 _x4 _x21 _x24 _x27
  have h6 : p 2 3 := Classical.byContradiction (fun t => c2407 h h5 h4 h2 _x21 t _x18)
  have h7 : p 0 2 := Classical.byContradiction (fun t => c7034 h t _x18 _x4 _x21 _x24 _x27)
  have h8 : ¬ p 1 3 := fun t => c184 h _x4 h7 h6 t h1 _x24
  have h9 : p 4 7 := Classical.byContradiction (fun t => c2509 h h5 h8 _x21 h2 h0 t)
  have h10 : p 2 5 := Classical.byContradiction (fun t => c2389 h h5 h8 _x21 h2 t _x18)
  have h11 : ¬ p 1 2 := fun t => c938 h h3 h7 t h1 _x24 h9
  have h12 : ¬ p 2 6 := fun t => c1930 h h3 _x4 _x24 t h10 _x27
  have h13 : ¬ p 3 4 := fun t => c1726 h h3 _x4 t h6 h10 _x27
  exact c2087 h h8 h11 h12 h2 h0 h13
theorem c7036 (_x17 : ¬ p 2 6) (_x3 : ¬ p 0 3) (_x13 : ¬ p 1 7) (_x7 : p 0 7) (_x4 : p 0 4) (_x21 : ¬ p 3 6) (_x24 : p 4 6) (_x27 : p 5 7) : False := by
  have h0 : p 2 7 := Classical.byContradiction (fun t => c7035 h t _x4 _x21 _x24 _x27)
  have h1 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h2 : ¬ p 1 2 := fun t => c966 h _x7 _x4 _x24 h1 t h0
  have h3 : ¬ p 1 5 := fun t => c1474 h _x7 _x4 _x24 h1 t _x27
  have h4 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h5 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h6 : p 0 5 := Classical.byContradiction (fun t => c467 h t _x3 _x21 _x17 h2 h3)
  have h7 : p 3 4 := Classical.byContradiction (fun t => c2077 h h3 h2 _x17 _x21 t h4)
  have h8 : p 4 7 := Classical.byContradiction (fun t => c2437 h _x13 h2 _x17 h5 h4 t)
  have h9 : ¬ p 0 1 := fun t => c1452 h h6 t h1 _x24 h8 _x27
  have h10 : ¬ p 2 5 := fun t => c6332 h t h3 _x7 _x3 h9 h7 _x4 _x24 _x27
  exact c367 h _x3 h9 h2 h10 h5 _x21
theorem c7037 (_x2 : p 0 2) (_x13 : ¬ p 1 7) (_x7 : p 0 7) (_x4 : p 0 4) (_x21 : ¬ p 3 6) (_x24 : p 4 6) (_x27 : p 5 7) : False := by
  have h0 : p 2 7 := Classical.byContradiction (fun t => c7035 h t _x4 _x21 _x24 _x27)
  have h1 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h2 : ¬ p 1 2 := fun t => c966 h _x7 _x4 _x24 h1 t h0
  have h3 : ¬ p 0 3 := fun t => c5541 h t _x2
  have h4 : p 2 6 := Classical.byContradiction (fun t => c7036 h t h3 _x13 _x7 _x4 _x21 _x24 _x27)
  have h5 : ¬ p 2 5 := fun t => c1930 h _x7 _x4 _x24 h4 t _x27
  have h6 : ¬ p 1 4 := fun t => c958 h _x7 _x4 t h1 h4 h0
  have h7 : ¬ p 0 5 := fun t => c1932 h t _x4 _x24 h4 h0 _x27
  have h8 : p 3 7 := Classical.byContradiction (fun t => c585 h h7 h3 t _x13 h2 h5)
  have h9 : p 3 4 := Classical.byContradiction (fun t => c101 h h7 h3 t h6 h2 h5)
  exact c1766 h _x7 _x2 h4 _x24 h9 h8
theorem c7038 (_x17 : p 2 6) (_x13 : ¬ p 1 7) (_x7 : p 0 7) (_x4 : p 0 4) (_x21 : ¬ p 3 6) (_x24 : p 4 6) (_x27 : p 5 7) : False := by
  have h0 : p 2 7 := Classical.byContradiction (fun t => c7035 h t _x4 _x21 _x24 _x27)
  have h1 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h2 : ¬ p 1 2 := fun t => c966 h _x7 _x4 _x24 h1 t h0
  have h3 : ¬ p 1 5 := fun t => c1474 h _x7 _x4 _x24 h1 t _x27
  have h4 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h5 : ¬ p 0 2 := fun t => c7037 h t _x13 _x7 _x4 _x21 _x24 _x27
  have h6 : p 0 3 := Classical.byContradiction (fun t => c415 h t h5 h2 h3 h4 _x21)
  have h7 : ¬ p 2 5 := fun t => c1930 h _x7 _x4 _x24 _x17 t _x27
  have h8 : ¬ p 3 7 := fun t => c1794 h _x4 h6 t h0 _x17 _x24
  exact c2357 h _x13 h2 h7 h4 _x21 h8
theorem c7039 (_x13 : ¬ p 1 7) (_x7 : p 0 7) (_x4 : p 0 4) (_x21 : ¬ p 3 6) (_x24 : p 4 6) (_x27 : p 5 7) : False := by
  have h0 : p 2 7 := Classical.byContradiction (fun t => c7035 h t _x4 _x21 _x24 _x27)
  have h1 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h2 : ¬ p 1 2 := fun t => c966 h _x7 _x4 _x24 h1 t h0
  have h3 : ¬ p 1 5 := fun t => c1474 h _x7 _x4 _x24 h1 t _x27
  have h4 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h5 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h6 : ¬ p 0 2 := fun t => c7037 h t _x13 _x7 _x4 _x21 _x24 _x27
  have h7 : p 0 3 := Classical.byContradiction (fun t => c415 h t h6 h2 h3 h5 _x21)
  have h8 : ¬ p 2 6 := fun t => c7038 h t _x13 _x7 _x4 _x21 _x24 _x27
  have h9 : p 3 4 := Classical.byContradiction (fun t => c2077 h h3 h2 h8 _x21 t h4)
  have h10 : p 4 7 := Classical.byContradiction (fun t => c2437 h _x13 h2 h8 h5 h4 t)
  have h11 : ¬ p 1 3 := fun t => c1322 h _x7 h7 t h1 _x24 h10
  have h12 : p 0 5 := Classical.byContradiction (fun t => c411 h t h6 h2 h11 _x21 h5)
  have h13 : p 2 4 := Classical.byContradiction (fun t => c2059 h h11 h2 t h4 h5 _x21)
  exact c1696 h h12 h7 h9 h13 h0 _x27
theorem c7040 (_x7 : p 0 7) (_x4 : p 0 4) (_x21 : ¬ p 3 6) (_x24 : p 4 6) (_x27 : p 5 7) : False := by
  have h0 : p 2 7 := Classical.byContradiction (fun t => c7035 h t _x4 _x21 _x24 _x27)
  have h1 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h2 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h3 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h4 : ¬ p 1 5 := fun t => c1474 h _x7 _x4 _x24 h2 t _x27
  have h5 : ¬ p 1 2 := fun t => c966 h _x7 _x4 _x24 h2 t h0
  have h6 : p 1 7 := Classical.byContradiction (fun t => c7039 h t _x7 _x4 _x21 _x24 _x27)
  have h7 : ¬ p 0 5 := fun t => c1476 h t _x4 _x24 h2 h6 _x27
  have h8 : ¬ p 0 2 := fun t => c954 h _x4 t h0 h6 h2 _x24
  have h9 : p 1 3 := Classical.byContradiction (fun t => c411 h h7 h8 h5 t _x21 h3)
  have h10 : p 0 3 := Classical.byContradiction (fun t => c415 h t h8 h5 h4 h3 _x21)
  have h11 : ¬ p 2 6 := fun t => c646 h _x7 h10 h9 h2 t h0
  have h12 : ¬ p 3 4 := fun t => c1326 h _x7 h10 t _x24 h2 h6
  exact c2077 h h4 h5 h11 _x21 h12 h1
theorem c7041 (_x17 : ¬ p 2 6) (_x13 : p 1 7) (_x4 : p 0 4) (_x21 : ¬ p 3 6) (_x24 : p 4 6) (_x27 : p 5 7) : False := by
  have h0 : p 2 7 := Classical.byContradiction (fun t => c7035 h t _x4 _x21 _x24 _x27)
  have h1 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h2 : ¬ p 0 2 := fun t => c954 h _x4 t h0 _x13 h1 _x24
  have h3 : ¬ p 0 5 := fun t => c1476 h t _x4 _x24 h1 _x13 _x27
  have h4 : ¬ p 0 7 := fun t => c7040 h t _x4 _x21 _x24 _x27
  have h5 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h6 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h7 : p 3 4 := Classical.byContradiction (fun t => c1549 h h3 h2 _x17 _x21 t h5)
  have h8 : ¬ p 3 5 := fun t => c2562 h _x13 h1 _x24 h7 t _x27
  have h9 : p 3 7 := Classical.byContradiction (fun t => c1837 h h4 h2 _x17 h6 h8 t)
  have h10 : ¬ p 1 2 := fun t => c2298 h h1 t h0 h9 h7 _x24
  have h11 : ¬ p 0 3 := fun t => c1338 h _x4 t h9 _x13 h1 _x24
  have h12 : ¬ p 1 5 := fun t => c2554 h h1 t _x27 h9 h7 _x24
  exact c415 h h11 h2 h10 h12 h6 _x21
theorem c7043 (_x19 : ¬ p 3 4) (_x13 : p 1 7) (_x4 : p 0 4) (_x21 : ¬ p 3 6) (_x24 : p 4 6) (_x27 : p 5 7) : False := by
  have h0 : p 2 7 := Classical.byContradiction (fun t => c7035 h t _x4 _x21 _x24 _x27)
  have h1 : p 2 6 := Classical.byContradiction (fun t => c7041 h t _x13 _x4 _x21 _x24 _x27)
  have h2 : ¬ p 0 1 := fun t => c932 h _x4 t _x13 h0 h1 _x24
  have h3 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h4 : ¬ p 0 5 := fun t => c1476 h t _x4 _x24 h3 _x13 _x27
  have h5 : ¬ p 0 7 := fun t => c7040 h t _x4 _x21 _x24 _x27
  have h6 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h7 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h8 : p 1 4 := Classical.byContradiction (fun t => c1071 h h4 h2 t _x19 _x21 h7)
  have h9 : p 4 7 := Classical.byContradiction (fun t => c2021 h h5 h4 h7 _x21 _x19 t)
  have h10 : ¬ p 2 5 := fun t => c2458 h _x13 h8 _x24 h1 t _x27
  have h11 : ¬ p 1 5 := fun t => c2460 h t h8 _x24 h1 h0 _x27
  have h12 : ¬ p 0 6 := fun t => c960 h t _x4 h8 _x13 h0 h1
  exact c2887 h _x19 h10 _x13 h11 h1 _x21 h12 h6 _x24 h9
theorem c7044 (_x13 : p 1 7) (_x4 : p 0 4) (_x21 : ¬ p 3 6) (_x24 : p 4 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 7 := fun t => c7040 h t _x4 _x21 _x24 _x27
  have h1 : p 2 7 := Classical.byContradiction (fun t => c7035 h t _x4 _x21 _x24 _x27)
  have h2 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h3 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h4 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h5 : ¬ p 0 5 := fun t => c1476 h t _x4 _x24 h3 _x13 _x27
  have h6 : ¬ p 0 2 := fun t => c954 h _x4 t h1 _x13 h3 _x24
  have h7 : p 2 6 := Classical.byContradiction (fun t => c7041 h t _x13 _x4 _x21 _x24 _x27)
  have h8 : ¬ p 0 1 := fun t => c932 h _x4 t _x13 h1 h7 _x24
  have h9 : p 3 4 := Classical.byContradiction (fun t => c7043 h t _x13 _x4 _x21 _x24 _x27)
  have h10 : ¬ p 3 5 := fun t => c2634 h h1 h7 _x24 h9 t _x27
  have h11 : ¬ p 2 3 := fun t => c2352 h _x13 h3 _x24 h9 t h1
  have h12 : ¬ p 1 3 := fun t => c2310 h _x13 t h9 _x24 h7 h1
  have h13 : p 4 7 := Classical.byContradiction (fun t => c1637 h h0 h6 h11 h10 h2 t)
  have h14 : p 1 5 := Classical.byContradiction (fun t => c395 h h6 h8 t h4 _x21 h11)
  have h15 : p 2 4 := Classical.byContradiction (fun t => c13 h h5 h8 h12 h11 t h2)
  exact c2484 h h3 h14 _x27 h13 h15 h7
theorem c7045 (_x19 : p 3 4) (_x5 : ¬ p 0 5) (_x17 : p 2 6) (_x13 : ¬ p 1 7) (_x7 : ¬ p 0 7) (_x18 : p 2 7) (_x4 : p 0 4) (_x21 : ¬ p 3 6) (_x27 : p 5 7) : False := by
  have h0 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h1 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h2 : p 1 3 := Classical.byContradiction (fun t => c1423 h _x7 _x5 h1 _x21 t _x13)
  have h3 : ¬ p 3 5 := fun t => c2384 h h0 h2 t _x27 _x18 _x17
  have h4 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h5 : ¬ p 0 2 := fun t => c198 h _x4 t _x17 h0 h2 _x19
  have h6 : ¬ p 4 7 := fun t => c2312 h h0 h2 _x19 t _x18 _x17
  have h7 : p 0 6 := Classical.byContradiction (fun t => c2031 h _x7 t _x21 h3 h4 h6)
  have h8 : p 1 2 := Classical.byContradiction (fun t => c849 h _x5 h5 t _x13 h6 h4)
  exact c238 h h7 _x4 _x19 h2 h8 _x17
theorem c7046 (_x17 : p 2 6) (_x4 : p 0 4) (_x21 : ¬ p 3 6) (_x24 : p 4 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 1 7 := fun t => c7044 h t _x4 _x21 _x24 _x27
  have h1 : ¬ p 0 7 := fun t => c7040 h t _x4 _x21 _x24 _x27
  have h2 : p 2 7 := Classical.byContradiction (fun t => c7035 h t _x4 _x21 _x24 _x27)
  have h3 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h4 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h5 : ¬ p 0 5 := fun t => c1932 h t _x4 _x24 _x17 h2 _x27
  have h6 : p 1 3 := Classical.byContradiction (fun t => c1423 h h1 h5 h4 _x21 t h0)
  have h7 : ¬ p 3 5 := fun t => c2384 h h3 h6 t _x27 h2 _x17
  have h8 : ¬ p 3 4 := fun t => c7045 h t h5 _x17 h0 h1 h2 _x4 _x21 _x27
  have h9 : p 4 7 := Classical.byContradiction (fun t => c2021 h h1 h5 h4 _x21 h8 t)
  have h10 : p 1 4 := Classical.byContradiction (fun t => c1291 h h1 h5 h7 h8 t h0)
  have h11 : ¬ p 0 1 := fun t => c924 h _x4 t h3 _x17 h2 h9
  have h12 : ¬ p 3 7 := fun t => c2322 h h10 h6 t h2 _x17 _x24
  exact c1387 h h5 h11 h0 h12 _x21 h4
theorem c7047 (_x5 : ¬ p 0 5) (_x19 : ¬ p 3 4) (_x4 : p 0 4) (_x21 : ¬ p 3 6) (_x24 : p 4 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 2 6 := fun t => c7046 h t _x4 _x21 _x24 _x27
  have h1 : ¬ p 1 7 := fun t => c7044 h t _x4 _x21 _x24 _x27
  have h2 : ¬ p 0 7 := fun t => c7040 h t _x4 _x21 _x24 _x27
  have h3 : p 2 7 := Classical.byContradiction (fun t => c7035 h t _x4 _x21 _x24 _x27)
  have h4 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h5 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h6 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h7 : p 1 3 := Classical.byContradiction (fun t => c1423 h h2 _x5 h6 _x21 t h1)
  have h8 : p 1 2 := Classical.byContradiction (fun t => c1039 h h2 _x5 h6 h0 t h1)
  have h9 : p 0 2 := Classical.byContradiction (fun t => c1549 h _x5 t h0 _x21 _x19 h4)
  have h10 : p 4 7 := Classical.byContradiction (fun t => c2021 h h2 _x5 h6 _x21 _x19 t)
  have h11 : ¬ p 3 5 := fun t => c2504 h h5 h7 t _x27 h10 _x24
  have h12 : ¬ p 3 7 := fun t => c292 h _x4 h9 h8 h7 t h10
  have h13 : ¬ p 0 6 := fun t => c972 h t _x4 h10 h3 h8 h5
  have h14 : ¬ p 0 1 := fun t => c928 h h9 t h5 _x24 h10 h3
  exact c1385 h h13 h14 h1 h12 h11 h6
theorem c7048 (_x22 : ¬ p 3 7) (_x20 : ¬ p 3 5) (_x1 : ¬ p 0 1) (_x19 : ¬ p 3 4) (_x17 : ¬ p 2 6) (_x13 : ¬ p 1 7) (_x7 : ¬ p 0 7) (_x18 : p 2 7) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h1 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h2 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h3 : p 0 6 := Classical.byContradiction (fun t => c1385 h t _x1 _x13 _x22 _x20 h2)
  have h4 : p 0 2 := Classical.byContradiction (fun t => c1837 h _x7 t _x17 h2 _x20 _x22)
  have h5 : p 1 5 := Classical.byContradiction (fun t => c1205 h _x7 _x1 t h0 _x19 _x22)
  exact c1028 h h3 h4 _x18 _x27 h5 h1
theorem c7049 (_x9 : p 1 3) (_x25 : p 4 7) (_x5 : p 0 5) (_x19 : ¬ p 3 4) (_x17 : ¬ p 2 6) (_x13 : ¬ p 1 7) (_x7 : ¬ p 0 7) (_x18 : p 2 7) (_x4 : p 0 4) (_x24 : p 4 6) (_x27 : p 5 7) : False := by
  have h0 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h1 : ¬ p 0 1 := fun t => c1452 h _x5 t h0 _x24 _x25 _x27
  have h2 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h3 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h4 : ¬ p 3 5 := fun t => c1162 h _x5 _x4 _x24 h0 _x9 t
  have h5 : ¬ p 2 3 := fun t => c2308 h h0 _x9 t _x18 _x25 _x24
  have h6 : p 3 7 := Classical.byContradiction (fun t => c7048 h t h4 h1 _x19 _x17 _x13 _x7 _x18 _x27)
  have h7 : ¬ p 0 6 := fun t => c1428 h t _x5 _x27 h6 _x9 h0
  have h8 : ¬ p 2 4 := fun t => c2320 h h0 _x9 h6 _x18 t _x24
  exact c6444 h h7 h5 h2 _x19 h8 h3
theorem c7050 (_x25 : p 4 7) (_x5 : p 0 5) (_x19 : ¬ p 3 4) (_x17 : ¬ p 2 6) (_x13 : ¬ p 1 7) (_x7 : ¬ p 0 7) (_x18 : p 2 7) (_x4 : p 0 4) (_x24 : p 4 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h1 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h2 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h3 : ¬ p 0 1 := fun t => c1452 h _x5 t h1 _x24 _x25 _x27
  have h4 : ¬ p 1 3 := fun t => c7049 h t _x25 _x5 _x19 _x17 _x13 _x7 _x18 _x4 _x24 _x27
  have h5 : p 1 2 := Classical.byContradiction (fun t => c2087 h h4 t _x17 h2 h0 _x19)
  have h6 : p 0 6 := Classical.byContradiction (fun t => c1057 h t h3 h4 _x19 h0 h2)
  exact c972 h h6 _x4 _x25 _x18 h5 h1
theorem c7051 (_x19 : ¬ p 3 4) (_x4 : p 0 4) (_x21 : ¬ p 3 6) (_x24 : p 4 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 2 6 := fun t => c7046 h t _x4 _x21 _x24 _x27
  have h1 : ¬ p 1 7 := fun t => c7044 h t _x4 _x21 _x24 _x27
  have h2 : ¬ p 0 7 := fun t => c7040 h t _x4 _x21 _x24 _x27
  have h3 : p 2 7 := Classical.byContradiction (fun t => c7035 h t _x4 _x21 _x24 _x27)
  have h4 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h5 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h6 : p 0 5 := Classical.byContradiction (fun t => c7047 h t _x19 _x4 _x21 _x24 _x27)
  have h7 : ¬ p 4 7 := fun t => c7050 h t h6 _x19 h0 h1 h2 h3 _x4 _x24 _x27
  have h8 : p 1 2 := Classical.byContradiction (fun t => c2437 h h1 t h0 h5 h4 h7)
  have h9 : p 1 3 := Classical.byContradiction (fun t => c2509 h h1 t _x21 h5 h4 h7)
  have h10 : p 0 3 := Classical.byContradiction (fun t => c1981 h h2 t _x21 h5 h4 h7)
  exact c568 h h6 h10 h9 h8 h3 _x27
theorem c7052 (_x25 : ¬ p 4 7) (_x5 : p 0 5) (_x17 : ¬ p 2 6) (_x13 : ¬ p 1 7) (_x7 : ¬ p 0 7) (_x18 : p 2 7) (_x21 : ¬ p 3 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h1 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h2 : p 1 2 := Classical.byContradiction (fun t => c2437 h _x13 t _x17 h1 h0 _x25)
  have h3 : p 1 3 := Classical.byContradiction (fun t => c2509 h _x13 t _x21 h1 h0 _x25)
  have h4 : p 0 3 := Classical.byContradiction (fun t => c1981 h _x7 t _x21 h1 h0 _x25)
  exact c568 h _x5 h4 h3 h2 _x18 _x27
theorem c7053 (_x8 : p 1 2) (_x25 : p 4 7) (_x5 : p 0 5) (_x19 : p 3 4) (_x17 : ¬ p 2 6) (_x13 : ¬ p 1 7) (_x18 : p 2 7) (_x4 : p 0 4) (_x21 : ¬ p 3 6) (_x24 : p 4 6) (_x12 : p 1 6) : False := by
  have h0 : ¬ p 2 5 := fun t => c778 h _x5 _x4 _x24 _x12 _x8 t
  have h1 : ¬ p 1 5 := fun t => c900 h _x5 _x4 _x25 _x18 _x8 t
  have h2 : ¬ p 3 7 := fun t => c2298 h _x12 _x8 _x18 t _x19 _x24
  exact c2397 h _x13 h1 h0 _x17 _x21 h2
theorem c7055 (_x5 : p 0 5) (_x4 : p 0 4) (_x21 : ¬ p 3 6) (_x24 : p 4 6) (_x27 : p 5 7) : False := by
  have h0 : p 3 4 := Classical.byContradiction (fun t => c7051 h t _x4 _x21 _x24 _x27)
  have h1 : ¬ p 2 6 := fun t => c7046 h t _x4 _x21 _x24 _x27
  have h2 : ¬ p 1 7 := fun t => c7044 h t _x4 _x21 _x24 _x27
  have h3 : ¬ p 0 7 := fun t => c7040 h t _x4 _x21 _x24 _x27
  have h4 : p 2 7 := Classical.byContradiction (fun t => c7035 h t _x4 _x21 _x24 _x27)
  have h5 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h6 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h7 : p 4 7 := Classical.byContradiction (fun t => c7052 h t _x5 h1 h2 h3 h4 _x21 _x27)
  have h8 : ¬ p 1 2 := fun t => c7053 h t h7 _x5 h0 h1 h2 h4 _x4 _x21 _x24 h6
  have h9 : p 0 3 := Classical.byContradiction (fun t => c655 h h3 t _x21 h1 h8 h2)
  have h10 : p 2 4 := Classical.byContradiction (fun t => c5884 h h5 _x24 h6 t h0 h8 h9 h3 h2)
  exact c1696 h _x5 h9 h0 h10 h4 _x27
end A5.SixCert
