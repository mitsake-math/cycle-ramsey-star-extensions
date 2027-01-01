import A5Cert21
namespace A5.SixCert
variable {p : I → I → Prop} (h : NoHex p)
include h
theorem c4419 (_x9 : p 1 3) (_x24 : ¬ p 4 6) (_x21 : p 3 6) (_x18 : p 2 7) (_x27 : p 5 7) (_x17 : ¬ p 2 6) (_x10 : ¬ p 1 4) (_x22 : p 3 7) (_x15 : ¬ p 2 4) (_x5 : ¬ p 0 5) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 5 6 := fun t => c1848 h _x3 _x2 _x18 _x27 t _x21
  have h1 : p 0 1 := Classical.byContradiction (fun t => c687 h _x5 t _x10 _x15 _x17 h0)
  have h2 : ¬ p 1 6 := fun t => c616 h _x2 h1 t _x21 _x22 _x18
  have h3 : ¬ p 1 5 := fun t => c564 h _x3 _x2 _x18 _x27 t _x9
  have h4 : ¬ p 2 5 := fun t => c504 h _x2 h1 _x9 _x22 _x27 t
  have h5 : ¬ p 3 5 := fun t => c500 h _x2 h1 _x9 t _x27 _x18
  have h6 : p 0 6 := Classical.byContradiction (fun t => c783 h t _x5 h3 _x10 _x15 _x17)
  have h7 : p 3 4 := Classical.byContradiction (fun t => c2137 h h2 _x10 t h5 h4 _x17)
  have h8 : ¬ p 1 2 := fun t => c604 h h6 h1 t _x18 _x22 _x21
  have h9 : ¬ p 1 7 := fun t => c640 h h6 _x2 _x18 t _x9 _x21
  have h10 : ¬ p 4 7 := fun t => c1774 h h6 _x2 _x18 t h7 _x21
  exact c2429 h h9 h8 h4 h0 _x24 h10
theorem c4420 (_x21 : p 3 6) (_x17 : ¬ p 2 6) (_x22 : p 3 7) (_x15 : ¬ p 2 4) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 7 := Classical.byContradiction (fun t => c4418 h t _x17 _x22 _x15 _x4 _x3 _x2)
  have h1 : p 5 7 := Classical.byContradiction (fun t => c4408 h t _x17 _x22 _x15 _x4 _x3 _x2)
  have h2 : ¬ p 1 4 := fun t => c4386 h t _x22 _x2 _x15 _x4 _x3
  have h3 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h4 : ¬ p 4 6 := fun t => c1772 h _x4 _x2 h0 _x22 _x21 t
  have h5 : ¬ p 5 6 := fun t => c1848 h _x3 _x2 h0 h1 t _x21
  have h6 : p 0 1 := Classical.byContradiction (fun t => c687 h h3 t h2 _x15 _x17 h5)
  have h7 : ¬ p 1 6 := fun t => c616 h _x2 h6 t _x21 _x22 h0
  have h8 : ¬ p 1 3 := fun t => c4419 h t h4 _x21 h0 h1 _x17 h2 _x22 _x15 h3 _x3 _x2
  have h9 : p 3 5 := Classical.byContradiction (fun t => c2115 h h2 h8 t h5 _x17 _x15)
  have h10 : ¬ p 4 5 := fun t => c1672 h _x4 _x2 h0 _x22 h9 t
  have h11 : ¬ p 0 6 := fun t => c1846 h t _x2 h0 h1 h9 _x21
  have h12 : ¬ p 1 2 := fun t => c492 h _x3 h6 t h0 h1 h9
  exact c791 h h11 h3 h10 _x15 h12 h7
theorem c4421 (_x9 : p 1 3) (_x17 : ¬ p 2 6) (_x22 : p 3 7) (_x15 : ¬ p 2 4) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 3 6 := fun t => c4420 h t _x17 _x22 _x15 _x4 _x3 _x2
  have h1 : p 2 7 := Classical.byContradiction (fun t => c4418 h t _x17 _x22 _x15 _x4 _x3 _x2)
  have h2 : p 5 7 := Classical.byContradiction (fun t => c4408 h t _x17 _x22 _x15 _x4 _x3 _x2)
  have h3 : ¬ p 1 4 := fun t => c4386 h t _x22 _x2 _x15 _x4 _x3
  have h4 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h5 : ¬ p 1 5 := fun t => c564 h _x3 _x2 h1 h2 t _x9
  have h6 : p 0 6 := Classical.byContradiction (fun t => c783 h t h4 h5 h3 _x15 _x17)
  have h7 : p 3 5 := Classical.byContradiction (fun t => c2131 h h5 h3 _x15 _x17 h0 t)
  have h8 : ¬ p 1 6 := fun t => c644 h h6 _x2 h1 _x22 _x9 t
  have h9 : ¬ p 4 5 := fun t => c1672 h _x4 _x2 h1 _x22 h7 t
  have h10 : ¬ p 0 1 := fun t => c500 h _x2 t _x9 h7 h2 h1
  exact c709 h h4 h10 h8 _x17 _x15 h9
theorem c4422 (_x17 : ¬ p 2 6) (_x22 : p 3 7) (_x15 : ¬ p 2 4) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 4 := fun t => c4386 h t _x22 _x2 _x15 _x4 _x3
  have h1 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h2 : p 5 7 := Classical.byContradiction (fun t => c4408 h t _x17 _x22 _x15 _x4 _x3 _x2)
  have h3 : p 2 7 := Classical.byContradiction (fun t => c4418 h t _x17 _x22 _x15 _x4 _x3 _x2)
  have h4 : ¬ p 3 6 := fun t => c4420 h t _x17 _x22 _x15 _x4 _x3 _x2
  have h5 : ¬ p 1 3 := fun t => c4421 h t _x17 _x22 _x15 _x4 _x3 _x2
  have h6 : p 1 5 := Classical.byContradiction (fun t => c4406 h t h4 h3 h5 _x17 h0 _x22 _x15 _x4 _x2)
  have h7 : ¬ p 5 6 := fun t => c3592 h h6 h5 t h2
  have h8 : p 0 1 := Classical.byContradiction (fun t => c687 h h1 t h0 _x15 _x17 h7)
  have h9 : p 2 5 := Classical.byContradiction (fun t => c2123 h h0 h5 h4 h7 t _x15)
  exact c508 h _x3 h8 h6 h9 h3 _x22
theorem c4423 (_x11 : ¬ p 1 5) (_x9 : p 1 3) (_x21 : p 3 6) (_x18 : ¬ p 2 7) (_x27 : ¬ p 5 7) (_x17 : p 2 6) (_x10 : ¬ p 1 4) (_x22 : p 3 7) (_x15 : ¬ p 2 4) (_x5 : ¬ p 0 5) (_x2 : p 0 2) : False := by
  have h0 : p 0 1 := Classical.byContradiction (fun t => c807 h _x5 t _x10 _x15 _x18 _x27)
  have h1 : p 0 7 := Classical.byContradiction (fun t => c903 h t _x5 _x11 _x10 _x15 _x18)
  have h2 : ¬ p 1 6 := fun t => c634 h h1 _x2 _x17 t _x9 _x22
  have h3 : ¬ p 1 2 := fun t => c602 h h1 h0 t _x17 _x21 _x22
  have h4 : p 5 6 := Classical.byContradiction (fun t => c2451 h h2 _x10 _x15 _x18 _x27 t)
  have h5 : p 4 6 := Classical.byContradiction (fun t => c2481 h h2 _x11 _x27 _x18 _x15 t)
  have h6 : ¬ p 3 5 := fun t => c380 h _x2 h0 _x9 t h4 _x17
  have h7 : ¬ p 3 4 := fun t => c140 h _x2 h0 _x9 t h5 _x17
  exact c2205 h _x10 h3 _x18 _x27 h6 h7
theorem c4424 (_x9 : p 1 3) (_x21 : p 3 6) (_x18 : ¬ p 2 7) (_x27 : ¬ p 5 7) (_x17 : p 2 6) (_x10 : ¬ p 1 4) (_x22 : p 3 7) (_x15 : ¬ p 2 4) (_x5 : ¬ p 0 5) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 0 1 := Classical.byContradiction (fun t => c807 h _x5 t _x10 _x15 _x18 _x27)
  have h1 : ¬ p 1 7 := fun t => c624 h _x2 h0 t _x22 _x21 _x17
  have h2 : p 1 5 := Classical.byContradiction (fun t => c4423 h t _x9 _x21 _x18 _x27 _x17 _x10 _x22 _x15 _x5 _x2)
  have h3 : ¬ p 5 6 := fun t => c444 h _x3 _x2 _x17 t h2 _x9
  have h4 : ¬ p 2 5 := fun t => c388 h _x3 h0 h2 t _x17 _x21
  have h5 : p 1 6 := Classical.byContradiction (fun t => c2451 h t _x10 _x15 _x18 _x27 h3)
  have h6 : p 0 7 := Classical.byContradiction (fun t => c907 h t _x5 h4 _x15 _x10 h1)
  exact c634 h h6 _x2 _x17 h5 _x9 _x22
theorem c4425 (_x21 : p 3 6) (_x18 : ¬ p 2 7) (_x27 : ¬ p 5 7) (_x22 : p 3 7) (_x15 : ¬ p 2 4) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 4 := fun t => c4386 h t _x22 _x2 _x15 _x4 _x3
  have h1 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h2 : p 0 1 := Classical.byContradiction (fun t => c807 h h1 t h0 _x15 _x18 _x27)
  have h3 : p 2 6 := Classical.byContradiction (fun t => c4422 h t _x22 _x15 _x4 _x3 _x2)
  have h4 : ¬ p 4 7 := fun t => c1764 h _x4 _x2 h3 _x21 _x22 t
  have h5 : ¬ p 1 3 := fun t => c4424 h t _x21 _x18 _x27 h3 h0 _x22 _x15 h1 _x3 _x2
  have h6 : p 3 5 := Classical.byContradiction (fun t => c2235 h h0 h5 t _x27 _x18 _x15)
  have h7 : ¬ p 1 5 := fun t => c3532 h _x21 h2 h0 _x2 _x18 h3 _x3 t h5 h4
  have h8 : p 0 7 := Classical.byContradiction (fun t => c903 h t h1 h7 h0 _x15 _x18)
  have h9 : p 3 4 := Classical.byContradiction (fun t => c2223 h h7 h5 t _x15 _x18 _x27)
  have h10 : ¬ p 1 2 := fun t => c602 h h8 h2 t h3 _x21 _x22
  have h11 : ¬ p 5 6 := fun t => c1838 h h8 _x2 h3 t h6 _x22
  have h12 : ¬ p 4 6 := fun t => c1766 h h8 _x2 h3 t h9 _x22
  exact c2447 h h0 h10 _x18 _x27 h11 h12
theorem c4426 (_x11 : ¬ p 1 5) (_x9 : p 1 3) (_x21 : ¬ p 3 6) (_x18 : ¬ p 2 7) (_x27 : ¬ p 5 7) (_x17 : p 2 6) (_x10 : ¬ p 1 4) (_x22 : p 3 7) (_x15 : ¬ p 2 4) (_x5 : ¬ p 0 5) (_x4 : p 0 4) (_x2 : p 0 2) : False := by
  have h0 : p 0 1 := Classical.byContradiction (fun t => c807 h _x5 t _x10 _x15 _x18 _x27)
  have h1 : p 0 7 := Classical.byContradiction (fun t => c903 h t _x5 _x11 _x10 _x15 _x18)
  have h2 : ¬ p 1 6 := fun t => c634 h h1 _x2 _x17 t _x9 _x22
  have h3 : p 2 3 := Classical.byContradiction (fun t => c2409 h h2 _x11 _x27 _x18 t _x21)
  have h4 : p 4 6 := Classical.byContradiction (fun t => c2481 h h2 _x11 _x27 _x18 _x15 t)
  exact c136 h _x4 h0 _x9 h3 _x17 h4
theorem c4427 (_x9 : p 1 3) (_x18 : ¬ p 2 7) (_x27 : ¬ p 5 7) (_x22 : p 3 7) (_x15 : ¬ p 2 4) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 3 6 := fun t => c4425 h t _x18 _x27 _x22 _x15 _x4 _x3 _x2
  have h1 : p 2 6 := Classical.byContradiction (fun t => c4422 h t _x22 _x15 _x4 _x3 _x2)
  have h2 : ¬ p 1 4 := fun t => c4386 h t _x22 _x2 _x15 _x4 _x3
  have h3 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h4 : p 1 5 := Classical.byContradiction (fun t => c4426 h t _x9 h0 _x18 _x27 h1 h2 _x22 _x15 h3 _x4 _x2)
  have h5 : ¬ p 5 6 := fun t => c444 h _x3 _x2 h1 t h4 _x9
  have h6 : p 3 4 := Classical.byContradiction (fun t => c2593 h _x18 _x15 t h0 h5 _x27)
  have h7 : p 1 6 := Classical.byContradiction (fun t => c2451 h t h2 _x15 _x18 _x27 h5)
  exact c198 h _x4 _x2 h1 h7 _x9 h6
theorem c4428 (_x11 : ¬ p 1 5) (_x18 : ¬ p 2 7) (_x27 : ¬ p 5 7) (_x22 : p 3 7) (_x15 : ¬ p 2 4) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 4 := fun t => c4386 h t _x22 _x2 _x15 _x4 _x3
  have h1 : ¬ p 1 3 := fun t => c4427 h t _x18 _x27 _x22 _x15 _x4 _x3 _x2
  have h2 : p 3 5 := Classical.byContradiction (fun t => c2235 h h0 h1 t _x27 _x18 _x15)
  have h3 : p 2 6 := Classical.byContradiction (fun t => c4422 h t _x22 _x15 _x4 _x3 _x2)
  have h4 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h5 : p 0 7 := Classical.byContradiction (fun t => c903 h t h4 _x11 h0 _x15 _x18)
  have h6 : p 3 4 := Classical.byContradiction (fun t => c2223 h _x11 h1 t _x15 _x18 _x27)
  have h7 : ¬ p 5 6 := fun t => c1838 h h5 _x2 h3 t h2 _x22
  have h8 : ¬ p 4 6 := fun t => c1766 h h5 _x2 h3 t h6 _x22
  have h9 : ¬ p 0 6 := fun t => c3753 h h3 _x27 _x15 h7 h0 _x22 h6 h1 h5 t _x4 _x3 _x2
  exact c1953 h h9 h4 _x27 _x18 _x15 h8
theorem c4429 (_x18 : ¬ p 2 7) (_x27 : ¬ p 5 7) (_x22 : p 3 7) (_x15 : ¬ p 2 4) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 6 := Classical.byContradiction (fun t => c4422 h t _x22 _x15 _x4 _x3 _x2)
  have h1 : ¬ p 1 4 := fun t => c4386 h t _x22 _x2 _x15 _x4 _x3
  have h2 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h3 : p 0 1 := Classical.byContradiction (fun t => c807 h h2 t h1 _x15 _x18 _x27)
  have h4 : ¬ p 3 6 := fun t => c4425 h t _x18 _x27 _x22 _x15 _x4 _x3 _x2
  have h5 : ¬ p 1 3 := fun t => c4427 h t _x18 _x27 _x22 _x15 _x4 _x3 _x2
  have h6 : p 3 5 := Classical.byContradiction (fun t => c2235 h h1 h5 t _x27 _x18 _x15)
  have h7 : p 1 5 := Classical.byContradiction (fun t => c4428 h t _x18 _x27 _x22 _x15 _x4 _x3 _x2)
  have h8 : ¬ p 4 7 := fun t => c4397 h _x18 h7 t h5 _x27 h1 _x22 _x15 h2 _x4
  have h9 : ¬ p 1 6 := fun t => c440 h _x3 _x2 h0 t h7 h6
  have h10 : p 0 6 := Classical.byContradiction (fun t => c1499 h t h2 _x27 h8 h1 h9)
  have h11 : p 2 3 := Classical.byContradiction (fun t => c2337 h h9 h1 h8 _x18 t h4)
  exact c390 h h10 h3 h7 h6 h11 h0
theorem c4430 (_x6 : ¬ p 0 6) (_x26 : ¬ p 5 6) (_x11 : ¬ p 1 5) (_x25 : ¬ p 4 7) (_x9 : p 1 3) (_x27 : ¬ p 5 7) (_x17 : p 2 6) (_x10 : ¬ p 1 4) (_x22 : p 3 7) (_x5 : ¬ p 0 5) (_x2 : p 0 2) : False := by
  have h0 : p 1 6 := Classical.byContradiction (fun t => c1499 h _x6 _x5 _x27 _x25 _x10 t)
  have h1 : p 0 7 := Classical.byContradiction (fun t => c1509 h t _x6 _x26 _x11 _x10 _x25)
  exact c634 h h1 _x2 _x17 h0 _x9 _x22
theorem c4431 (_x26 : ¬ p 5 6) (_x11 : ¬ p 1 5) (_x25 : ¬ p 4 7) (_x21 : p 3 6) (_x9 : p 1 3) (_x24 : ¬ p 4 6) (_x18 : p 2 7) (_x27 : ¬ p 5 7) (_x17 : p 2 6) (_x10 : ¬ p 1 4) (_x22 : p 3 7) (_x5 : ¬ p 0 5) (_x2 : p 0 2) : False := by
  have h0 : p 0 6 := Classical.byContradiction (fun t => c4430 h t _x26 _x11 _x25 _x9 _x27 _x17 _x10 _x22 _x5 _x2)
  have h1 : ¬ p 1 7 := fun t => c640 h h0 _x2 _x18 t _x9 _x21
  have h2 : ¬ p 0 1 := fun t => c608 h h0 t _x9 _x22 _x18 _x17
  exact c1459 h _x5 h2 h1 _x25 _x24 _x26
theorem c4432 (_x6 : ¬ p 0 6) (_x11 : ¬ p 1 5) (_x25 : ¬ p 4 7) (_x9 : p 1 3) (_x24 : ¬ p 4 6) (_x27 : ¬ p 5 7) (_x17 : p 2 6) (_x10 : ¬ p 1 4) (_x22 : p 3 7) (_x5 : ¬ p 0 5) (_x2 : p 0 2) : False := by
  have h0 : p 1 6 := Classical.byContradiction (fun t => c1499 h _x6 _x5 _x27 _x25 _x10 t)
  have h1 : p 0 7 := Classical.byContradiction (fun t => c1505 h t _x6 _x24 _x10 _x11 _x27)
  exact c634 h h1 _x2 _x17 h0 _x9 _x22
theorem c4433 (_x11 : ¬ p 1 5) (_x25 : ¬ p 4 7) (_x21 : p 3 6) (_x9 : p 1 3) (_x24 : ¬ p 4 6) (_x18 : p 2 7) (_x27 : ¬ p 5 7) (_x17 : p 2 6) (_x10 : ¬ p 1 4) (_x22 : p 3 7) (_x15 : ¬ p 2 4) (_x5 : ¬ p 0 5) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 5 6 := Classical.byContradiction (fun t => c4431 h t _x11 _x25 _x21 _x9 _x24 _x18 _x27 _x17 _x10 _x22 _x5 _x2)
  have h1 : p 0 6 := Classical.byContradiction (fun t => c4432 h t _x11 _x25 _x9 _x24 _x27 _x17 _x10 _x22 _x5 _x2)
  have h2 : ¬ p 1 7 := fun t => c640 h h1 _x2 _x18 t _x9 _x21
  have h3 : ¬ p 1 6 := fun t => c644 h h1 _x2 _x18 _x22 _x9 t
  have h4 : ¬ p 2 5 := fun t => c1864 h h1 _x3 _x22 _x18 t h0
  exact c2489 h h2 h3 _x24 _x15 h4 _x27
theorem c4434 (_x6 : ¬ p 0 6) (_x25 : ¬ p 4 7) (_x24 : ¬ p 4 6) (_x27 : ¬ p 5 7) (_x17 : p 2 6) (_x10 : ¬ p 1 4) (_x22 : p 3 7) (_x5 : ¬ p 0 5) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 1 6 := Classical.byContradiction (fun t => c1499 h _x6 _x5 _x27 _x25 _x10 t)
  have h1 : p 1 7 := Classical.byContradiction (fun t => c1497 h _x6 _x5 _x27 t _x10 _x24)
  exact c636 h _x3 _x2 _x17 h0 h1 _x22
theorem c4435 (_x25 : ¬ p 4 7) (_x21 : p 3 6) (_x2 : p 0 2) (_x9 : p 1 3) (_x24 : ¬ p 4 6) (_x18 : p 2 7) (_x27 : ¬ p 5 7) (_x17 : p 2 6) (_x10 : ¬ p 1 4) (_x22 : p 3 7) (_x15 : ¬ p 2 4) (_x5 : ¬ p 0 5) (_x3 : p 0 3) : False := by
  have h0 : p 1 5 := Classical.byContradiction (fun t => c4433 h t _x25 _x21 _x9 _x24 _x18 _x27 _x17 _x10 _x22 _x15 _x5 _x3 _x2)
  have h1 : p 0 6 := Classical.byContradiction (fun t => c4434 h t _x25 _x24 _x27 _x17 _x10 _x22 _x5 _x3 _x2)
  have h2 : ¬ p 2 5 := fun t => c430 h h1 _x2 t h0 _x9 _x21
  have h3 : ¬ p 1 7 := fun t => c640 h h1 _x2 _x18 t _x9 _x21
  have h4 : ¬ p 1 6 := fun t => c644 h h1 _x2 _x18 _x22 _x9 t
  exact c2489 h h3 h4 _x24 _x15 h2 _x27
theorem c4436 (_x21 : p 3 6) (_x9 : p 1 3) (_x27 : ¬ p 5 7) (_x22 : p 3 7) (_x15 : ¬ p 2 4) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 6 := Classical.byContradiction (fun t => c4422 h t _x22 _x15 _x4 _x3 _x2)
  have h1 : p 2 7 := Classical.byContradiction (fun t => c4429 h t _x27 _x22 _x15 _x4 _x3 _x2)
  have h2 : ¬ p 4 6 := fun t => c1794 h _x4 _x3 _x22 h1 h0 t
  have h3 : ¬ p 1 4 := fun t => c4386 h t _x22 _x2 _x15 _x4 _x3
  have h4 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h5 : ¬ p 4 7 := fun t => c1764 h _x4 _x2 h0 _x21 _x22 t
  exact c4435 h h5 _x21 _x2 _x9 h2 h1 _x27 h0 h3 _x22 _x15 h4 _x3
theorem c4437 (_x6 : ¬ p 0 6) (_x11 : ¬ p 1 5) (_x9 : p 1 3) (_x24 : ¬ p 4 6) (_x27 : ¬ p 5 7) (_x17 : p 2 6) (_x10 : ¬ p 1 4) (_x22 : p 3 7) (_x15 : ¬ p 2 4) (_x5 : ¬ p 0 5) (_x4 : p 0 4) (_x2 : p 0 2) : False := by
  have h0 : p 1 2 := Classical.byContradiction (fun t => c781 h _x6 _x5 _x11 t _x15 _x24)
  have h1 : p 4 7 := Classical.byContradiction (fun t => c4432 h _x6 _x11 t _x9 _x24 _x27 _x17 _x10 _x22 _x5 _x2)
  exact c292 h _x4 _x2 h0 _x9 _x22 h1
theorem c4438 (_x11 : ¬ p 1 5) (_x9 : p 1 3) (_x27 : ¬ p 5 7) (_x22 : p 3 7) (_x15 : ¬ p 2 4) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 3 6 := fun t => c4436 h t _x9 _x27 _x22 _x15 _x4 _x3 _x2
  have h1 : p 2 6 := Classical.byContradiction (fun t => c4422 h t _x22 _x15 _x4 _x3 _x2)
  have h2 : p 2 7 := Classical.byContradiction (fun t => c4429 h t _x27 _x22 _x15 _x4 _x3 _x2)
  have h3 : ¬ p 4 6 := fun t => c1794 h _x4 _x3 _x22 h2 h1 t
  have h4 : ¬ p 1 4 := fun t => c4386 h t _x22 _x2 _x15 _x4 _x3
  have h5 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h6 : p 0 6 := Classical.byContradiction (fun t => c4437 h t _x11 _x9 h3 _x27 h1 h4 _x22 _x15 h5 _x4 _x2)
  have h7 : ¬ p 1 6 := fun t => c644 h h6 _x2 h2 _x22 _x9 t
  have h8 : ¬ p 3 4 := fun t => c1804 h h6 _x4 t _x22 h2 h1
  have h9 : ¬ p 1 7 := fun t => c648 h h6 _x3 _x9 t h2 h1
  have h10 : p 4 7 := Classical.byContradiction (fun t => c2555 h h7 _x11 _x27 t h8 h0)
  have h11 : p 3 5 := Classical.byContradiction (fun t => c2561 h h9 h7 h3 h8 t _x27)
  have h12 : p 5 6 := Classical.byContradiction (fun t => c2521 h h9 h4 h8 h0 t _x27)
  exact c2008 h h6 _x4 h10 _x22 h11 h12
theorem c4439 (_x13 : p 1 7) (_x11 : p 1 5) (_x21 : ¬ p 3 6) (_x18 : p 2 7) (_x17 : p 2 6) (_x10 : ¬ p 1 4) (_x22 : p 3 7) (_x15 : ¬ p 2 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 6 := fun t => c636 h _x3 _x2 _x17 t _x13 _x22
  exact c4395 h _x13 _x11 h0 _x18 _x21 _x10 _x22 _x15 _x3 _x2
theorem c4440 (_x9 : p 1 3) (_x27 : ¬ p 5 7) (_x22 : p 3 7) (_x15 : ¬ p 2 4) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 6 := Classical.byContradiction (fun t => c4422 h t _x22 _x15 _x4 _x3 _x2)
  have h1 : p 2 7 := Classical.byContradiction (fun t => c4429 h t _x27 _x22 _x15 _x4 _x3 _x2)
  have h2 : ¬ p 4 6 := fun t => c1794 h _x4 _x3 _x22 h1 h0 t
  have h3 : ¬ p 1 4 := fun t => c4386 h t _x22 _x2 _x15 _x4 _x3
  have h4 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h5 : ¬ p 3 6 := fun t => c4436 h t _x9 _x27 _x22 _x15 _x4 _x3 _x2
  have h6 : p 1 5 := Classical.byContradiction (fun t => c4438 h t _x9 _x27 _x22 _x15 _x4 _x3 _x2)
  have h7 : ¬ p 5 6 := fun t => c444 h _x3 _x2 h0 t h6 _x9
  have h8 : ¬ p 1 7 := fun t => c4439 h t h6 h5 h1 h0 h3 _x22 _x15 _x3 _x2
  have h9 : p 0 6 := Classical.byContradiction (fun t => c1497 h t h4 _x27 h8 h3 h2)
  have h10 : p 3 4 := Classical.byContradiction (fun t => c2521 h h8 h3 t h5 h7 _x27)
  exact c1804 h h9 _x4 h10 _x22 h1 h0
theorem c4441 (_x21 : p 3 6) (_x9 : ¬ p 1 3) (_x18 : p 2 7) (_x27 : ¬ p 5 7) (_x17 : p 2 6) (_x10 : ¬ p 1 4) (_x22 : p 3 7) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 4 6 := fun t => c1794 h _x4 _x3 _x22 _x18 _x17 t
  have h1 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h2 : ¬ p 4 7 := fun t => c1764 h _x4 _x2 _x17 _x21 _x22 t
  have h3 : p 0 6 := Classical.byContradiction (fun t => c4434 h t h2 h0 _x27 _x17 _x10 _x22 h1 _x3 _x2)
  have h4 : ¬ p 3 4 := fun t => c1804 h h3 _x4 t _x22 _x18 _x17
  have h5 : p 0 1 := Classical.byContradiction (fun t => c1179 h h1 t _x9 h4 h2 _x27)
  have h6 : ¬ p 1 7 := fun t => c620 h _x3 h5 t _x18 _x17 _x21
  have h7 : ¬ p 1 6 := fun t => c612 h _x3 h5 t _x17 _x18 _x22
  have h8 : p 5 6 := Classical.byContradiction (fun t => c2497 h h6 _x9 h4 h0 t _x27)
  have h9 : p 3 5 := Classical.byContradiction (fun t => c2503 h h7 _x9 t _x27 h2 h0)
  exact c1842 h h3 _x2 _x18 _x22 h9 h8
theorem c4442 (_x11 : ¬ p 1 5) (_x21 : ¬ p 3 6) (_x9 : ¬ p 1 3) (_x18 : p 2 7) (_x27 : ¬ p 5 7) (_x17 : p 2 6) (_x10 : ¬ p 1 4) (_x22 : p 3 7) (_x15 : ¬ p 2 4) (_x5 : ¬ p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) : False := by
  have h0 : ¬ p 4 6 := fun t => c1794 h _x4 _x3 _x22 _x18 _x17 t
  have h1 : p 4 7 := Classical.byContradiction (fun t => c2507 h _x11 _x9 _x21 h0 t _x27)
  have h2 : p 2 5 := Classical.byContradiction (fun t => c2121 h _x11 _x9 _x21 h0 _x15 t)
  have h3 : ¬ p 3 5 := fun t => c1704 h _x4 _x3 t h2 _x18 h1
  have h4 : p 1 2 := Classical.byContradiction (fun t => c2061 h _x11 t _x15 h0 _x21 h3)
  have h5 : p 1 7 := Classical.byContradiction (fun t => c2529 h t _x10 h0 _x21 h3 _x27)
  have h6 : p 0 6 := Classical.byContradiction (fun t => c1169 h t _x5 h3 _x9 _x10 h0)
  exact c658 h h6 _x3 _x22 h5 h4 _x17
theorem c4443 (_x27 : ¬ p 5 7) (_x22 : p 3 7) (_x15 : ¬ p 2 4) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 6 := Classical.byContradiction (fun t => c4422 h t _x22 _x15 _x4 _x3 _x2)
  have h1 : ¬ p 1 4 := fun t => c4386 h t _x22 _x2 _x15 _x4 _x3
  have h2 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h3 : p 2 7 := Classical.byContradiction (fun t => c4429 h t _x27 _x22 _x15 _x4 _x3 _x2)
  have h4 : ¬ p 4 6 := fun t => c1794 h _x4 _x3 _x22 h3 h0 t
  have h5 : ¬ p 1 3 := fun t => c4440 h t _x27 _x22 _x15 _x4 _x3 _x2
  have h6 : ¬ p 3 6 := fun t => c4441 h t h5 h3 _x27 h0 h1 _x22 _x4 _x3 _x2
  have h7 : p 1 5 := Classical.byContradiction (fun t => c4442 h t h6 h5 h3 _x27 h0 h1 _x22 _x15 h2 _x4 _x3)
  have h8 : p 0 6 := Classical.byContradiction (fun t => c4398 h h4 h3 h7 t h5 _x27 h1 h2 _x3 _x2)
  have h9 : ¬ p 1 7 := fun t => c4439 h t h7 h6 h3 h0 h1 _x22 _x15 _x3 _x2
  have h10 : ¬ p 3 4 := fun t => c1804 h h8 _x4 t _x22 h3 h0
  have h11 : p 5 6 := Classical.byContradiction (fun t => c2497 h h9 h5 h10 h4 t _x27)
  have h12 : p 3 5 := Classical.byContradiction (fun t => c2529 h h9 h1 h4 h6 t _x27)
  exact c1842 h h8 _x2 h3 _x22 h12 h11
theorem c4444 (_x7 : p 0 7) (_x25 : ¬ p 4 7) (_x21 : p 3 6) (_x9 : p 1 3) (_x18 : ¬ p 2 7) (_x27 : p 5 7) (_x17 : p 2 6) (_x10 : ¬ p 1 4) (_x22 : p 3 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 5 6 := fun t => c1840 h _x3 _x2 _x17 t _x27 _x22
  have h1 : ¬ p 1 6 := fun t => c634 h _x7 _x2 _x17 t _x9 _x22
  have h2 : ¬ p 2 5 := fun t => c1858 h _x7 _x3 _x21 _x17 t _x27
  exact c2463 h h1 _x10 _x25 _x18 h2 h0
theorem c4445 (_x21 : p 3 6) (_x9 : p 1 3) (_x18 : ¬ p 2 7) (_x22 : p 3 7) (_x15 : ¬ p 2 4) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 6 := Classical.byContradiction (fun t => c4422 h t _x22 _x15 _x4 _x3 _x2)
  have h1 : p 5 7 := Classical.byContradiction (fun t => c4443 h t _x22 _x15 _x4 _x3 _x2)
  have h2 : ¬ p 5 6 := fun t => c1840 h _x3 _x2 h0 t h1 _x22
  have h3 : ¬ p 1 4 := fun t => c4386 h t _x22 _x2 _x15 _x4 _x3
  have h4 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h5 : ¬ p 4 7 := fun t => c1764 h _x4 _x2 h0 _x21 _x22 t
  have h6 : ¬ p 0 7 := fun t => c4444 h t h5 _x21 _x9 _x18 h1 h0 h3 _x22 _x3 _x2
  have h7 : p 4 6 := Classical.byContradiction (fun t => c1951 h h6 h4 h2 t _x15 _x18)
  have h8 : p 1 6 := Classical.byContradiction (fun t => c1493 h h6 h4 h2 t h3 h5)
  have h9 : ¬ p 1 2 := fun t => c208 h _x4 _x3 _x9 t h0 h7
  have h10 : ¬ p 2 5 := fun t => c2396 h h8 _x9 _x22 h1 t h0
  exact c905 h h6 h4 h10 h9 h3 h5
theorem c4446 (_x11 : ¬ p 1 5) (_x9 : p 1 3) (_x18 : ¬ p 2 7) (_x22 : p 3 7) (_x15 : ¬ p 2 4) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 3 6 := fun t => c4445 h t _x9 _x18 _x22 _x15 _x4 _x3 _x2
  have h1 : p 2 6 := Classical.byContradiction (fun t => c4422 h t _x22 _x15 _x4 _x3 _x2)
  have h2 : p 5 7 := Classical.byContradiction (fun t => c4443 h t _x22 _x15 _x4 _x3 _x2)
  have h3 : ¬ p 5 6 := fun t => c1840 h _x3 _x2 h1 t h2 _x22
  have h4 : ¬ p 1 4 := fun t => c4386 h t _x22 _x2 _x15 _x4 _x3
  have h5 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h6 : p 0 7 := Classical.byContradiction (fun t => c903 h t h5 _x11 h4 _x15 _x18)
  have h7 : p 2 3 := Classical.byContradiction (fun t => c2127 h _x11 h4 _x15 t h0 h3)
  have h8 : ¬ p 1 6 := fun t => c634 h h6 _x2 h1 t _x9 _x22
  have h9 : ¬ p 4 5 := fun t => c1644 h _x4 _x2 h7 _x22 h2 t
  have h10 : p 1 7 := Classical.byContradiction (fun t => c2495 h t h8 h3 h9 _x15 _x18)
  have h11 : ¬ p 2 5 := fun t => c556 h _x3 _x2 t h2 h10 _x9
  have h12 : ¬ p 0 6 := fun t => c668 h h6 t h1 h7 _x9 h10
  exact c787 h h12 h5 h11 _x15 h4 h8
theorem c4448 (_x12 : ¬ p 1 6) (_x6 : ¬ p 0 6) (_x25 : ¬ p 4 7) (_x11 : p 1 5) (_x9 : p 1 3) (_x18 : ¬ p 2 7) (_x26 : ¬ p 5 6) (_x10 : ¬ p 1 4) (_x22 : p 3 7) (_x15 : ¬ p 2 4) (_x2 : p 0 2) : False := by
  have h0 : p 0 7 := Classical.byContradiction (fun t => c975 h t _x6 _x12 _x10 _x15 _x18)
  have h1 : p 2 5 := Classical.byContradiction (fun t => c2463 h _x12 _x10 _x25 _x18 t _x26)
  exact c550 h h0 _x2 h1 _x11 _x9 _x22
theorem c4449 (_x6 : ¬ p 0 6) (_x25 : ¬ p 4 7) (_x11 : p 1 5) (_x21 : ¬ p 3 6) (_x9 : p 1 3) (_x18 : ¬ p 2 7) (_x26 : ¬ p 5 6) (_x27 : p 5 7) (_x17 : p 2 6) (_x10 : ¬ p 1 4) (_x22 : p 3 7) (_x15 : ¬ p 2 4) (_x2 : p 0 2) : False := by
  have h0 : p 1 6 := Classical.byContradiction (fun t => c4448 h t _x6 _x25 _x11 _x9 _x18 _x26 _x10 _x22 _x15 _x2)
  have h1 : ¬ p 0 7 := fun t => c634 h t _x2 _x17 h0 _x9 _x22
  have h2 : ¬ p 2 3 := fun t => c2412 h h0 _x11 _x27 _x22 t _x17
  exact c1817 h h1 _x6 _x21 h2 _x15 _x25
theorem c4450 (_x9 : p 1 3) (_x18 : ¬ p 2 7) (_x22 : p 3 7) (_x15 : ¬ p 2 4) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 6 := Classical.byContradiction (fun t => c4422 h t _x22 _x15 _x4 _x3 _x2)
  have h1 : p 5 7 := Classical.byContradiction (fun t => c4443 h t _x22 _x15 _x4 _x3 _x2)
  have h2 : ¬ p 5 6 := fun t => c1840 h _x3 _x2 h0 t h1 _x22
  have h3 : ¬ p 1 4 := fun t => c4386 h t _x22 _x2 _x15 _x4 _x3
  have h4 : ¬ p 3 6 := fun t => c4445 h t _x9 _x18 _x22 _x15 _x4 _x3 _x2
  have h5 : p 1 5 := Classical.byContradiction (fun t => c4446 h t _x9 _x18 _x22 _x15 _x4 _x3 _x2)
  have h6 : ¬ p 4 7 := fun t => c1232 h _x4 _x3 _x9 h5 h1 t
  have h7 : p 0 6 := Classical.byContradiction (fun t => c4449 h t h6 h5 h4 _x9 _x18 h2 h1 h0 h3 _x22 _x15 _x2)
  have h8 : ¬ p 2 5 := fun t => c1868 h h7 _x3 _x22 h1 t h0
  have h9 : ¬ p 1 6 := fun t => c1412 h h7 _x3 _x22 h1 h5 t
  exact c2463 h h9 h3 h6 _x18 h8 h2
theorem c4451 (_x7 : p 0 7) (_x25 : ¬ p 4 7) (_x21 : p 3 6) (_x9 : ¬ p 1 3) (_x18 : ¬ p 2 7) (_x27 : p 5 7) (_x17 : p 2 6) (_x10 : ¬ p 1 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 3 5 := fun t => c1834 h _x7 _x2 _x17 _x21 t _x27
  have h1 : ¬ p 2 5 := fun t => c1858 h _x7 _x3 _x21 _x17 t _x27
  exact c2231 h _x10 _x9 h0 h1 _x18 _x25
theorem c4452 (_x21 : p 3 6) (_x18 : ¬ p 2 7) (_x22 : p 3 7) (_x15 : ¬ p 2 4) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 3 := fun t => c4450 h t _x18 _x22 _x15 _x4 _x3 _x2
  have h1 : p 2 6 := Classical.byContradiction (fun t => c4422 h t _x22 _x15 _x4 _x3 _x2)
  have h2 : p 5 7 := Classical.byContradiction (fun t => c4443 h t _x22 _x15 _x4 _x3 _x2)
  have h3 : ¬ p 5 6 := fun t => c1840 h _x3 _x2 h1 t h2 _x22
  have h4 : ¬ p 1 4 := fun t => c4386 h t _x22 _x2 _x15 _x4 _x3
  have h5 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h6 : ¬ p 4 7 := fun t => c1764 h _x4 _x2 h1 _x21 _x22 t
  have h7 : ¬ p 0 7 := fun t => c4451 h t h6 _x21 h0 _x18 h2 h1 h4 _x3 _x2
  have h8 : p 1 6 := Classical.byContradiction (fun t => c1493 h h7 h5 h3 t h4 h6)
  have h9 : p 3 5 := Classical.byContradiction (fun t => c1289 h h7 h5 t h0 h4 h6)
  have h10 : p 1 5 := Classical.byContradiction (fun t => c903 h h7 h5 t h4 _x15 _x18)
  exact c440 h _x3 _x2 h1 h8 h10 h9
theorem c4453 (_x18 : ¬ p 2 7) (_x22 : p 3 7) (_x15 : ¬ p 2 4) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 6 := Classical.byContradiction (fun t => c4422 h t _x22 _x15 _x4 _x3 _x2)
  have h1 : p 5 7 := Classical.byContradiction (fun t => c4443 h t _x22 _x15 _x4 _x3 _x2)
  have h2 : ¬ p 5 6 := fun t => c1840 h _x3 _x2 h0 t h1 _x22
  have h3 : ¬ p 1 4 := fun t => c4386 h t _x22 _x2 _x15 _x4 _x3
  have h4 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h5 : ¬ p 1 3 := fun t => c4450 h t _x18 _x22 _x15 _x4 _x3 _x2
  have h6 : ¬ p 3 6 := fun t => c4452 h t _x18 _x22 _x15 _x4 _x3 _x2
  have h7 : p 2 5 := Classical.byContradiction (fun t => c2123 h h3 h5 h6 h2 t _x15)
  have h8 : ¬ p 0 6 := fun t => c1868 h t _x3 _x22 h1 h7 h0
  have h9 : ¬ p 3 4 := fun t => c1666 h _x4 _x2 h7 h1 _x22 t
  have h10 : p 0 7 := Classical.byContradiction (fun t => c1819 h t h8 h6 h9 _x15 _x18)
  have h11 : p 1 5 := Classical.byContradiction (fun t => c1167 h h8 h4 t h3 h9 h6)
  have h12 : ¬ p 1 7 := fun t => c4150 h t h11 h0 _x15 h2 h9 h5 _x22 _x3 _x2
  exact c4384 h _x18 h10 h12 h6 h5 h2 h1 h0 _x15 _x4
theorem c4454 (_x6 : ¬ p 0 6) (_x25 : ¬ p 4 7) (_x21 : p 3 6) (_x11 : ¬ p 1 5) (_x9 : p 1 3) (_x24 : ¬ p 4 6) (_x26 : ¬ p 5 6) (_x17 : p 2 6) (_x10 : ¬ p 1 4) (_x5 : ¬ p 0 5) (_x2 : p 0 2) : False := by
  have h0 : p 0 7 := Classical.byContradiction (fun t => c1509 h t _x6 _x26 _x11 _x10 _x25)
  have h1 : p 1 7 := Classical.byContradiction (fun t => c1487 h _x6 _x5 _x11 t _x25 _x24)
  exact c638 h h0 _x2 _x17 _x21 _x9 h1
theorem c4455 (_x21 : p 3 6) (_x11 : ¬ p 1 5) (_x9 : p 1 3) (_x24 : ¬ p 4 6) (_x18 : p 2 7) (_x26 : ¬ p 5 6) (_x27 : p 5 7) (_x17 : p 2 6) (_x10 : ¬ p 1 4) (_x22 : p 3 7) (_x15 : ¬ p 2 4) (_x5 : ¬ p 0 5) (_x4 : p 0 4) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 4 7 := fun t => c1764 h _x4 _x2 _x17 _x21 _x22 t
  have h1 : p 0 6 := Classical.byContradiction (fun t => c4454 h t h0 _x21 _x11 _x9 _x24 _x26 _x17 _x10 _x5 _x2)
  have h2 : ¬ p 2 5 := fun t => c1832 h h1 _x2 t _x27 _x22 _x21
  have h3 : ¬ p 1 6 := fun t => c644 h h1 _x2 _x18 _x22 _x9 t
  have h4 : ¬ p 0 1 := fun t => c608 h h1 t _x9 _x22 _x18 _x17
  exact c713 h _x5 h4 h3 _x24 _x15 h2
theorem c4456 (_x6 : ¬ p 0 6) (_x23 : ¬ p 4 5) (_x21 : ¬ p 3 6) (_x11 : ¬ p 1 5) (_x9 : p 1 3) (_x24 : ¬ p 4 6) (_x18 : p 2 7) (_x27 : p 5 7) (_x17 : p 2 6) (_x10 : ¬ p 1 4) (_x22 : p 3 7) (_x15 : ¬ p 2 4) (_x5 : ¬ p 0 5) (_x4 : p 0 4) (_x2 : p 0 2) : False := by
  have h0 : p 1 2 := Classical.byContradiction (fun t => c781 h _x6 _x5 _x11 t _x15 _x24)
  have h1 : p 3 4 := Classical.byContradiction (fun t => c1167 h _x6 _x5 _x11 _x10 t _x21)
  have h2 : ¬ p 4 7 := fun t => c292 h _x4 _x2 h0 _x9 _x22 t
  have h3 : ¬ p 1 6 := fun t => c198 h _x4 _x2 _x17 t _x9 h1
  have h4 : ¬ p 3 5 := fun t => c1678 h _x4 _x2 _x18 _x27 t h1
  have h5 : ¬ p 1 7 := fun t => c318 h _x4 _x2 _x18 t _x9 h1
  exact c2559 h h5 h3 _x21 h4 _x23 h2
theorem c4457 (_x9 : p 1 3) (_x22 : p 3 7) (_x15 : ¬ p 2 4) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 6 := Classical.byContradiction (fun t => c4422 h t _x22 _x15 _x4 _x3 _x2)
  have h1 : p 2 7 := Classical.byContradiction (fun t => c4453 h t _x22 _x15 _x4 _x3 _x2)
  have h2 : ¬ p 4 6 := fun t => c1794 h _x4 _x3 _x22 h1 h0 t
  have h3 : p 5 7 := Classical.byContradiction (fun t => c4443 h t _x22 _x15 _x4 _x3 _x2)
  have h4 : ¬ p 5 6 := fun t => c1840 h _x3 _x2 h0 t h3 _x22
  have h5 : ¬ p 1 4 := fun t => c4386 h t _x22 _x2 _x15 _x4 _x3
  have h6 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h7 : ¬ p 1 5 := fun t => c564 h _x3 _x2 h1 h3 t _x9
  have h8 : ¬ p 3 6 := fun t => c4455 h t h7 _x9 h2 h1 h4 h3 h0 h5 _x22 _x15 h6 _x4 _x2
  have h9 : p 2 3 := Classical.byContradiction (fun t => c2127 h h7 h5 _x15 t h8 h4)
  have h10 : ¬ p 4 5 := fun t => c1644 h _x4 _x2 h9 _x22 h3 t
  have h11 : p 0 6 := Classical.byContradiction (fun t => c4456 h t h10 h8 h7 _x9 h2 h1 h3 h0 h5 _x22 _x15 h6 _x4 _x2)
  have h12 : ¬ p 2 5 := fun t => c1868 h h11 _x3 _x22 h3 t h0
  have h13 : ¬ p 1 6 := fun t => c644 h h11 _x2 h1 _x22 _x9 t
  have h14 : ¬ p 3 4 := fun t => c1804 h h11 _x4 t _x22 h1 h0
  exact c2151 h h13 h7 h12 _x15 h14 h8
theorem c4458 (_x6 : ¬ p 0 6) (_x11 : ¬ p 1 5) (_x25 : ¬ p 4 7) (_x21 : p 3 6) (_x9 : ¬ p 1 3) (_x24 : ¬ p 4 6) (_x26 : ¬ p 5 6) (_x27 : p 5 7) (_x17 : p 2 6) (_x10 : ¬ p 1 4) (_x5 : ¬ p 0 5) (_x2 : p 0 2) : False := by
  have h0 : p 3 5 := Classical.byContradiction (fun t => c1169 h _x6 _x5 t _x9 _x10 _x24)
  have h1 : p 0 7 := Classical.byContradiction (fun t => c1509 h t _x6 _x26 _x11 _x10 _x25)
  exact c1834 h h1 _x2 _x17 _x21 h0 _x27
theorem c4459 (_x6 : p 0 6) (_x21 : p 3 6) (_x22 : p 3 7) (_x15 : ¬ p 2 4) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 6 := Classical.byContradiction (fun t => c4422 h t _x22 _x15 _x4 _x3 _x2)
  have h1 : ¬ p 4 7 := fun t => c1764 h _x4 _x2 h0 _x21 _x22 t
  have h2 : ¬ p 1 3 := fun t => c4457 h t _x22 _x15 _x4 _x3 _x2
  have h3 : p 2 7 := Classical.byContradiction (fun t => c4453 h t _x22 _x15 _x4 _x3 _x2)
  have h4 : p 5 7 := Classical.byContradiction (fun t => c4443 h t _x22 _x15 _x4 _x3 _x2)
  have h5 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h6 : ¬ p 2 5 := fun t => c1832 h _x6 _x2 t h4 _x22 _x21
  have h7 : ¬ p 3 5 := fun t => c1846 h _x6 _x2 h3 h4 t _x21
  have h8 : ¬ p 3 4 := fun t => c1804 h _x6 _x4 t _x22 h3 h0
  have h9 : p 0 1 := Classical.byContradiction (fun t => c17 h h5 t h2 h8 _x15 h6)
  have h10 : p 1 7 := Classical.byContradiction (fun t => c2229 h t h2 h7 h6 _x15 h1)
  exact c620 h _x3 h9 h10 h3 h0 _x21
theorem c4460 (_x21 : p 3 6) (_x22 : p 3 7) (_x15 : ¬ p 2 4) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 3 := fun t => c4457 h t _x22 _x15 _x4 _x3 _x2
  have h1 : p 2 6 := Classical.byContradiction (fun t => c4422 h t _x22 _x15 _x4 _x3 _x2)
  have h2 : p 2 7 := Classical.byContradiction (fun t => c4453 h t _x22 _x15 _x4 _x3 _x2)
  have h3 : ¬ p 4 6 := fun t => c1794 h _x4 _x3 _x22 h2 h1 t
  have h4 : p 5 7 := Classical.byContradiction (fun t => c4443 h t _x22 _x15 _x4 _x3 _x2)
  have h5 : ¬ p 5 6 := fun t => c1840 h _x3 _x2 h1 t h4 _x22
  have h6 : ¬ p 1 4 := fun t => c4386 h t _x22 _x2 _x15 _x4 _x3
  have h7 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h8 : ¬ p 4 7 := fun t => c1764 h _x4 _x2 h1 _x21 _x22 t
  have h9 : ¬ p 0 6 := fun t => c4459 h t _x21 _x22 _x15 _x4 _x3 _x2
  have h10 : p 3 5 := Classical.byContradiction (fun t => c1169 h h9 h7 t h0 h6 h3)
  have h11 : p 1 5 := Classical.byContradiction (fun t => c4458 h h9 t h8 _x21 h0 h3 h5 h4 h1 h6 h7 _x2)
  have h12 : ¬ p 0 7 := fun t => c1834 h t _x2 h1 _x21 h10 h4
  have h13 : ¬ p 1 6 := fun t => c2404 h t h11 h10 _x22 h2 h1
  exact c1493 h h12 h7 h5 h13 h6 h8
theorem c4461 (_x22 : p 3 7) (_x15 : ¬ p 2 4) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h1 : ¬ p 1 4 := fun t => c4386 h t _x22 _x2 _x15 _x4 _x3
  have h2 : p 2 6 := Classical.byContradiction (fun t => c4422 h t _x22 _x15 _x4 _x3 _x2)
  have h3 : p 5 7 := Classical.byContradiction (fun t => c4443 h t _x22 _x15 _x4 _x3 _x2)
  have h4 : ¬ p 5 6 := fun t => c1840 h _x3 _x2 h2 t h3 _x22
  have h5 : p 2 7 := Classical.byContradiction (fun t => c4453 h t _x22 _x15 _x4 _x3 _x2)
  have h6 : ¬ p 1 3 := fun t => c4457 h t _x22 _x15 _x4 _x3 _x2
  have h7 : ¬ p 3 6 := fun t => c4460 h t _x22 _x15 _x4 _x3 _x2
  have h8 : p 2 5 := Classical.byContradiction (fun t => c2123 h h1 h6 h7 h4 t _x15)
  have h9 : ¬ p 0 6 := fun t => c1868 h t _x3 _x22 h3 h8 h2
  have h10 : ¬ p 4 5 := fun t => c1712 h _x4 _x3 _x22 h5 h8 t
  exact c1173 h h9 h0 h10 h1 h6 h7
theorem c4462 (_x6 : ¬ p 0 6) (_x11 : ¬ p 1 5) (_x9 : p 1 3) (_x18 : ¬ p 2 7) (_x27 : ¬ p 5 7) (_x17 : ¬ p 2 6) (_x22 : ¬ p 3 7) (_x15 : ¬ p 2 4) (_x5 : ¬ p 0 5) (_x4 : p 0 4) (_x2 : p 0 2) : False := by
  have h0 : p 4 7 := Classical.byContradiction (fun t => c1955 h _x6 _x5 _x27 t _x15 _x17)
  have h1 : p 2 3 := Classical.byContradiction (fun t => c1883 h _x6 _x5 _x27 _x22 t _x17)
  have h2 : p 1 7 := Classical.byContradiction (fun t => c1031 h _x6 _x5 _x11 t _x18 _x17)
  exact c304 h _x4 _x2 h1 _x9 h2 h0
theorem c4463 (_x25 : p 4 7) (_x8 : ¬ p 1 2) (_x26 : ¬ p 5 6) (_x6 : p 0 6) (_x21 : p 3 6) (_x10 : p 1 4) (_x9 : p 1 3) (_x17 : ¬ p 2 6) (_x5 : ¬ p 0 5) (_x4 : p 0 4) : False := by
  have h0 : ¬ p 0 7 := fun t => c1362 h t _x6 _x21 _x9 _x10 _x25
  have h1 : ¬ p 1 7 := fun t => c1354 h _x6 _x4 _x25 t _x9 _x21
  exact c1039 h h0 _x5 _x26 _x17 _x8 h1
theorem c4464 (_x26 : ¬ p 5 6) (_x6 : p 0 6) (_x11 : ¬ p 1 5) (_x21 : p 3 6) (_x10 : p 1 4) (_x9 : p 1 3) (_x27 : ¬ p 5 7) (_x17 : ¬ p 2 6) (_x15 : ¬ p 2 4) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 3 7 := fun t => c4461 h t _x15 _x4 _x3 _x2
  have h1 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h2 : p 3 4 := Classical.byContradiction (fun t => c3654 h _x15 _x26 _x27 h0 t _x10 _x9 _x6 _x4 _x3 _x2)
  have h3 : ¬ p 1 2 := fun t => c174 h _x6 _x2 t _x10 h2 _x21
  have h4 : ¬ p 4 7 := fun t => c4463 h t h3 _x26 _x6 _x21 _x10 _x9 _x17 h1 _x4
  have h5 : p 1 6 := Classical.byContradiction (fun t => c2483 h t _x11 _x27 h4 _x15 _x17)
  have h6 : p 1 7 := Classical.byContradiction (fun t => c2477 h t _x11 _x26 _x17 _x15 h4)
  have h7 : p 0 7 := Classical.byContradiction (fun t => c1949 h t h1 _x26 _x17 _x15 h4)
  exact c1346 h h7 _x4 h2 _x21 h5 h6
theorem c4465 (_x11 : ¬ p 1 5) (_x21 : p 3 6) (_x10 : p 1 4) (_x9 : p 1 3) (_x18 : ¬ p 2 7) (_x27 : ¬ p 5 7) (_x17 : ¬ p 2 6) (_x15 : ¬ p 2 4) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 3 7 := fun t => c4461 h t _x15 _x4 _x3 _x2
  have h1 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h2 : p 0 6 := Classical.byContradiction (fun t => c4462 h t _x11 _x9 _x18 _x27 _x17 h0 _x15 h1 _x4 _x2)
  have h3 : p 5 6 := Classical.byContradiction (fun t => c4464 h t h2 _x11 _x21 _x10 _x9 _x27 _x17 _x15 _x4 _x3 _x2)
  have h4 : ¬ p 4 5 := fun t => c1106 h h2 _x3 _x9 _x10 t h3
  have h5 : ¬ p 3 5 := fun t => c1142 h h2 _x4 _x10 _x9 t h3
  have h6 : p 4 6 := Classical.byContradiction (fun t => c2635 h _x18 _x17 t h4 h5 h0)
  have h7 : ¬ p 2 3 := fun t => c182 h h2 _x2 t _x9 _x10 h6
  have h8 : ¬ p 1 2 := fun t => c176 h _x3 _x2 t _x10 h6 _x21
  have h9 : p 0 7 := Classical.byContradiction (fun t => c589 h t h1 _x11 h8 h7 h0)
  have h10 : p 4 7 := Classical.byContradiction (fun t => c2169 h _x11 h8 h7 h0 t h4)
  exact c1362 h h9 h2 _x21 _x9 _x10 h10
theorem c4466 (_x6 : ¬ p 0 6) (_x11 : p 1 5) (_x10 : p 1 4) (_x18 : ¬ p 2 7) (_x27 : ¬ p 5 7) (_x17 : ¬ p 2 6) (_x22 : ¬ p 3 7) (_x5 : ¬ p 0 5) (_x4 : p 0 4) (_x2 : p 0 2) : False := by
  have h0 : p 2 3 := Classical.byContradiction (fun t => c1883 h _x6 _x5 _x27 _x22 t _x17)
  have h1 : p 3 5 := Classical.byContradiction (fun t => c1875 h _x6 _x5 t _x22 _x18 _x17)
  exact c68 h _x4 _x2 h0 h1 _x11 _x10
theorem c4467 (_x21 : p 3 6) (_x10 : p 1 4) (_x9 : p 1 3) (_x18 : ¬ p 2 7) (_x27 : ¬ p 5 7) (_x17 : ¬ p 2 6) (_x15 : ¬ p 2 4) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 3 7 := fun t => c4461 h t _x15 _x4 _x3 _x2
  have h1 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h2 : p 1 5 := Classical.byContradiction (fun t => c4465 h t _x21 _x10 _x9 _x18 _x27 _x17 _x15 _x4 _x3 _x2)
  have h3 : ¬ p 5 6 := fun t => c1140 h _x4 _x3 _x21 t h2 _x10
  have h4 : p 3 4 := Classical.byContradiction (fun t => c2595 h _x17 _x15 t h0 _x27 h3)
  have h5 : p 0 6 := Classical.byContradiction (fun t => c4466 h t h2 _x10 _x18 _x27 _x17 h0 h1 _x4 _x2)
  have h6 : ¬ p 3 5 := fun t => c1146 h h5 _x4 _x10 h2 t _x21
  have h7 : ¬ p 1 2 := fun t => c174 h h5 _x2 t _x10 h4 _x21
  have h8 : p 4 7 := Classical.byContradiction (fun t => c2607 h _x17 _x15 t h0 h6 h3)
  exact c4463 h h8 h7 h3 h5 _x21 _x10 _x9 _x17 h1 _x4
theorem c4468 (_x10 : p 1 4) (_x9 : p 1 3) (_x18 : ¬ p 2 7) (_x27 : ¬ p 5 7) (_x17 : ¬ p 2 6) (_x15 : ¬ p 2 4) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 3 7 := fun t => c4461 h t _x15 _x4 _x3 _x2
  have h1 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h2 : ¬ p 3 6 := fun t => c4467 h t _x10 _x9 _x18 _x27 _x17 _x15 _x4 _x3 _x2
  have h3 : p 4 6 := Classical.byContradiction (fun t => c4308 h _x27 _x17 h0 t h2 _x15 _x9 _x10 _x3 _x2)
  have h4 : p 4 5 := Classical.byContradiction (fun t => c2599 h _x17 _x15 t _x27 h0 h2)
  have h5 : ¬ p 2 5 := fun t => c84 h _x3 _x2 t h4 _x10 _x9
  have h6 : p 0 7 := Classical.byContradiction (fun t => c1869 h t h1 h5 _x17 h2 h0)
  have h7 : p 0 6 := Classical.byContradiction (fun t => c1871 h t h1 h5 _x18 h0 h2)
  have h8 : ¬ p 2 3 := fun t => c182 h h7 _x2 t _x9 _x10 h3
  have h9 : ¬ p 1 5 := fun t => c1110 h h7 _x3 _x9 t h4 h3
  have h10 : ¬ p 5 6 := fun t => c1106 h h7 _x3 _x9 _x10 h4 t
  have h11 : p 1 6 := Classical.byContradiction (fun t => c2411 h t h9 _x27 h0 h8 _x17)
  have h12 : p 4 7 := Classical.byContradiction (fun t => c2583 h _x15 h8 h2 h10 _x27 t)
  have h13 : p 1 2 := Classical.byContradiction (fun t => c2363 h h9 t _x17 h2 h0 _x27)
  exact c938 h h6 _x2 h13 h11 h3 h12
theorem c4469 (_x11 : ¬ p 1 5) (_x21 : p 3 6) (_x10 : ¬ p 1 4) (_x9 : p 1 3) (_x18 : ¬ p 2 7) (_x27 : ¬ p 5 7) (_x17 : ¬ p 2 6) (_x22 : ¬ p 3 7) (_x15 : ¬ p 2 4) (_x5 : ¬ p 0 5) (_x4 : p 0 4) (_x2 : p 0 2) : False := by
  have h0 : p 2 3 := Classical.byContradiction (fun t => c2247 h _x11 _x10 _x15 t _x22 _x27)
  have h1 : p 4 6 := Classical.byContradiction (fun t => c2459 h _x11 _x10 t _x17 _x18 _x27)
  have h2 : p 0 7 := Classical.byContradiction (fun t => c903 h t _x5 _x11 _x10 _x15 _x18)
  have h3 : p 3 5 := Classical.byContradiction (fun t => c2251 h _x11 _x10 _x15 _x18 _x22 t)
  have h4 : ¬ p 5 6 := fun t => c1520 h _x4 _x2 h0 h3 t h1
  have h5 : ¬ p 1 7 := fun t => c1352 h h2 _x4 h1 _x21 _x9 t
  exact c2449 h h5 _x10 _x15 _x17 h4 _x27
theorem c4470 (_x6 : ¬ p 0 6) (_x11 : p 1 5) (_x21 : p 3 6) (_x1 : p 0 1) (_x18 : ¬ p 2 7) (_x27 : ¬ p 5 7) (_x17 : ¬ p 2 6) (_x22 : ¬ p 3 7) (_x15 : ¬ p 2 4) (_x5 : ¬ p 0 5) (_x4 : p 0 4) : False := by
  have h0 : p 4 6 := Classical.byContradiction (fun t => c1953 h _x6 _x5 _x27 _x18 _x15 t)
  have h1 : p 3 5 := Classical.byContradiction (fun t => c1875 h _x6 _x5 t _x22 _x18 _x17)
  exact c1084 h _x4 _x1 _x11 h1 _x21 h0
theorem c4471 (_x26 : ¬ p 5 6) (_x12 : p 1 6) (_x6 : p 0 6) (_x11 : p 1 5) (_x21 : p 3 6) (_x10 : ¬ p 1 4) (_x9 : p 1 3) (_x27 : ¬ p 5 7) (_x17 : ¬ p 2 6) (_x22 : ¬ p 3 7) (_x15 : ¬ p 2 4) (_x4 : p 0 4) : False := by
  have h0 : p 1 7 := Classical.byContradiction (fun t => c2449 h t _x10 _x15 _x17 _x26 _x27)
  have h1 : p 3 4 := Classical.byContradiction (fun t => c2595 h _x17 _x15 t _x22 _x27 _x26)
  have h2 : ¬ p 4 7 := fun t => c1354 h _x6 _x4 t h0 _x9 _x21
  have h3 : ¬ p 3 5 := fun t => c1154 h _x6 _x4 h1 t _x11 _x12
  exact c2607 h _x17 _x15 h2 _x22 h3 _x26
theorem c4472 (_x21 : p 3 6) (_x9 : p 1 3) (_x18 : ¬ p 2 7) (_x27 : ¬ p 5 7) (_x17 : ¬ p 2 6) (_x15 : ¬ p 2 4) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h1 : ¬ p 1 4 := fun t => c4468 h t _x9 _x18 _x27 _x17 _x15 _x4 _x3 _x2
  have h2 : p 0 1 := Classical.byContradiction (fun t => c807 h h0 t h1 _x15 _x18 _x27)
  have h3 : ¬ p 3 7 := fun t => c4461 h t _x15 _x4 _x3 _x2
  have h4 : p 1 5 := Classical.byContradiction (fun t => c4469 h t _x21 h1 _x9 _x18 _x27 _x17 h3 _x15 h0 _x4 _x2)
  have h5 : p 0 6 := Classical.byContradiction (fun t => c4470 h t h4 _x21 h2 _x18 _x27 _x17 h3 _x15 h0 _x4)
  have h6 : ¬ p 4 5 := fun t => c1158 h h5 _x4 t h4 _x9 _x21
  have h7 : p 1 6 := Classical.byContradiction (fun t => c2455 h t h1 h6 _x27 _x18 _x17)
  have h8 : p 5 6 := Classical.byContradiction (fun t => c4471 h t h7 h5 h4 _x21 h1 _x9 _x27 _x17 h3 _x15 _x4)
  have h9 : ¬ p 1 2 := fun t => c416 h _x3 _x2 t h4 h8 _x21
  have h10 : ¬ p 2 3 := fun t => c422 h h5 _x2 t _x9 h4 h8
  exact c2171 h h1 h9 h10 h3 _x27 h6
theorem c4473 (_x9 : p 1 3) (_x18 : ¬ p 2 7) (_x27 : ¬ p 5 7) (_x17 : ¬ p 2 6) (_x15 : ¬ p 2 4) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 3 7 := fun t => c4461 h t _x15 _x4 _x3 _x2
  have h1 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h2 : ¬ p 1 4 := fun t => c4468 h t _x9 _x18 _x27 _x17 _x15 _x4 _x3 _x2
  have h3 : p 0 1 := Classical.byContradiction (fun t => c807 h h1 t h2 _x15 _x18 _x27)
  have h4 : ¬ p 3 6 := fun t => c4472 h t _x9 _x18 _x27 _x17 _x15 _x4 _x3 _x2
  have h5 : p 4 5 := Classical.byContradiction (fun t => c2599 h _x17 _x15 t _x27 h0 h4)
  have h6 : p 1 6 := Classical.byContradiction (fun t => c2327 h t h2 _x15 _x18 h0 h4)
  have h7 : ¬ p 5 6 := fun t => c1116 h _x4 _x3 _x9 h6 t h5
  have h8 : p 3 4 := Classical.byContradiction (fun t => c2595 h _x17 _x15 t h0 _x27 h7)
  have h9 : ¬ p 2 5 := fun t => c20 h _x2 h3 _x9 h8 h5 t
  have h10 : p 0 7 := Classical.byContradiction (fun t => c1869 h t h1 h9 _x17 h4 h0)
  have h11 : p 4 6 := Classical.byContradiction (fun t => c2603 h h9 _x15 t h4 h0 _x27)
  have h12 : p 4 7 := Classical.byContradiction (fun t => c2609 h h9 _x15 t h0 h4 h7)
  exact c1322 h h10 _x3 _x9 h6 h11 h12
theorem c4474 (_x11 : ¬ p 1 5) (_x21 : p 3 6) (_x10 : p 1 4) (_x18 : ¬ p 2 7) (_x27 : ¬ p 5 7) (_x17 : ¬ p 2 6) (_x15 : ¬ p 2 4) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 3 := fun t => c4473 h t _x18 _x27 _x17 _x15 _x4 _x3 _x2
  have h1 : ¬ p 3 7 := fun t => c4461 h t _x15 _x4 _x3 _x2
  have h2 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h3 : p 5 6 := Classical.byContradiction (fun t => c2393 h _x11 h0 h1 _x18 _x17 t)
  have h4 : p 4 5 := Classical.byContradiction (fun t => c2237 h _x11 h0 h1 _x18 _x15 t)
  have h5 : ¬ p 2 3 := fun t => c1524 h _x4 _x2 t _x21 h3 h4
  have h6 : ¬ p 0 1 := fun t => c1076 h _x3 t _x10 h4 h3 _x21
  exact c495 h h2 h6 h0 h5 _x18 _x27
theorem c4475 (_x21 : p 3 6) (_x10 : p 1 4) (_x18 : ¬ p 2 7) (_x27 : ¬ p 5 7) (_x17 : ¬ p 2 6) (_x15 : ¬ p 2 4) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 3 := fun t => c4473 h t _x18 _x27 _x17 _x15 _x4 _x3 _x2
  have h1 : ¬ p 3 7 := fun t => c4461 h t _x15 _x4 _x3 _x2
  have h2 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h3 : p 1 5 := Classical.byContradiction (fun t => c4474 h t _x21 _x10 _x18 _x27 _x17 _x15 _x4 _x3 _x2)
  have h4 : ¬ p 5 6 := fun t => c1140 h _x4 _x3 _x21 t h3 _x10
  have h5 : p 0 6 := Classical.byContradiction (fun t => c4466 h t h3 _x10 _x18 _x27 _x17 h1 h2 _x4 _x2)
  have h6 : p 3 4 := Classical.byContradiction (fun t => c4013 h h0 _x18 _x17 _x27 t h1 _x10 h4 h5 _x3 _x2)
  have h7 : p 1 2 := Classical.byContradiction (fun t => c2367 h h0 t _x17 h4 _x27 h1)
  exact c174 h h5 _x2 h7 _x10 h6 _x21
theorem c4476 (_x26 : ¬ p 5 6) (_x6 : p 0 6) (_x11 : p 1 5) (_x23 : p 4 5) (_x10 : p 1 4) (_x9 : ¬ p 1 3) (_x18 : ¬ p 2 7) (_x27 : ¬ p 5 7) (_x17 : ¬ p 2 6) (_x22 : ¬ p 3 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 3 4 := Classical.byContradiction (fun t => c4013 h _x9 _x18 _x17 _x27 t _x22 _x10 _x26 _x6 _x3 _x2)
  have h1 : p 1 2 := Classical.byContradiction (fun t => c2367 h _x9 t _x17 _x26 _x27 _x22)
  exact c60 h _x3 _x2 h1 _x11 _x23 h0
theorem c4477 (_x10 : p 1 4) (_x18 : ¬ p 2 7) (_x27 : ¬ p 5 7) (_x17 : ¬ p 2 6) (_x15 : ¬ p 2 4) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 3 := fun t => c4473 h t _x18 _x27 _x17 _x15 _x4 _x3 _x2
  have h1 : ¬ p 3 7 := fun t => c4461 h t _x15 _x4 _x3 _x2
  have h2 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h3 : ¬ p 3 6 := fun t => c4475 h t _x10 _x18 _x27 _x17 _x15 _x4 _x3 _x2
  have h4 : p 4 5 := Classical.byContradiction (fun t => c2599 h _x17 _x15 t _x27 h1 h3)
  have h5 : p 1 5 := Classical.byContradiction (fun t => c2387 h t h0 h3 _x17 _x18 _x27)
  have h6 : p 0 6 := Classical.byContradiction (fun t => c4466 h t h5 _x10 _x18 _x27 _x17 h1 h2 _x4 _x2)
  have h7 : p 5 6 := Classical.byContradiction (fun t => c4476 h t h6 h5 h4 _x10 h0 _x18 _x27 _x17 h1 _x3 _x2)
  have h8 : ¬ p 3 4 := fun t => c1118 h h6 _x3 t _x10 h5 h7
  have h9 : p 4 7 := Classical.byContradiction (fun t => c3891 h t h3 h0 _x17 h8 _x27 _x15 h1 _x10 h7 _x4 _x2)
  have h10 : ¬ p 1 2 := fun t => c722 h h6 _x2 t _x10 h4 h7
  have h11 : ¬ p 1 7 := fun t => c1480 h h6 _x4 h9 t h5 h7
  have h12 : p 3 5 := Classical.byContradiction (fun t => c2173 h h11 h10 _x15 h8 t _x27)
  have h13 : p 4 6 := Classical.byContradiction (fun t => c2285 h h11 h10 _x15 t h3 h1)
  exact c1126 h h6 _x3 h12 h5 _x10 h13
theorem c4478 (_x18 : ¬ p 2 7) (_x27 : ¬ p 5 7) (_x17 : ¬ p 2 6) (_x15 : ¬ p 2 4) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 3 7 := fun t => c4461 h t _x15 _x4 _x3 _x2
  have h1 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h2 : ¬ p 1 3 := fun t => c4473 h t _x18 _x27 _x17 _x15 _x4 _x3 _x2
  have h3 : ¬ p 1 4 := fun t => c4477 h t _x18 _x27 _x17 _x15 _x4 _x3 _x2
  have h4 : p 0 1 := Classical.byContradiction (fun t => c807 h h1 t h3 _x15 _x18 _x27)
  have h5 : p 3 5 := Classical.byContradiction (fun t => c2235 h h3 h2 t _x27 _x18 _x15)
  have h6 : p 2 5 := Classical.byContradiction (fun t => c2243 h h3 h2 h0 _x27 t _x15)
  have h7 : p 4 6 := Classical.byContradiction (fun t => c2321 h h3 h2 h0 _x18 _x17 t)
  have h8 : ¬ p 3 6 := fun t => c1540 h _x4 _x2 h6 h5 t h7
  have h9 : p 1 7 := Classical.byContradiction (fun t => c2325 h t h3 _x15 _x17 h8 h0)
  have h10 : p 4 5 := Classical.byContradiction (fun t => c2599 h _x17 _x15 t _x27 h0 h8)
  have h11 : p 4 7 := Classical.byContradiction (fun t => c2315 h h3 h2 h8 _x17 _x18 t)
  exact c1220 h _x3 h4 h9 h11 h10 h5
theorem c4479 (_x11 : ¬ p 1 5) (_x21 : p 3 6) (_x10 : p 1 4) (_x9 : p 1 3) (_x27 : ¬ p 5 7) (_x17 : ¬ p 2 6) (_x15 : ¬ p 2 4) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 7 := Classical.byContradiction (fun t => c4478 h t _x27 _x17 _x15 _x4 _x3 _x2)
  have h1 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h2 : ¬ p 4 7 := fun t => c324 h _x3 _x2 h0 t _x10 _x9
  have h3 : p 0 6 := Classical.byContradiction (fun t => c1955 h t h1 _x27 h2 _x15 _x17)
  have h4 : ¬ p 1 7 := fun t => c640 h h3 _x2 h0 t _x9 _x21
  have h5 : ¬ p 3 7 := fun t => c4461 h t _x15 _x4 _x3 _x2
  have h6 : p 5 6 := Classical.byContradiction (fun t => c4464 h t h3 _x11 _x21 _x10 _x9 _x27 _x17 _x15 _x4 _x3 _x2)
  have h7 : p 1 6 := Classical.byContradiction (fun t => c2483 h t _x11 _x27 h2 _x15 _x17)
  have h8 : ¬ p 4 5 := fun t => c1106 h h3 _x3 _x9 _x10 t h6
  have h9 : ¬ p 2 3 := fun t => c188 h _x4 _x2 t _x21 h7 _x10
  exact c2277 h h4 _x11 h8 _x15 h9 h5
theorem c4480 (_x21 : p 3 6) (_x10 : p 1 4) (_x9 : p 1 3) (_x27 : ¬ p 5 7) (_x17 : ¬ p 2 6) (_x15 : ¬ p 2 4) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h1 : p 2 7 := Classical.byContradiction (fun t => c4478 h t _x27 _x17 _x15 _x4 _x3 _x2)
  have h2 : ¬ p 4 7 := fun t => c324 h _x3 _x2 h1 t _x10 _x9
  have h3 : p 0 6 := Classical.byContradiction (fun t => c1955 h t h0 _x27 h2 _x15 _x17)
  have h4 : ¬ p 3 7 := fun t => c4461 h t _x15 _x4 _x3 _x2
  have h5 : p 1 5 := Classical.byContradiction (fun t => c4479 h t _x21 _x10 _x9 _x27 _x17 _x15 _x4 _x3 _x2)
  have h6 : ¬ p 5 6 := fun t => c1140 h _x4 _x3 _x21 t h5 _x10
  have h7 : ¬ p 3 5 := fun t => c1146 h h3 _x4 _x10 h5 t _x21
  exact c2607 h _x17 _x15 h2 h4 h7 h6
theorem c4481 (_x10 : p 1 4) (_x9 : p 1 3) (_x27 : ¬ p 5 7) (_x17 : ¬ p 2 6) (_x15 : ¬ p 2 4) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 7 := Classical.byContradiction (fun t => c4478 h t _x27 _x17 _x15 _x4 _x3 _x2)
  have h1 : ¬ p 3 7 := fun t => c4461 h t _x15 _x4 _x3 _x2
  have h2 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h3 : ¬ p 4 7 := fun t => c324 h _x3 _x2 h0 t _x10 _x9
  have h4 : p 0 6 := Classical.byContradiction (fun t => c1955 h t h2 _x27 h3 _x15 _x17)
  have h5 : ¬ p 3 6 := fun t => c4480 h t _x10 _x9 _x27 _x17 _x15 _x4 _x3 _x2
  have h6 : p 4 6 := Classical.byContradiction (fun t => c4308 h _x27 _x17 h1 t h5 _x15 _x9 _x10 _x3 _x2)
  have h7 : p 4 5 := Classical.byContradiction (fun t => c2599 h _x17 _x15 t _x27 h1 h5)
  have h8 : ¬ p 1 7 := fun t => c952 h h4 _x2 h0 t _x10 h6
  have h9 : ¬ p 1 5 := fun t => c1110 h h4 _x3 _x9 t h7 h6
  have h10 : ¬ p 2 5 := fun t => c84 h _x3 _x2 t h7 _x10 _x9
  exact c2397 h h8 h9 h10 _x17 h5 h1
theorem c4482 (_x11 : ¬ p 1 5) (_x21 : p 3 6) (_x9 : p 1 3) (_x27 : ¬ p 5 7) (_x17 : ¬ p 2 6) (_x15 : ¬ p 2 4) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 4 := fun t => c4481 h t _x9 _x27 _x17 _x15 _x4 _x3 _x2
  have h1 : p 2 7 := Classical.byContradiction (fun t => c4478 h t _x27 _x17 _x15 _x4 _x3 _x2)
  have h2 : ¬ p 3 7 := fun t => c4461 h t _x15 _x4 _x3 _x2
  have h3 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h4 : p 2 3 := Classical.byContradiction (fun t => c2247 h _x11 h0 _x15 t h2 _x27)
  have h5 : p 0 6 := Classical.byContradiction (fun t => c783 h t h3 _x11 h0 _x15 _x17)
  have h6 : ¬ p 4 7 := fun t => c1810 h h5 _x4 t h1 h4 _x21
  have h7 : ¬ p 1 7 := fun t => c640 h h5 _x2 h1 t _x9 _x21
  have h8 : p 1 6 := Classical.byContradiction (fun t => c2483 h t _x11 _x27 h6 _x15 _x17)
  have h9 : p 5 6 := Classical.byContradiction (fun t => c2449 h h7 h0 _x15 _x17 t _x27)
  have h10 : ¬ p 2 5 := fun t => c436 h _x3 _x2 t h9 h8 _x9
  have h11 : ¬ p 4 6 := fun t => c184 h _x4 _x2 h4 _x9 h8 t
  exact c2469 h h7 _x11 h10 _x17 h11 h6
theorem c4483 (_x6 : ¬ p 0 6) (_x11 : p 1 5) (_x9 : p 1 3) (_x27 : ¬ p 5 7) (_x17 : ¬ p 2 6) (_x15 : ¬ p 2 4) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 4 := fun t => c4481 h t _x9 _x27 _x17 _x15 _x4 _x3 _x2
  have h1 : p 2 7 := Classical.byContradiction (fun t => c4478 h t _x27 _x17 _x15 _x4 _x3 _x2)
  have h2 : ¬ p 3 7 := fun t => c4461 h t _x15 _x4 _x3 _x2
  have h3 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h4 : p 4 7 := Classical.byContradiction (fun t => c1955 h _x6 h3 _x27 t _x15 _x17)
  have h5 : p 2 3 := Classical.byContradiction (fun t => c1883 h _x6 h3 _x27 h2 t _x17)
  have h6 : ¬ p 1 2 := fun t => c328 h _x4 _x3 _x9 t h1 h4
  have h7 : ¬ p 4 5 := fun t => c64 h _x4 _x2 h5 _x9 _x11 t
  exact c789 h _x6 h3 h7 h0 h6 _x17
theorem c4484 (_x21 : p 3 6) (_x9 : p 1 3) (_x27 : ¬ p 5 7) (_x17 : ¬ p 2 6) (_x15 : ¬ p 2 4) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 4 := fun t => c4481 h t _x9 _x27 _x17 _x15 _x4 _x3 _x2
  have h1 : p 2 7 := Classical.byContradiction (fun t => c4478 h t _x27 _x17 _x15 _x4 _x3 _x2)
  have h2 : p 1 5 := Classical.byContradiction (fun t => c4482 h t _x21 _x9 _x27 _x17 _x15 _x4 _x3 _x2)
  have h3 : p 0 6 := Classical.byContradiction (fun t => c4483 h t h2 _x9 _x27 _x17 _x15 _x4 _x3 _x2)
  have h4 : ¬ p 1 7 := fun t => c640 h h3 _x2 h1 t _x9 _x21
  have h5 : ¬ p 2 5 := fun t => c430 h h3 _x2 t h2 _x9 _x21
  have h6 : p 5 6 := Classical.byContradiction (fun t => c2449 h h4 h0 _x15 _x17 t _x27)
  have h7 : p 4 6 := Classical.byContradiction (fun t => c2457 h h4 h0 t _x17 h5 _x27)
  exact c1112 h _x4 _x3 _x9 h2 h6 h7
theorem c4485 (_x9 : p 1 3) (_x27 : ¬ p 5 7) (_x17 : ¬ p 2 6) (_x15 : ¬ p 2 4) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 7 := Classical.byContradiction (fun t => c4478 h t _x27 _x17 _x15 _x4 _x3 _x2)
  have h1 : ¬ p 3 7 := fun t => c4461 h t _x15 _x4 _x3 _x2
  have h2 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h3 : ¬ p 1 4 := fun t => c4481 h t _x9 _x27 _x17 _x15 _x4 _x3 _x2
  have h4 : ¬ p 3 6 := fun t => c4484 h t _x9 _x27 _x17 _x15 _x4 _x3 _x2
  have h5 : p 1 7 := Classical.byContradiction (fun t => c2325 h t h3 _x15 _x17 h4 h1)
  have h6 : p 4 5 := Classical.byContradiction (fun t => c2599 h _x17 _x15 t _x27 h1 h4)
  have h7 : ¬ p 3 4 := fun t => c318 h _x4 _x2 h0 h5 _x9 t
  have h8 : ¬ p 1 5 := fun t => c872 h _x4 _x2 h0 h5 t h6
  have h9 : p 5 6 := Classical.byContradiction (fun t => c2595 h _x17 _x15 h7 h1 _x27 t)
  have h10 : p 0 6 := Classical.byContradiction (fun t => c1167 h t h2 h8 h3 h7 h4)
  have h11 : p 0 7 := Classical.byContradiction (fun t => c1287 h t h2 h8 h3 h7 h1)
  have h12 : p 3 5 := Classical.byContradiction (fun t => c2131 h h8 h3 _x15 _x17 h4 t)
  exact c1440 h h11 h10 h9 h12 _x9 h5
theorem c4486 (_x6 : ¬ p 0 6) (_x21 : p 3 6) (_x10 : p 1 4) (_x9 : ¬ p 1 3) (_x27 : ¬ p 5 7) (_x17 : ¬ p 2 6) (_x22 : ¬ p 3 7) (_x5 : ¬ p 0 5) (_x4 : p 0 4) (_x2 : p 0 2) : False := by
  have h0 : p 1 6 := Classical.byContradiction (fun t => c1427 h _x6 _x5 _x27 _x22 _x9 t)
  have h1 : p 2 3 := Classical.byContradiction (fun t => c1883 h _x6 _x5 _x27 _x22 t _x17)
  exact c188 h _x4 _x2 h1 _x21 h0 _x10
theorem c4487 (_x26 : ¬ p 5 6) (_x6 : p 0 6) (_x21 : p 3 6) (_x10 : p 1 4) (_x9 : ¬ p 1 3) (_x27 : ¬ p 5 7) (_x17 : ¬ p 2 6) (_x22 : ¬ p 3 7) (_x15 : ¬ p 2 4) (_x2 : p 0 2) : False := by
  have h0 : p 3 4 := Classical.byContradiction (fun t => c2595 h _x17 _x15 t _x22 _x27 _x26)
  have h1 : p 1 2 := Classical.byContradiction (fun t => c2367 h _x9 t _x17 _x26 _x27 _x22)
  exact c174 h _x6 _x2 h1 _x10 h0 _x21
theorem c4488 (_x25 : p 4 7) (_x26 : p 5 6) (_x6 : p 0 6) (_x10 : p 1 4) (_x9 : ¬ p 1 3) (_x18 : p 2 7) (_x27 : ¬ p 5 7) (_x17 : ¬ p 2 6) (_x22 : ¬ p 3 7) (_x4 : p 0 4) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 6 := fun t => c956 h _x6 _x2 _x18 _x25 _x10 t
  have h1 : ¬ p 2 5 := fun t => c1936 h _x6 _x4 _x25 _x18 t _x26
  exact c2395 h h0 _x9 _x22 _x27 h1 _x17
theorem c4489 (_x21 : p 3 6) (_x10 : p 1 4) (_x27 : ¬ p 5 7) (_x17 : ¬ p 2 6) (_x15 : ¬ p 2 4) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 3 := fun t => c4485 h t _x27 _x17 _x15 _x4 _x3 _x2
  have h1 : p 2 7 := Classical.byContradiction (fun t => c4478 h t _x27 _x17 _x15 _x4 _x3 _x2)
  have h2 : ¬ p 3 7 := fun t => c4461 h t _x15 _x4 _x3 _x2
  have h3 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h4 : p 0 6 := Classical.byContradiction (fun t => c4486 h t _x21 _x10 h0 _x27 _x17 h2 h3 _x4 _x2)
  have h5 : p 5 6 := Classical.byContradiction (fun t => c4487 h t h4 _x21 _x10 h0 _x27 _x17 h2 _x15 _x2)
  have h6 : ¬ p 4 7 := fun t => c4488 h t h5 h4 _x10 h0 h1 _x27 _x17 h2 _x4 _x2
  have h7 : ¬ p 1 5 := fun t => c1140 h _x4 _x3 _x21 h5 t _x10
  exact c3601 h h2 _x15 _x17 _x10 _x2 _x4 h7 h0 h6 h5
theorem c4490 (_x6 : ¬ p 0 6) (_x21 : ¬ p 3 6) (_x10 : p 1 4) (_x9 : ¬ p 1 3) (_x18 : p 2 7) (_x27 : ¬ p 5 7) (_x17 : ¬ p 2 6) (_x22 : ¬ p 3 7) (_x5 : ¬ p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) : False := by
  have h0 : p 2 3 := Classical.byContradiction (fun t => c1883 h _x6 _x5 _x27 _x22 t _x17)
  have h1 : p 1 7 := Classical.byContradiction (fun t => c1425 h _x6 _x5 _x27 t _x9 _x21)
  exact c340 h _x4 _x3 h0 _x18 h1 _x10
theorem c4491 (_x26 : ¬ p 5 6) (_x6 : p 0 6) (_x21 : ¬ p 3 6) (_x10 : p 1 4) (_x9 : ¬ p 1 3) (_x18 : p 2 7) (_x27 : ¬ p 5 7) (_x17 : ¬ p 2 6) (_x22 : ¬ p 3 7) (_x15 : ¬ p 2 4) (_x5 : ¬ p 0 5) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 3 4 := Classical.byContradiction (fun t => c2595 h _x17 _x15 t _x22 _x27 _x26)
  have h1 : ¬ p 0 7 := fun t => c3745 h _x15 _x27 _x26 _x10 _x22 h0 _x9 t _x6 _x3 _x2
  have h2 : ¬ p 1 7 := fun t => c320 h _x3 _x2 _x18 t _x10 h0
  exact c1423 h h1 _x5 _x26 _x21 _x9 h2
theorem c4492 (_x10 : p 1 4) (_x27 : ¬ p 5 7) (_x17 : ¬ p 2 6) (_x15 : ¬ p 2 4) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 3 := fun t => c4485 h t _x27 _x17 _x15 _x4 _x3 _x2
  have h1 : p 2 7 := Classical.byContradiction (fun t => c4478 h t _x27 _x17 _x15 _x4 _x3 _x2)
  have h2 : ¬ p 3 7 := fun t => c4461 h t _x15 _x4 _x3 _x2
  have h3 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h4 : ¬ p 3 6 := fun t => c4489 h t _x10 _x27 _x17 _x15 _x4 _x3 _x2
  have h5 : p 0 6 := Classical.byContradiction (fun t => c4490 h t h4 _x10 h0 h1 _x27 _x17 h2 h3 _x4 _x3)
  have h6 : p 5 6 := Classical.byContradiction (fun t => c4491 h t h5 h4 _x10 h0 h1 _x27 _x17 h2 _x15 h3 _x3 _x2)
  have h7 : ¬ p 4 7 := fun t => c4488 h t h6 h5 _x10 h0 h1 _x27 _x17 h2 _x4 _x2
  have h8 : p 1 5 := Classical.byContradiction (fun t => c3601 h h2 _x15 _x17 _x10 _x2 _x4 t h0 h7 h6)
  have h9 : p 1 7 := Classical.byContradiction (fun t => c2313 h t h0 h4 _x17 _x15 h7)
  have h10 : p 3 5 := Classical.byContradiction (fun t => c2611 h _x17 _x15 h7 _x27 t h4)
  exact c560 h _x3 _x2 h1 h9 h8 h10
theorem c4493 (_x6 : ¬ p 0 6) (_x27 : ¬ p 5 7) (_x17 : ¬ p 2 6) (_x15 : ¬ p 2 4) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 3 := fun t => c4485 h t _x27 _x17 _x15 _x4 _x3 _x2
  have h1 : ¬ p 3 7 := fun t => c4461 h t _x15 _x4 _x3 _x2
  have h2 : ¬ p 1 4 := fun t => c4492 h t _x27 _x17 _x15 _x4 _x3 _x2
  have h3 : p 2 5 := Classical.byContradiction (fun t => c2243 h h2 h0 h1 _x27 t _x15)
  have h4 : p 2 7 := Classical.byContradiction (fun t => c4478 h t _x27 _x17 _x15 _x4 _x3 _x2)
  have h5 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h6 : p 1 6 := Classical.byContradiction (fun t => c1427 h _x6 h5 _x27 h1 h0 t)
  have h7 : p 1 5 := Classical.byContradiction (fun t => c783 h _x6 h5 t h2 _x15 _x17)
  have h8 : p 4 6 := Classical.byContradiction (fun t => c4398 h t h4 h7 _x6 h0 _x27 h2 h5 _x3 _x2)
  exact c744 h _x4 _x2 h3 h7 h6 h8
theorem c4494 (_x14 : p 2 3) (_x21 : p 3 6) (_x6 : p 0 6) (_x10 : ¬ p 1 4) (_x9 : ¬ p 1 3) (_x18 : p 2 7) (_x27 : ¬ p 5 7) (_x17 : ¬ p 2 6) (_x22 : ¬ p 3 7) (_x15 : ¬ p 2 4) (_x5 : ¬ p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) : False := by
  have h0 : p 2 5 := Classical.byContradiction (fun t => c2243 h _x10 _x9 _x22 _x27 t _x15)
  have h1 : ¬ p 4 7 := fun t => c1810 h _x6 _x4 t _x18 _x14 _x21
  have h2 : ¬ p 4 5 := fun t => c1614 h _x6 _x4 t h0 _x14 _x21
  have h3 : p 1 6 := Classical.byContradiction (fun t => c2323 h t _x9 _x22 h1 _x15 _x17)
  have h4 : p 0 7 := Classical.byContradiction (fun t => c1293 h t _x5 h2 _x10 _x9 _x22)
  have h5 : p 1 2 := Classical.byContradiction (fun t => c2179 h _x9 t _x15 h2 _x27 _x22)
  exact c654 h h4 _x3 _x21 h3 h5 _x18
theorem c4495 (_x21 : p 3 6) (_x27 : ¬ p 5 7) (_x17 : ¬ p 2 6) (_x15 : ¬ p 2 4) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 0 6 := Classical.byContradiction (fun t => c4493 h t _x27 _x17 _x15 _x4 _x3 _x2)
  have h1 : ¬ p 1 3 := fun t => c4485 h t _x27 _x17 _x15 _x4 _x3 _x2
  have h2 : ¬ p 3 7 := fun t => c4461 h t _x15 _x4 _x3 _x2
  have h3 : ¬ p 1 4 := fun t => c4492 h t _x27 _x17 _x15 _x4 _x3 _x2
  have h4 : p 2 5 := Classical.byContradiction (fun t => c2243 h h3 h1 h2 _x27 t _x15)
  have h5 : p 2 7 := Classical.byContradiction (fun t => c4478 h t _x27 _x17 _x15 _x4 _x3 _x2)
  have h6 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h7 : ¬ p 2 3 := fun t => c4494 h t _x21 h0 h3 h1 h5 _x27 _x17 h2 _x15 h6 _x4 _x3
  have h8 : p 1 5 := Classical.byContradiction (fun t => c2247 h t h3 _x15 h7 h2 _x27)
  have h9 : ¬ p 1 7 := fun t => c4407 h t h8 h5 h0 h1 _x17 h3 _x15 _x3 _x2
  have h10 : ¬ p 1 6 := fun t => c432 h _x3 _x2 h4 h8 t _x21
  have h11 : p 3 4 := Classical.byContradiction (fun t => c3852 h h9 h4 _x17 t h8 h2 _x15 h3 _x3 _x2)
  have h12 : p 4 7 := Classical.byContradiction (fun t => c2339 h h10 h3 t h2 h7 _x17)
  exact c1774 h h0 _x2 h5 h12 h11 _x21
theorem c4496 (_x27 : ¬ p 5 7) (_x17 : ¬ p 2 6) (_x15 : ¬ p 2 4) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 3 7 := fun t => c4461 h t _x15 _x4 _x3 _x2
  have h1 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h2 : p 2 7 := Classical.byContradiction (fun t => c4478 h t _x27 _x17 _x15 _x4 _x3 _x2)
  have h3 : ¬ p 1 3 := fun t => c4485 h t _x27 _x17 _x15 _x4 _x3 _x2
  have h4 : ¬ p 1 4 := fun t => c4492 h t _x27 _x17 _x15 _x4 _x3 _x2
  have h5 : p 2 5 := Classical.byContradiction (fun t => c2243 h h4 h3 h0 _x27 t _x15)
  have h6 : p 0 6 := Classical.byContradiction (fun t => c4493 h t _x27 _x17 _x15 _x4 _x3 _x2)
  have h7 : ¬ p 3 6 := fun t => c4495 h t _x27 _x17 _x15 _x4 _x3 _x2
  have h8 : p 1 7 := Classical.byContradiction (fun t => c2325 h t h4 _x15 _x17 h7 h0)
  have h9 : p 4 5 := Classical.byContradiction (fun t => c2599 h _x17 _x15 t _x27 h0 h7)
  have h10 : ¬ p 1 5 := fun t => c4407 h h8 t h2 h6 h3 _x17 h4 _x15 _x3 _x2
  have h11 : ¬ p 0 1 := fun t => c832 h _x4 t h8 h2 h5 h9
  have h12 : p 2 3 := Classical.byContradiction (fun t => c2247 h h10 h4 _x15 t h0 _x27)
  have h13 : p 4 6 := Classical.byContradiction (fun t => c2531 h h10 h4 t h7 h0 _x27)
  have h14 : p 1 6 := Classical.byContradiction (fun t => c1379 h h1 h11 t h7 h0 _x27)
  have h15 : p 3 4 := Classical.byContradiction (fun t => c1191 h h1 h11 h4 t h0 _x27)
  exact c2352 h h8 h14 h13 h15 h12 h2
theorem c4497 (_x18 : ¬ p 2 7) (_x6 : ¬ p 0 6) (_x21 : p 3 6) (_x10 : p 1 4) (_x9 : p 1 3) (_x17 : ¬ p 2 6) (_x15 : ¬ p 2 4) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 5 7 := Classical.byContradiction (fun t => c4496 h t _x17 _x15 _x4 _x3 _x2)
  have h1 : ¬ p 3 7 := fun t => c4461 h t _x15 _x4 _x3 _x2
  have h2 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h3 : p 3 5 := Classical.byContradiction (fun t => c1875 h _x6 h2 t h1 _x18 _x17)
  have h4 : ¬ p 2 5 := fun t => c82 h _x4 _x2 t h3 _x9 _x10
  have h5 : ¬ p 1 7 := fun t => c1252 h _x4 _x3 h3 h0 t _x10
  have h6 : ¬ p 0 7 := fun t => c1262 h t _x4 _x10 _x9 h3 h0
  have h7 : p 1 6 := Classical.byContradiction (fun t => c1035 h _x6 h2 h4 _x18 h5 t)
  have h8 : p 1 5 := Classical.byContradiction (fun t => c1031 h _x6 h2 t h5 _x18 _x17)
  have h9 : p 3 4 := Classical.byContradiction (fun t => c1815 h h6 _x6 _x17 _x15 t h1)
  have h10 : ¬ p 4 7 := fun t => c2556 h h7 h8 h0 t h9 _x21
  have h11 : ¬ p 4 6 := fun t => c1128 h _x4 _x3 h3 h8 h7 t
  exact c1943 h _x6 h2 h4 _x18 h10 h11
theorem c4498 (_x18 : p 2 7) (_x21 : p 3 6) (_x10 : p 1 4) (_x9 : p 1 3) (_x17 : ¬ p 2 6) (_x15 : ¬ p 2 4) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 5 7 := Classical.byContradiction (fun t => c4496 h t _x17 _x15 _x4 _x3 _x2)
  have h1 : ¬ p 3 7 := fun t => c4461 h t _x15 _x4 _x3 _x2
  have h2 : ¬ p 1 5 := fun t => c564 h _x3 _x2 _x18 h0 t _x9
  have h3 : ¬ p 4 7 := fun t => c324 h _x3 _x2 _x18 t _x10 _x9
  have h4 : ¬ p 5 6 := fun t => c1848 h _x3 _x2 _x18 h0 t _x21
  have h5 : p 3 5 := Classical.byContradiction (fun t => c2607 h _x17 _x15 h3 h1 t h4)
  have h6 : p 1 7 := Classical.byContradiction (fun t => c2477 h t h2 h4 _x17 _x15 h3)
  exact c1252 h _x4 _x3 h5 h0 h6 _x10
theorem c4499 (_x25 : p 4 7) (_x26 : ¬ p 5 6) (_x11 : ¬ p 1 5) (_x6 : p 0 6) (_x18 : ¬ p 2 7) (_x21 : p 3 6) (_x10 : p 1 4) (_x9 : p 1 3) (_x27 : p 5 7) (_x17 : ¬ p 2 6) (_x15 : ¬ p 2 4) (_x5 : ¬ p 0 5) (_x4 : p 0 4) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 3 5 := fun t => c2012 h _x6 _x4 _x25 _x27 t _x21
  have h1 : ¬ p 1 7 := fun t => c1354 h _x6 _x4 _x25 t _x9 _x21
  have h2 : p 1 2 := Classical.byContradiction (fun t => c4463 h _x25 t _x26 _x6 _x21 _x10 _x9 _x17 _x5 _x4)
  have h3 : p 3 4 := Classical.byContradiction (fun t => c2275 h h1 _x11 h0 t _x15 _x18)
  exact c174 h _x6 _x2 h2 _x10 h3 _x21
theorem c4500 (_x26 : ¬ p 5 6) (_x11 : ¬ p 1 5) (_x21 : p 3 6) (_x10 : p 1 4) (_x9 : p 1 3) (_x17 : ¬ p 2 6) (_x15 : ¬ p 2 4) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 2 7 := fun t => c4498 h t _x21 _x10 _x9 _x17 _x15 _x4 _x3 _x2
  have h1 : p 0 6 := Classical.byContradiction (fun t => c4497 h h0 t _x21 _x10 _x9 _x17 _x15 _x4 _x3 _x2)
  have h2 : p 5 7 := Classical.byContradiction (fun t => c4496 h t _x17 _x15 _x4 _x3 _x2)
  have h3 : ¬ p 3 7 := fun t => c4461 h t _x15 _x4 _x3 _x2
  have h4 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h5 : ¬ p 4 7 := fun t => c4499 h t _x26 _x11 h1 h0 _x21 _x10 _x9 h2 _x17 _x15 h4 _x4 _x2
  have h6 : p 3 5 := Classical.byContradiction (fun t => c2607 h _x17 _x15 h5 h3 t _x26)
  have h7 : p 1 7 := Classical.byContradiction (fun t => c2477 h t _x11 _x26 _x17 _x15 h5)
  exact c1252 h _x4 _x3 h6 h2 h7 _x10
theorem c4501 (_x11 : ¬ p 1 5) (_x21 : p 3 6) (_x10 : p 1 4) (_x9 : p 1 3) (_x17 : ¬ p 2 6) (_x15 : ¬ p 2 4) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 2 7 := fun t => c4498 h t _x21 _x10 _x9 _x17 _x15 _x4 _x3 _x2
  have h1 : p 0 6 := Classical.byContradiction (fun t => c4497 h h0 t _x21 _x10 _x9 _x17 _x15 _x4 _x3 _x2)
  have h2 : p 5 7 := Classical.byContradiction (fun t => c4496 h t _x17 _x15 _x4 _x3 _x2)
  have h3 : ¬ p 3 7 := fun t => c4461 h t _x15 _x4 _x3 _x2
  have h4 : p 5 6 := Classical.byContradiction (fun t => c4500 h t _x11 _x21 _x10 _x9 _x17 _x15 _x4 _x3 _x2)
  have h5 : ¬ p 1 7 := fun t => c1468 h h1 _x4 _x10 t h2 h4
  have h6 : ¬ p 4 5 := fun t => c1106 h h1 _x3 _x9 _x10 t h4
  have h7 : p 2 3 := Classical.byContradiction (fun t => c2277 h h5 _x11 h6 _x15 t h3)
  have h8 : p 4 6 := Classical.byContradiction (fun t => c2473 h h5 _x11 h6 t _x17 h0)
  exact c182 h h1 _x2 h7 _x9 _x10 h8
theorem c4502 (_x21 : p 3 6) (_x10 : p 1 4) (_x9 : p 1 3) (_x17 : ¬ p 2 6) (_x15 : ¬ p 2 4) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 5 7 := Classical.byContradiction (fun t => c4496 h t _x17 _x15 _x4 _x3 _x2)
  have h1 : ¬ p 3 7 := fun t => c4461 h t _x15 _x4 _x3 _x2
  have h2 : ¬ p 2 7 := fun t => c4498 h t _x21 _x10 _x9 _x17 _x15 _x4 _x3 _x2
  have h3 : p 0 6 := Classical.byContradiction (fun t => c4497 h h2 t _x21 _x10 _x9 _x17 _x15 _x4 _x3 _x2)
  have h4 : p 1 5 := Classical.byContradiction (fun t => c4501 h t _x21 _x10 _x9 _x17 _x15 _x4 _x3 _x2)
  have h5 : ¬ p 5 6 := fun t => c1140 h _x4 _x3 _x21 t h4 _x10
  have h6 : ¬ p 4 7 := fun t => c1232 h _x4 _x3 _x9 h4 h0 t
  have h7 : ¬ p 3 5 := fun t => c1146 h h3 _x4 _x10 h4 t _x21
  exact c2607 h _x17 _x15 h6 h1 h7 h5
theorem c4503 (_x18 : ¬ p 2 7) (_x6 : ¬ p 0 6) (_x21 : ¬ p 3 6) (_x10 : p 1 4) (_x9 : p 1 3) (_x17 : ¬ p 2 6) (_x22 : ¬ p 3 7) (_x5 : ¬ p 0 5) (_x4 : p 0 4) (_x2 : p 0 2) : False := by
  have h0 : p 2 5 := Classical.byContradiction (fun t => c1871 h _x6 _x5 t _x18 _x22 _x21)
  have h1 : p 3 5 := Classical.byContradiction (fun t => c1875 h _x6 _x5 t _x22 _x18 _x17)
  exact c82 h _x4 _x2 h0 h1 _x9 _x10
theorem c4504 (_x6 : ¬ p 0 6) (_x21 : ¬ p 3 6) (_x10 : p 1 4) (_x9 : p 1 3) (_x27 : p 5 7) (_x17 : ¬ p 2 6) (_x22 : ¬ p 3 7) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h1 : p 2 7 := Classical.byContradiction (fun t => c4503 h t _x6 _x21 _x10 _x9 _x17 _x22 h0 _x4 _x2)
  have h2 : ¬ p 1 5 := fun t => c564 h _x3 _x2 h1 _x27 t _x9
  have h3 : ¬ p 4 7 := fun t => c324 h _x3 _x2 h1 t _x10 _x9
  have h4 : p 1 7 := Classical.byContradiction (fun t => c1415 h _x6 h0 h2 t _x22 _x21)
  have h5 : p 4 5 := Classical.byContradiction (fun t => c2019 h _x6 h0 t h3 _x22 _x21)
  exact c1236 h _x4 _x3 _x9 h4 _x27 h5
theorem c4505 (_x26 : ¬ p 5 6) (_x18 : ¬ p 2 7) (_x6 : p 0 6) (_x21 : ¬ p 3 6) (_x10 : p 1 4) (_x9 : p 1 3) (_x27 : p 5 7) (_x22 : ¬ p 3 7) (_x15 : ¬ p 2 4) (_x5 : ¬ p 0 5) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 4 5 := Classical.byContradiction (fun t => c2597 h _x18 _x15 t _x26 _x21 _x22)
  have h1 : p 0 7 := Classical.byContradiction (fun t => c4351 h _x26 t _x6 _x21 _x18 _x9 _x10 _x15 _x5 _x2)
  exact c1226 h h1 _x3 _x9 _x10 h0 _x27
theorem c4506 (_x18 : ¬ p 2 7) (_x10 : p 1 4) (_x9 : p 1 3) (_x17 : ¬ p 2 6) (_x15 : ¬ p 2 4) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 3 7 := fun t => c4461 h t _x15 _x4 _x3 _x2
  have h1 : p 5 7 := Classical.byContradiction (fun t => c4496 h t _x17 _x15 _x4 _x3 _x2)
  have h2 : ¬ p 3 6 := fun t => c4502 h t _x10 _x9 _x17 _x15 _x4 _x3 _x2
  have h3 : p 0 6 := Classical.byContradiction (fun t => c4504 h t h2 _x10 _x9 h1 _x17 h0 _x4 _x3 _x2)
  have h4 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h5 : p 5 6 := Classical.byContradiction (fun t => c4505 h t _x18 h3 h2 _x10 _x9 h1 h0 _x15 h4 _x3 _x2)
  have h6 : ¬ p 4 5 := fun t => c1106 h h3 _x3 _x9 _x10 t h5
  have h7 : ¬ p 3 5 := fun t => c1142 h h3 _x4 _x10 _x9 t h5
  have h8 : ¬ p 4 7 := fun t => c3393 h t h5 h1
  exact c2631 h _x18 _x17 h2 h7 h6 h8
theorem c4507 (_x26 : ¬ p 5 6) (_x25 : ¬ p 4 7) (_x11 : ¬ p 1 5) (_x21 : ¬ p 3 6) (_x10 : p 1 4) (_x27 : p 5 7) (_x17 : ¬ p 2 6) (_x22 : ¬ p 3 7) (_x15 : ¬ p 2 4) (_x4 : p 0 4) (_x2 : p 0 2) : False := by
  have h0 : p 2 5 := Classical.byContradiction (fun t => c2609 h t _x15 _x25 _x22 _x21 _x26)
  have h1 : p 1 7 := Classical.byContradiction (fun t => c2477 h t _x11 _x26 _x17 _x15 _x25)
  exact c868 h _x4 _x2 h0 _x27 h1 _x10
theorem c4508 (_x10 : p 1 4) (_x9 : p 1 3) (_x17 : ¬ p 2 6) (_x15 : ¬ p 2 4) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 5 7 := Classical.byContradiction (fun t => c4496 h t _x17 _x15 _x4 _x3 _x2)
  have h1 : ¬ p 3 7 := fun t => c4461 h t _x15 _x4 _x3 _x2
  have h2 : ¬ p 3 6 := fun t => c4502 h t _x10 _x9 _x17 _x15 _x4 _x3 _x2
  have h3 : p 0 6 := Classical.byContradiction (fun t => c4504 h t h2 _x10 _x9 h0 _x17 h1 _x4 _x3 _x2)
  have h4 : p 2 7 := Classical.byContradiction (fun t => c4506 h t _x10 _x9 _x17 _x15 _x4 _x3 _x2)
  have h5 : ¬ p 1 5 := fun t => c564 h _x3 _x2 h4 h0 t _x9
  have h6 : ¬ p 4 7 := fun t => c324 h _x3 _x2 h4 t _x10 _x9
  have h7 : p 5 6 := Classical.byContradiction (fun t => c4507 h t h6 h5 h2 _x10 h0 _x17 h1 _x15 _x4 _x2)
  have h8 : ¬ p 1 7 := fun t => c1468 h h3 _x4 _x10 t h0 h7
  have h9 : ¬ p 3 5 := fun t => c1142 h h3 _x4 _x10 _x9 t h7
  have h10 : ¬ p 4 6 := fun t => c1920 h _x4 _x2 h4 h0 h7 t
  exact c2541 h h8 h5 h9 h2 h10 h6
theorem c4509 (_x6 : ¬ p 0 6) (_x18 : ¬ p 2 7) (_x21 : p 3 6) (_x9 : p 1 3) (_x17 : ¬ p 2 6) (_x15 : ¬ p 2 4) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 4 := fun t => c4508 h t _x9 _x17 _x15 _x4 _x3 _x2
  have h1 : p 5 7 := Classical.byContradiction (fun t => c4496 h t _x17 _x15 _x4 _x3 _x2)
  have h2 : ¬ p 3 7 := fun t => c4461 h t _x15 _x4 _x3 _x2
  have h3 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h4 : p 1 5 := Classical.byContradiction (fun t => c783 h _x6 h3 t h0 _x15 _x17)
  have h5 : ¬ p 4 7 := fun t => c1232 h _x4 _x3 _x9 h4 h1 t
  have h6 : p 4 5 := Classical.byContradiction (fun t => c1947 h _x6 h3 t h5 _x18 _x17)
  have h7 : ¬ p 1 6 := fun t => c1136 h _x4 _x3 _x21 t h4 h6
  have h8 : ¬ p 2 3 := fun t => c64 h _x4 _x2 t _x9 h4 h6
  exact c2339 h h7 h0 h5 h2 h8 _x17
theorem c4510 (_x11 : ¬ p 1 5) (_x18 : ¬ p 2 7) (_x21 : p 3 6) (_x9 : p 1 3) (_x17 : ¬ p 2 6) (_x15 : ¬ p 2 4) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 0 6 := Classical.byContradiction (fun t => c4509 h t _x18 _x21 _x9 _x17 _x15 _x4 _x3 _x2)
  have h1 : ¬ p 1 4 := fun t => c4508 h t _x9 _x17 _x15 _x4 _x3 _x2
  have h2 : p 5 7 := Classical.byContradiction (fun t => c4496 h t _x17 _x15 _x4 _x3 _x2)
  have h3 : ¬ p 3 7 := fun t => c4461 h t _x15 _x4 _x3 _x2
  have h4 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h5 : p 0 7 := Classical.byContradiction (fun t => c903 h t h4 _x11 h1 _x15 _x18)
  have h6 : p 3 5 := Classical.byContradiction (fun t => c2251 h _x11 h1 _x15 _x18 h3 t)
  have h7 : ¬ p 1 7 := fun t => c4409 h t h0 _x11 _x9 _x21 _x18 h2 _x17 h1 _x4 _x3
  have h8 : ¬ p 4 6 := fun t => c2002 h h5 _x4 t _x21 h6 h2
  have h9 : p 5 6 := Classical.byContradiction (fun t => c4413 h _x11 h6 t _x21 _x18 h2 _x17 h1 _x15 h4 _x4)
  have h10 : p 2 3 := Classical.byContradiction (fun t => c2333 h h7 h1 h8 _x17 t h3)
  have h11 : p 4 5 := Classical.byContradiction (fun t => c2473 h h7 _x11 t h8 _x17 _x18)
  exact c1524 h _x4 _x2 h10 _x21 h9 h11
theorem c4511 (_x18 : ¬ p 2 7) (_x21 : p 3 6) (_x9 : p 1 3) (_x17 : ¬ p 2 6) (_x15 : ¬ p 2 4) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 4 := fun t => c4508 h t _x9 _x17 _x15 _x4 _x3 _x2
  have h1 : p 5 7 := Classical.byContradiction (fun t => c4496 h t _x17 _x15 _x4 _x3 _x2)
  have h2 : ¬ p 3 7 := fun t => c4461 h t _x15 _x4 _x3 _x2
  have h3 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h4 : p 0 6 := Classical.byContradiction (fun t => c4509 h t _x18 _x21 _x9 _x17 _x15 _x4 _x3 _x2)
  have h5 : p 1 5 := Classical.byContradiction (fun t => c4510 h t _x18 _x21 _x9 _x17 _x15 _x4 _x3 _x2)
  have h6 : ¬ p 4 7 := fun t => c1232 h _x4 _x3 _x9 h5 h1 t
  have h7 : ¬ p 0 7 := fun t => c1434 h t h4 _x21 _x9 h5 h1
  have h8 : ¬ p 5 6 := fun t => c3841 h h5 h1 h2 h0 t h4 _x4 _x3 _x2
  exact c1949 h h7 h3 h8 _x17 _x15 h6
theorem c4512 (_x21 : p 3 6) (_x9 : p 1 3) (_x17 : ¬ p 2 6) (_x15 : ¬ p 2 4) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 4 := fun t => c4508 h t _x9 _x17 _x15 _x4 _x3 _x2
  have h1 : p 5 7 := Classical.byContradiction (fun t => c4496 h t _x17 _x15 _x4 _x3 _x2)
  have h2 : ¬ p 3 7 := fun t => c4461 h t _x15 _x4 _x3 _x2
  have h3 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h4 : p 2 7 := Classical.byContradiction (fun t => c4511 h t _x21 _x9 _x17 _x15 _x4 _x3 _x2)
  have h5 : ¬ p 1 5 := fun t => c564 h _x3 _x2 h4 h1 t _x9
  have h6 : ¬ p 5 6 := fun t => c1848 h _x3 _x2 h4 h1 t _x21
  have h7 : p 0 6 := Classical.byContradiction (fun t => c783 h t h3 h5 h0 _x15 _x17)
  have h8 : ¬ p 3 5 := fun t => c1846 h h7 _x2 h4 h1 t _x21
  have h9 : ¬ p 1 7 := fun t => c640 h h7 _x2 h4 t _x9 _x21
  have h10 : p 4 6 := Classical.byContradiction (fun t => c2533 h h9 h0 t h6 h8 h2)
  have h11 : p 1 2 := Classical.byContradiction (fun t => c2365 h h9 t _x17 h6 h8 h2)
  exact c172 h _x4 _x2 h11 _x9 _x21 h10
theorem c4513 (_x9 : p 1 3) (_x17 : ¬ p 2 6) (_x15 : ¬ p 2 4) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 5 7 := Classical.byContradiction (fun t => c4496 h t _x17 _x15 _x4 _x3 _x2)
  have h1 : ¬ p 3 7 := fun t => c4461 h t _x15 _x4 _x3 _x2
  have h2 : ¬ p 1 4 := fun t => c4508 h t _x9 _x17 _x15 _x4 _x3 _x2
  have h3 : ¬ p 3 6 := fun t => c4512 h t _x9 _x17 _x15 _x4 _x3 _x2
  have h4 : p 1 7 := Classical.byContradiction (fun t => c2325 h t h2 _x15 _x17 h3 h1)
  have h5 : ¬ p 4 5 := fun t => c1236 h _x4 _x3 _x9 h4 h0 t
  have h6 : ¬ p 2 5 := fun t => c556 h _x3 _x2 t h0 h4 _x9
  have h7 : p 4 7 := Classical.byContradiction (fun t => c2619 h _x17 h6 h5 t h1 h3)
  have h8 : ¬ p 5 6 := fun t => c3393 h h7 t h0
  have h9 : ¬ p 1 5 := fun t => c1232 h _x4 _x3 _x9 t h0 h7
  have h10 : ¬ p 2 3 := fun t => c304 h _x4 _x2 t _x9 h4 h7
  exact c2127 h h9 h2 _x15 h10 h3 h8
theorem c4514 (_x6 : ¬ p 0 6) (_x18 : ¬ p 2 7) (_x21 : p 3 6) (_x10 : p 1 4) (_x9 : ¬ p 1 3) (_x27 : p 5 7) (_x17 : ¬ p 2 6) (_x22 : ¬ p 3 7) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 5 6 := fun t => c3620 h _x21 _x18 _x4 _x9 t _x27
  have h1 : p 1 5 := Classical.byContradiction (fun t => c2393 h t _x9 _x22 _x18 _x17 h0)
  have h2 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h3 : p 3 5 := Classical.byContradiction (fun t => c1875 h _x6 h2 t _x22 _x18 _x17)
  have h4 : p 0 1 := Classical.byContradiction (fun t => c607 h _x6 t _x9 _x22 _x18 _x17)
  have h5 : ¬ p 1 7 := fun t => c1252 h _x4 _x3 h3 _x27 t _x10
  have h6 : ¬ p 2 3 := fun t => c68 h _x4 _x2 t h3 h1 _x10
  have h7 : ¬ p 4 7 := fun t => c1200 h _x3 h4 _x10 t _x27 h3
  have h8 : ¬ p 4 6 := fun t => c1084 h _x4 h4 h1 h3 _x21 t
  exact c2305 h h5 _x9 h6 _x17 h8 h7
theorem c4515 (_x18 : ¬ p 2 7) (_x21 : p 3 6) (_x10 : p 1 4) (_x17 : ¬ p 2 6) (_x15 : ¬ p 2 4) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 3 := fun t => c4513 h t _x17 _x15 _x4 _x3 _x2
  have h1 : p 5 7 := Classical.byContradiction (fun t => c4496 h t _x17 _x15 _x4 _x3 _x2)
  have h2 : ¬ p 3 7 := fun t => c4461 h t _x15 _x4 _x3 _x2
  have h3 : ¬ p 5 6 := fun t => c3620 h _x21 _x18 _x4 h0 t h1
  have h4 : p 1 5 := Classical.byContradiction (fun t => c2393 h t h0 h2 _x18 _x17 h3)
  have h5 : p 0 6 := Classical.byContradiction (fun t => c4514 h t _x18 _x21 _x10 h0 h1 _x17 h2 _x4 _x3 _x2)
  have h6 : ¬ p 3 5 := fun t => c1146 h h5 _x4 _x10 h4 t _x21
  have h7 : p 4 6 := Classical.byContradiction (fun t => c2605 h _x18 _x15 t h3 h6 h2)
  have h8 : p 1 7 := Classical.byContradiction (fun t => c2381 h t h0 h6 h3 _x17 _x18)
  have h9 : p 4 7 := Classical.byContradiction (fun t => c2607 h _x17 _x15 t h2 h6 h3)
  have h10 : ¬ p 0 7 := fun t => c1506 h t h5 h7 _x10 h4 h1
  have h11 : ¬ p 0 1 := fun t => c1320 h _x3 t h8 h9 h7 _x21
  have h12 : ¬ p 1 6 := fun t => c1332 h _x4 _x3 _x21 t h8 h9
  exact c1381 h h10 h11 h12 h3 h6 h2
theorem c4516 (_x21 : p 3 6) (_x10 : p 1 4) (_x17 : ¬ p 2 6) (_x15 : ¬ p 2 4) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 3 := fun t => c4513 h t _x17 _x15 _x4 _x3 _x2
  have h1 : p 5 7 := Classical.byContradiction (fun t => c4496 h t _x17 _x15 _x4 _x3 _x2)
  have h2 : ¬ p 3 7 := fun t => c4461 h t _x15 _x4 _x3 _x2
  have h3 : p 2 7 := Classical.byContradiction (fun t => c4515 h t _x21 _x10 _x17 _x15 _x4 _x3 _x2)
  have h4 : ¬ p 1 5 := fun t => c876 h _x4 _x2 h3 h1 t _x10
  have h5 : ¬ p 5 6 := fun t => c1848 h _x3 _x2 h3 h1 t _x21
  have h6 : p 3 4 := Classical.byContradiction (fun t => c2103 h h4 h0 t _x15 _x17 h5)
  have h7 : ¬ p 3 5 := fun t => c1678 h _x4 _x2 h3 h1 t h6
  have h8 : ¬ p 1 7 := fun t => c320 h _x3 _x2 h3 t _x10 h6
  have h9 : ¬ p 4 5 := fun t => c1680 h _x3 _x2 h3 h1 t h6
  have h10 : p 4 7 := Classical.byContradiction (fun t => c2607 h _x17 _x15 t h2 h7 h5)
  have h11 : p 2 3 := Classical.byContradiction (fun t => c2405 h h8 h4 h5 _x17 t h2)
  have h12 : p 1 6 := Classical.byContradiction (fun t => c2113 h t h0 h7 h9 _x15 _x17)
  exact c2338 h h12 _x10 h10 h3 h11 _x21
theorem c4517 (_x11 : ¬ p 1 5) (_x18 : ¬ p 2 7) (_x10 : p 1 4) (_x9 : ¬ p 1 3) (_x27 : p 5 7) (_x17 : ¬ p 2 6) (_x22 : ¬ p 3 7) (_x15 : ¬ p 2 4) (_x4 : p 0 4) (_x2 : p 0 2) : False := by
  have h0 : p 5 6 := Classical.byContradiction (fun t => c2393 h _x11 _x9 _x22 _x18 _x17 t)
  have h1 : ¬ p 4 7 := fun t => c3393 h t h0 _x27
  exact c3601 h _x22 _x15 _x17 _x10 _x2 _x4 _x11 _x9 h1 h0
theorem c4518 (_x6 : ¬ p 0 6) (_x18 : ¬ p 2 7) (_x10 : p 1 4) (_x17 : ¬ p 2 6) (_x15 : ¬ p 2 4) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 3 6 := fun t => c4516 h t _x10 _x17 _x15 _x4 _x3 _x2
  have h1 : ¬ p 1 3 := fun t => c4513 h t _x17 _x15 _x4 _x3 _x2
  have h2 : p 5 7 := Classical.byContradiction (fun t => c4496 h t _x17 _x15 _x4 _x3 _x2)
  have h3 : ¬ p 3 7 := fun t => c4461 h t _x15 _x4 _x3 _x2
  have h4 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h5 : p 2 5 := Classical.byContradiction (fun t => c1871 h _x6 h4 t _x18 h3 h0)
  have h6 : p 3 5 := Classical.byContradiction (fun t => c1875 h _x6 h4 t h3 _x18 _x17)
  have h7 : p 0 1 := Classical.byContradiction (fun t => c607 h _x6 t h1 h3 _x18 _x17)
  have h8 : ¬ p 1 7 := fun t => c868 h _x4 _x2 h5 h2 t _x10
  have h9 : ¬ p 4 7 := fun t => c1200 h _x3 h7 _x10 t h2 h6
  exact c2313 h h8 h1 h0 _x17 _x15 h9
theorem c4519 (_x25 : p 4 7) (_x6 : p 0 6) (_x11 : p 1 5) (_x18 : ¬ p 2 7) (_x10 : p 1 4) (_x9 : ¬ p 1 3) (_x27 : p 5 7) (_x22 : ¬ p 3 7) (_x5 : ¬ p 0 5) (_x4 : p 0 4) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 5 6 := fun t => c3592 h _x11 _x9 t _x27
  have h1 : ¬ p 1 6 := fun t => c1484 h _x6 _x4 _x25 _x27 _x11 t
  have h2 : p 0 7 := Classical.byContradiction (fun t => c1421 h t _x5 h0 h1 _x9 _x22)
  have h3 : p 2 5 := Classical.byContradiction (fun t => c2391 h h1 _x9 _x22 _x18 t h0)
  exact c862 h h2 _x2 h3 _x11 _x10 _x25
theorem c4520 (_x18 : ¬ p 2 7) (_x10 : p 1 4) (_x17 : ¬ p 2 6) (_x15 : ¬ p 2 4) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 3 6 := fun t => c4516 h t _x10 _x17 _x15 _x4 _x3 _x2
  have h1 : ¬ p 1 3 := fun t => c4513 h t _x17 _x15 _x4 _x3 _x2
  have h2 : p 5 7 := Classical.byContradiction (fun t => c4496 h t _x17 _x15 _x4 _x3 _x2)
  have h3 : ¬ p 3 7 := fun t => c4461 h t _x15 _x4 _x3 _x2
  have h4 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h5 : p 1 5 := Classical.byContradiction (fun t => c4517 h t _x18 _x10 h1 h2 _x17 h3 _x15 _x4 _x2)
  have h6 : ¬ p 5 6 := fun t => c3592 h h5 h1 t h2
  have h7 : p 0 6 := Classical.byContradiction (fun t => c4518 h t _x18 _x10 _x17 _x15 _x4 _x3 _x2)
  have h8 : ¬ p 4 7 := fun t => c4519 h t h7 h5 _x18 _x10 h1 h2 h3 h4 _x4 _x2
  have h9 : p 1 6 := Classical.byContradiction (fun t => c2323 h t h1 h3 h8 _x15 _x17)
  have h10 : p 0 7 := Classical.byContradiction (fun t => c1949 h t h4 h6 _x17 _x15 h8)
  have h11 : p 2 5 := Classical.byContradiction (fun t => c2609 h t _x15 h8 h3 h0 h6)
  have h12 : p 1 2 := Classical.byContradiction (fun t => c4236 h h8 t h5 _x17 h6 h3 _x15 h1 _x4 _x3)
  exact c1046 h h10 h7 h9 h12 h11 h2
theorem c4521 (_x10 : p 1 4) (_x17 : ¬ p 2 6) (_x15 : ¬ p 2 4) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 3 := fun t => c4513 h t _x17 _x15 _x4 _x3 _x2
  have h1 : p 5 7 := Classical.byContradiction (fun t => c4496 h t _x17 _x15 _x4 _x3 _x2)
  have h2 : ¬ p 3 7 := fun t => c4461 h t _x15 _x4 _x3 _x2
  have h3 : ¬ p 3 6 := fun t => c4516 h t _x10 _x17 _x15 _x4 _x3 _x2
  have h4 : p 2 7 := Classical.byContradiction (fun t => c4520 h t _x10 _x17 _x15 _x4 _x3 _x2)
  have h5 : ¬ p 1 5 := fun t => c876 h _x4 _x2 h4 h1 t _x10
  have h6 : p 4 5 := Classical.byContradiction (fun t => c2117 h h5 h0 h3 _x17 _x15 t)
  have h7 : ¬ p 3 4 := fun t => c1680 h _x3 _x2 h4 h1 h6 t
  have h8 : ¬ p 0 1 := fun t => c812 h _x2 t _x10 h6 h1 h4
  have h9 : p 5 6 := Classical.byContradiction (fun t => c2103 h h5 h0 h7 _x15 _x17 t)
  have h10 : ¬ p 4 7 := fun t => c3164 h _x15 h8 _x4 t h9 h1
  exact c3601 h h2 _x15 _x17 _x10 _x2 _x4 h5 h0 h10 h9
theorem c4522 (_x21 : p 3 6) (_x18 : ¬ p 2 7) (_x10 : ¬ p 1 4) (_x9 : ¬ p 1 3) (_x27 : p 5 7) (_x17 : ¬ p 2 6) (_x22 : ¬ p 3 7) (_x15 : ¬ p 2 4) (_x5 : ¬ p 0 5) (_x4 : p 0 4) : False := by
  have h0 : p 4 6 := Classical.byContradiction (fun t => c2321 h _x10 _x9 _x22 _x18 _x17 t)
  have h1 : ¬ p 5 6 := fun t => c3620 h _x21 _x18 _x4 _x9 t _x27
  have h2 : p 0 1 := Classical.byContradiction (fun t => c687 h _x5 t _x10 _x15 _x17 h1)
  have h3 : p 3 5 := Classical.byContradiction (fun t => c2115 h _x10 _x9 t h1 _x17 _x15)
  have h4 : p 1 5 := Classical.byContradiction (fun t => c2393 h t _x9 _x22 _x18 _x17 h1)
  exact c1084 h _x4 h2 h4 h3 _x21 h0
theorem c4523 (_x18 : ¬ p 2 7) (_x10 : ¬ p 1 4) (_x9 : ¬ p 1 3) (_x27 : p 5 7) (_x17 : ¬ p 2 6) (_x22 : ¬ p 3 7) (_x15 : ¬ p 2 4) (_x5 : ¬ p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) : False := by
  have h0 : ¬ p 3 6 := fun t => c4522 h t _x18 _x10 _x9 _x27 _x17 _x22 _x15 _x5 _x4
  have h1 : p 1 7 := Classical.byContradiction (fun t => c2325 h t _x10 _x15 _x17 h0 _x22)
  have h2 : p 4 7 := Classical.byContradiction (fun t => c2315 h _x10 _x9 h0 _x17 _x18 t)
  have h3 : ¬ p 5 6 := fun t => c3393 h h2 t _x27
  have h4 : p 4 5 := Classical.byContradiction (fun t => c2597 h _x18 _x15 t h3 h0 _x22)
  have h5 : p 0 1 := Classical.byContradiction (fun t => c687 h _x5 t _x10 _x15 _x17 h3)
  have h6 : p 3 5 := Classical.byContradiction (fun t => c2115 h _x10 _x9 t h3 _x17 _x15)
  exact c1220 h _x3 h5 h1 h2 h4 h6
theorem c4524 (_x21 : p 3 6) (_x17 : ¬ p 2 6) (_x15 : ¬ p 2 4) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h1 : ¬ p 3 7 := fun t => c4461 h t _x15 _x4 _x3 _x2
  have h2 : p 5 7 := Classical.byContradiction (fun t => c4496 h t _x17 _x15 _x4 _x3 _x2)
  have h3 : ¬ p 1 3 := fun t => c4513 h t _x17 _x15 _x4 _x3 _x2
  have h4 : ¬ p 1 4 := fun t => c4521 h t _x17 _x15 _x4 _x3 _x2
  have h5 : p 2 7 := Classical.byContradiction (fun t => c4523 h t h4 h3 h2 _x17 h1 _x15 h0 _x4 _x3)
  have h6 : ¬ p 5 6 := fun t => c1848 h _x3 _x2 h5 h2 t _x21
  have h7 : p 0 1 := Classical.byContradiction (fun t => c687 h h0 t h4 _x15 _x17 h6)
  have h8 : p 3 5 := Classical.byContradiction (fun t => c2115 h h4 h3 t h6 _x17 _x15)
  have h9 : ¬ p 3 4 := fun t => c1678 h _x4 _x2 h5 h2 h8 t
  have h10 : ¬ p 0 6 := fun t => c1846 h t _x2 h5 h2 h8 _x21
  have h11 : p 0 7 := Classical.byContradiction (fun t => c1815 h t h10 _x17 _x15 h9 h1)
  exact c4057 h h2 h11 h7 _x17 h3 _x15 h9 h1 h4 _x4 _x3 _x2
theorem c4525 (_x11 : ¬ p 1 5) (_x21 : ¬ p 3 6) (_x18 : p 2 7) (_x10 : ¬ p 1 4) (_x9 : ¬ p 1 3) (_x27 : p 5 7) (_x17 : ¬ p 2 6) (_x22 : ¬ p 3 7) (_x15 : ¬ p 2 4) (_x5 : ¬ p 0 5) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 1 7 := Classical.byContradiction (fun t => c2325 h t _x10 _x15 _x17 _x21 _x22)
  have h1 : p 0 6 := Classical.byContradiction (fun t => c783 h t _x5 _x11 _x10 _x15 _x17)
  have h2 : p 3 5 := Classical.byContradiction (fun t => c2131 h _x11 _x10 _x15 _x17 _x21 t)
  have h3 : p 4 5 := Classical.byContradiction (fun t => c2117 h _x11 _x9 _x21 _x17 _x15 t)
  have h4 : ¬ p 4 6 := fun t => c1918 h h1 _x2 _x18 _x27 h3 t
  have h5 : ¬ p 1 2 := fun t => c540 h _x3 _x2 t h0 _x27 h2
  have h6 : ¬ p 4 7 := fun t => c1676 h _x3 _x2 _x18 t h3 h2
  exact c2295 h _x9 h5 _x17 h4 h6 _x22
theorem c4526 (_x17 : ¬ p 2 6) (_x15 : ¬ p 2 4) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 3 7 := fun t => c4461 h t _x15 _x4 _x3 _x2
  have h1 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h2 : p 5 7 := Classical.byContradiction (fun t => c4496 h t _x17 _x15 _x4 _x3 _x2)
  have h3 : ¬ p 1 3 := fun t => c4513 h t _x17 _x15 _x4 _x3 _x2
  have h4 : ¬ p 1 4 := fun t => c4521 h t _x17 _x15 _x4 _x3 _x2
  have h5 : p 2 7 := Classical.byContradiction (fun t => c4523 h t h4 h3 h2 _x17 h0 _x15 h1 _x4 _x3)
  have h6 : ¬ p 3 6 := fun t => c4524 h t _x17 _x15 _x4 _x3 _x2
  have h7 : p 1 7 := Classical.byContradiction (fun t => c2325 h t h4 _x15 _x17 h6 h0)
  have h8 : p 1 5 := Classical.byContradiction (fun t => c4525 h t h6 h5 h4 h3 h2 _x17 h0 _x15 h1 _x3 _x2)
  have h9 : ¬ p 5 6 := fun t => c3592 h h8 h3 t h2
  have h10 : ¬ p 3 5 := fun t => c560 h _x3 _x2 h5 h7 h8 t
  exact c2115 h h4 h3 h10 h9 _x17 _x15
theorem c4527 (_x27 : ¬ p 5 7) (_x10 : p 1 4) (_x9 : p 1 3) (_x15 : ¬ p 2 4) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 6 := Classical.byContradiction (fun t => c4526 h t _x15 _x4 _x3 _x2)
  have h1 : ¬ p 4 6 := fun t => c204 h _x3 _x2 h0 t _x10 _x9
  have h2 : ¬ p 3 6 := fun t => c202 h _x4 _x2 h0 t _x9 _x10
  have h3 : ¬ p 3 7 := fun t => c4461 h t _x15 _x4 _x3 _x2
  have h4 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h5 : p 2 5 := Classical.byContradiction (fun t => c2603 h t _x15 h1 h2 h3 _x27)
  have h6 : ¬ p 4 5 := fun t => c84 h _x3 _x2 h5 t _x10 _x9
  have h7 : ¬ p 3 5 := fun t => c82 h _x4 _x2 h5 t _x9 _x10
  have h8 : p 0 7 := Classical.byContradiction (fun t => c2017 h t h4 h6 h1 h2 h3)
  have h9 : p 2 7 := Classical.byContradiction (fun t => c2601 h t _x15 h1 h2 h7 _x27)
  have h10 : ¬ p 1 6 := fun t => c958 h h8 _x4 _x10 t h0 h9
  have h11 : ¬ p 1 5 := fun t => c882 h h8 _x4 _x10 t h5 h9
  have h12 : ¬ p 4 7 := fun t => c324 h _x3 _x2 h9 t _x10 _x9
  exact c2543 h h10 h11 h7 h3 h12 h1
theorem c4528 (_x26 : ¬ p 5 6) (_x18 : ¬ p 2 7) (_x27 : p 5 7) (_x24 : ¬ p 4 6) (_x21 : ¬ p 3 6) (_x10 : p 1 4) (_x9 : p 1 3) (_x22 : ¬ p 3 7) (_x15 : ¬ p 2 4) (_x5 : ¬ p 0 5) (_x3 : p 0 3) : False := by
  have h0 : p 4 5 := Classical.byContradiction (fun t => c2597 h _x18 _x15 t _x26 _x21 _x22)
  have h1 : p 0 7 := Classical.byContradiction (fun t => c1951 h t _x5 _x26 _x24 _x15 _x18)
  exact c1226 h h1 _x3 _x9 _x10 h0 _x27
theorem c4529 (_x6 : ¬ p 0 6) (_x11 : ¬ p 1 5) (_x18 : ¬ p 2 7) (_x27 : p 5 7) (_x21 : ¬ p 3 6) (_x10 : p 1 4) (_x22 : ¬ p 3 7) (_x5 : ¬ p 0 5) (_x4 : p 0 4) (_x2 : p 0 2) : False := by
  have h0 : p 2 5 := Classical.byContradiction (fun t => c1871 h _x6 _x5 t _x18 _x22 _x21)
  have h1 : p 1 7 := Classical.byContradiction (fun t => c1415 h _x6 _x5 _x11 t _x22 _x21)
  exact c868 h _x4 _x2 h0 _x27 h1 _x10
theorem c4530 (_x11 : ¬ p 1 5) (_x18 : ¬ p 2 7) (_x10 : p 1 4) (_x9 : p 1 3) (_x15 : ¬ p 2 4) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h1 : ¬ p 3 7 := fun t => c4461 h t _x15 _x4 _x3 _x2
  have h2 : p 2 6 := Classical.byContradiction (fun t => c4526 h t _x15 _x4 _x3 _x2)
  have h3 : ¬ p 3 6 := fun t => c202 h _x4 _x2 h2 t _x9 _x10
  have h4 : ¬ p 4 6 := fun t => c204 h _x3 _x2 h2 t _x10 _x9
  have h5 : p 5 7 := Classical.byContradiction (fun t => c4527 h t _x10 _x9 _x15 _x4 _x3 _x2)
  have h6 : p 5 6 := Classical.byContradiction (fun t => c4528 h t _x18 h5 h4 h3 _x10 _x9 h1 _x15 h0 _x3)
  have h7 : p 0 6 := Classical.byContradiction (fun t => c4529 h t _x11 _x18 h5 h3 _x10 h1 h0 _x4 _x2)
  have h8 : ¬ p 2 3 := fun t => c232 h h7 _x4 _x10 _x9 t h2
  have h9 : ¬ p 1 7 := fun t => c1396 h h7 _x3 _x9 t h5 h6
  have h10 : ¬ p 4 5 := fun t => c1106 h h7 _x3 _x9 _x10 t h6
  exact c2277 h h9 _x11 h10 _x15 h8 h1
theorem c4531 (_x18 : ¬ p 2 7) (_x10 : p 1 4) (_x9 : p 1 3) (_x15 : ¬ p 2 4) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 5 7 := Classical.byContradiction (fun t => c4527 h t _x10 _x9 _x15 _x4 _x3 _x2)
  have h1 : p 2 6 := Classical.byContradiction (fun t => c4526 h t _x15 _x4 _x3 _x2)
  have h2 : ¬ p 4 6 := fun t => c204 h _x3 _x2 h1 t _x10 _x9
  have h3 : ¬ p 3 6 := fun t => c202 h _x4 _x2 h1 t _x9 _x10
  have h4 : ¬ p 3 7 := fun t => c4461 h t _x15 _x4 _x3 _x2
  have h5 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h6 : p 5 6 := Classical.byContradiction (fun t => c4528 h t _x18 h0 h2 h3 _x10 _x9 h4 _x15 h5 _x3)
  have h7 : p 1 5 := Classical.byContradiction (fun t => c4530 h t _x18 _x10 _x9 _x15 _x4 _x3 _x2)
  exact c756 h _x4 _x2 h1 h6 h7 _x10
theorem c4532 (_x16 : p 2 5) (_x25 : ¬ p 4 7) (_x11 : ¬ p 1 5) (_x27 : p 5 7) (_x24 : ¬ p 4 6) (_x21 : ¬ p 3 6) (_x10 : p 1 4) (_x9 : p 1 3) (_x4 : p 0 4) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 7 := fun t => c868 h _x4 _x2 _x16 _x27 t _x10
  have h1 : ¬ p 3 5 := fun t => c82 h _x4 _x2 _x16 t _x9 _x10
  exact c2541 h h0 _x11 h1 _x21 _x24 _x25
theorem c4533 (_x6 : ¬ p 0 6) (_x25 : ¬ p 4 7) (_x11 : ¬ p 1 5) (_x27 : p 5 7) (_x24 : ¬ p 4 6) (_x21 : ¬ p 3 6) (_x10 : p 1 4) (_x22 : ¬ p 3 7) (_x5 : ¬ p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) : False := by
  have h0 : p 1 7 := Classical.byContradiction (fun t => c1415 h _x6 _x5 _x11 t _x22 _x21)
  have h1 : p 3 5 := Classical.byContradiction (fun t => c2015 h _x6 _x5 t _x22 _x25 _x24)
  exact c1252 h _x4 _x3 h1 _x27 h0 _x10
theorem c4534 (_x10 : p 1 4) (_x9 : p 1 3) (_x15 : ¬ p 2 4) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 6 := Classical.byContradiction (fun t => c4526 h t _x15 _x4 _x3 _x2)
  have h1 : ¬ p 3 7 := fun t => c4461 h t _x15 _x4 _x3 _x2
  have h2 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h3 : ¬ p 3 6 := fun t => c202 h _x4 _x2 h0 t _x9 _x10
  have h4 : ¬ p 4 6 := fun t => c204 h _x3 _x2 h0 t _x10 _x9
  have h5 : p 5 7 := Classical.byContradiction (fun t => c4527 h t _x10 _x9 _x15 _x4 _x3 _x2)
  have h6 : p 2 7 := Classical.byContradiction (fun t => c4531 h t _x10 _x9 _x15 _x4 _x3 _x2)
  have h7 : ¬ p 1 5 := fun t => c564 h _x3 _x2 h6 h5 t _x9
  have h8 : ¬ p 4 7 := fun t => c324 h _x3 _x2 h6 t _x10 _x9
  have h9 : p 0 6 := Classical.byContradiction (fun t => c4533 h t h8 h7 h5 h4 h3 _x10 h1 h2 _x4 _x3)
  have h10 : ¬ p 2 3 := fun t => c232 h h9 _x4 _x10 _x9 t h0
  have h11 : ¬ p 1 7 := fun t => c648 h h9 _x3 _x9 t h6 h0
  have h12 : ¬ p 4 5 := fun t => c1928 h h9 _x4 t h5 h6 h0
  exact c2277 h h11 h7 h12 _x15 h10 h1
theorem c4535 (_x11 : ¬ p 1 5) (_x21 : p 3 6) (_x18 : ¬ p 2 7) (_x27 : ¬ p 5 7) (_x10 : ¬ p 1 4) (_x9 : p 1 3) (_x17 : p 2 6) (_x22 : ¬ p 3 7) (_x15 : ¬ p 2 4) (_x5 : ¬ p 0 5) (_x4 : p 0 4) (_x2 : p 0 2) : False := by
  have h0 : p 0 1 := Classical.byContradiction (fun t => c807 h _x5 t _x10 _x15 _x18 _x27)
  have h1 : p 2 3 := Classical.byContradiction (fun t => c2247 h _x11 _x10 _x15 t _x22 _x27)
  have h2 : p 0 7 := Classical.byContradiction (fun t => c903 h t _x5 _x11 _x10 _x15 _x18)
  have h3 : p 3 5 := Classical.byContradiction (fun t => c2251 h _x11 _x10 _x15 _x18 _x22 t)
  have h4 : ¬ p 4 6 := fun t => c136 h _x4 h0 _x9 h1 _x17 t
  have h5 : ¬ p 1 7 := fun t => c638 h h2 _x2 _x17 _x21 _x9 t
  have h6 : ¬ p 5 6 := fun t => c380 h _x2 h0 _x9 h3 t _x17
  exact c2479 h h5 _x11 h6 h4 _x15 _x18
theorem c4536 (_x21 : p 3 6) (_x18 : ¬ p 2 7) (_x27 : ¬ p 5 7) (_x9 : p 1 3) (_x15 : ¬ p 2 4) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 4 := fun t => c4534 h t _x9 _x15 _x4 _x3 _x2
  have h1 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h2 : p 0 1 := Classical.byContradiction (fun t => c807 h h1 t h0 _x15 _x18 _x27)
  have h3 : p 2 6 := Classical.byContradiction (fun t => c4526 h t _x15 _x4 _x3 _x2)
  have h4 : ¬ p 3 7 := fun t => c4461 h t _x15 _x4 _x3 _x2
  have h5 : p 1 5 := Classical.byContradiction (fun t => c4535 h t _x21 _x18 _x27 h0 _x9 h3 h4 _x15 h1 _x4 _x2)
  have h6 : ¬ p 5 6 := fun t => c444 h _x3 _x2 h3 t h5 _x9
  have h7 : ¬ p 3 5 := fun t => c392 h _x2 h2 h5 t _x21 h3
  have h8 : p 1 6 := Classical.byContradiction (fun t => c2451 h t h0 _x15 _x18 _x27 h6)
  have h9 : p 4 6 := Classical.byContradiction (fun t => c2605 h _x18 _x15 t h6 h7 h4)
  have h10 : ¬ p 3 4 := fun t => c198 h _x4 _x2 h3 h8 _x9 t
  have h11 : ¬ p 1 2 := fun t => c208 h _x4 _x3 _x9 t h3 h9
  exact c2205 h h0 h11 _x18 _x27 h7 h10
theorem c4537 (_x18 : ¬ p 2 7) (_x27 : ¬ p 5 7) (_x9 : p 1 3) (_x15 : ¬ p 2 4) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 4 := fun t => c4534 h t _x9 _x15 _x4 _x3 _x2
  have h1 : p 2 6 := Classical.byContradiction (fun t => c4526 h t _x15 _x4 _x3 _x2)
  have h2 : ¬ p 3 7 := fun t => c4461 h t _x15 _x4 _x3 _x2
  have h3 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h4 : p 0 1 := Classical.byContradiction (fun t => c807 h h3 t h0 _x15 _x18 _x27)
  have h5 : ¬ p 3 6 := fun t => c4536 h t _x18 _x27 _x9 _x15 _x4 _x3 _x2
  have h6 : p 1 6 := Classical.byContradiction (fun t => c2327 h t h0 _x15 _x18 h2 h5)
  have h7 : ¬ p 3 4 := fun t => c198 h _x4 _x2 h1 h6 _x9 t
  have h8 : p 5 6 := Classical.byContradiction (fun t => c2593 h _x18 _x15 h7 h5 t _x27)
  have h9 : ¬ p 1 5 := fun t => c444 h _x3 _x2 h1 h8 t _x9
  have h10 : ¬ p 3 5 := fun t => c380 h _x2 h4 _x9 t h8 h1
  exact c2251 h h9 h0 _x15 _x18 h2 h10
theorem c4538 (_x1 : p 0 1) (_x26 : ¬ p 5 6) (_x14 : p 2 3) (_x21 : p 3 6) (_x18 : p 2 7) (_x10 : ¬ p 1 4) (_x9 : p 1 3) (_x17 : p 2 6) (_x5 : ¬ p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) : False := by
  have h0 : ¬ p 1 7 := fun t => c620 h _x3 _x1 t _x18 _x17 _x21
  have h1 : ¬ p 0 7 := fun t => c606 h t _x1 _x9 _x21 _x17 _x18
  have h2 : ¬ p 4 6 := fun t => c136 h _x4 _x1 _x9 _x14 _x17 t
  exact c1495 h h1 _x5 _x26 h2 _x10 h0
theorem c4539 (_x26 : ¬ p 5 6) (_x14 : p 2 3) (_x21 : p 3 6) (_x27 : ¬ p 5 7) (_x9 : p 1 3) (_x15 : ¬ p 2 4) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 7 := Classical.byContradiction (fun t => c4537 h t _x27 _x9 _x15 _x4 _x3 _x2)
  have h1 : p 2 6 := Classical.byContradiction (fun t => c4526 h t _x15 _x4 _x3 _x2)
  have h2 : ¬ p 4 7 := fun t => c1788 h _x4 _x3 _x21 h1 h0 t
  have h3 : ¬ p 1 4 := fun t => c4534 h t _x9 _x15 _x4 _x3 _x2
  have h4 : ¬ p 3 7 := fun t => c4461 h t _x15 _x4 _x3 _x2
  have h5 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h6 : ¬ p 0 1 := fun t => c4538 h t _x26 _x14 _x21 h0 h3 _x9 h1 h5 _x4 _x3
  have h7 : p 3 4 := Classical.byContradiction (fun t => c1191 h h5 h6 h3 t h4 _x27)
  have h8 : p 0 6 := Classical.byContradiction (fun t => c1443 h t h6 h3 h2 _x27 _x26)
  exact c3927 h _x9 h1 _x27 h7 _x15 h3 _x26 h8 _x4 _x3 _x2
theorem c4540 (_x20 : ¬ p 3 5) (_x26 : p 5 6) (_x11 : ¬ p 1 5) (_x21 : p 3 6) (_x18 : p 2 7) (_x9 : p 1 3) (_x15 : ¬ p 2 4) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 6 := Classical.byContradiction (fun t => c4526 h t _x15 _x4 _x3 _x2)
  have h1 : ¬ p 4 7 := fun t => c1788 h _x4 _x3 _x21 h0 _x18 t
  have h2 : ¬ p 1 4 := fun t => c4534 h t _x9 _x15 _x4 _x3 _x2
  have h3 : ¬ p 3 7 := fun t => c4461 h t _x15 _x4 _x3 _x2
  have h4 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h5 : p 0 1 := Classical.byContradiction (fun t => c1197 h h4 t h2 h1 h3 _x20)
  have h6 : p 1 2 := Classical.byContradiction (fun t => c2181 h _x11 t _x15 h1 h3 _x20)
  have h7 : ¬ p 1 7 := fun t => c620 h _x3 h5 t _x18 h0 _x21
  have h8 : ¬ p 2 5 := fun t => c384 h _x2 h5 _x9 _x21 _x26 t
  have h9 : ¬ p 3 4 := fun t => c130 h _x4 h5 h6 h0 _x21 t
  exact c2271 h h7 _x11 h8 _x15 h9 h3
theorem c4541 (_x11 : ¬ p 1 5) (_x21 : p 3 6) (_x27 : ¬ p 5 7) (_x9 : p 1 3) (_x15 : ¬ p 2 4) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 7 := Classical.byContradiction (fun t => c4537 h t _x27 _x9 _x15 _x4 _x3 _x2)
  have h1 : ¬ p 1 4 := fun t => c4534 h t _x9 _x15 _x4 _x3 _x2
  have h2 : p 2 6 := Classical.byContradiction (fun t => c4526 h t _x15 _x4 _x3 _x2)
  have h3 : ¬ p 3 7 := fun t => c4461 h t _x15 _x4 _x3 _x2
  have h4 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h5 : p 2 3 := Classical.byContradiction (fun t => c2247 h _x11 h1 _x15 t h3 _x27)
  have h6 : p 5 6 := Classical.byContradiction (fun t => c4539 h t h5 _x21 _x27 _x9 _x15 _x4 _x3 _x2)
  have h7 : p 3 5 := Classical.byContradiction (fun t => c4540 h t h6 _x11 _x21 h0 _x9 _x15 _x4 _x3 _x2)
  have h8 : ¬ p 0 1 := fun t => c380 h _x2 t _x9 h7 h6 h2
  have h9 : ¬ p 3 4 := fun t => c1558 h _x4 _x2 h2 h6 h7 t
  exact c1191 h h4 h8 h1 h9 h3 _x27
theorem c4542 (_x21 : p 3 6) (_x27 : ¬ p 5 7) (_x9 : p 1 3) (_x15 : ¬ p 2 4) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 7 := Classical.byContradiction (fun t => c4537 h t _x27 _x9 _x15 _x4 _x3 _x2)
  have h1 : ¬ p 1 4 := fun t => c4534 h t _x9 _x15 _x4 _x3 _x2
  have h2 : p 2 6 := Classical.byContradiction (fun t => c4526 h t _x15 _x4 _x3 _x2)
  have h3 : ¬ p 3 7 := fun t => c4461 h t _x15 _x4 _x3 _x2
  have h4 : ¬ p 4 7 := fun t => c1788 h _x4 _x3 _x21 h2 h0 t
  have h5 : p 1 5 := Classical.byContradiction (fun t => c4541 h t _x21 _x27 _x9 _x15 _x4 _x3 _x2)
  have h6 : ¬ p 5 6 := fun t => c444 h _x3 _x2 h2 t h5 _x9
  have h7 : ¬ p 2 3 := fun t => c4539 h h6 t _x21 _x27 _x9 _x15 _x4 _x3 _x2
  have h8 : p 4 6 := Classical.byContradiction (fun t => c2591 h _x15 h7 h3 _x27 h6 t)
  have h9 : ¬ p 1 2 := fun t => c208 h _x4 _x3 _x9 t h2 h8
  have h10 : p 4 5 := Classical.byContradiction (fun t => c2171 h h1 h9 h7 h3 _x27 t)
  have h11 : p 3 5 := Classical.byContradiction (fun t => c2167 h h1 h9 h7 t _x27 h4)
  exact c1552 h _x4 _x2 h2 _x21 h11 h10
theorem c4543 (_x11 : ¬ p 1 5) (_x21 : ¬ p 3 6) (_x27 : ¬ p 5 7) (_x10 : ¬ p 1 4) (_x9 : p 1 3) (_x17 : p 2 6) (_x22 : ¬ p 3 7) (_x15 : ¬ p 2 4) (_x5 : ¬ p 0 5) (_x4 : p 0 4) (_x2 : p 0 2) : False := by
  have h0 : p 2 3 := Classical.byContradiction (fun t => c2247 h _x11 _x10 _x15 t _x22 _x27)
  have h1 : p 4 6 := Classical.byContradiction (fun t => c2531 h _x11 _x10 t _x21 _x22 _x27)
  have h2 : ¬ p 0 1 := fun t => c136 h _x4 t _x9 h0 _x17 h1
  have h3 : ¬ p 1 6 := fun t => c184 h _x4 _x2 h0 _x9 t h1
  exact c1379 h _x5 h2 h3 _x21 _x22 _x27
theorem c4544 (_x24 : ¬ p 4 6) (_x25 : p 4 7) (_x20 : ¬ p 3 5) (_x11 : p 1 5) (_x21 : ¬ p 3 6) (_x18 : p 2 7) (_x27 : ¬ p 5 7) (_x10 : ¬ p 1 4) (_x22 : ¬ p 3 7) (_x15 : ¬ p 2 4) (_x5 : ¬ p 0 5) (_x4 : p 0 4) : False := by
  have h0 : p 2 5 := Classical.byContradiction (fun t => c2603 h t _x15 _x24 _x21 _x22 _x27)
  have h1 : p 0 1 := Classical.byContradiction (fun t => c1077 h _x5 t _x10 _x24 _x21 _x20)
  exact c820 h _x4 h1 _x11 h0 _x18 _x25
theorem c4545 (_x1 : p 0 1) (_x24 : p 4 6) (_x20 : ¬ p 3 5) (_x18 : p 2 7) (_x27 : ¬ p 5 7) (_x10 : ¬ p 1 4) (_x9 : p 1 3) (_x17 : p 2 6) (_x15 : ¬ p 2 4) (_x4 : p 0 4) : False := by
  have h0 : ¬ p 2 3 := fun t => c136 h _x4 _x1 _x9 t _x17 _x24
  have h1 : ¬ p 1 7 := fun t => c932 h _x4 _x1 t _x18 _x17 _x24
  exact c2245 h h1 _x10 _x15 h0 _x20 _x27
theorem c4546 (_x1 : ¬ p 0 1) (_x21 : ¬ p 3 6) (_x27 : ¬ p 5 7) (_x10 : ¬ p 1 4) (_x9 : p 1 3) (_x17 : p 2 6) (_x22 : ¬ p 3 7) (_x5 : ¬ p 0 5) (_x4 : p 0 4) (_x2 : p 0 2) : False := by
  have h0 : p 1 6 := Classical.byContradiction (fun t => c1379 h _x5 _x1 t _x21 _x22 _x27)
  have h1 : p 3 4 := Classical.byContradiction (fun t => c1191 h _x5 _x1 _x10 t _x22 _x27)
  exact c198 h _x4 _x2 _x17 h0 _x9 h1
theorem c4547 (_x20 : ¬ p 3 5) (_x1 : p 0 1) (_x11 : p 1 5) (_x21 : ¬ p 3 6) (_x18 : p 2 7) (_x27 : ¬ p 5 7) (_x10 : ¬ p 1 4) (_x9 : p 1 3) (_x17 : p 2 6) (_x22 : ¬ p 3 7) (_x15 : ¬ p 2 4) (_x5 : ¬ p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) : False := by
  have h0 : ¬ p 4 6 := fun t => c4545 h _x1 t _x20 _x18 _x27 _x10 _x9 _x17 _x15 _x4
  have h1 : p 2 5 := Classical.byContradiction (fun t => c2603 h t _x15 h0 _x21 _x22 _x27)
  have h2 : ¬ p 4 7 := fun t => c4544 h h0 t _x20 _x11 _x21 _x18 _x27 _x10 _x22 _x15 _x5 _x4
  have h3 : ¬ p 0 7 := fun t => c570 h t _x3 _x9 _x11 h1 _x18
  exact c2013 h h3 _x5 _x20 _x21 h0 h2
theorem c4548 (_x27 : ¬ p 5 7) (_x9 : p 1 3) (_x15 : ¬ p 2 4) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 4 := fun t => c4534 h t _x9 _x15 _x4 _x3 _x2
  have h1 : p 2 6 := Classical.byContradiction (fun t => c4526 h t _x15 _x4 _x3 _x2)
  have h2 : ¬ p 3 7 := fun t => c4461 h t _x15 _x4 _x3 _x2
  have h3 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h4 : p 2 7 := Classical.byContradiction (fun t => c4537 h t _x27 _x9 _x15 _x4 _x3 _x2)
  have h5 : ¬ p 3 6 := fun t => c4542 h t _x27 _x9 _x15 _x4 _x3 _x2
  have h6 : p 1 5 := Classical.byContradiction (fun t => c4543 h t h5 _x27 h0 _x9 h1 h2 _x15 h3 _x4 _x2)
  have h7 : ¬ p 5 6 := fun t => c444 h _x3 _x2 h1 t h6 _x9
  have h8 : p 0 1 := Classical.byContradiction (fun t => c4546 h t h5 _x27 h0 _x9 h1 h2 h3 _x4 _x2)
  have h9 : p 3 5 := Classical.byContradiction (fun t => c4547 h t h8 h6 h5 h4 _x27 h0 _x9 h1 h2 _x15 h3 _x4 _x3)
  have h10 : ¬ p 1 6 := fun t => c440 h _x3 _x2 h1 t h6 h9
  have h11 : ¬ p 1 7 := fun t => c560 h _x3 _x2 h4 t h6 h9
  have h12 : p 3 4 := Classical.byContradiction (fun t => c2523 h h10 h0 t h2 _x27 h7)
  have h13 : ¬ p 0 6 := fun t => c3927 h _x9 h1 _x27 h12 _x15 h0 h7 t _x4 _x3 _x2
  have h14 : ¬ p 4 6 := fun t => c140 h _x2 h8 _x9 h12 t h1
  exact c1497 h h13 h3 _x27 h11 h0 h14
theorem c4549 (_x11 : ¬ p 1 5) (_x18 : ¬ p 2 7) (_x21 : p 3 6) (_x27 : p 5 7) (_x10 : ¬ p 1 4) (_x17 : p 2 6) (_x22 : ¬ p 3 7) (_x15 : ¬ p 2 4) (_x5 : ¬ p 0 5) (_x2 : p 0 2) : False := by
  have h0 : p 0 7 := Classical.byContradiction (fun t => c903 h t _x5 _x11 _x10 _x15 _x18)
  have h1 : p 3 5 := Classical.byContradiction (fun t => c2251 h _x11 _x10 _x15 _x18 _x22 t)
  exact c1834 h h0 _x2 _x17 _x21 h1 _x27
theorem c4550 (_x20 : ¬ p 3 5) (_x11 : p 1 5) (_x18 : ¬ p 2 7) (_x9 : p 1 3) (_x15 : ¬ p 2 4) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 5 7 := Classical.byContradiction (fun t => c4548 h t _x9 _x15 _x4 _x3 _x2)
  have h1 : ¬ p 4 7 := fun t => c1232 h _x4 _x3 _x9 _x11 h0 t
  have h2 : p 2 6 := Classical.byContradiction (fun t => c4526 h t _x15 _x4 _x3 _x2)
  have h3 : ¬ p 5 6 := fun t => c444 h _x3 _x2 h2 t _x11 _x9
  have h4 : ¬ p 1 4 := fun t => c4534 h t _x9 _x15 _x4 _x3 _x2
  have h5 : ¬ p 3 7 := fun t => c4461 h t _x15 _x4 _x3 _x2
  have h6 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h7 : p 4 6 := Classical.byContradiction (fun t => c2605 h _x18 _x15 t h3 _x20 h5)
  have h8 : p 0 1 := Classical.byContradiction (fun t => c1197 h h6 t h4 h1 h5 _x20)
  have h9 : ¬ p 1 2 := fun t => c208 h _x4 _x3 _x9 t h2 h7
  have h10 : ¬ p 4 5 := fun t => c704 h _x2 h8 _x11 t h7 h2
  exact c2199 h h4 h9 _x18 h5 _x20 h10
theorem c4551 (_x18 : ¬ p 2 7) (_x21 : p 3 6) (_x9 : p 1 3) (_x15 : ¬ p 2 4) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 5 7 := Classical.byContradiction (fun t => c4548 h t _x9 _x15 _x4 _x3 _x2)
  have h1 : ¬ p 1 4 := fun t => c4534 h t _x9 _x15 _x4 _x3 _x2
  have h2 : p 2 6 := Classical.byContradiction (fun t => c4526 h t _x15 _x4 _x3 _x2)
  have h3 : ¬ p 3 7 := fun t => c4461 h t _x15 _x4 _x3 _x2
  have h4 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h5 : p 1 5 := Classical.byContradiction (fun t => c4549 h t _x18 _x21 h0 h1 h2 h3 _x15 h4 _x2)
  have h6 : ¬ p 5 6 := fun t => c444 h _x3 _x2 h2 t h5 _x9
  have h7 : ¬ p 4 7 := fun t => c1232 h _x4 _x3 _x9 h5 h0 t
  have h8 : p 3 5 := Classical.byContradiction (fun t => c4550 h t h5 _x18 _x9 _x15 _x4 _x3 _x2)
  have h9 : ¬ p 0 7 := fun t => c1834 h t _x2 h2 _x21 h8 h0
  have h10 : ¬ p 1 6 := fun t => c440 h _x3 _x2 h2 t h5 h8
  exact c1493 h h9 h4 h6 h10 h1 h7
theorem c4552 (_x20 : ¬ p 3 5) (_x26 : ¬ p 5 6) (_x11 : ¬ p 1 5) (_x18 : p 2 7) (_x21 : p 3 6) (_x10 : ¬ p 1 4) (_x9 : p 1 3) (_x17 : p 2 6) (_x22 : ¬ p 3 7) (_x15 : ¬ p 2 4) (_x5 : ¬ p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) : False := by
  have h0 : ¬ p 4 7 := fun t => c1788 h _x4 _x3 _x21 _x17 _x18 t
  have h1 : p 0 1 := Classical.byContradiction (fun t => c1197 h _x5 t _x10 h0 _x22 _x20)
  have h2 : p 1 2 := Classical.byContradiction (fun t => c2181 h _x11 t _x15 h0 _x22 _x20)
  have h3 : ¬ p 1 7 := fun t => c620 h _x3 h1 t _x18 _x17 _x21
  have h4 : ¬ p 4 6 := fun t => c208 h _x4 _x3 _x9 h2 _x17 t
  exact c2533 h h3 _x10 h4 _x26 _x20 _x22
theorem c4553 (_x21 : p 3 6) (_x9 : p 1 3) (_x15 : ¬ p 2 4) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 5 7 := Classical.byContradiction (fun t => c4548 h t _x9 _x15 _x4 _x3 _x2)
  have h1 : ¬ p 1 4 := fun t => c4534 h t _x9 _x15 _x4 _x3 _x2
  have h2 : p 2 6 := Classical.byContradiction (fun t => c4526 h t _x15 _x4 _x3 _x2)
  have h3 : ¬ p 3 7 := fun t => c4461 h t _x15 _x4 _x3 _x2
  have h4 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h5 : p 2 7 := Classical.byContradiction (fun t => c4551 h t _x21 _x9 _x15 _x4 _x3 _x2)
  have h6 : ¬ p 1 5 := fun t => c564 h _x3 _x2 h5 h0 t _x9
  have h7 : ¬ p 4 7 := fun t => c1788 h _x4 _x3 _x21 h2 h5 t
  have h8 : ¬ p 5 6 := fun t => c1848 h _x3 _x2 h5 h0 t _x21
  have h9 : p 3 5 := Classical.byContradiction (fun t => c4552 h t h8 h6 h5 _x21 h1 _x9 h2 h3 _x15 h4 _x4 _x3)
  have h10 : ¬ p 0 6 := fun t => c1856 h t _x3 h9 h0 h5 h2
  have h11 : ¬ p 0 7 := fun t => c1834 h t _x2 h2 _x21 h9 h0
  exact c1509 h h11 h10 h8 h6 h1 h7
theorem c4554 (_x11 : ¬ p 1 5) (_x19 : ¬ p 3 4) (_x18 : ¬ p 2 7) (_x21 : ¬ p 3 6) (_x27 : p 5 7) (_x10 : ¬ p 1 4) (_x9 : p 1 3) (_x22 : ¬ p 3 7) (_x15 : ¬ p 2 4) (_x5 : ¬ p 0 5) : False := by
  have h0 : p 1 6 := Classical.byContradiction (fun t => c2327 h t _x10 _x15 _x18 _x22 _x21)
  have h1 : p 0 7 := Classical.byContradiction (fun t => c903 h t _x5 _x11 _x10 _x15 _x18)
  have h2 : p 3 5 := Classical.byContradiction (fun t => c2251 h _x11 _x10 _x15 _x18 _x22 t)
  have h3 : p 0 6 := Classical.byContradiction (fun t => c1167 h t _x5 _x11 _x10 _x19 _x21)
  exact c1430 h h1 h3 h0 _x9 h2 _x27
theorem c4555 (_x18 : ¬ p 2 7) (_x9 : p 1 3) (_x15 : ¬ p 2 4) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 3 6 := fun t => c4553 h t _x9 _x15 _x4 _x3 _x2
  have h1 : p 5 7 := Classical.byContradiction (fun t => c4548 h t _x9 _x15 _x4 _x3 _x2)
  have h2 : ¬ p 1 4 := fun t => c4534 h t _x9 _x15 _x4 _x3 _x2
  have h3 : p 2 6 := Classical.byContradiction (fun t => c4526 h t _x15 _x4 _x3 _x2)
  have h4 : ¬ p 3 7 := fun t => c4461 h t _x15 _x4 _x3 _x2
  have h5 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h6 : p 1 6 := Classical.byContradiction (fun t => c2327 h t h2 _x15 _x18 h4 h0)
  have h7 : ¬ p 3 4 := fun t => c198 h _x4 _x2 h3 h6 _x9 t
  have h8 : p 1 5 := Classical.byContradiction (fun t => c4554 h t h7 _x18 h0 h1 h2 _x9 h4 _x15 h5)
  have h9 : p 3 5 := Classical.byContradiction (fun t => c4550 h t h8 _x18 _x9 _x15 _x4 _x3 _x2)
  exact c440 h _x3 _x2 h3 h6 h8 h9
theorem c4556 (_x25 : p 4 7) (_x20 : ¬ p 3 5) (_x11 : ¬ p 1 5) (_x18 : p 2 7) (_x21 : ¬ p 3 6) (_x27 : p 5 7) (_x10 : ¬ p 1 4) (_x9 : p 1 3) (_x22 : ¬ p 3 7) (_x15 : ¬ p 2 4) (_x4 : p 0 4) (_x3 : p 0 3) : False := by
  have h0 : ¬ p 5 6 := fun t => c3393 h _x25 t _x27
  have h1 : ¬ p 1 2 := fun t => c328 h _x4 _x3 _x9 t _x18 _x25
  have h2 : p 2 3 := Classical.byContradiction (fun t => c2127 h _x11 _x10 _x15 t _x21 h0)
  have h3 : ¬ p 2 5 := fun t => c4042 h _x11 t h0 _x21 _x27 _x15 _x22 _x10 _x4 _x3
  have h4 : p 4 6 := Classical.byContradiction (fun t => c2061 h _x11 h1 _x15 t _x21 _x20)
  have h5 : ¬ p 0 1 := fun t => c256 h _x4 t _x9 h2 _x18 _x25
  have h6 : ¬ p 0 6 := fun t => c1780 h t _x3 h2 _x18 _x25 h4
  exact c685 h h6 h5 _x10 _x15 h3 h0
theorem c4557 (_x20 : ¬ p 3 5) (_x9 : p 1 3) (_x15 : ¬ p 2 4) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 5 7 := Classical.byContradiction (fun t => c4548 h t _x9 _x15 _x4 _x3 _x2)
  have h1 : p 2 7 := Classical.byContradiction (fun t => c4555 h t _x9 _x15 _x4 _x3 _x2)
  have h2 : ¬ p 1 5 := fun t => c564 h _x3 _x2 h1 h0 t _x9
  have h3 : ¬ p 3 6 := fun t => c4553 h t _x9 _x15 _x4 _x3 _x2
  have h4 : ¬ p 1 4 := fun t => c4534 h t _x9 _x15 _x4 _x3 _x2
  have h5 : p 2 6 := Classical.byContradiction (fun t => c4526 h t _x15 _x4 _x3 _x2)
  have h6 : ¬ p 3 7 := fun t => c4461 h t _x15 _x4 _x3 _x2
  have h7 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h8 : ¬ p 4 7 := fun t => c4556 h t _x20 h2 h1 h3 h0 h4 _x9 h6 _x15 _x4 _x3
  have h9 : p 5 6 := Classical.byContradiction (fun t => c2537 h h2 h4 h8 h6 h3 t)
  have h10 : p 0 1 := Classical.byContradiction (fun t => c1197 h h7 t h4 h8 h6 _x20)
  have h11 : ¬ p 4 6 := fun t => c1920 h _x4 _x2 h1 h0 h9 t
  have h12 : ¬ p 1 7 := fun t => c1008 h _x2 h10 t h0 h9 h5
  exact c2541 h h12 h2 _x20 h3 h11 h8
theorem c4558 (_x9 : p 1 3) (_x15 : ¬ p 2 4) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 6 := Classical.byContradiction (fun t => c4526 h t _x15 _x4 _x3 _x2)
  have h1 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h2 : ¬ p 1 4 := fun t => c4534 h t _x9 _x15 _x4 _x3 _x2
  have h3 : p 5 7 := Classical.byContradiction (fun t => c4548 h t _x9 _x15 _x4 _x3 _x2)
  have h4 : ¬ p 3 6 := fun t => c4553 h t _x9 _x15 _x4 _x3 _x2
  have h5 : p 2 7 := Classical.byContradiction (fun t => c4555 h t _x9 _x15 _x4 _x3 _x2)
  have h6 : ¬ p 1 5 := fun t => c564 h _x3 _x2 h5 h3 t _x9
  have h7 : p 3 5 := Classical.byContradiction (fun t => c4557 h t _x9 _x15 _x4 _x3 _x2)
  have h8 : ¬ p 0 6 := fun t => c1856 h t _x3 h7 h3 h5 h0
  have h9 : ¬ p 3 4 := fun t => c1678 h _x4 _x2 h5 h3 h7 t
  exact c1167 h h8 h1 h6 h2 h9 h4
theorem c4559 (_x21 : p 3 6) (_x27 : ¬ p 5 7) (_x10 : p 1 4) (_x15 : ¬ p 2 4) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 3 := fun t => c4558 h t _x15 _x4 _x3 _x2
  have h1 : p 2 6 := Classical.byContradiction (fun t => c4526 h t _x15 _x4 _x3 _x2)
  have h2 : ¬ p 3 7 := fun t => c4461 h t _x15 _x4 _x3 _x2
  have h3 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h4 : ¬ p 1 2 := fun t => c228 h _x4 _x3 _x21 h1 t _x10
  have h5 : p 4 5 := Classical.byContradiction (fun t => c2179 h h0 h4 _x15 t _x27 h2)
  have h6 : ¬ p 2 5 := fun t => c1592 h _x4 _x3 _x21 h1 t h5
  have h7 : ¬ p 3 5 := fun t => c1552 h _x4 _x2 h1 _x21 t h5
  have h8 : p 0 7 := Classical.byContradiction (fun t => c593 h t h3 h6 h4 h0 h2)
  have h9 : p 4 7 := Classical.byContradiction (fun t => c2183 h h0 h4 _x15 t _x27 h7)
  have h10 : ¬ p 1 6 := fun t => c1330 h h8 _x3 _x21 t _x10 h9
  have h11 : ¬ p 2 7 := fun t => c1788 h _x4 _x3 _x21 h1 t h9
  have h12 : ¬ p 3 4 := fun t => c1762 h h8 _x2 h1 _x21 t h9
  have h13 : ¬ p 5 6 := fun t => c1982 h h8 _x3 _x21 t h5 h9
  exact c4048 h h10 h4 h13 h11 h1 h0 _x15 h12 h2 _x4 _x3
theorem c4560 (_x18 : ¬ p 2 7) (_x27 : ¬ p 5 7) (_x10 : p 1 4) (_x15 : ¬ p 2 4) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 3 6 := fun t => c4559 h t _x27 _x10 _x15 _x4 _x3 _x2
  have h1 : ¬ p 1 3 := fun t => c4558 h t _x15 _x4 _x3 _x2
  have h2 : p 2 6 := Classical.byContradiction (fun t => c4526 h t _x15 _x4 _x3 _x2)
  have h3 : ¬ p 3 7 := fun t => c4461 h t _x15 _x4 _x3 _x2
  have h4 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h5 : ¬ p 0 6 := fun t => c4379 h _x18 t _x2 h0 h1 _x27 h2 _x10 _x15 _x4 _x3
  have h6 : p 1 6 := Classical.byContradiction (fun t => c1427 h h5 h4 _x27 h3 h1 t)
  have h7 : p 2 3 := Classical.byContradiction (fun t => c1881 h h5 h4 _x27 _x18 t h0)
  exact c220 h _x4 _x3 h7 h2 h6 _x10
theorem c4562 (_x1 : p 0 1) (_x25 : p 4 7) (_x18 : p 2 7) (_x27 : ¬ p 5 7) (_x10 : p 1 4) (_x9 : ¬ p 1 3) (_x17 : p 2 6) (_x22 : ¬ p 3 7) (_x5 : ¬ p 0 5) (_x4 : p 0 4) : False := by
  have h0 : ¬ p 0 6 := fun t => c920 h t _x1 _x10 _x25 _x18 _x17
  have h1 : ¬ p 1 6 := fun t => c924 h _x4 _x1 t _x17 _x18 _x25
  exact c1427 h h0 _x5 _x27 _x22 _x9 h1
theorem c4563 (_x26 : ¬ p 5 6) (_x1 : ¬ p 0 1) (_x18 : p 2 7) (_x21 : ¬ p 3 6) (_x27 : ¬ p 5 7) (_x10 : p 1 4) (_x9 : ¬ p 1 3) (_x17 : p 2 6) (_x22 : ¬ p 3 7) (_x5 : ¬ p 0 5) (_x4 : p 0 4) : False := by
  have h0 : p 0 6 := Classical.byContradiction (fun t => c1371 h t _x1 _x9 _x22 _x27 _x26)
  have h1 : p 1 7 := Classical.byContradiction (fun t => c1387 h _x5 _x1 t _x22 _x21 _x26)
  exact c960 h h0 _x4 _x10 h1 _x18 _x17
theorem c4564 (_x25 : p 4 7) (_x11 : ¬ p 1 5) (_x18 : p 2 7) (_x21 : ¬ p 3 6) (_x27 : ¬ p 5 7) (_x10 : p 1 4) (_x9 : ¬ p 1 3) (_x17 : p 2 6) (_x22 : ¬ p 3 7) (_x5 : ¬ p 0 5) (_x4 : p 0 4) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 0 1 := fun t => c4562 h t _x25 _x18 _x27 _x10 _x9 _x17 _x22 _x5 _x4
  have h1 : p 1 6 := Classical.byContradiction (fun t => c1379 h _x5 h0 t _x21 _x22 _x27)
  have h2 : p 0 6 := Classical.byContradiction (fun t => c1375 h t h0 _x11 _x27 _x22 _x21)
  exact c956 h h2 _x2 _x18 _x25 _x10 h1
theorem c4565 (_x11 : ¬ p 1 5) (_x27 : ¬ p 5 7) (_x10 : p 1 4) (_x15 : ¬ p 2 4) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 7 := Classical.byContradiction (fun t => c4560 h t _x27 _x10 _x15 _x4 _x3 _x2)
  have h1 : ¬ p 3 6 := fun t => c4559 h t _x27 _x10 _x15 _x4 _x3 _x2
  have h2 : ¬ p 1 3 := fun t => c4558 h t _x15 _x4 _x3 _x2
  have h3 : p 2 6 := Classical.byContradiction (fun t => c4526 h t _x15 _x4 _x3 _x2)
  have h4 : ¬ p 3 7 := fun t => c4461 h t _x15 _x4 _x3 _x2
  have h5 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h6 : ¬ p 4 7 := fun t => c4564 h t _x11 h0 h1 _x27 _x10 h2 h3 h4 h5 _x4 _x2
  have h7 : p 2 5 := Classical.byContradiction (fun t => c2241 h _x11 h2 h4 h6 _x15 t)
  have h8 : p 4 6 := Classical.byContradiction (fun t => c2507 h _x11 h2 h1 t h6 _x27)
  have h9 : p 2 3 := Classical.byContradiction (fun t => c2211 h _x11 h2 t _x15 h6 _x27)
  have h10 : ¬ p 5 6 := fun t => c1568 h _x4 _x3 h9 h7 t h8
  have h11 : ¬ p 0 1 := fun t => c154 h _x3 t _x10 h8 h3 h9
  exact c4563 h h10 h11 h0 h1 _x27 _x10 h2 h3 h4 h5 _x4
theorem c4566 (_x27 : ¬ p 5 7) (_x10 : p 1 4) (_x15 : ¬ p 2 4) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 3 := fun t => c4558 h t _x15 _x4 _x3 _x2
  have h1 : p 2 6 := Classical.byContradiction (fun t => c4526 h t _x15 _x4 _x3 _x2)
  have h2 : ¬ p 3 7 := fun t => c4461 h t _x15 _x4 _x3 _x2
  have h3 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h4 : ¬ p 3 6 := fun t => c4559 h t _x27 _x10 _x15 _x4 _x3 _x2
  have h5 : p 2 7 := Classical.byContradiction (fun t => c4560 h t _x27 _x10 _x15 _x4 _x3 _x2)
  have h6 : p 1 5 := Classical.byContradiction (fun t => c4565 h t _x27 _x10 _x15 _x4 _x3 _x2)
  have h7 : ¬ p 5 6 := fun t => c756 h _x4 _x2 h1 t h6 _x10
  have h8 : p 0 1 := Classical.byContradiction (fun t => c4563 h h7 t h5 h4 _x27 _x10 h0 h1 h2 h3 _x4)
  have h9 : ¬ p 4 7 := fun t => c4562 h h8 t h5 _x27 _x10 h0 h1 h2 h3 _x4
  have h10 : p 2 5 := Classical.byContradiction (fun t => c2609 h t _x15 h9 h2 h4 h7)
  have h11 : p 2 3 := Classical.byContradiction (fun t => c2583 h _x15 t h4 h7 _x27 h9)
  exact c100 h _x4 _x3 h11 h10 h6 _x10
theorem c4567 (_x11 : ¬ p 1 5) (_x26 : ¬ p 5 6) (_x18 : ¬ p 2 7) (_x21 : p 3 6) (_x10 : p 1 4) (_x9 : ¬ p 1 3) (_x17 : p 2 6) (_x22 : ¬ p 3 7) (_x15 : ¬ p 2 4) (_x5 : ¬ p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) : False := by
  have h0 : ¬ p 1 2 := fun t => c228 h _x4 _x3 _x21 _x17 t _x10
  have h1 : p 4 5 := Classical.byContradiction (fun t => c2237 h _x11 _x9 _x22 _x18 _x15 t)
  have h2 : ¬ p 2 5 := fun t => c1592 h _x4 _x3 _x21 _x17 t h1
  have h3 : p 0 7 := Classical.byContradiction (fun t => c593 h t _x5 h2 h0 _x9 _x22)
  have h4 : p 1 6 := Classical.byContradiction (fun t => c2391 h t _x9 _x22 _x18 h2 _x26)
  have h5 : p 4 7 := Classical.byContradiction (fun t => c2241 h _x11 _x9 _x22 t _x15 h2)
  exact c1330 h h3 _x3 _x21 h4 _x10 h5
theorem c4569 (_x20 : p 3 5) (_x18 : ¬ p 2 7) (_x21 : p 3 6) (_x10 : p 1 4) (_x15 : ¬ p 2 4) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h1 : ¬ p 3 7 := fun t => c4461 h t _x15 _x4 _x3 _x2
  have h2 : p 2 6 := Classical.byContradiction (fun t => c4526 h t _x15 _x4 _x3 _x2)
  have h3 : ¬ p 1 3 := fun t => c4558 h t _x15 _x4 _x3 _x2
  have h4 : p 5 7 := Classical.byContradiction (fun t => c4566 h t _x10 _x15 _x4 _x3 _x2)
  have h5 : ¬ p 5 6 := fun t => c3620 h _x21 _x18 _x4 h3 t h4
  have h6 : p 1 5 := Classical.byContradiction (fun t => c4567 h t h5 _x18 _x21 _x10 h3 h2 h1 _x15 h0 _x4 _x3)
  have h7 : ¬ p 1 7 := fun t => c1252 h _x4 _x3 _x20 h4 t _x10
  have h8 : ¬ p 4 5 := fun t => c1552 h _x4 _x2 h2 _x21 _x20 t
  have h9 : ¬ p 0 1 := fun t => c392 h _x2 t h6 _x20 _x21 h2
  exact c829 h h0 h9 h7 _x18 _x15 h8
theorem c4570 (_x18 : ¬ p 2 7) (_x21 : p 3 6) (_x10 : p 1 4) (_x15 : ¬ p 2 4) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 6 := Classical.byContradiction (fun t => c4526 h t _x15 _x4 _x3 _x2)
  have h1 : ¬ p 1 2 := fun t => c228 h _x4 _x3 _x21 h0 t _x10
  have h2 : p 5 7 := Classical.byContradiction (fun t => c4566 h t _x10 _x15 _x4 _x3 _x2)
  have h3 : ¬ p 1 3 := fun t => c4558 h t _x15 _x4 _x3 _x2
  have h4 : ¬ p 3 7 := fun t => c4461 h t _x15 _x4 _x3 _x2
  have h5 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h6 : ¬ p 5 6 := fun t => c3620 h _x21 _x18 _x4 h3 t h2
  have h7 : p 1 5 := Classical.byContradiction (fun t => c4567 h t h6 _x18 _x21 _x10 h3 h0 h4 _x15 h5 _x4 _x3)
  have h8 : ¬ p 3 5 := fun t => c4569 h t _x18 _x21 _x10 _x15 _x4 _x3 _x2
  have h9 : p 1 6 := Classical.byContradiction (fun t => c2369 h t h1 _x18 h4 h8 h6)
  have h10 : p 0 7 := Classical.byContradiction (fun t => c597 h t h5 h8 h3 h1 _x18)
  exact c1018 h h10 _x2 h0 h9 h7 h2
theorem c4571 (_x21 : p 3 6) (_x10 : p 1 4) (_x15 : ¬ p 2 4) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 5 7 := Classical.byContradiction (fun t => c4566 h t _x10 _x15 _x4 _x3 _x2)
  have h1 : ¬ p 1 3 := fun t => c4558 h t _x15 _x4 _x3 _x2
  have h2 : p 2 6 := Classical.byContradiction (fun t => c4526 h t _x15 _x4 _x3 _x2)
  have h3 : ¬ p 3 7 := fun t => c4461 h t _x15 _x4 _x3 _x2
  have h4 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h5 : ¬ p 1 2 := fun t => c228 h _x4 _x3 _x21 h2 t _x10
  have h6 : p 2 7 := Classical.byContradiction (fun t => c4570 h t _x21 _x10 _x15 _x4 _x3 _x2)
  have h7 : ¬ p 1 5 := fun t => c876 h _x4 _x2 h6 h0 t _x10
  have h8 : ¬ p 4 7 := fun t => c1788 h _x4 _x3 _x21 h2 h6 t
  have h9 : ¬ p 5 6 := fun t => c1848 h _x3 _x2 h6 h0 t _x21
  have h10 : p 0 7 := Classical.byContradiction (fun t => c901 h t h4 h7 h5 _x15 h8)
  exact c4231 h h8 h10 h7 h0 h2 h9 h3 _x15 h1 _x4
theorem c4572 (_x25 : p 4 7) (_x6 : p 0 6) (_x11 : ¬ p 1 5) (_x18 : ¬ p 2 7) (_x21 : ¬ p 3 6) (_x27 : p 5 7) (_x9 : ¬ p 1 3) (_x17 : p 2 6) (_x22 : ¬ p 3 7) (_x15 : ¬ p 2 4) (_x4 : p 0 4) : False := by
  have h0 : p 4 5 := Classical.byContradiction (fun t => c2237 h _x11 _x9 _x22 _x18 _x15 t)
  have h1 : ¬ p 5 6 := fun t => c3393 h _x25 t _x27
  have h2 : ¬ p 2 5 := fun t => c1940 h _x6 _x4 _x25 _x27 t _x17
  have h3 : p 1 2 := Classical.byContradiction (fun t => c2371 h _x11 t _x18 _x22 _x21 h1)
  have h4 : p 4 6 := Classical.byContradiction (fun t => c2121 h _x11 _x9 _x21 t _x15 h2)
  have h5 : p 1 7 := Classical.byContradiction (fun t => c2389 h t _x9 _x21 h1 h2 _x18)
  exact c2434 h h5 h3 _x17 h4 h0 _x27
theorem c4573 (_x11 : ¬ p 1 5) (_x18 : ¬ p 2 7) (_x10 : p 1 4) (_x15 : ¬ p 2 4) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 3 6 := fun t => c4571 h t _x10 _x15 _x4 _x3 _x2
  have h1 : p 5 7 := Classical.byContradiction (fun t => c4566 h t _x10 _x15 _x4 _x3 _x2)
  have h2 : ¬ p 1 3 := fun t => c4558 h t _x15 _x4 _x3 _x2
  have h3 : p 2 6 := Classical.byContradiction (fun t => c4526 h t _x15 _x4 _x3 _x2)
  have h4 : ¬ p 3 7 := fun t => c4461 h t _x15 _x4 _x3 _x2
  have h5 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h6 : p 4 5 := Classical.byContradiction (fun t => c2237 h _x11 h2 h4 _x18 _x15 t)
  have h7 : p 0 6 := Classical.byContradiction (fun t => c4529 h t _x11 _x18 h1 h0 _x10 h4 h5 _x4 _x2)
  have h8 : ¬ p 4 7 := fun t => c4572 h t h7 _x11 _x18 h0 h1 h2 h3 h4 _x15 _x4
  have h9 : p 2 5 := Classical.byContradiction (fun t => c2241 h _x11 h2 h4 h8 _x15 t)
  have h10 : ¬ p 1 7 := fun t => c868 h _x4 _x2 h9 h1 t _x10
  have h11 : ¬ p 3 4 := fun t => c1578 h h7 _x3 t h6 h9 h3
  have h12 : ¬ p 1 6 := fun t => c746 h h7 _x2 h9 h6 _x10 t
  exact c2347 h h10 h12 h0 h11 _x15 _x18
theorem c4574 (_x18 : ¬ p 2 7) (_x10 : p 1 4) (_x15 : ¬ p 2 4) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 3 6 := fun t => c4571 h t _x10 _x15 _x4 _x3 _x2
  have h1 : p 5 7 := Classical.byContradiction (fun t => c4566 h t _x10 _x15 _x4 _x3 _x2)
  have h2 : ¬ p 1 3 := fun t => c4558 h t _x15 _x4 _x3 _x2
  have h3 : p 2 6 := Classical.byContradiction (fun t => c4526 h t _x15 _x4 _x3 _x2)
  have h4 : ¬ p 3 7 := fun t => c4461 h t _x15 _x4 _x3 _x2
  have h5 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h6 : p 1 5 := Classical.byContradiction (fun t => c4573 h t _x18 _x10 _x15 _x4 _x3 _x2)
  have h7 : ¬ p 5 6 := fun t => c3592 h h6 h2 t h1
  have h8 : p 4 5 := Classical.byContradiction (fun t => c2597 h _x18 _x15 t h7 h0 h4)
  have h9 : ¬ p 1 6 := fun t => c752 h _x4 _x2 h3 t h6 h8
  have h10 : p 0 7 := Classical.byContradiction (fun t => c1421 h t h5 h7 h9 h2 h4)
  have h11 : p 2 5 := Classical.byContradiction (fun t => c2391 h h9 h2 h4 _x18 t h7)
  have h12 : p 4 6 := Classical.byContradiction (fun t => c2319 h h9 h2 h4 _x18 _x15 t)
  exact c1930 h h10 _x4 h12 h3 h11 h1
theorem c4575 (_x1 : p 0 1) (_x25 : p 4 7) (_x18 : p 2 7) (_x21 : ¬ p 3 6) (_x27 : p 5 7) (_x10 : p 1 4) (_x17 : p 2 6) (_x15 : ¬ p 2 4) (_x5 : ¬ p 0 5) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 4 5 := fun t => c812 h _x2 _x1 _x10 t _x27 _x18
  have h1 : ¬ p 2 3 := fun t => c274 h _x3 _x1 _x10 _x25 _x18 t
  have h2 : ¬ p 0 6 := fun t => c920 h t _x1 _x10 _x25 _x18 _x17
  exact c1629 h h2 _x5 h0 _x15 h1 _x21
theorem c4576 (_x25 : p 4 7) (_x10 : p 1 4) (_x15 : ¬ p 2 4) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 5 7 := Classical.byContradiction (fun t => c4566 h t _x10 _x15 _x4 _x3 _x2)
  have h1 : p 2 7 := Classical.byContradiction (fun t => c4574 h t _x10 _x15 _x4 _x3 _x2)
  have h2 : ¬ p 1 5 := fun t => c876 h _x4 _x2 h1 h0 t _x10
  have h3 : ¬ p 3 6 := fun t => c4571 h t _x10 _x15 _x4 _x3 _x2
  have h4 : p 2 6 := Classical.byContradiction (fun t => c4526 h t _x15 _x4 _x3 _x2)
  have h5 : ¬ p 3 7 := fun t => c4461 h t _x15 _x4 _x3 _x2
  have h6 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h7 : ¬ p 5 6 := fun t => c3393 h _x25 t h0
  have h8 : ¬ p 0 1 := fun t => c4575 h t _x25 h1 h3 h0 _x10 h4 _x15 h6 _x3 _x2
  have h9 : p 0 7 := Classical.byContradiction (fun t => c1373 h t h8 h2 h7 h3 h5)
  have h10 : p 1 7 := Classical.byContradiction (fun t => c1387 h h6 h8 t h5 h3 h7)
  have h11 : ¬ p 1 6 := fun t => c946 h h9 _x2 h4 t _x10 _x25
  have h12 : ¬ p 3 4 := fun t => c320 h _x3 _x2 h1 h10 _x10 t
  have h13 : ¬ p 4 6 := fun t => c950 h h9 _x2 h4 t _x10 h10
  have h14 : p 3 5 := Classical.byContradiction (fun t => c1097 h h6 h8 h11 h13 h12 t)
  exact c1252 h _x4 _x3 h14 h0 h10 _x10
theorem c4577 (_x10 : p 1 4) (_x15 : ¬ p 2 4) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 3 := fun t => c4558 h t _x15 _x4 _x3 _x2
  have h1 : p 2 6 := Classical.byContradiction (fun t => c4526 h t _x15 _x4 _x3 _x2)
  have h2 : ¬ p 3 7 := fun t => c4461 h t _x15 _x4 _x3 _x2
  have h3 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h4 : p 5 7 := Classical.byContradiction (fun t => c4566 h t _x10 _x15 _x4 _x3 _x2)
  have h5 : ¬ p 3 6 := fun t => c4571 h t _x10 _x15 _x4 _x3 _x2
  have h6 : p 2 7 := Classical.byContradiction (fun t => c4574 h t _x10 _x15 _x4 _x3 _x2)
  have h7 : ¬ p 1 5 := fun t => c876 h _x4 _x2 h6 h4 t _x10
  have h8 : ¬ p 4 7 := fun t => c4576 h t _x10 _x15 _x4 _x3 _x2
  have h9 : p 2 5 := Classical.byContradiction (fun t => c2241 h h7 h0 h2 h8 _x15 t)
  have h10 : ¬ p 1 7 := fun t => c868 h _x4 _x2 h9 h4 t _x10
  have h11 : p 0 6 := Classical.byContradiction (fun t => c1415 h t h3 h7 h10 h2 h5)
  have h12 : ¬ p 3 5 := fun t => c1856 h h11 _x3 t h4 h6 h1
  have h13 : ¬ p 4 5 := fun t => c1928 h h11 _x4 t h4 h6 h1
  have h14 : p 1 2 := Classical.byContradiction (fun t => c2181 h h7 t _x15 h8 h2 h12)
  have h15 : p 5 6 := Classical.byContradiction (fun t => c2509 h h10 h0 h5 t h13 h8)
  have h16 : p 0 1 := Classical.byContradiction (fun t => c1185 h h3 t h0 h2 h8 h13)
  exact c988 h h11 h16 h14 h6 h4 h15
theorem c4578 (_x18 : ¬ p 2 7) (_x23 : ¬ p 4 5) (_x21 : p 3 6) (_x27 : ¬ p 5 7) (_x10 : ¬ p 1 4) (_x9 : ¬ p 1 3) (_x17 : p 2 6) (_x22 : ¬ p 3 7) (_x15 : ¬ p 2 4) (_x5 : ¬ p 0 5) (_x2 : p 0 2) : False := by
  have h0 : p 0 1 := Classical.byContradiction (fun t => c807 h _x5 t _x10 _x15 _x18 _x27)
  have h1 : p 3 5 := Classical.byContradiction (fun t => c2235 h _x10 _x9 t _x27 _x18 _x15)
  have h2 : p 1 5 := Classical.byContradiction (fun t => c2237 h t _x9 _x22 _x18 _x15 _x23)
  exact c392 h _x2 h0 h2 h1 _x21 _x17
theorem c4579 (_x21 : p 3 6) (_x27 : ¬ p 5 7) (_x15 : ¬ p 2 4) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 3 := fun t => c4558 h t _x15 _x4 _x3 _x2
  have h1 : ¬ p 1 4 := fun t => c4577 h t _x15 _x4 _x3 _x2
  have h2 : ¬ p 3 7 := fun t => c4461 h t _x15 _x4 _x3 _x2
  have h3 : p 2 5 := Classical.byContradiction (fun t => c2243 h h1 h0 h2 _x27 t _x15)
  have h4 : p 2 6 := Classical.byContradiction (fun t => c4526 h t _x15 _x4 _x3 _x2)
  have h5 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h6 : ¬ p 4 5 := fun t => c1592 h _x4 _x3 _x21 h4 h3 t
  have h7 : p 0 7 := Classical.byContradiction (fun t => c1293 h t h5 h6 h1 h0 h2)
  have h8 : p 1 2 := Classical.byContradiction (fun t => c2179 h h0 t _x15 h6 _x27 h2)
  have h9 : p 2 7 := Classical.byContradiction (fun t => c4578 h t h6 _x21 _x27 h1 h0 h4 h2 _x15 h5 _x2)
  have h10 : ¬ p 4 7 := fun t => c1788 h _x4 _x3 _x21 h4 h9 t
  have h11 : ¬ p 5 6 := fun t => c1862 h h7 _x3 _x21 t h3 h9
  have h12 : ¬ p 1 6 := fun t => c654 h h7 _x3 _x21 t h8 h9
  exact c2513 h h12 h0 h2 h10 h6 h11
theorem c4580 (_x18 : ¬ p 2 7) (_x21 : ¬ p 3 6) (_x27 : ¬ p 5 7) (_x10 : ¬ p 1 4) (_x9 : ¬ p 1 3) (_x17 : p 2 6) (_x22 : ¬ p 3 7) (_x15 : ¬ p 2 4) (_x5 : ¬ p 0 5) (_x3 : p 0 3) : False := by
  have h0 : p 2 5 := Classical.byContradiction (fun t => c2243 h _x10 _x9 _x22 _x27 t _x15)
  have h1 : p 0 1 := Classical.byContradiction (fun t => c807 h _x5 t _x10 _x15 _x18 _x27)
  have h2 : p 3 5 := Classical.byContradiction (fun t => c2235 h _x10 _x9 t _x27 _x18 _x15)
  have h3 : p 1 6 := Classical.byContradiction (fun t => c2327 h t _x10 _x15 _x18 _x22 _x21)
  exact c400 h _x3 h1 h3 _x17 h0 h2
theorem c4581 (_x11 : ¬ p 1 5) (_x18 : p 2 7) (_x21 : ¬ p 3 6) (_x27 : ¬ p 5 7) (_x10 : ¬ p 1 4) (_x9 : ¬ p 1 3) (_x17 : p 2 6) (_x22 : ¬ p 3 7) (_x15 : ¬ p 2 4) (_x4 : p 0 4) (_x3 : p 0 3) : False := by
  have h0 : p 2 5 := Classical.byContradiction (fun t => c2243 h _x10 _x9 _x22 _x27 t _x15)
  have h1 : p 2 3 := Classical.byContradiction (fun t => c2247 h _x11 _x10 _x15 t _x22 _x27)
  have h2 : p 4 6 := Classical.byContradiction (fun t => c2531 h _x11 _x10 t _x21 _x22 _x27)
  have h3 : ¬ p 5 6 := fun t => c1568 h _x4 _x3 h1 h0 t h2
  have h4 : p 4 7 := Classical.byContradiction (fun t => c2511 h _x10 _x9 _x21 h3 _x27 t)
  have h5 : ¬ p 0 7 := fun t => c1778 h t _x3 h1 _x17 h2 h4
  have h6 : ¬ p 0 6 := fun t => c1780 h t _x3 h1 _x18 h4 h2
  exact c1437 h h5 h6 h3 _x11 _x9 _x22
theorem c4582 (_x25 : p 4 7) (_x11 : p 1 5) (_x18 : p 2 7) (_x21 : ¬ p 3 6) (_x16 : p 2 5) (_x27 : ¬ p 5 7) (_x10 : ¬ p 1 4) (_x22 : ¬ p 3 7) (_x15 : ¬ p 2 4) (_x5 : ¬ p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) : False := by
  have h0 : ¬ p 0 1 := fun t => c820 h _x4 t _x11 _x16 _x18 _x25
  have h1 : ¬ p 3 5 := fun t => c1704 h _x4 _x3 t _x16 _x18 _x25
  have h2 : p 1 6 := Classical.byContradiction (fun t => c1379 h _x5 h0 t _x21 _x22 _x27)
  have h3 : p 3 4 := Classical.byContradiction (fun t => c1191 h _x5 h0 _x10 t _x22 _x27)
  have h4 : p 2 3 := Classical.byContradiction (fun t => c25 h _x5 h0 _x10 _x15 t h1)
  have h5 : p 4 6 := Classical.byContradiction (fun t => c1077 h _x5 h0 _x10 t _x21 h1)
  exact c2150 h h2 _x11 _x16 h4 h3 h5
theorem c4583 (_x27 : ¬ p 5 7) (_x15 : ¬ p 2 4) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 4 := fun t => c4577 h t _x15 _x4 _x3 _x2
  have h1 : ¬ p 1 3 := fun t => c4558 h t _x15 _x4 _x3 _x2
  have h2 : p 2 6 := Classical.byContradiction (fun t => c4526 h t _x15 _x4 _x3 _x2)
  have h3 : ¬ p 3 7 := fun t => c4461 h t _x15 _x4 _x3 _x2
  have h4 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h5 : p 2 5 := Classical.byContradiction (fun t => c2243 h h0 h1 h3 _x27 t _x15)
  have h6 : ¬ p 3 6 := fun t => c4579 h t _x27 _x15 _x4 _x3 _x2
  have h7 : p 2 7 := Classical.byContradiction (fun t => c4580 h t h6 _x27 h0 h1 h2 h3 _x15 h4 _x3)
  have h8 : p 1 5 := Classical.byContradiction (fun t => c4581 h t h7 h6 _x27 h0 h1 h2 h3 _x15 _x4 _x3)
  have h9 : ¬ p 4 7 := fun t => c4582 h t h8 h7 h6 h5 _x27 h0 h3 _x15 h4 _x4 _x3
  have h10 : p 5 6 := Classical.byContradiction (fun t => c2511 h h0 h1 h6 t _x27 h9)
  have h11 : p 0 6 := Classical.byContradiction (fun t => c4051 h h6 h8 h9 h10 h7 h2 h1 h3 h0 t)
  have h12 : ¬ p 0 7 := fun t => c3774 h h7 h2 h8 h10 _x27 _x15 h3 h1 t h11 _x4
  have h13 : p 1 6 := Classical.byContradiction (fun t => c3848 h h6 t h9 h2 h8 _x27 h3 _x15 h0 h11 _x4)
  have h14 : p 4 5 := Classical.byContradiction (fun t => c1293 h h12 h4 t h0 h1 h3)
  exact c752 h _x4 _x2 h2 h13 h8 h14
theorem c4584 (_x20 : ¬ p 3 5) (_x8 : ¬ p 1 2) (_x26 : ¬ p 5 6) (_x11 : p 1 5) (_x18 : ¬ p 2 7) (_x21 : p 3 6) (_x10 : ¬ p 1 4) (_x22 : ¬ p 3 7) (_x15 : ¬ p 2 4) (_x5 : ¬ p 0 5) (_x3 : p 0 3) : False := by
  have h0 : p 4 6 := Classical.byContradiction (fun t => c2605 h _x18 _x15 t _x26 _x20 _x22)
  have h1 : p 0 1 := Classical.byContradiction (fun t => c489 h _x5 t _x8 _x18 _x22 _x20)
  have h2 : p 4 5 := Classical.byContradiction (fun t => c2199 h _x10 _x8 _x18 _x22 _x20 t)
  exact c1088 h _x3 h1 _x11 h2 h0 _x21
theorem c4585 (_x8 : ¬ p 1 2) (_x26 : ¬ p 5 6) (_x18 : ¬ p 2 7) (_x21 : p 3 6) (_x27 : p 5 7) (_x10 : ¬ p 1 4) (_x17 : p 2 6) (_x22 : ¬ p 3 7) (_x15 : ¬ p 2 4) (_x5 : ¬ p 0 5) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 1 5 := Classical.byContradiction (fun t => c4549 h t _x18 _x21 _x27 _x10 _x17 _x22 _x15 _x5 _x2)
  have h1 : p 3 5 := Classical.byContradiction (fun t => c4584 h t _x8 _x26 h0 _x18 _x21 _x10 _x22 _x15 _x5 _x3)
  have h2 : ¬ p 0 7 := fun t => c1834 h t _x2 _x17 _x21 h1 _x27
  have h3 : ¬ p 1 6 := fun t => c440 h _x3 _x2 _x17 t h0 h1
  exact c1037 h h2 _x5 _x26 h3 _x8 _x18
theorem c4586 (_x18 : ¬ p 2 7) (_x21 : p 3 6) (_x15 : ¬ p 2 4) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 5 7 := Classical.byContradiction (fun t => c4583 h t _x15 _x4 _x3 _x2)
  have h1 : ¬ p 1 4 := fun t => c4577 h t _x15 _x4 _x3 _x2
  have h2 : ¬ p 1 3 := fun t => c4558 h t _x15 _x4 _x3 _x2
  have h3 : p 2 6 := Classical.byContradiction (fun t => c4526 h t _x15 _x4 _x3 _x2)
  have h4 : ¬ p 3 7 := fun t => c4461 h t _x15 _x4 _x3 _x2
  have h5 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h6 : p 1 5 := Classical.byContradiction (fun t => c4549 h t _x18 _x21 h0 h1 h3 h4 _x15 h5 _x2)
  have h7 : ¬ p 5 6 := fun t => c3620 h _x21 _x18 _x4 h2 t h0
  have h8 : p 1 2 := Classical.byContradiction (fun t => c4585 h t h7 _x18 _x21 h0 h1 h3 h4 _x15 h5 _x3 _x2)
  have h9 : ¬ p 4 7 := fun t => c848 h _x4 _x2 h8 h6 h0 t
  have h10 : ¬ p 0 7 := fun t => c4451 h t h9 _x21 h2 _x18 h0 h3 h1 _x3 _x2
  have h11 : ¬ p 0 1 := fun t => c3532 h _x21 t h1 _x2 _x18 h3 _x3 h6 h2 h9
  have h12 : p 1 6 := Classical.byContradiction (fun t => c1493 h h10 h5 h7 t h1 h9)
  have h13 : p 4 6 := Classical.byContradiction (fun t => c1951 h h10 h5 h7 t _x15 _x18)
  have h14 : p 2 5 := Classical.byContradiction (fun t => c501 h h5 h11 h2 h4 _x18 t)
  have h15 : p 3 4 := Classical.byContradiction (fun t => c257 h h10 h11 h2 t _x15 _x18)
  have h16 : p 2 3 := Classical.byContradiction (fun t => c265 h h10 h11 h1 _x15 t h4)
  exact c2150 h h12 h6 h14 h16 h15 h13
theorem c4587 (_x11 : ¬ p 1 5) (_x26 : ¬ p 5 6) (_x25 : ¬ p 4 7) (_x21 : p 3 6) (_x27 : p 5 7) (_x10 : ¬ p 1 4) (_x9 : ¬ p 1 3) (_x17 : p 2 6) (_x22 : ¬ p 3 7) (_x15 : ¬ p 2 4) (_x5 : ¬ p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) : False := by
  have h0 : p 2 5 := Classical.byContradiction (fun t => c2241 h _x11 _x9 _x22 _x25 _x15 t)
  have h1 : ¬ p 0 7 := fun t => c4231 h _x25 t _x11 _x27 _x17 _x26 _x22 _x15 _x9 _x4
  have h2 : ¬ p 4 5 := fun t => c1592 h _x4 _x3 _x21 _x17 h0 t
  exact c1293 h h1 _x5 h2 _x10 _x9 _x22
theorem c4588 (_x16 : p 2 5) (_x21 : p 3 6) (_x27 : p 5 7) (_x10 : ¬ p 1 4) (_x9 : ¬ p 1 3) (_x17 : p 2 6) (_x22 : ¬ p 3 7) (_x5 : ¬ p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) : False := by
  have h0 : ¬ p 4 5 := fun t => c1592 h _x4 _x3 _x21 _x17 _x16 t
  have h1 : ¬ p 0 7 := fun t => c1858 h t _x3 _x21 _x17 _x16 _x27
  exact c1293 h h1 _x5 h0 _x10 _x9 _x22
theorem c4589 (_x7 : p 0 7) (_x11 : p 1 5) (_x26 : ¬ p 5 6) (_x25 : ¬ p 4 7) (_x21 : p 3 6) (_x27 : p 5 7) (_x10 : ¬ p 1 4) (_x17 : p 2 6) (_x22 : ¬ p 3 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 3 5 := fun t => c1834 h _x7 _x2 _x17 _x21 t _x27
  have h1 : ¬ p 1 6 := fun t => c1402 h _x7 _x3 _x21 t _x11 _x27
  exact c2535 h h1 _x10 _x25 _x22 h0 _x26
theorem c4590 (_x21 : p 3 6) (_x15 : ¬ p 2 4) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 5 7 := Classical.byContradiction (fun t => c4583 h t _x15 _x4 _x3 _x2)
  have h1 : ¬ p 1 4 := fun t => c4577 h t _x15 _x4 _x3 _x2
  have h2 : ¬ p 1 3 := fun t => c4558 h t _x15 _x4 _x3 _x2
  have h3 : p 2 6 := Classical.byContradiction (fun t => c4526 h t _x15 _x4 _x3 _x2)
  have h4 : ¬ p 3 7 := fun t => c4461 h t _x15 _x4 _x3 _x2
  have h5 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h6 : p 2 7 := Classical.byContradiction (fun t => c4586 h t _x21 _x15 _x4 _x3 _x2)
  have h7 : ¬ p 4 7 := fun t => c1788 h _x4 _x3 _x21 h3 h6 t
  have h8 : ¬ p 5 6 := fun t => c1848 h _x3 _x2 h6 h0 t _x21
  have h9 : p 1 5 := Classical.byContradiction (fun t => c4587 h t h8 h7 _x21 h0 h1 h2 h3 h4 _x15 h5 _x4 _x3)
  have h10 : ¬ p 2 5 := fun t => c4588 h t _x21 h0 h1 h2 h3 h4 h5 _x4 _x3
  have h11 : ¬ p 0 7 := fun t => c4589 h t h9 h8 h7 _x21 h0 h1 h3 h4 _x3 _x2
  have h12 : p 1 6 := Classical.byContradiction (fun t => c1493 h h11 h5 h8 t h1 h7)
  have h13 : p 1 7 := Classical.byContradiction (fun t => c907 h h11 h5 h10 _x15 h1 t)
  exact c642 h _x3 _x2 h6 h13 h12 _x21
theorem c4591 (_x11 : ¬ p 1 5) (_x18 : ¬ p 2 7) (_x21 : ¬ p 3 6) (_x27 : p 5 7) (_x10 : ¬ p 1 4) (_x9 : ¬ p 1 3) (_x17 : p 2 6) (_x22 : ¬ p 3 7) (_x15 : ¬ p 2 4) (_x5 : ¬ p 0 5) (_x4 : p 0 4) (_x2 : p 0 2) : False := by
  have h0 : p 4 5 := Classical.byContradiction (fun t => c2237 h _x11 _x9 _x22 _x18 _x15 t)
  have h1 : p 0 7 := Classical.byContradiction (fun t => c903 h t _x5 _x11 _x10 _x15 _x18)
  have h2 : ¬ p 4 6 := fun t => c1906 h h1 _x2 _x17 t h0 _x27
  have h3 : p 1 2 := Classical.byContradiction (fun t => c2299 h _x10 t _x18 _x22 _x21 h2)
  have h4 : p 1 7 := Classical.byContradiction (fun t => c2317 h t _x9 _x21 h2 _x15 _x18)
  have h5 : p 2 5 := Classical.byContradiction (fun t => c2121 h _x11 _x9 _x21 h2 _x15 t)
  exact c896 h h1 _x4 h0 h5 h3 h4
theorem c4592 (_x18 : ¬ p 2 7) (_x21 : ¬ p 3 6) (_x27 : p 5 7) (_x10 : ¬ p 1 4) (_x9 : ¬ p 1 3) (_x17 : p 2 6) (_x22 : ¬ p 3 7) (_x15 : ¬ p 2 4) (_x5 : ¬ p 0 5) (_x4 : p 0 4) (_x2 : p 0 2) : False := by
  have h0 : p 1 6 := Classical.byContradiction (fun t => c2327 h t _x10 _x15 _x18 _x22 _x21)
  have h1 : p 1 5 := Classical.byContradiction (fun t => c4591 h t _x18 _x21 _x27 _x10 _x9 _x17 _x22 _x15 _x5 _x4 _x2)
  have h2 : ¬ p 5 6 := fun t => c3592 h h1 _x9 t _x27
  have h3 : ¬ p 4 5 := fun t => c752 h _x4 _x2 _x17 h0 h1 t
  exact c2597 h _x18 _x15 h3 h2 _x21 _x22
theorem c4593 (_x26 : ¬ p 5 6) (_x11 : ¬ p 1 5) (_x21 : ¬ p 3 6) (_x27 : p 5 7) (_x10 : ¬ p 1 4) (_x9 : ¬ p 1 3) (_x22 : ¬ p 3 7) (_x15 : ¬ p 2 4) (_x4 : p 0 4) (_x3 : p 0 3) : False := by
  have h0 : p 2 5 := Classical.byContradiction (fun t => c2123 h _x10 _x9 _x21 _x26 t _x15)
  exact c4042 h _x11 h0 _x26 _x21 _x27 _x15 _x22 _x10 _x4 _x3
theorem c4594 (_x26 : p 5 6) (_x15 : ¬ p 2 4) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h1 : ¬ p 3 7 := fun t => c4461 h t _x15 _x4 _x3 _x2
  have h2 : p 2 6 := Classical.byContradiction (fun t => c4526 h t _x15 _x4 _x3 _x2)
  have h3 : ¬ p 1 3 := fun t => c4558 h t _x15 _x4 _x3 _x2
  have h4 : ¬ p 1 4 := fun t => c4577 h t _x15 _x4 _x3 _x2
  have h5 : p 5 7 := Classical.byContradiction (fun t => c4583 h t _x15 _x4 _x3 _x2)
  have h6 : ¬ p 3 6 := fun t => c4590 h t _x15 _x4 _x3 _x2
  have h7 : p 2 7 := Classical.byContradiction (fun t => c4592 h t h6 h5 h4 h3 h2 h1 _x15 h0 _x4 _x2)
  have h8 : ¬ p 4 6 := fun t => c1920 h _x4 _x2 h7 h5 _x26 t
  have h9 : ¬ p 0 7 := fun t => c4041 h _x26 t h6 h7 h5 h2 h3 h1 _x4 _x3 _x2
  have h10 : p 0 6 := Classical.byContradiction (fun t => c1365 h h9 t h8 h4 h3 h1)
  exact c3842 h h2 h5 h1 _x15 h4 _x26 h9 h10 _x4 _x3 _x2
theorem c4595 (_x25 : p 4 7) (_x11 : p 1 5) (_x16 : p 2 5) (_x18 : p 2 7) (_x27 : p 5 7) (_x10 : ¬ p 1 4) (_x15 : ¬ p 2 4) (_x5 : ¬ p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) : False := by
  have h0 : ¬ p 2 3 := fun t => c1688 h _x4 _x3 t _x16 _x27 _x25
  have h1 : ¬ p 0 1 := fun t => c820 h _x4 t _x11 _x16 _x18 _x25
  have h2 : ¬ p 3 5 := fun t => c1704 h _x4 _x3 t _x16 _x18 _x25
  exact c25 h _x5 h1 _x10 _x15 h0 h2
theorem c4596 (_x7 : p 0 7) (_x25 : ¬ p 4 7) (_x11 : p 1 5) (_x26 : ¬ p 5 6) (_x18 : p 2 7) (_x21 : ¬ p 3 6) (_x27 : p 5 7) (_x10 : ¬ p 1 4) (_x17 : p 2 6) (_x22 : ¬ p 3 7) (_x15 : ¬ p 2 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 6 := fun t => c1018 h _x7 _x2 _x17 t _x11 _x27
  have h1 : p 3 5 := Classical.byContradiction (fun t => c2535 h h0 _x10 _x25 _x22 t _x26)
  have h2 : p 1 2 := Classical.byContradiction (fun t => c2287 h h0 t _x15 _x25 _x22 _x21)
  exact c582 h _x7 _x3 h1 _x11 h2 _x18
theorem c4597 (_x15 : ¬ p 2 4) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h1 : ¬ p 3 7 := fun t => c4461 h t _x15 _x4 _x3 _x2
  have h2 : p 2 6 := Classical.byContradiction (fun t => c4526 h t _x15 _x4 _x3 _x2)
  have h3 : ¬ p 1 3 := fun t => c4558 h t _x15 _x4 _x3 _x2
  have h4 : ¬ p 1 4 := fun t => c4577 h t _x15 _x4 _x3 _x2
  have h5 : p 5 7 := Classical.byContradiction (fun t => c4583 h t _x15 _x4 _x3 _x2)
  have h6 : ¬ p 3 6 := fun t => c4590 h t _x15 _x4 _x3 _x2
  have h7 : p 2 7 := Classical.byContradiction (fun t => c4592 h t h6 h5 h4 h3 h2 h1 _x15 h0 _x4 _x2)
  have h8 : ¬ p 5 6 := fun t => c4594 h t _x15 _x4 _x3 _x2
  have h9 : p 2 5 := Classical.byContradiction (fun t => c2123 h h4 h3 h6 h8 t _x15)
  have h10 : p 1 5 := Classical.byContradiction (fun t => c4593 h h8 t h6 h5 h4 h3 h1 _x15 _x4 _x3)
  have h11 : ¬ p 4 7 := fun t => c4595 h t h10 h9 h7 h5 h4 _x15 h0 _x4 _x3
  have h12 : ¬ p 0 7 := fun t => c4596 h t h11 h10 h8 h7 h6 h5 h4 h2 h1 _x15 _x3 _x2
  have h13 : p 0 6 := Classical.byContradiction (fun t => c1361 h h12 t h6 h3 h4 h11)
  have h14 : p 3 5 := Classical.byContradiction (fun t => c1289 h h12 h0 t h3 h4 h11)
  exact c1856 h h13 _x3 h14 h5 h7 h2
theorem c4598 (_x9 : p 1 3) (_x22 : p 3 7) (_x21 : p 3 6) (_x10 : p 1 4) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 4 := Classical.byContradiction (fun t => c4597 h t _x4 _x3 _x2)
  have h1 : ¬ p 1 7 := fun t => c312 h _x3 _x2 h0 _x10 t _x22
  have h2 : ¬ p 1 6 := fun t => c192 h _x3 _x2 h0 _x10 t _x21
  have h3 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h4 : ¬ p 2 7 := fun t => c322 h _x4 _x2 t _x22 _x9 _x10
  have h5 : ¬ p 2 6 := fun t => c202 h _x4 _x2 t _x21 _x9 _x10
  have h6 : ¬ p 0 6 := fun t => c190 h t _x2 h0 _x10 _x9 _x21
  have h7 : p 1 5 := Classical.byContradiction (fun t => c1031 h h6 h3 t h1 h4 h5)
  have h8 : p 2 5 := Classical.byContradiction (fun t => c1035 h h6 h3 t h4 h1 h2)
  exact c92 h _x4 _x3 _x9 h7 h8 h0
theorem c4599 (_x18 : ¬ p 2 7) (_x17 : ¬ p 2 6) (_x22 : p 3 7) (_x21 : p 3 6) (_x27 : ¬ p 5 7) (_x10 : p 1 4) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 3 := fun t => c4598 h t _x22 _x21 _x10 _x4 _x3 _x2
  have h1 : p 2 4 := Classical.byContradiction (fun t => c4597 h t _x4 _x3 _x2)
  have h2 : ¬ p 1 7 := fun t => c312 h _x3 _x2 h1 _x10 t _x22
  have h3 : ¬ p 1 6 := fun t => c192 h _x3 _x2 h1 _x10 t _x21
  have h4 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h5 : p 3 5 := Classical.byContradiction (fun t => c2383 h h3 h0 t _x27 _x18 _x17)
  have h6 : p 0 1 := Classical.byContradiction (fun t => c995 h h4 t h3 _x17 _x18 _x27)
  have h7 : ¬ p 1 5 := fun t => c72 h _x3 _x2 h1 _x10 t h5
  have h8 : ¬ p 2 5 := fun t => c28 h _x3 h6 _x10 h1 t h5
  have h9 : p 0 7 := Classical.byContradiction (fun t => c1029 h t h4 h7 h3 _x17 _x18)
  have h10 : p 0 6 := Classical.byContradiction (fun t => c1031 h t h4 h7 h2 _x18 _x17)
  have h11 : ¬ p 4 6 := fun t => c1758 h h9 _x2 h1 t _x21 _x22
  have h12 : ¬ p 4 7 := fun t => c1760 h h10 _x2 h1 t _x22 _x21
  exact c2471 h h3 h7 h8 _x18 h12 h11
theorem c4600 (_x17 : ¬ p 2 6) (_x22 : p 3 7) (_x21 : p 3 6) (_x27 : ¬ p 5 7) (_x10 : p 1 4) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 4 := Classical.byContradiction (fun t => c4597 h t _x4 _x3 _x2)
  have h1 : ¬ p 1 7 := fun t => c312 h _x3 _x2 h0 _x10 t _x22
  have h2 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h3 : p 2 7 := Classical.byContradiction (fun t => c4599 h t _x17 _x22 _x21 _x27 _x10 _x4 _x3 _x2)
  have h4 : ¬ p 0 6 := fun t => c1800 h t _x4 h0 h3 _x22 _x21
  have h5 : ¬ p 1 2 := fun t => c348 h _x4 _x3 _x22 h3 t _x10
  exact c1041 h h4 h2 _x27 h1 h5 _x17
theorem c4601 (_x22 : p 3 7) (_x21 : p 3 6) (_x27 : ¬ p 5 7) (_x10 : p 1 4) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 4 := Classical.byContradiction (fun t => c4597 h t _x4 _x3 _x2)
  have h1 : ¬ p 1 6 := fun t => c192 h _x3 _x2 h0 _x10 t _x21
  have h2 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h3 : ¬ p 1 3 := fun t => c4598 h t _x22 _x21 _x10 _x4 _x3 _x2
  have h4 : p 2 6 := Classical.byContradiction (fun t => c4600 h t _x22 _x21 _x27 _x10 _x4 _x3 _x2)
  have h5 : ¬ p 1 2 := fun t => c228 h _x4 _x3 _x21 h4 t _x10
  have h6 : ¬ p 0 1 := fun t => c148 h _x3 t _x10 h0 h4 _x21
  have h7 : ¬ p 0 7 := fun t => c1798 h t _x4 h0 h4 _x21 _x22
  have h8 : ¬ p 4 7 := fun t => c1764 h _x4 _x2 h4 _x21 _x22 t
  have h9 : p 4 6 := Classical.byContradiction (fun t => c1451 h h2 h6 h1 t h8 _x27)
  have h10 : ¬ p 2 7 := fun t => c1794 h _x4 _x3 _x22 t h4 h9
  have h11 : p 5 6 := Classical.byContradiction (fun t => c1037 h h7 h2 t h1 h5 h10)
  have h12 : p 2 3 := Classical.byContradiction (fun t => c495 h h2 h6 h3 t h10 _x27)
  have h13 : p 4 5 := Classical.byContradiction (fun t => c801 h h2 h6 h5 h10 h8 t)
  exact c1524 h _x4 _x2 h12 _x21 h11 h13
theorem c4602 (_x9 : p 1 3) (_x18 : ¬ p 2 7) (_x17 : ¬ p 2 6) (_x22 : ¬ p 3 7) (_x12 : ¬ p 1 6) (_x21 : p 3 6) (_x27 : ¬ p 5 7) (_x10 : p 1 4) (_x15 : p 2 4) (_x5 : ¬ p 0 5) (_x4 : p 0 4) (_x2 : p 0 2) : False := by
  have h0 : p 0 1 := Classical.byContradiction (fun t => c995 h _x5 t _x12 _x17 _x18 _x27)
  have h1 : ¬ p 0 6 := fun t => c190 h t _x2 _x15 _x10 _x9 _x21
  have h2 : ¬ p 4 6 := fun t => c144 h _x2 h0 _x9 _x21 t _x15
  have h3 : ¬ p 1 5 := fun t => c4466 h h1 t _x10 _x18 _x27 _x17 _x22 _x5 _x4 _x2
  have h4 : p 3 4 := Classical.byContradiction (fun t => c2025 h h1 _x5 _x27 _x22 t h2)
  have h5 : p 0 7 := Classical.byContradiction (fun t => c1029 h t _x5 h3 _x12 _x17 _x18)
  have h6 : p 1 7 := Classical.byContradiction (fun t => c1031 h h1 _x5 h3 t _x18 _x17)
  exact c314 h h5 _x2 _x15 h4 _x9 h6
theorem c4603 (_x18 : ¬ p 2 7) (_x17 : ¬ p 2 6) (_x2 : p 0 2) (_x22 : ¬ p 3 7) (_x12 : ¬ p 1 6) (_x21 : p 3 6) (_x27 : ¬ p 5 7) (_x10 : p 1 4) (_x15 : p 2 4) (_x5 : ¬ p 0 5) (_x4 : p 0 4) : False := by
  have h0 : ¬ p 1 3 := fun t => c4602 h t _x18 _x17 _x22 _x12 _x21 _x27 _x10 _x15 _x5 _x4 _x2
  have h1 : p 0 6 := Classical.byContradiction (fun t => c1427 h t _x5 _x27 _x22 h0 _x12)
  have h2 : p 2 5 := Classical.byContradiction (fun t => c2395 h _x12 h0 _x22 _x27 t _x17)
  have h3 : p 3 5 := Classical.byContradiction (fun t => c2383 h _x12 h0 t _x27 _x18 _x17)
  exact c1602 h h1 _x4 _x15 h2 h3 _x21
theorem c4604 (_x9 : p 1 3) (_x17 : ¬ p 2 6) (_x21 : p 3 6) (_x27 : ¬ p 5 7) (_x10 : p 1 4) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h1 : p 2 4 := Classical.byContradiction (fun t => c4597 h t _x4 _x3 _x2)
  have h2 : ¬ p 1 6 := fun t => c192 h _x3 _x2 h1 _x10 t _x21
  have h3 : ¬ p 3 7 := fun t => c4601 h t _x21 _x27 _x10 _x4 _x3 _x2
  have h4 : p 2 7 := Classical.byContradiction (fun t => c4603 h t _x17 _x2 h3 h2 _x21 _x27 _x10 h1 h0 _x4)
  have h5 : ¬ p 0 6 := fun t => c190 h t _x2 h1 _x10 _x9 _x21
  have h6 : ¬ p 0 7 := fun t => c330 h t _x3 _x9 _x10 h1 h4
  have h7 : ¬ p 1 7 := fun t => c332 h _x4 _x3 _x9 t h4 h1
  have h8 : p 1 2 := Classical.byContradiction (fun t => c1041 h h5 h0 _x27 h7 t _x17)
  have h9 : p 2 5 := Classical.byContradiction (fun t => c1033 h h6 h0 t _x17 h2 h7)
  have h10 : p 3 5 := Classical.byContradiction (fun t => c1419 h h5 h0 t h3 h7 h2)
  exact c108 h _x4 _x3 h10 h9 h8 _x10
theorem c4605 (_x17 : ¬ p 2 6) (_x21 : p 3 6) (_x27 : ¬ p 5 7) (_x10 : p 1 4) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 3 7 := fun t => c4601 h t _x21 _x27 _x10 _x4 _x3 _x2
  have h1 : p 2 4 := Classical.byContradiction (fun t => c4597 h t _x4 _x3 _x2)
  have h2 : ¬ p 1 6 := fun t => c192 h _x3 _x2 h1 _x10 t _x21
  have h3 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h4 : p 2 7 := Classical.byContradiction (fun t => c4603 h t _x17 _x2 h0 h2 _x21 _x27 _x10 h1 h3 _x4)
  have h5 : ¬ p 1 3 := fun t => c4604 h t _x17 _x21 _x27 _x10 _x4 _x3 _x2
  have h6 : p 0 6 := Classical.byContradiction (fun t => c1427 h t h3 _x27 h0 h5 h2)
  have h7 : p 2 5 := Classical.byContradiction (fun t => c2395 h h2 h5 h0 _x27 t _x17)
  have h8 : ¬ p 5 6 := fun t => c1596 h _x4 _x3 _x21 t h7 h1
  have h9 : p 1 2 := Classical.byContradiction (fun t => c2367 h h5 t _x17 h8 _x27 h0)
  have h10 : p 0 7 := Classical.byContradiction (fun t => c1421 h t h3 h8 h2 h5 h0)
  have h11 : ¬ p 2 3 := fun t => c230 h h6 _x4 _x10 h9 t _x21
  have h12 : ¬ p 1 5 := fun t => c882 h h10 _x4 _x10 t h7 h4
  exact c2411 h h2 h12 _x27 h0 h11 _x17
theorem c4606 (_x18 : ¬ p 2 7) (_x6 : p 0 6) (_x1 : ¬ p 0 1) (_x8 : ¬ p 1 2) (_x9 : ¬ p 1 3) (_x22 : ¬ p 3 7) (_x21 : p 3 6) (_x15 : p 2 4) (_x5 : ¬ p 0 5) (_x4 : p 0 4) : False := by
  have h0 : p 2 5 := Classical.byContradiction (fun t => c501 h _x5 _x1 _x9 _x22 _x18 t)
  have h1 : p 3 5 := Classical.byContradiction (fun t => c489 h _x5 _x1 _x8 _x18 _x22 t)
  exact c1602 h _x6 _x4 _x15 h0 h1 _x21
theorem c4607 (_x21 : p 3 6) (_x27 : ¬ p 5 7) (_x10 : p 1 4) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 4 := Classical.byContradiction (fun t => c4597 h t _x4 _x3 _x2)
  have h1 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h2 : ¬ p 1 6 := fun t => c192 h _x3 _x2 h0 _x10 t _x21
  have h3 : ¬ p 3 7 := fun t => c4601 h t _x21 _x27 _x10 _x4 _x3 _x2
  have h4 : p 2 6 := Classical.byContradiction (fun t => c4605 h t _x21 _x27 _x10 _x4 _x3 _x2)
  have h5 : ¬ p 1 3 := fun t => c202 h _x4 _x2 h4 _x21 t _x10
  have h6 : ¬ p 1 2 := fun t => c228 h _x4 _x3 _x21 h4 t _x10
  have h7 : ¬ p 0 1 := fun t => c148 h _x3 t _x10 h0 h4 _x21
  have h8 : p 0 6 := Classical.byContradiction (fun t => c1427 h t h1 _x27 h3 h5 h2)
  have h9 : p 2 7 := Classical.byContradiction (fun t => c4606 h t h8 h7 h6 h5 h3 _x21 h0 h1 _x4)
  have h10 : ¬ p 4 7 := fun t => c1788 h _x4 _x3 _x21 h4 h9 t
  have h11 : p 4 5 := Classical.byContradiction (fun t => c1185 h h1 h7 h5 h3 h10 t)
  have h12 : p 3 4 := Classical.byContradiction (fun t => c1179 h h1 h7 h5 t h10 _x27)
  have h13 : ¬ p 5 6 := fun t => c1532 h _x3 _x2 h0 h11 t _x21
  have h14 : ¬ p 0 7 := fun t => c1820 h t h8 _x21 h12 h0 h9
  exact c1421 h h14 h1 h13 h2 h5 h3
theorem c4608 (_x7 : ¬ p 0 7) (_x18 : ¬ p 2 7) (_x17 : ¬ p 2 6) (_x13 : ¬ p 1 7) (_x21 : ¬ p 3 6) (_x10 : p 1 4) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 4 := Classical.byContradiction (fun t => c4597 h t _x4 _x3 _x2)
  have h1 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h2 : p 3 5 := Classical.byContradiction (fun t => c1873 h _x7 h1 t _x21 _x17 _x18)
  have h3 : ¬ p 1 5 := fun t => c72 h _x3 _x2 h0 _x10 t h2
  have h4 : p 1 6 := Classical.byContradiction (fun t => c1029 h _x7 h1 h3 t _x17 _x18)
  have h5 : p 0 6 := Classical.byContradiction (fun t => c1031 h t h1 h3 _x13 _x18 _x17)
  have h6 : p 5 6 := Classical.byContradiction (fun t => c4008 h h4 _x13 _x18 h3 h0 _x10 t h5 _x3 _x2)
  exact c1132 h _x4 _x3 h2 h6 h4 _x10
theorem c4609 (_x18 : ¬ p 2 7) (_x17 : ¬ p 2 6) (_x22 : p 3 7) (_x27 : ¬ p 5 7) (_x10 : p 1 4) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 4 := Classical.byContradiction (fun t => c4597 h t _x4 _x3 _x2)
  have h1 : ¬ p 1 7 := fun t => c312 h _x3 _x2 h0 _x10 t _x22
  have h2 : ¬ p 3 6 := fun t => c4607 h t _x27 _x10 _x4 _x3 _x2
  have h3 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h4 : p 0 7 := Classical.byContradiction (fun t => c4608 h t _x18 _x17 h1 h2 _x10 _x4 _x3 _x2)
  have h5 : ¬ p 1 3 := fun t => c310 h h4 _x2 h0 _x10 t _x22
  have h6 : p 0 6 := Classical.byContradiction (fun t => c1425 h t h3 _x27 h1 h5 h2)
  have h7 : p 2 5 := Classical.byContradiction (fun t => c2385 h h1 h5 h2 _x17 t _x27)
  have h8 : p 1 5 := Classical.byContradiction (fun t => c2387 h t h5 h2 _x17 _x18 _x27)
  have h9 : ¬ p 1 6 := fun t => c770 h h6 _x4 h0 h7 h8 t
  have h10 : ¬ p 3 5 := fun t => c1722 h h4 _x4 h0 h7 t _x22
  exact c2383 h h9 h5 h10 _x27 _x18 _x17
theorem c4610 (_x17 : ¬ p 2 6) (_x22 : p 3 7) (_x27 : ¬ p 5 7) (_x10 : p 1 4) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 4 := Classical.byContradiction (fun t => c4597 h t _x4 _x3 _x2)
  have h1 : ¬ p 1 7 := fun t => c312 h _x3 _x2 h0 _x10 t _x22
  have h2 : ¬ p 3 6 := fun t => c4607 h t _x27 _x10 _x4 _x3 _x2
  have h3 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h4 : p 2 7 := Classical.byContradiction (fun t => c4609 h t _x17 _x22 _x27 _x10 _x4 _x3 _x2)
  have h5 : ¬ p 0 1 := fun t => c268 h _x3 t _x10 h0 h4 _x22
  have h6 : ¬ p 1 3 := fun t => c322 h _x4 _x2 h4 _x22 t _x10
  have h7 : ¬ p 1 2 := fun t => c348 h _x4 _x3 _x22 h4 t _x10
  have h8 : p 2 5 := Classical.byContradiction (fun t => c381 h h3 h5 h6 h2 _x17 t)
  have h9 : p 0 6 := Classical.byContradiction (fun t => c1425 h t h3 _x27 h1 h6 h2)
  have h10 : ¬ p 4 5 := fun t => c1712 h _x4 _x3 _x22 h4 h8 t
  have h11 : ¬ p 4 6 := fun t => c1792 h h9 _x3 _x22 h4 h0 t
  exact c2433 h h1 h7 _x17 h11 h10 _x27
theorem c4611 (_x9 : p 1 3) (_x18 : ¬ p 2 7) (_x17 : p 2 6) (_x22 : p 3 7) (_x10 : p 1 4) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 4 := Classical.byContradiction (fun t => c4597 h t _x4 _x3 _x2)
  have h1 : ¬ p 1 7 := fun t => c312 h _x3 _x2 h0 _x10 t _x22
  have h2 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h3 : ¬ p 4 6 := fun t => c204 h _x3 _x2 _x17 t _x10 _x9
  have h4 : ¬ p 0 7 := fun t => c310 h t _x2 h0 _x10 _x9 _x22
  have h5 : ¬ p 1 6 := fun t => c212 h _x4 _x3 _x9 t _x17 h0
  have h6 : ¬ p 0 6 := fun t => c210 h t _x3 _x9 _x10 h0 _x17
  have h7 : p 4 5 := Classical.byContradiction (fun t => c1489 h h4 h2 t h3 h5 h1)
  have h8 : p 2 5 := Classical.byContradiction (fun t => c1035 h h6 h2 t _x18 h1 h5)
  exact c84 h _x3 _x2 h8 h7 _x10 _x9
theorem c4612 (_x16 : p 2 5) (_x12 : ¬ p 1 6) (_x25 : ¬ p 4 7) (_x9 : ¬ p 1 3) (_x18 : ¬ p 2 7) (_x17 : p 2 6) (_x13 : ¬ p 1 7) (_x22 : p 3 7) (_x21 : ¬ p 3 6) (_x27 : ¬ p 5 7) (_x10 : p 1 4) (_x5 : ¬ p 0 5) (_x4 : p 0 4) : False := by
  have h0 : p 0 6 := Classical.byContradiction (fun t => c1425 h t _x5 _x27 _x13 _x9 _x21)
  have h1 : ¬ p 1 5 := fun t => c762 h h0 _x4 _x10 t _x16 _x17
  have h2 : p 2 3 := Classical.byContradiction (fun t => c2409 h _x12 h1 _x27 _x18 t _x21)
  have h3 : p 4 6 := Classical.byContradiction (fun t => c2507 h h1 _x9 _x21 t _x25 _x27)
  have h4 : p 3 4 := Classical.byContradiction (fun t => c2555 h _x12 h1 _x27 _x25 t _x21)
  have h5 : ¬ p 0 7 := fun t => c1806 h t _x4 h3 _x17 h2 _x22
  have h6 : ¬ p 5 6 := fun t => c1606 h h0 _x4 h4 h2 _x16 t
  exact c1423 h h5 _x5 h6 _x21 _x9 _x13
theorem c4613 (_x12 : ¬ p 1 6) (_x25 : ¬ p 4 7) (_x9 : ¬ p 1 3) (_x18 : ¬ p 2 7) (_x17 : p 2 6) (_x13 : ¬ p 1 7) (_x22 : p 3 7) (_x21 : ¬ p 3 6) (_x27 : ¬ p 5 7) (_x10 : p 1 4) (_x15 : p 2 4) (_x5 : ¬ p 0 5) (_x4 : p 0 4) : False := by
  have h0 : p 0 6 := Classical.byContradiction (fun t => c1425 h t _x5 _x27 _x13 _x9 _x21)
  have h1 : ¬ p 2 5 := fun t => c4612 h t _x12 _x25 _x9 _x18 _x17 _x13 _x22 _x21 _x27 _x10 _x5 _x4
  have h2 : p 5 6 := Classical.byContradiction (fun t => c2389 h _x13 _x9 _x21 t h1 _x18)
  have h3 : p 2 3 := Classical.byContradiction (fun t => c2417 h _x13 _x12 _x21 t h1 _x27)
  have h4 : p 3 5 := Classical.byContradiction (fun t => c2419 h _x13 _x12 _x21 t h1 _x18)
  exact c1598 h h0 _x4 _x15 h3 h4 h2
theorem c4614 (_x16 : p 2 5) (_x1 : p 0 1) (_x19 : ¬ p 3 4) (_x12 : p 1 6) (_x25 : ¬ p 4 7) (_x6 : p 0 6) (_x17 : p 2 6) (_x13 : ¬ p 1 7) (_x21 : ¬ p 3 6) (_x10 : p 1 4) (_x15 : p 2 4) (_x4 : p 0 4) : False := by
  have h0 : ¬ p 5 6 := fun t => c718 h _x4 _x1 _x12 t _x16 _x15
  have h1 : ¬ p 1 5 := fun t => c762 h _x6 _x4 _x10 t _x16 _x17
  exact c2549 h _x13 h1 h0 _x21 _x19 _x25
theorem c4615 (_x18 : ¬ p 2 7) (_x22 : p 3 7) (_x27 : ¬ p 5 7) (_x10 : p 1 4) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 6 := Classical.byContradiction (fun t => c4610 h t _x22 _x27 _x10 _x4 _x3 _x2)
  have h1 : p 2 4 := Classical.byContradiction (fun t => c4597 h t _x4 _x3 _x2)
  have h2 : ¬ p 1 7 := fun t => c312 h _x3 _x2 h1 _x10 t _x22
  have h3 : ¬ p 3 6 := fun t => c4607 h t _x27 _x10 _x4 _x3 _x2
  have h4 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h5 : ¬ p 1 3 := fun t => c4611 h t _x18 h0 _x22 _x10 _x4 _x3 _x2
  have h6 : p 0 6 := Classical.byContradiction (fun t => c1425 h t h4 _x27 h2 h5 h3)
  have h7 : ¬ p 4 7 := fun t => c1796 h h6 _x3 _x22 t h1 h0
  have h8 : p 1 6 := Classical.byContradiction (fun t => c4613 h t h7 h5 _x18 h0 h2 _x22 h3 _x27 _x10 h1 h4 _x4)
  have h9 : ¬ p 3 4 := fun t => c200 h _x3 _x2 h0 h8 _x10 t
  have h10 : ¬ p 2 3 := fun t => c218 h h6 _x3 t h1 _x10 h8
  have h11 : p 0 1 := Classical.byContradiction (fun t => c1179 h h4 t h5 h9 h7 _x27)
  have h12 : ¬ p 2 5 := fun t => c4614 h t h11 h9 h8 h7 h6 h0 h2 h3 _x10 h1 _x4
  have h13 : p 5 6 := Classical.byContradiction (fun t => c2389 h h2 h5 h3 t h12 _x18)
  have h14 : p 1 5 := Classical.byContradiction (fun t => c2269 h h2 t h12 h10 h9 h7)
  exact c756 h _x4 _x2 h0 h13 h14 _x10
theorem c4616 (_x22 : p 3 7) (_x27 : ¬ p 5 7) (_x10 : p 1 4) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 3 6 := fun t => c4607 h t _x27 _x10 _x4 _x3 _x2
  have h1 : p 2 4 := Classical.byContradiction (fun t => c4597 h t _x4 _x3 _x2)
  have h2 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h3 : ¬ p 1 7 := fun t => c312 h _x3 _x2 h1 _x10 t _x22
  have h4 : p 2 6 := Classical.byContradiction (fun t => c4610 h t _x22 _x27 _x10 _x4 _x3 _x2)
  have h5 : p 2 7 := Classical.byContradiction (fun t => c4615 h t _x22 _x27 _x10 _x4 _x3 _x2)
  have h6 : ¬ p 0 1 := fun t => c268 h _x3 t _x10 h1 h5 _x22
  have h7 : ¬ p 4 6 := fun t => c1794 h _x4 _x3 _x22 h5 h4 t
  have h8 : ¬ p 1 3 := fun t => c322 h _x4 _x2 h5 _x22 t _x10
  have h9 : ¬ p 1 2 := fun t => c348 h _x4 _x3 _x22 h5 t _x10
  have h10 : p 4 5 := Classical.byContradiction (fun t => c1065 h h2 h6 h8 h0 h7 t)
  have h11 : p 0 6 := Classical.byContradiction (fun t => c1425 h t h2 _x27 h3 h8 h0)
  have h12 : ¬ p 3 5 := fun t => c1586 h h11 _x3 t h10 h1 h4
  have h13 : ¬ p 2 5 := fun t => c1712 h _x4 _x3 _x22 h5 t h10
  have h14 : ¬ p 4 7 := fun t => c1796 h h11 _x3 _x22 t h1 h4
  have h15 : ¬ p 3 4 := fun t => c1804 h h11 _x4 t _x22 h5 h4
  exact c2185 h h3 h9 h13 h12 h15 h14
theorem c4617 (_x16 : p 2 5) (_x9 : p 1 3) (_x18 : ¬ p 2 7) (_x17 : ¬ p 2 6) (_x27 : ¬ p 5 7) (_x10 : p 1 4) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h1 : ¬ p 3 7 := fun t => c4616 h t _x27 _x10 _x4 _x3 _x2
  have h2 : ¬ p 3 6 := fun t => c4607 h t _x27 _x10 _x4 _x3 _x2
  have h3 : p 0 6 := Classical.byContradiction (fun t => c4503 h _x18 t h2 _x10 _x9 _x17 h1 h0 _x4 _x2)
  have h4 : p 2 4 := Classical.byContradiction (fun t => c4597 h t _x4 _x3 _x2)
  have h5 : ¬ p 1 5 := fun t => c92 h _x4 _x3 _x9 t _x16 h4
  have h6 : ¬ p 4 5 := fun t => c84 h _x3 _x2 _x16 t _x10 _x9
  have h7 : ¬ p 3 5 := fun t => c82 h _x4 _x2 _x16 t _x9 _x10
  have h8 : p 1 2 := Classical.byContradiction (fun t => c2363 h h5 t _x17 h2 h1 _x27)
  have h9 : p 3 4 := Classical.byContradiction (fun t => c2629 h _x18 _x17 h2 t h6 _x27)
  have h10 : p 1 6 := Classical.byContradiction (fun t => c2403 h t h5 h7 h1 _x18 _x17)
  exact c224 h h3 _x3 h9 h4 h8 h10
theorem c4618 (_x12 : ¬ p 1 6) (_x16 : ¬ p 2 5) (_x6 : p 0 6) (_x9 : p 1 3) (_x18 : ¬ p 2 7) (_x22 : ¬ p 3 7) (_x21 : ¬ p 3 6) (_x27 : ¬ p 5 7) (_x15 : p 2 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 1 2 := Classical.byContradiction (fun t => c2359 h _x12 t _x16 _x27 _x22 _x21)
  have h1 : p 1 5 := Classical.byContradiction (fun t => c2399 h _x12 t _x16 _x18 _x22 _x21)
  have h2 : ¬ p 4 6 := fun t => c206 h _x6 _x3 _x9 h0 _x15 t
  have h3 : ¬ p 4 5 := fun t => c76 h _x3 _x2 _x15 t h1 _x9
  exact c2617 h _x18 _x16 h3 h2 _x21 _x22
theorem c4619 (_x9 : p 1 3) (_x18 : ¬ p 2 7) (_x17 : ¬ p 2 6) (_x27 : ¬ p 5 7) (_x10 : p 1 4) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 3 7 := fun t => c4616 h t _x27 _x10 _x4 _x3 _x2
  have h1 : ¬ p 3 6 := fun t => c4607 h t _x27 _x10 _x4 _x3 _x2
  have h2 : p 2 4 := Classical.byContradiction (fun t => c4597 h t _x4 _x3 _x2)
  have h3 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h4 : p 0 6 := Classical.byContradiction (fun t => c4503 h _x18 t h1 _x10 _x9 _x17 h0 h3 _x4 _x2)
  have h5 : ¬ p 2 5 := fun t => c4617 h t _x9 _x18 _x17 _x27 _x10 _x4 _x3 _x2
  have h6 : p 1 6 := Classical.byContradiction (fun t => c4618 h t h5 h4 _x9 _x18 h0 h1 _x27 h2 _x3 _x2)
  have h7 : ¬ p 4 6 := fun t => c196 h _x3 _x2 h2 t h6 _x9
  have h8 : ¬ p 3 4 := fun t => c194 h h4 _x2 h2 t _x9 h6
  exact c2625 h _x17 h5 _x27 h0 h8 h7
theorem c4620 (_x18 : ¬ p 2 7) (_x17 : ¬ p 2 6) (_x27 : ¬ p 5 7) (_x10 : p 1 4) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 3 7 := fun t => c4616 h t _x27 _x10 _x4 _x3 _x2
  have h1 : ¬ p 3 6 := fun t => c4607 h t _x27 _x10 _x4 _x3 _x2
  have h2 : p 2 4 := Classical.byContradiction (fun t => c4597 h t _x4 _x3 _x2)
  have h3 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h4 : ¬ p 1 3 := fun t => c4619 h t _x18 _x17 _x27 _x10 _x4 _x3 _x2
  have h5 : p 1 5 := Classical.byContradiction (fun t => c2387 h t h4 h1 _x17 _x18 _x27)
  have h6 : ¬ p 3 5 := fun t => c72 h _x3 _x2 h2 _x10 h5 t
  have h7 : p 0 6 := Classical.byContradiction (fun t => c4466 h t h5 _x10 _x18 _x27 _x17 h0 h3 _x4 _x2)
  have h8 : ¬ p 5 6 := fun t => c734 h h7 _x2 h2 _x10 h5 t
  have h9 : p 1 6 := Classical.byContradiction (fun t => c2383 h t h4 h6 _x27 _x18 _x17)
  have h10 : ¬ p 3 4 := fun t => c3945 h h9 _x17 _x27 t h2 h0 h8 h7 _x3 _x2
  exact c4013 h h4 _x18 _x17 _x27 h10 h0 _x10 h8 h7 _x3 _x2
theorem c4621 (_x9 : p 1 3) (_x17 : ¬ p 2 6) (_x27 : ¬ p 5 7) (_x10 : p 1 4) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 7 := Classical.byContradiction (fun t => c4620 h t _x17 _x27 _x10 _x4 _x3 _x2)
  have h1 : ¬ p 3 7 := fun t => c4616 h t _x27 _x10 _x4 _x3 _x2
  have h2 : ¬ p 3 6 := fun t => c4607 h t _x27 _x10 _x4 _x3 _x2
  have h3 : p 2 4 := Classical.byContradiction (fun t => c4597 h t _x4 _x3 _x2)
  have h4 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h5 : ¬ p 0 7 := fun t => c330 h t _x3 _x9 _x10 h3 h0
  have h6 : ¬ p 1 7 := fun t => c332 h _x4 _x3 _x9 t h0 h3
  have h7 : p 2 5 := Classical.byContradiction (fun t => c1869 h h5 h4 t _x17 h2 h1)
  have h8 : ¬ p 1 5 := fun t => c92 h _x4 _x3 _x9 t h7 h3
  have h9 : ¬ p 4 5 := fun t => c84 h _x3 _x2 h7 t _x10 _x9
  have h10 : p 1 2 := Classical.byContradiction (fun t => c2363 h h8 t _x17 h2 h1 _x27)
  have h11 : p 0 6 := Classical.byContradiction (fun t => c1415 h t h4 h8 h6 h1 h2)
  have h12 : p 4 6 := Classical.byContradiction (fun t => c2017 h h5 h4 h9 t h2 h1)
  exact c206 h h11 _x3 _x9 h10 h3 h12
end A5.SixCert
