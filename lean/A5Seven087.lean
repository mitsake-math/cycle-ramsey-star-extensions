import A5Seven086
namespace A5.SevenCert
variable {p : Coloring} (h : Bad p)
include h
theorem c18715 (_x14 : ¬ p false 2 5) (_x25 : p true 0 4) (_x1 : p false 0 1) (_x2 : p false 0 2) (_x31 : p true 1 5) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c18619 h t _x2 _x31)
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h2 : ¬ p true 1 6 := fun t => c18709 h t _x25 _x1 _x2 _x31
  have h3 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h2)
  have h4 : ¬ p false 5 6 := fun t => c428 h _x2 _x1 h3 t h1 h0
  have h5 : p true 5 6 := Classical.byContradiction (fun t => c21 h h4 t)
  have h6 : ¬ p false 0 3 := fun t => c18674 h t _x2 _x31
  have h7 : p true 0 3 := Classical.byContradiction (fun t => c3 h h6 t)
  have h8 : ¬ p false 4 6 := fun t => c18712 h t _x25 _x1 _x2 _x31
  have h9 : p true 4 6 := Classical.byContradiction (fun t => c20 h h8 t)
  have h10 : ¬ p true 1 3 := fun t => c557 h _x25 h7 t _x31 h5 h9
  have h11 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h10)
  have h12 : ¬ p false 3 5 := fun t => c18706 h t _x2 _x31
  have h13 : p true 3 5 := Classical.byContradiction (fun t => c17 h h12 t)
  have h14 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h15 : p false 2 6 := Classical.byContradiction (fun t => c12544 h h13 _x14 t _x25 _x2 _x1 h8)
  have h16 : ¬ p true 2 6 := fun t => c693 h _x25 h7 h13 h14 t h9
  have h17 : ¬ p true 2 3 := fun t => c677 h _x25 h7 t h14 h5 h9
  have h18 : ¬ p false 0 5 := fun t => c418 h t _x1 h3 h15 h0 h1
  have h19 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h17)
  have h20 : ¬ p true 0 6 := fun t => c18714 h t _x14 _x25 _x1 _x2 _x31
  have h21 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h20)
  have h22 : ¬ p false 3 4 := fun t => c214 h h21 _x2 h0 t h11 h3
  have h23 : ¬ p false 1 5 := fun t => c446 h h21 _x2 h0 h1 t h3
  have h24 : ¬ p false 0 4 := fun t => c256 h h21 t h0 h19 h11 h3
  have h25 : p true 3 4 := Classical.byContradiction (fun t => c16 h h22 t)
  have h26 : p false 1 4 := Classical.byContradiction (fun t => c1774 h h24 t h22 h8 h18 h23 h12 h4)
  have h27 : ¬ p true 0 1 := fun t => c537 h h7 t _x31 h5 h9 h25
  have h28 : ¬ p false 3 6 := fun t => c210 h h21 _x2 h0 h26 h11 t
  have h29 : p true 3 6 := Classical.byContradiction (fun t => c18 h h28 t)
  have h30 : ¬ p true 1 4 := fun t => c585 h _x25 h7 h29 h5 _x31 t
  have h31 : ¬ p true 2 4 := fun t => c705 h _x25 h7 h29 h5 h14 t
  exact c13795 h h16 h31 h30 h29 h17 h9 h27 _x25 h13 h2 h10
theorem c18716 (_x35 : p true 2 5) (_x27 : p true 0 6) (_x39 : p true 3 6) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) (_x42 : p true 5 6) (_x32 : ¬ p true 1 6) (_x25 : p true 0 4) (_x2 : p false 0 2) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p false 0 3 := fun t => c18674 h t _x2 _x31
  have h1 : p true 0 3 := Classical.byContradiction (fun t => c3 h h0 t)
  have h2 : ¬ p true 1 4 := fun t => c585 h _x25 h1 _x39 _x42 _x31 t
  have h3 : ¬ p false 3 5 := fun t => c18706 h t _x2 _x31
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c17 h h3 t)
  have h5 : ¬ p true 2 4 := fun t => c705 h _x25 h1 _x39 _x42 _x35 t
  exact c18711 h _x37 _x27 h5 h2 _x39 _x29 _x35 _x42 _x32 _x25 h4 _x31
theorem c18717 (_x36 : ¬ p true 2 6) (_x34 : ¬ p true 2 4) (_x35 : ¬ p true 2 5) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) (_x22 : ¬ p true 0 1) (_x29 : ¬ p true 1 3) (_x41 : p true 4 6) (_x42 : p true 5 6) (_x32 : ¬ p true 1 6) (_x25 : p true 0 4) (_x38 : p true 3 5) : False := by
  have h0 : p true 2 3 := Classical.byContradiction (fun t => c13795 h _x36 _x34 _x30 _x39 t _x41 _x22 _x25 _x38 _x32 _x29)
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c1203 h _x22 _x29 _x30 _x32 t _x34 _x35 _x36)
  exact c629 h _x25 h1 h0 _x38 _x42 _x41
theorem c18718 (_x5 : p false 0 5) (_x6 : ¬ p false 0 6) (_x16 : ¬ p false 3 4) (_x8 : p false 1 3) (_x20 : ¬ p false 4 6) (_x21 : ¬ p false 5 6) (_x11 : p false 1 6) (_x1 : p false 0 1) (_x17 : ¬ p false 3 5) (_x3 : ¬ p false 0 3) (_x13 : p false 2 4) (_x19 : p false 4 5) : False := by
  have h0 : ¬ p false 2 3 := fun t => c34 h _x5 _x1 _x8 t _x13 _x19
  have h1 : ¬ p false 2 6 := fun t => c418 h _x5 _x1 _x11 t _x13 _x19
  exact c1718 h _x3 h0 _x16 _x17 _x6 h1 _x20 _x21
theorem c18719 (_x36 : p true 2 6) (_x26 : p true 0 5) (_x35 : ¬ p true 2 5) (_x30 : ¬ p true 1 4) (_x22 : ¬ p true 0 1) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) (_x41 : p true 4 6) (_x42 : p true 5 6) (_x32 : ¬ p true 1 6) (_x25 : p true 0 4) (_x38 : p true 3 5) (_x24 : p true 0 3) : False := by
  have h0 : ¬ p true 2 4 := fun t => c697 h _x25 _x24 _x38 _x42 _x36 t
  have h1 : ¬ p true 0 2 := fun t => c667 h _x25 t _x36 _x42 _x38 _x37
  have h2 : ¬ p true 2 3 := fun t => c727 h _x26 _x25 _x41 _x36 t _x38
  exact c1206 h _x22 _x29 _x30 _x32 h1 h2 h0 _x35
theorem c18720 (_x39 : p true 3 6) (_x25 : p true 0 4) (_x1 : p false 0 1) (_x2 : p false 0 2) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p false 0 3 := fun t => c18674 h t _x2 _x31
  have h1 : p true 0 3 := Classical.byContradiction (fun t => c3 h h0 t)
  have h2 : ¬ p false 4 6 := fun t => c18712 h t _x25 _x1 _x2 _x31
  have h3 : p true 4 6 := Classical.byContradiction (fun t => c20 h h2 t)
  have h4 : p false 2 4 := Classical.byContradiction (fun t => c18619 h t _x2 _x31)
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h6 : ¬ p true 1 6 := fun t => c18709 h t _x25 _x1 _x2 _x31
  have h7 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h6)
  have h8 : ¬ p false 5 6 := fun t => c428 h _x2 _x1 h7 t h5 h4
  have h9 : p true 5 6 := Classical.byContradiction (fun t => c21 h h8 t)
  have h10 : ¬ p true 1 3 := fun t => c557 h _x25 h1 t _x31 h9 h3
  have h11 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h10)
  have h12 : p false 2 5 := Classical.byContradiction (fun t => c18715 h t _x25 _x1 _x2 _x31)
  have h13 : ¬ p false 3 4 := fun t => c40 h _x2 _x1 h11 t h5 h12
  have h14 : p true 3 4 := Classical.byContradiction (fun t => c16 h h13 t)
  have h15 : ¬ p true 0 1 := fun t => c537 h h1 t _x31 h9 h3 h14
  have h16 : ¬ p false 3 5 := fun t => c18706 h t _x2 _x31
  have h17 : p true 3 5 := Classical.byContradiction (fun t => c17 h h16 t)
  have h18 : ¬ p true 1 4 := fun t => c585 h _x25 h1 _x39 h9 _x31 t
  have h19 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h18)
  have h20 : ¬ p false 0 6 := fun t => c454 h t _x2 h12 h5 h19 h7
  have h21 : p true 0 6 := Classical.byContradiction (fun t => c6 h h20 t)
  have h22 : ¬ p true 2 5 := fun t => c18716 h t h21 _x39 h14 h10 h9 h6 _x25 _x2 _x31
  have h23 : ¬ p false 0 5 := fun t => c18718 h t h20 h13 h11 h2 h8 h7 _x1 h16 h0 h4 h5
  have h24 : p true 0 5 := Classical.byContradiction (fun t => c5 h h23 t)
  have h25 : ¬ p true 2 6 := fun t => c18719 h t h24 h22 h18 h15 h14 h10 h3 h9 h6 _x25 h17 h1
  have h26 : p true 2 4 := Classical.byContradiction (fun t => c18717 h h25 t h22 h18 _x39 h15 h10 h3 h9 h6 _x25 h17)
  have h27 : ¬ p true 0 2 := fun t => c635 h h21 t h26 h14 h17 h9
  exact c17804 h h26 h21 h9 h15 h1 _x25 h3 h17 h27 h10 h25 _x31
theorem c18721 (_x30 : ¬ p true 1 4) (_x35 : ¬ p true 2 5) (_x26 : p true 0 5) (_x18 : p false 3 6) (_x22 : ¬ p true 0 1) (_x37 : p true 3 4) (_x14 : p false 2 5) (_x29 : ¬ p true 1 3) (_x41 : p true 4 6) (_x42 : p true 5 6) (_x32 : ¬ p true 1 6) (_x25 : p true 0 4) (_x38 : p true 3 5) (_x24 : p true 0 3) (_x19 : p false 4 5) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h1 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h2 : ¬ p true 2 6 := fun t => c18719 h t _x26 _x35 _x30 _x22 _x37 _x29 _x41 _x42 _x32 _x25 _x38 _x24
  have h3 : ¬ p false 2 6 := fun t => c820 h h1 h0 _x18 t _x14 _x19
  exact c15 h h3 h2
theorem c18722 (_x6 : p false 0 6) (_x5 : ¬ p false 0 5) (_x16 : ¬ p false 3 4) (_x14 : p false 2 5) (_x20 : ¬ p false 4 6) (_x21 : ¬ p false 5 6) (_x11 : p false 1 6) (_x17 : ¬ p false 3 5) (_x13 : p false 2 4) (_x2 : p false 0 2) (_x19 : p false 4 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 0 4 := fun t => c484 h _x6 t _x19 _x14 h0 _x11
  have h2 : ¬ p false 1 4 := fun t => c454 h _x6 _x2 _x14 _x19 t _x11
  have h3 : ¬ p false 1 5 := fun t => c446 h _x6 _x2 _x13 _x19 t _x11
  exact c1774 h h1 h2 _x16 _x20 _x5 h3 _x17 _x21
theorem c18723 (_x5 : ¬ p false 0 5) (_x18 : p false 3 6) (_x16 : ¬ p false 3 4) (_x14 : p false 2 5) (_x20 : ¬ p false 4 6) (_x21 : ¬ p false 5 6) (_x32 : ¬ p true 1 6) (_x25 : p true 0 4) (_x2 : p false 0 2) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p false 0 3 := fun t => c18674 h t _x2 _x31
  have h1 : p true 0 3 := Classical.byContradiction (fun t => c3 h h0 t)
  have h2 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h3 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h4 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h5 : ¬ p true 0 1 := fun t => c537 h h1 t _x31 h3 h2 h4
  have h6 : ¬ p true 1 3 := fun t => c557 h _x25 h1 t _x31 h3 h2
  have h7 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h8 : ¬ p false 3 5 := fun t => c18706 h t _x2 _x31
  have h9 : p true 3 5 := Classical.byContradiction (fun t => c17 h h8 t)
  have h10 : p false 2 4 := Classical.byContradiction (fun t => c18619 h t _x2 _x31)
  have h11 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h12 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h13 : ¬ p false 0 6 := fun t => c18722 h t _x5 _x16 _x14 _x20 _x21 h7 h8 h10 _x2 h11
  have h14 : p true 0 6 := Classical.byContradiction (fun t => c6 h h13 t)
  have h15 : ¬ p true 1 4 := fun t => c571 h h14 h1 h9 _x31 t h2
  have h16 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h15)
  have h17 : p true 2 5 := Classical.byContradiction (fun t => c18721 h h15 t h12 _x18 h5 h4 _x14 h6 h2 h3 _x32 _x25 h9 h1 h11)
  have h18 : ¬ p false 2 3 := fun t => c842 h h7 h16 h11 _x14 t _x18
  have h19 : ¬ p true 2 3 := fun t => c677 h _x25 h1 t h17 h3 h2
  exact c12 h h18 h19
theorem c18724 (_x25 : p true 0 4) (_x1 : p false 0 1) (_x2 : p false 0 2) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 3 5 := fun t => c18706 h t _x2 _x31
  have h2 : ¬ p false 0 3 := fun t => c18674 h t _x2 _x31
  have h3 : p true 0 3 := Classical.byContradiction (fun t => c3 h h2 t)
  have h4 : p false 2 4 := Classical.byContradiction (fun t => c18619 h t _x2 _x31)
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h6 : ¬ p true 1 6 := fun t => c18709 h t _x25 _x1 _x2 _x31
  have h7 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h6)
  have h8 : ¬ p false 5 6 := fun t => c428 h _x2 _x1 h7 t h5 h4
  have h9 : p true 5 6 := Classical.byContradiction (fun t => c21 h h8 t)
  have h10 : ¬ p false 4 6 := fun t => c18712 h t _x25 _x1 _x2 _x31
  have h11 : p true 4 6 := Classical.byContradiction (fun t => c20 h h10 t)
  have h12 : ¬ p true 1 3 := fun t => c557 h _x25 h3 t _x31 h9 h11
  have h13 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h12)
  have h14 : p false 2 5 := Classical.byContradiction (fun t => c18715 h t _x25 _x1 _x2 _x31)
  have h15 : ¬ p false 3 4 := fun t => c40 h _x2 _x1 h13 t h5 h14
  have h16 : ¬ p true 3 6 := fun t => c18720 h t _x25 _x1 _x2 _x31
  have h17 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h16)
  have h18 : p false 0 5 := Classical.byContradiction (fun t => c18723 h t h17 h15 h14 h10 h8 h6 _x25 _x2 _x31)
  have h19 : ¬ p false 0 6 := fun t => c500 h t h18 h5 h4 h0 h7
  exact c18718 h h18 h19 h15 h13 h10 h8 h7 _x1 h1 h2 h4 h5
theorem c18725 (_x5 : p false 0 5) (_x16 : ¬ p false 3 4) (_x20 : ¬ p false 4 6) (_x21 : ¬ p false 5 6) (_x11 : p false 1 6) (_x1 : p false 0 1) (_x17 : ¬ p false 3 5) (_x3 : ¬ p false 0 3) (_x13 : p false 2 4) (_x19 : p false 4 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 0 6 := fun t => c500 h t _x5 _x19 _x13 h0 _x11
  have h2 : ¬ p false 2 6 := fun t => c418 h _x5 _x1 _x11 t _x13 _x19
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c1723 h _x3 t _x16 _x17 h1 h2 _x20 _x21)
  exact c18718 h _x5 h1 _x16 h3 _x20 _x21 _x11 _x1 _x17 _x3 _x13 _x19
theorem c18726 (_x15 : ¬ p false 2 6) (_x6 : ¬ p false 0 6) (_x26 : p true 0 5) (_x16 : ¬ p false 3 4) (_x20 : ¬ p false 4 6) (_x21 : ¬ p false 5 6) (_x4 : p false 0 4) (_x1 : p false 0 1) (_x17 : ¬ p false 3 5) (_x3 : ¬ p false 0 3) (_x19 : p false 4 5) : False := by
  have h0 : ¬ p true 1 3 := fun t => c10284 h _x26 t
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h0)
  have h2 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h3 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h4 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h5 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h6 : p false 2 3 := Classical.byContradiction (fun t => c1718 h _x3 t _x16 _x17 _x6 _x15 _x20 _x21)
  have h7 : ¬ p true 2 5 := fun t => c689 h _x26 h4 h2 h3 h5 t
  have h8 : ¬ p false 2 5 := fun t => c36 h _x4 _x1 h1 h6 t _x19
  exact c14 h h8 h7
theorem c18727 (_x6 : ¬ p false 0 6) (_x16 : ¬ p false 3 4) (_x20 : ¬ p false 4 6) (_x32 : ¬ p true 1 6) (_x1 : p false 0 1) (_x2 : p false 0 2) (_x31 : p true 1 5) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c18619 h t _x2 _x31)
  have h2 : ¬ p false 0 3 := fun t => c18674 h t _x2 _x31
  have h3 : ¬ p false 3 5 := fun t => c18706 h t _x2 _x31
  have h4 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h5 : ¬ p false 5 6 := fun t => c428 h _x2 _x1 h4 t h0 h1
  have h6 : ¬ p false 0 5 := fun t => c18725 h t _x16 _x20 h5 h4 _x1 h3 h2 h1 h0
  have h7 : p true 0 5 := Classical.byContradiction (fun t => c5 h h6 t)
  have h8 : ¬ p true 1 3 := fun t => c10284 h h7 t
  have h9 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h10 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h11 : p true 5 6 := Classical.byContradiction (fun t => c21 h h5 t)
  have h12 : ¬ p true 0 4 := fun t => c18724 h t _x1 _x2 _x31
  have h13 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h12)
  have h14 : p true 3 5 := Classical.byContradiction (fun t => c17 h h3 t)
  have h15 : p true 0 3 := Classical.byContradiction (fun t => c3 h h2 t)
  have h16 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h17 : p false 2 6 := Classical.byContradiction (fun t => c18726 h t _x6 h7 _x16 _x20 h5 h13 _x1 h3 h2 h0)
  have h18 : ¬ p false 2 5 := fun t => c420 h h13 _x1 h4 h17 t h0
  have h19 : p true 2 5 := Classical.byContradiction (fun t => c14 h h18 t)
  have h20 : ¬ p true 2 6 := fun t => c689 h h7 h15 h9 h10 t h19
  have h21 : ¬ p true 0 2 := fun t => c657 h h15 t h19 h11 h10 h9
  have h22 : ¬ p true 2 3 := fun t => c731 h h16 h7 h19 t h9 h10
  exact c17962 h h14 h9 h22 h10 h15 h16 _x32 h21 h8 h20 _x31
theorem c18728 (_x16 : ¬ p false 3 4) (_x20 : ¬ p false 4 6) (_x32 : ¬ p true 1 6) (_x1 : p false 0 1) (_x2 : p false 0 2) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c18619 h t _x2 _x31)
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h3 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h4 : ¬ p false 5 6 := fun t => c428 h _x2 _x1 h3 t h2 h1
  have h5 : ¬ p true 0 4 := fun t => c18724 h t _x1 _x2 _x31
  have h6 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h5)
  have h7 : ¬ p false 3 5 := fun t => c18706 h t _x2 _x31
  have h8 : ¬ p false 0 3 := fun t => c18674 h t _x2 _x31
  have h9 : ¬ p false 0 5 := fun t => c18725 h t _x16 _x20 h4 h3 _x1 h7 h8 h1 h2
  have h10 : p true 0 5 := Classical.byContradiction (fun t => c5 h h9 t)
  have h11 : ¬ p true 1 3 := fun t => c10284 h h10 t
  have h12 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h11)
  have h13 : p false 0 6 := Classical.byContradiction (fun t => c18727 h t _x16 _x20 _x32 _x1 _x2 _x31)
  have h14 : ¬ p false 2 5 := fun t => c484 h h13 h6 h2 t h0 h3
  have h15 : ¬ p false 1 5 := fun t => c446 h h13 _x2 h1 h2 t h3
  have h16 : ¬ p false 2 3 := fun t => c256 h h13 h6 h1 t h12 h3
  have h17 : ¬ p false 3 6 := fun t => c254 h h13 h6 h1 h0 h12 t
  exact c1670 h h8 h16 _x16 h17 h9 h15 h14 h4
theorem c18729 (_x6 : p false 0 6) (_x16 : p false 3 4) (_x11 : p false 1 6) (_x13 : p false 2 4) (_x2 : p false 0 2) (_x19 : p false 4 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 1 3 := fun t => c214 h _x6 _x2 _x13 _x16 t _x11
  have h2 : ¬ p false 0 5 := fun t => c500 h _x6 t _x19 _x13 h0 _x11
  have h3 : p true 1 3 := Classical.byContradiction (fun t => c8 h h1 t)
  have h4 : p true 0 5 := Classical.byContradiction (fun t => c5 h h2 t)
  exact c10284 h h4 h3
theorem c18730 (_x20 : ¬ p false 4 6) (_x32 : ¬ p true 1 6) (_x1 : p false 0 1) (_x2 : p false 0 2) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h2 : ¬ p true 0 4 := fun t => c18724 h t _x1 _x2 _x31
  have h3 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h2)
  have h4 : ¬ p false 3 5 := fun t => c18706 h t _x2 _x31
  have h5 : p true 3 5 := Classical.byContradiction (fun t => c17 h h4 t)
  have h6 : ¬ p false 0 3 := fun t => c18674 h t _x2 _x31
  have h7 : p true 0 3 := Classical.byContradiction (fun t => c3 h h6 t)
  have h8 : p false 2 4 := Classical.byContradiction (fun t => c18619 h t _x2 _x31)
  have h9 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h10 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h11 : p false 3 4 := Classical.byContradiction (fun t => c18728 h t _x20 _x32 _x1 _x2 _x31)
  have h12 : ¬ p false 3 6 := fun t => c184 h _x2 _x1 h1 t h11 h8
  have h13 : p true 3 6 := Classical.byContradiction (fun t => c18 h h12 t)
  have h14 : ¬ p false 0 6 := fun t => c18729 h t h11 h1 h8 _x2 h9
  have h15 : p true 0 6 := Classical.byContradiction (fun t => c6 h h14 t)
  have h16 : ¬ p true 1 3 := fun t => c6727 h h4 h14 t
  have h17 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h16)
  have h18 : ¬ p false 0 5 := fun t => c70 h t _x2 h0 h17 h11 h9
  have h19 : ¬ p false 2 5 := fun t => c40 h _x2 _x1 h17 h11 h9 t
  have h20 : ¬ p false 2 6 := fun t => c218 h h3 _x2 t h1 h17 h11
  have h21 : p true 0 5 := Classical.byContradiction (fun t => c5 h h18 t)
  have h22 : p true 2 5 := Classical.byContradiction (fun t => c14 h h19 t)
  have h23 : p true 2 6 := Classical.byContradiction (fun t => c15 h h20 t)
  have h24 : p false 1 5 := Classical.byContradiction (fun t => c1883 h h18 t h19 h4 h14 h20 h12 _x20)
  have h25 : ¬ p true 2 4 := fun t => c703 h h21 h7 h13 h10 t h22
  have h26 : ¬ p true 1 2 := fun t => c363 h h15 h7 h5 _x31 t h23
  have h27 : ¬ p true 0 1 := fun t => c289 h h7 t _x31 h22 h23 h13
  have h28 : ¬ p true 3 4 := fun t => c689 h h21 h7 t h10 h23 h22
  have h29 : ¬ p false 2 3 := fun t => c68 h _x2 _x1 h24 h9 h11 t
  have h30 : p true 4 5 := Classical.byContradiction (fun t => c1306 h h27 h26 h16 _x32 h2 h25 h28 t)
  have h31 : p true 2 3 := Classical.byContradiction (fun t => c12 h h29 t)
  exact c679 h h21 h7 h31 h23 h10 h30
theorem c18731 (_x41 : p true 4 6) (_x22 : ¬ p true 0 1) (_x28 : ¬ p true 1 2) (_x27 : p true 0 6) (_x33 : p true 2 3) (_x39 : p true 3 6) (_x29 : ¬ p true 1 3) (_x26 : p true 0 5) (_x35 : p true 2 5) (_x32 : ¬ p true 1 6) (_x25 : ¬ p true 0 4) (_x24 : p true 0 3) : False := by
  have h0 : ¬ p true 2 4 := fun t => c703 h _x26 _x24 _x39 _x41 t _x35
  have h1 : ¬ p true 3 4 := fun t => c731 h _x27 _x26 _x35 _x33 t _x41
  have h2 : ¬ p true 4 5 := fun t => c675 h _x27 _x24 _x33 _x35 t _x41
  exact c1306 h _x22 _x28 _x29 _x32 _x25 h0 h1 h2
theorem c18732 (_x37 : ¬ p true 3 4) (_x41 : ¬ p true 4 6) (_x27 : p true 0 6) (_x33 : p true 2 3) (_x39 : p true 3 6) (_x29 : ¬ p true 1 3) (_x26 : p true 0 5) (_x35 : p true 2 5) (_x32 : ¬ p true 1 6) (_x25 : ¬ p true 0 4) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p true 0 1 := fun t => c287 h _x27 t _x31 _x35 _x33 _x39
  have h1 : ¬ p true 1 2 := fun t => c371 h _x27 _x26 _x31 t _x33 _x39
  have h2 : ¬ p true 4 5 := fun t => c17676 h _x39 _x32 _x41 _x33 _x37 h0 _x27 _x35 _x26 _x29 t _x31
  exact c1303 h h0 h1 _x29 _x32 _x25 _x37 h2 _x41
theorem c18733 (_x32 : ¬ p true 1 6) (_x1 : p false 0 1) (_x2 : p false 0 2) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p true 0 4 := fun t => c18724 h t _x1 _x2 _x31
  have h2 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h1)
  have h3 : ¬ p false 0 3 := fun t => c18674 h t _x2 _x31
  have h4 : p true 0 3 := Classical.byContradiction (fun t => c3 h h3 t)
  have h5 : p false 2 4 := Classical.byContradiction (fun t => c18619 h t _x2 _x31)
  have h6 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h7 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h8 : ¬ p false 5 6 := fun t => c428 h _x2 _x1 h7 t h6 h5
  have h9 : p true 5 6 := Classical.byContradiction (fun t => c21 h h8 t)
  have h10 : p false 4 6 := Classical.byContradiction (fun t => c18730 h t _x32 _x1 _x2 _x31)
  have h11 : ¬ p false 2 5 := fun t => c424 h _x2 _x1 h7 h10 h6 t
  have h12 : ¬ p false 0 5 := fun t => c438 h t _x2 h0 h7 h10 h6
  have h13 : p true 2 5 := Classical.byContradiction (fun t => c14 h h11 t)
  have h14 : p true 0 5 := Classical.byContradiction (fun t => c5 h h12 t)
  have h15 : ¬ p true 1 3 := fun t => c18606 h t _x1 h13 h3 h10 _x31
  have h16 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h15)
  have h17 : ¬ p false 3 6 := fun t => c164 h _x2 _x1 h16 t h10 h5
  have h18 : ¬ p false 2 3 := fun t => c204 h h2 _x2 t h16 h7 h10
  have h19 : ¬ p false 0 6 := fun t => c18710 h t h16 h12 h11 h10 h8 _x1 h3 h5 _x2 h6
  have h20 : p true 3 6 := Classical.byContradiction (fun t => c18 h h17 t)
  have h21 : p true 2 3 := Classical.byContradiction (fun t => c12 h h18 t)
  have h22 : ¬ p false 2 6 := fun t => c13187 h h17 h12 _x2 h6 h18 h8 h11 t h10 _x1 h3
  have h23 : p true 0 6 := Classical.byContradiction (fun t => c6 h h19 t)
  have h24 : ¬ p true 1 2 := fun t => c371 h h23 h14 _x31 t h21 h20
  have h25 : ¬ p true 0 1 := fun t => c287 h h23 t _x31 h13 h21 h20
  have h26 : p true 2 6 := Classical.byContradiction (fun t => c15 h h22 t)
  have h27 : ¬ p true 4 6 := fun t => c18731 h t h25 h24 h23 h21 h20 h15 h14 h13 _x32 h1 h4
  have h28 : p true 3 4 := Classical.byContradiction (fun t => c18732 h t h27 h23 h21 h20 h15 h14 h13 _x32 h1 _x31)
  have h29 : ¬ p true 4 5 := fun t => c687 h h23 h4 h28 t h13 h26
  have h30 : ¬ p true 2 4 := fun t => c683 h h23 h4 h28 t h13 h9
  exact c1304 h h25 h24 h15 _x32 h1 h30 h29 h27
theorem c18734 (_x14 : ¬ p false 2 5) (_x6 : ¬ p false 0 6) (_x20 : p false 4 6) (_x1 : p false 0 1) (_x2 : p false 0 2) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p false 3 5 := fun t => c18706 h t _x2 _x31
  have h1 : ¬ p true 1 3 := fun t => c6727 h h0 _x6 t
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h1)
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h4 : p true 1 6 := Classical.byContradiction (fun t => c18733 h t _x1 _x2 _x31)
  have h5 : ¬ p true 0 4 := fun t => c18724 h t _x1 _x2 _x31
  have h6 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h5)
  have h7 : ¬ p false 0 3 := fun t => c18674 h t _x2 _x31
  have h8 : p true 0 3 := Classical.byContradiction (fun t => c3 h h7 t)
  have h9 : p false 2 4 := Classical.byContradiction (fun t => c18619 h t _x2 _x31)
  have h10 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h11 : ¬ p false 2 3 := fun t => c4666 h _x20 t h9 _x14 h2 h6 _x2 _x1
  have h12 : ¬ p true 2 3 := fun t => c359 h h3 h8 t h10 _x31 h4
  exact c12 h h11 h12
theorem c18735 (_x26 : p true 0 5) (_x33 : p true 2 3) (_x37 : p true 3 4) (_x39 : p true 3 6) (_x27 : p true 0 6) (_x32 : p true 1 6) (_x25 : ¬ p true 0 4) (_x24 : p true 0 3) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p true 2 5 := fun t => c359 h _x27 _x24 _x33 t _x31 _x32
  have h1 : ¬ p true 4 5 := fun t => c567 h _x27 _x24 _x37 t _x31 _x32
  have h2 : ¬ p true 4 6 := fun t => c569 h _x26 _x24 _x37 t _x32 _x31
  have h3 : ¬ p true 2 6 := fun t => c361 h _x26 _x24 _x33 t _x32 _x31
  have h4 : ¬ p true 0 2 := fun t => c329 h _x26 t _x33 _x39 _x32 _x31
  exact c9455 h h4 h3 _x26 _x27 _x39 h0 _x25 _x31 h1 h2
theorem c18736 (_x6 : ¬ p false 0 6) (_x20 : p false 4 6) (_x1 : p false 0 1) (_x2 : p false 0 2) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 1 6 := Classical.byContradiction (fun t => c18733 h t _x1 _x2 _x31)
  have h2 : ¬ p true 0 4 := fun t => c18724 h t _x1 _x2 _x31
  have h3 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h2)
  have h4 : ¬ p false 3 5 := fun t => c18706 h t _x2 _x31
  have h5 : ¬ p false 0 3 := fun t => c18674 h t _x2 _x31
  have h6 : p true 0 3 := Classical.byContradiction (fun t => c3 h h5 t)
  have h7 : p false 2 4 := Classical.byContradiction (fun t => c18619 h t _x2 _x31)
  have h8 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h9 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h10 : ¬ p true 1 3 := fun t => c6727 h h4 _x6 t
  have h11 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h10)
  have h12 : ¬ p false 3 6 := fun t => c164 h _x2 _x1 h11 t _x20 h7
  have h13 : p true 3 6 := Classical.byContradiction (fun t => c18 h h12 t)
  have h14 : p false 2 5 := Classical.byContradiction (fun t => c18734 h t _x6 _x20 _x1 _x2 _x31)
  have h15 : ¬ p false 5 6 := fun t => c388 h h3 _x1 h0 h14 t _x20
  have h16 : ¬ p false 3 4 := fun t => c40 h _x2 _x1 h11 t h8 h14
  have h17 : ¬ p false 1 6 := fun t => c424 h _x2 _x1 t _x20 h8 h14
  have h18 : ¬ p false 2 3 := fun t => c36 h h3 _x1 h11 t h14 h8
  have h19 : p true 3 4 := Classical.byContradiction (fun t => c16 h h16 t)
  have h20 : p true 2 3 := Classical.byContradiction (fun t => c12 h h18 t)
  have h21 : p false 2 6 := Classical.byContradiction (fun t => c1720 h h5 h18 h16 h4 _x6 h17 t h15)
  have h22 : ¬ p true 0 5 := fun t => c18735 h t h20 h19 h13 h9 h1 h2 h6 _x31
  have h23 : ¬ p false 0 5 := fun t => c390 h t _x1 h0 h21 _x20 h8
  exact c5 h h23 h22
theorem c18737 (_x20 : p false 4 6) (_x1 : p false 0 1) (_x2 : p false 0 2) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 1 6 := Classical.byContradiction (fun t => c18733 h t _x1 _x2 _x31)
  have h2 : ¬ p true 0 4 := fun t => c18724 h t _x1 _x2 _x31
  have h3 : ¬ p false 3 5 := fun t => c18706 h t _x2 _x31
  have h4 : ¬ p false 0 3 := fun t => c18674 h t _x2 _x31
  have h5 : p true 0 3 := Classical.byContradiction (fun t => c3 h h4 t)
  have h6 : p false 2 4 := Classical.byContradiction (fun t => c18619 h t _x2 _x31)
  have h7 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h8 : p false 0 6 := Classical.byContradiction (fun t => c18736 h t _x20 _x1 _x2 _x31)
  have h9 : ¬ p false 2 5 := fun t => c386 h h8 _x1 h0 t h7 _x20
  have h10 : ¬ p false 5 6 := fun t => c382 h h8 _x1 h0 h6 h7 t
  have h11 : ¬ p false 1 5 := fun t => c434 h h8 _x2 h0 t h7 _x20
  have h12 : p true 2 5 := Classical.byContradiction (fun t => c14 h h9 t)
  have h13 : p true 5 6 := Classical.byContradiction (fun t => c21 h h10 t)
  have h14 : ¬ p true 1 3 := fun t => c18606 h t _x1 h12 h4 _x20 _x31
  have h15 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h14)
  have h16 : ¬ p false 3 6 := fun t => c164 h _x2 _x1 h15 t _x20 h6
  have h17 : p false 0 5 := Classical.byContradiction (fun t => c18710 h h8 h15 t h9 _x20 h10 _x1 h4 h6 _x2 h7)
  have h18 : ¬ p false 3 4 := fun t => c190 h h8 _x2 h0 h15 t _x20
  have h19 : ¬ p false 2 3 := fun t => c154 h h8 _x1 h15 t h6 _x20
  have h20 : p true 3 6 := Classical.byContradiction (fun t => c18 h h16 t)
  have h21 : ¬ p false 2 6 := fun t => c390 h h17 _x1 h0 t _x20 h7
  have h22 : ¬ p false 1 6 := fun t => c438 h h17 _x2 h0 t _x20 h7
  have h23 : p true 3 4 := Classical.byContradiction (fun t => c16 h h18 t)
  have h24 : p true 2 3 := Classical.byContradiction (fun t => c12 h h19 t)
  have h25 : ¬ p true 0 2 := fun t => c333 h h5 t h12 _x31 h1 h20
  have h26 : p true 2 6 := Classical.byContradiction (fun t => c15 h h21 t)
  have h27 : ¬ p true 0 1 := fun t => c16208 h _x2 h3 h8 h22 h11 h15 h21 h9 h2 t
  have h28 : ¬ p true 1 4 := fun t => c835 h h1 t h23 h24 h12 h13
  have h29 : ¬ p true 2 4 := fun t => c853 h h1 _x31 h12 t h23 h20
  have h30 : ¬ p true 4 6 := fun t => c851 h h1 _x31 h12 h24 h23 t
  have h31 : ¬ p true 0 6 := fun t => c359 h t h5 h24 h12 _x31 h1
  have h32 : ¬ p true 4 5 := fun t => c861 h h1 _x31 t h23 h24 h26
  exact c3941 h h31 h25 h27 h26 h28 h24 h32 _x31 h1 h29 h30
theorem c18738 (_x37 : p true 3 4) (_x27 : ¬ p true 0 6) (_x12 : ¬ p false 2 3) (_x6 : p false 0 6) (_x1 : p false 0 1) (_x2 : p false 0 2) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 3 5 := fun t => c18706 h t _x2 _x31
  have h2 : ¬ p true 1 3 := fun t => c11418 h h1 _x27 t
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h2)
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c17 h h1 t)
  have h5 : ¬ p false 4 6 := fun t => c18737 h t _x1 _x2 _x31
  have h6 : p true 4 6 := Classical.byContradiction (fun t => c20 h h5 t)
  have h7 : p true 1 6 := Classical.byContradiction (fun t => c18733 h t _x1 _x2 _x31)
  have h8 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h9 : ¬ p true 2 4 := fun t => c855 h h7 _x31 h4 h8 t h6
  have h10 : p false 2 4 := Classical.byContradiction (fun t => c18619 h t _x2 _x31)
  have h11 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h12 : ¬ p false 5 6 := fun t => c382 h _x6 _x1 h0 h10 h11 t
  have h13 : p true 5 6 := Classical.byContradiction (fun t => c21 h h12 t)
  have h14 : ¬ p true 0 4 := fun t => c18724 h t _x1 _x2 _x31
  have h15 : ¬ p false 0 3 := fun t => c18674 h t _x2 _x31
  have h16 : p true 0 3 := Classical.byContradiction (fun t => c3 h h15 t)
  have h17 : ¬ p true 0 5 := fun t => c569 h t h16 _x37 h6 h7 _x31
  have h18 : ¬ p true 0 1 := fun t => c537 h h16 t _x31 h13 h6 _x37
  have h19 : ¬ p true 2 5 := fun t => c851 h h7 _x31 t h8 _x37 h6
  have h20 : ¬ p true 1 2 := fun t => c745 h _x31 t h8 _x37 h6 h13
  have h21 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h17)
  have h22 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h19)
  have h23 : p true 2 6 := Classical.byContradiction (fun t => c943 h h18 h14 h17 _x27 h20 h9 h19 t)
  have h24 : ¬ p false 3 4 := fun t => c70 h h21 _x2 h0 h3 t h11
  have h25 : ¬ p false 1 6 := fun t => c500 h _x6 h21 h11 h10 h0 t
  have h26 : ¬ p true 1 4 := fun t => c847 h _x31 t h6 h23 h8 h4
  have h27 : p false 2 6 := Classical.byContradiction (fun t => c1717 h h15 _x12 h24 h1 h25 t h5 h12)
  have h28 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h26)
  exact c398 h _x6 _x1 h28 h11 h22 h27
theorem c18739 (_x27 : ¬ p true 0 6) (_x12 : ¬ p false 2 3) (_x6 : p false 0 6) (_x1 : p false 0 1) (_x2 : p false 0 2) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h2 : p true 1 6 := Classical.byContradiction (fun t => c18733 h t _x1 _x2 _x31)
  have h3 : ¬ p true 0 4 := fun t => c18724 h t _x1 _x2 _x31
  have h4 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h3)
  have h5 : ¬ p false 3 5 := fun t => c18706 h t _x2 _x31
  have h6 : ¬ p false 0 3 := fun t => c18674 h t _x2 _x31
  have h7 : p true 0 3 := Classical.byContradiction (fun t => c3 h h6 t)
  have h8 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h9 : ¬ p true 1 3 := fun t => c11418 h h5 _x27 t
  have h10 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h9)
  have h11 : ¬ p true 3 4 := fun t => c18738 h t _x27 _x12 _x6 _x1 _x2 _x31
  have h12 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h11)
  have h13 : ¬ p false 2 6 := fun t => c258 h _x6 h4 h12 h10 h0 t
  have h14 : ¬ p false 0 5 := fun t => c70 h t _x2 h0 h10 h12 h8
  have h15 : p true 2 6 := Classical.byContradiction (fun t => c15 h h13 t)
  have h16 : p true 0 5 := Classical.byContradiction (fun t => c5 h h14 t)
  exact c361 h h16 h7 h1 h15 h2 _x31
theorem c18740 (_x12 : ¬ p false 2 3) (_x6 : p false 0 6) (_x1 : p false 0 1) (_x2 : p false 0 2) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c18619 h t _x2 _x31)
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h3 : ¬ p false 5 6 := fun t => c382 h _x6 _x1 h0 h1 h2 t
  have h4 : ¬ p false 4 6 := fun t => c18737 h t _x1 _x2 _x31
  have h5 : p true 4 6 := Classical.byContradiction (fun t => c20 h h4 t)
  have h6 : p true 1 6 := Classical.byContradiction (fun t => c18733 h t _x1 _x2 _x31)
  have h7 : ¬ p true 0 4 := fun t => c18724 h t _x1 _x2 _x31
  have h8 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h7)
  have h9 : ¬ p false 3 5 := fun t => c18706 h t _x2 _x31
  have h10 : p true 3 5 := Classical.byContradiction (fun t => c17 h h9 t)
  have h11 : ¬ p false 0 3 := fun t => c18674 h t _x2 _x31
  have h12 : p true 0 3 := Classical.byContradiction (fun t => c3 h h11 t)
  have h13 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h14 : p true 0 6 := Classical.byContradiction (fun t => c18739 h t _x12 _x6 _x1 _x2 _x31)
  have h15 : ¬ p true 2 5 := fun t => c359 h h14 h12 h13 t _x31 h6
  have h16 : ¬ p true 1 4 := fun t => c571 h h14 h12 h10 _x31 t h5
  have h17 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h15)
  have h18 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h16)
  have h19 : ¬ p false 1 6 := fun t => c484 h _x6 h8 h2 h17 h0 t
  have h20 : ¬ p false 2 6 := fun t => c398 h _x6 _x1 h18 h2 h17 t
  have h21 : p false 1 3 := Classical.byContradiction (fun t => c1727 h h11 t _x12 h9 h19 h20 h4 h3)
  have h22 : p false 3 4 := Classical.byContradiction (fun t => c1717 h h11 _x12 t h9 h19 h20 h4 h3)
  exact c40 h _x2 _x1 h21 h22 h2 h17
theorem c18741 (_x14 : p false 2 5) (_x18 : ¬ p false 3 6) (_x9 : p false 1 4) (_x12 : p false 2 3) (_x21 : ¬ p false 5 6) (_x6 : p false 0 6) (_x20 : ¬ p false 4 6) (_x4 : p false 0 4) (_x1 : p false 0 1) (_x17 : ¬ p false 3 5) (_x3 : ¬ p false 0 3) (_x2 : p false 0 2) (_x19 : p false 4 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 1 3 := fun t => c36 h _x4 _x1 t _x12 _x14 _x19
  have h2 : ¬ p false 1 6 := fun t => c484 h _x6 _x4 _x19 _x14 h0 t
  have h3 : ¬ p false 2 6 := fun t => c398 h _x6 _x1 _x9 _x19 _x14 t
  have h4 : p true 1 3 := Classical.byContradiction (fun t => c8 h h1 t)
  have h5 : p false 3 4 := Classical.byContradiction (fun t => c1722 h _x3 h1 t _x17 h2 h3 _x20 _x21)
  have h6 : ¬ p true 0 5 := fun t => c10284 h t h4
  have h7 : ¬ p false 0 5 := fun t => c13375 h _x18 _x12 _x1 _x17 _x6 _x2 h0 t h5 _x9
  exact c5 h h7 h6
theorem c18742 (_x16 : p false 3 4) (_x14 : ¬ p false 2 5) (_x9 : p false 1 4) (_x12 : p false 2 3) (_x6 : p false 0 6) (_x20 : ¬ p false 4 6) (_x1 : p false 0 1) (_x17 : ¬ p false 3 5) (_x13 : p false 2 4) (_x2 : p false 0 2) (_x19 : p false 4 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 3 6 := fun t => c166 h _x6 _x1 _x9 _x13 _x12 t
  have h2 : ¬ p false 1 6 := fun t => c18729 h _x6 _x16 t _x13 _x2 _x19
  have h3 : ¬ p false 0 5 := fun t => c13375 h h1 _x12 _x1 _x17 _x6 _x2 h0 t _x16 _x9
  have h4 : ¬ p false 1 5 := fun t => c68 h _x2 _x1 t _x19 _x16 _x12
  have h5 : ¬ p false 2 6 := fun t => c170 h _x6 _x1 _x9 _x16 _x12 t
  exact c1882 h h3 h4 _x14 _x17 h2 h5 h1 _x20
theorem c18743 (_x9 : p false 1 4) (_x6 : p false 0 6) (_x1 : p false 0 1) (_x2 : p false 0 2) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 2 3 := Classical.byContradiction (fun t => c18740 h t _x6 _x1 _x2 _x31)
  have h2 : p false 2 4 := Classical.byContradiction (fun t => c18619 h t _x2 _x31)
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h4 : ¬ p false 5 6 := fun t => c382 h _x6 _x1 h0 h2 h3 t
  have h5 : ¬ p false 4 6 := fun t => c18737 h t _x1 _x2 _x31
  have h6 : p true 4 6 := Classical.byContradiction (fun t => c20 h h5 t)
  have h7 : p true 1 6 := Classical.byContradiction (fun t => c18733 h t _x1 _x2 _x31)
  have h8 : ¬ p true 0 4 := fun t => c18724 h t _x1 _x2 _x31
  have h9 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h8)
  have h10 : ¬ p false 3 5 := fun t => c18706 h t _x2 _x31
  have h11 : ¬ p false 0 3 := fun t => c18674 h t _x2 _x31
  have h12 : p true 0 3 := Classical.byContradiction (fun t => c3 h h11 t)
  have h13 : ¬ p false 3 6 := fun t => c166 h _x6 _x1 _x9 h2 h1 t
  have h14 : ¬ p false 2 5 := fun t => c18741 h t h13 _x9 h1 h4 _x6 h5 h9 _x1 h10 h11 _x2 h3
  have h15 : ¬ p false 3 4 := fun t => c18742 h t h14 _x9 h1 _x6 h5 _x1 h10 h2 _x2 h3
  have h16 : p true 3 4 := Classical.byContradiction (fun t => c16 h h15 t)
  have h17 : ¬ p true 0 5 := fun t => c569 h t h12 h16 h6 h7 _x31
  have h18 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h17)
  have h19 : ¬ p false 1 6 := fun t => c500 h _x6 h18 h3 h2 h0 t
  have h20 : ¬ p false 1 3 := fun t => c34 h h18 _x1 t h1 h2 h3
  have h21 : ¬ p false 2 6 := fun t => c10571 h t _x1 h4 _x9 h0 h1 h14 h2 _x6 h18
  exact c1722 h h11 h20 h15 h10 h19 h21 h5 h4
theorem c18744 (_x6 : p false 0 6) (_x1 : p false 0 1) (_x2 : p false 0 2) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 4 6 := fun t => c18737 h t _x1 _x2 _x31
  have h2 : p true 4 6 := Classical.byContradiction (fun t => c20 h h1 t)
  have h3 : ¬ p true 0 4 := fun t => c18724 h t _x1 _x2 _x31
  have h4 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h3)
  have h5 : ¬ p false 3 5 := fun t => c18706 h t _x2 _x31
  have h6 : p true 3 5 := Classical.byContradiction (fun t => c17 h h5 t)
  have h7 : ¬ p false 0 3 := fun t => c18674 h t _x2 _x31
  have h8 : p true 0 3 := Classical.byContradiction (fun t => c3 h h7 t)
  have h9 : p false 2 4 := Classical.byContradiction (fun t => c18619 h t _x2 _x31)
  have h10 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h11 : p false 2 3 := Classical.byContradiction (fun t => c18740 h t _x6 _x1 _x2 _x31)
  have h12 : ¬ p false 1 4 := fun t => c18743 h t _x6 _x1 _x2 _x31
  have h13 : p true 1 4 := Classical.byContradiction (fun t => c9 h h12 t)
  have h14 : ¬ p true 0 6 := fun t => c571 h t h8 h6 _x31 h13 h2
  have h15 : ¬ p true 1 3 := fun t => c11418 h h5 h14 t
  have h16 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h15)
  have h17 : ¬ p false 3 6 := fun t => c254 h _x6 h4 h9 h0 h16 t
  have h18 : ¬ p false 0 5 := fun t => c34 h t _x1 h16 h11 h9 h10
  have h19 : p true 3 6 := Classical.byContradiction (fun t => c18 h h17 t)
  have h20 : p true 0 5 := Classical.byContradiction (fun t => c5 h h18 t)
  exact c583 h h20 h8 h19 h2 h13 _x31
theorem c18745 (_x18 : ¬ p false 3 6) (_x16 : p false 3 4) (_x10 : ¬ p false 1 5) (_x14 : ¬ p false 2 5) (_x5 : ¬ p false 0 5) (_x6 : ¬ p false 0 6) (_x20 : ¬ p false 4 6) (_x4 : p false 0 4) (_x17 : ¬ p false 3 5) (_x2 : p false 0 2) : False := by
  have h0 : ¬ p true 1 3 := fun t => c6727 h _x17 _x6 t
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h0)
  have h2 : p false 1 6 := Classical.byContradiction (fun t => c1884 h _x5 _x10 _x14 _x17 _x6 t _x18 _x20)
  have h3 : p false 2 6 := Classical.byContradiction (fun t => c1883 h _x5 _x10 _x14 _x17 _x6 t _x18 _x20)
  exact c218 h _x4 _x2 h3 h2 h1 _x16
theorem c18746 (_x12 : p false 2 3) (_x1 : p false 0 1) (_x2 : p false 0 2) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 3 5 := fun t => c18706 h t _x2 _x31
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h h1 t)
  have h3 : ¬ p false 0 3 := fun t => c18674 h t _x2 _x31
  have h4 : p true 0 3 := Classical.byContradiction (fun t => c3 h h3 t)
  have h5 : ¬ p false 4 6 := fun t => c18737 h t _x1 _x2 _x31
  have h6 : p true 4 6 := Classical.byContradiction (fun t => c20 h h5 t)
  have h7 : ¬ p false 0 6 := fun t => c18744 h t _x1 _x2 _x31
  have h8 : p true 0 6 := Classical.byContradiction (fun t => c6 h h7 t)
  have h9 : ¬ p true 1 4 := fun t => c571 h h8 h4 h2 _x31 t h6
  have h10 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h9)
  have h11 : ¬ p true 1 3 := fun t => c6727 h h1 h7 t
  have h12 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h11)
  have h13 : p true 1 6 := Classical.byContradiction (fun t => c18733 h t _x1 _x2 _x31)
  have h14 : ¬ p true 0 4 := fun t => c18724 h t _x1 _x2 _x31
  have h15 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h14)
  have h16 : p false 2 4 := Classical.byContradiction (fun t => c18619 h t _x2 _x31)
  have h17 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h18 : ¬ p false 0 5 := fun t => c34 h t _x1 h12 _x12 h16 h17
  have h19 : ¬ p false 2 5 := fun t => c36 h h15 _x1 h12 _x12 t h17
  have h20 : ¬ p false 1 5 := fun t => c84 h h15 _x2 _x12 h12 t h17
  have h21 : p true 0 5 := Classical.byContradiction (fun t => c5 h h18 t)
  have h22 : ¬ p true 3 4 := fun t => c569 h h21 h4 t h6 h13 _x31
  have h23 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h22)
  have h24 : p false 3 6 := Classical.byContradiction (fun t => c18745 h t h23 h20 h19 h18 h7 h5 h15 h1 _x2)
  have h25 : ¬ p false 2 6 := fun t => c172 h _x2 _x1 h10 h23 h24 t
  have h26 : ¬ p false 1 6 := fun t => c198 h h15 _x2 h0 t h24 h23
  exact c1885 h h18 h20 h19 h1 h7 h26 h25 h5
theorem c18747 (_x1 : p false 0 1) (_x2 : p false 0 2) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 3 5 := fun t => c18706 h t _x2 _x31
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h h1 t)
  have h3 : ¬ p false 0 3 := fun t => c18674 h t _x2 _x31
  have h4 : p true 0 3 := Classical.byContradiction (fun t => c3 h h3 t)
  have h5 : p false 2 4 := Classical.byContradiction (fun t => c18619 h t _x2 _x31)
  have h6 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h7 : ¬ p true 0 4 := fun t => c18724 h t _x1 _x2 _x31
  have h8 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h7)
  have h9 : p true 1 6 := Classical.byContradiction (fun t => c18733 h t _x1 _x2 _x31)
  have h10 : ¬ p false 4 6 := fun t => c18737 h t _x1 _x2 _x31
  have h11 : p true 4 6 := Classical.byContradiction (fun t => c20 h h10 t)
  have h12 : ¬ p false 0 6 := fun t => c18744 h t _x1 _x2 _x31
  have h13 : p true 0 6 := Classical.byContradiction (fun t => c6 h h12 t)
  have h14 : ¬ p true 1 3 := fun t => c6727 h h1 h12 t
  have h15 : ¬ p true 1 4 := fun t => c571 h h13 h4 h2 _x31 t h11
  have h16 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h14)
  have h17 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h15)
  have h18 : ¬ p false 2 3 := fun t => c18746 h t _x1 _x2 _x31
  have h19 : p true 2 3 := Classical.byContradiction (fun t => c12 h h18 t)
  have h20 : ¬ p true 2 5 := fun t => c359 h h13 h4 h19 t _x31 h9
  have h21 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h20)
  have h22 : ¬ p false 3 4 := fun t => c40 h _x2 _x1 h16 t h6 h21
  have h23 : p true 3 4 := Classical.byContradiction (fun t => c16 h h22 t)
  have h24 : ¬ p true 0 5 := fun t => c569 h t h4 h23 h11 h9 _x31
  have h25 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h24)
  have h26 : ¬ p false 1 6 := fun t => c2090 h t h3 h5 h18 h22 h1 h25 h17 h0 h8 h21
  exact c4202 h h17 h18 h5 h0 _x1 h21 _x2 h26 h12 h25 h8
theorem c18748 (_x5 : p false 0 5) (_x6 : ¬ p false 0 6) (_x2 : p false 0 2) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 3 5 := fun t => c18706 h t _x2 _x31
  have h2 : ¬ p true 1 3 := fun t => c6727 h h1 _x6 t
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h2)
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h5 : ¬ p false 0 1 := fun t => c18747 h t _x2 _x31
  have h6 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t h5)
  have h7 : p true 0 1 := Classical.byContradiction (fun t => c1 h h5 t)
  have h8 : p true 3 5 := Classical.byContradiction (fun t => c17 h h1 t)
  have h9 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h10 : ¬ p false 3 4 := fun t => c70 h _x5 _x2 h0 h3 t h9
  have h11 : p true 3 4 := Classical.byContradiction (fun t => c16 h h10 t)
  have h12 : ¬ p true 1 6 := fun t => c599 h h4 h6 h11 h8 _x31 t
  have h13 : ¬ p true 4 6 := fun t => c527 h h4 h7 _x31 h8 h11 t
  have h14 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h12)
  have h15 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h13)
  exact c438 h _x5 _x2 h0 h14 h15 h9
theorem c18749 (_x16 : ¬ p false 3 4) (_x12 : ¬ p false 2 3) (_x6 : ¬ p false 0 6) (_x2 : p false 0 2) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h2 : ¬ p false 0 5 := fun t => c18748 h t _x6 _x2 _x31
  have h3 : ¬ p false 0 1 := fun t => c18747 h t _x2 _x31
  have h4 : ¬ p false 3 5 := fun t => c18706 h t _x2 _x31
  have h5 : ¬ p true 1 3 := fun t => c6727 h h4 _x6 t
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h5)
  have h7 : ¬ p false 0 4 := fun t => c17144 h t h6 h3
  have h8 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h9 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t h3)
  have h10 : p true 0 1 := Classical.byContradiction (fun t => c1 h h3 t)
  have h11 : p true 3 5 := Classical.byContradiction (fun t => c17 h h4 t)
  have h12 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h13 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h14 : p false 3 6 := Classical.byContradiction (fun t => c967 h h3 h7 h2 _x6 _x12 _x16 h4 t)
  have h15 : ¬ p true 2 5 := fun t => c59 h h9 h10 _x31 t h1 h13
  have h16 : ¬ p true 4 6 := fun t => c527 h h8 h10 _x31 h11 h13 t
  have h17 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h15)
  have h18 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h16)
  exact c772 h h6 h0 h17 h12 h18 h14
theorem c18750 (_x37 : p true 3 4) (_x42 : p true 5 6) (_x16 : p false 3 4) (_x33 : p true 2 3) (_x27 : p true 0 6) (_x2 : p false 0 2) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 0 1 := fun t => c18747 h t _x2 _x31
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t h1)
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h h1 t)
  have h4 : ¬ p false 3 5 := fun t => c18706 h t _x2 _x31
  have h5 : p true 3 5 := Classical.byContradiction (fun t => c17 h h4 t)
  have h6 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h7 : ¬ p true 1 6 := fun t => c599 h _x27 h2 _x37 h5 _x31 t
  have h8 : ¬ p true 2 5 := fun t => c59 h h2 h3 _x31 t _x33 _x37
  have h9 : ¬ p true 3 6 := fun t => c535 h h2 h3 _x31 _x42 t _x37
  have h10 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h7)
  have h11 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h8)
  have h12 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h9)
  exact c770 h h10 h0 h11 h6 _x16 h12
theorem c18751 (_x14 : p false 2 5) (_x20 : p false 4 6) (_x12 : ¬ p false 2 3) (_x6 : ¬ p false 0 6) (_x2 : p false 0 2) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h2 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h3 : p false 3 4 := Classical.byContradiction (fun t => c18749 h t _x12 _x6 _x2 _x31)
  have h4 : ¬ p false 3 5 := fun t => c18706 h t _x2 _x31
  have h5 : ¬ p true 1 3 := fun t => c6727 h h4 _x6 t
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h5)
  have h7 : p true 3 5 := Classical.byContradiction (fun t => c17 h h4 t)
  have h8 : ¬ p false 0 1 := fun t => c18747 h t _x2 _x31
  have h9 : p true 0 1 := Classical.byContradiction (fun t => c1 h h8 t)
  have h10 : ¬ p true 2 6 := fun t => c291 h h1 h9 _x31 h7 h2 t
  have h11 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h10)
  have h12 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h13 : ¬ p false 5 6 := fun t => c788 h h6 h0 h11 t h12 h3
  have h14 : p true 5 6 := Classical.byContradiction (fun t => c21 h h13 t)
  have h15 : ¬ p true 3 4 := fun t => c18750 h t h14 h3 h2 h1 _x2 _x31
  have h16 : ¬ p false 0 3 := fun t => c18674 h t _x2 _x31
  have h17 : p true 0 3 := Classical.byContradiction (fun t => c3 h h16 t)
  have h18 : ¬ p true 1 2 := fun t => c355 h h1 h17 h2 t _x31 h14
  have h19 : ¬ p false 0 5 := fun t => c18748 h t _x6 _x2 _x31
  have h20 : p true 0 5 := Classical.byContradiction (fun t => c5 h h19 t)
  have h21 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t h8)
  have h22 : ¬ p false 3 6 := fun t => c772 h h6 h0 _x14 h12 _x20 t
  have h23 : ¬ p false 1 6 := fun t => c806 h t h6 h3 h12 _x14 h11
  have h24 : p true 3 6 := Classical.byContradiction (fun t => c18 h h22 t)
  have h25 : p true 1 6 := Classical.byContradiction (fun t => c11 h h23 t)
  have h26 : ¬ p true 4 5 := fun t => c581 h h21 h17 h24 h25 _x31 t
  have h27 : ¬ p true 1 4 := fun t => c585 h h21 h17 h24 h14 _x31 t
  have h28 : ¬ p true 4 6 := fun t => c529 h h21 h9 _x31 h7 h24 t
  have h29 : ¬ p true 2 5 := fun t => c287 h h1 h9 _x31 t h2 h24
  have h30 : ¬ p true 0 2 := fun t => c329 h h20 t h2 h24 h25 _x31
  exact c1497 h h30 h18 h29 h10 h27 h15 h26 h28
theorem c18752 (_x14 : ¬ p false 2 5) (_x12 : ¬ p false 2 3) (_x6 : ¬ p false 0 6) (_x2 : p false 0 2) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 3 5 := fun t => c18706 h t _x2 _x31
  have h2 : ¬ p true 1 3 := fun t => c6727 h h1 _x6 t
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h2)
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c17 h h1 t)
  have h5 : ¬ p false 0 1 := fun t => c18747 h t _x2 _x31
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c1 h h5 t)
  have h7 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h8 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h9 : ¬ p true 2 6 := fun t => c291 h h7 h6 _x31 h4 h8 t
  have h10 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h9)
  have h11 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h12 : p false 3 4 := Classical.byContradiction (fun t => c18749 h t _x12 _x6 _x2 _x31)
  have h13 : ¬ p false 5 6 := fun t => c788 h h3 h0 h10 t h11 h12
  have h14 : ¬ p false 0 4 := fun t => c17144 h t h3 h5
  have h15 : ¬ p false 0 3 := fun t => c18674 h t _x2 _x31
  have h16 : p false 2 4 := Classical.byContradiction (fun t => c18619 h t _x2 _x31)
  have h17 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h18 : p false 1 5 := Classical.byContradiction (fun t => c1070 h h5 h15 h14 _x6 t _x14 h1 h13)
  have h19 : ¬ p true 3 6 := fun t => c287 h h7 h6 _x31 h17 h8 t
  have h20 : ¬ p false 3 6 := fun t => c818 h h18 h3 t h10 h16 h11
  exact c18 h h20 h19
theorem c18753 (_x12 : ¬ p false 2 3) (_x6 : ¬ p false 0 6) (_x2 : p false 0 2) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p false 3 5 := fun t => c18706 h t _x2 _x31
  have h1 : ¬ p true 1 3 := fun t => c6727 h h0 _x6 t
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h1)
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h4 : ¬ p false 0 1 := fun t => c18747 h t _x2 _x31
  have h5 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t h4)
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c1 h h4 t)
  have h7 : p true 3 5 := Classical.byContradiction (fun t => c17 h h0 t)
  have h8 : ¬ p false 0 3 := fun t => c18674 h t _x2 _x31
  have h9 : p true 0 3 := Classical.byContradiction (fun t => c3 h h8 t)
  have h10 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h11 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h12 : ¬ p true 2 6 := fun t => c291 h h3 h6 _x31 h7 h11 t
  have h13 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h12)
  have h14 : p false 3 4 := Classical.byContradiction (fun t => c18749 h t _x12 _x6 _x2 _x31)
  have h15 : p false 2 5 := Classical.byContradiction (fun t => c18752 h t _x12 _x6 _x2 _x31)
  have h16 : ¬ p false 1 6 := fun t => c806 h t h2 h14 h10 h15 h13
  have h17 : ¬ p false 4 6 := fun t => c18751 h h15 t _x12 _x6 _x2 _x31
  have h18 : p true 1 6 := Classical.byContradiction (fun t => c11 h h16 t)
  have h19 : p true 4 6 := Classical.byContradiction (fun t => c20 h h17 t)
  exact c573 h h5 h9 h7 _x31 h18 h19
theorem c18754 (_x41 : p true 4 6) (_x14 : p false 2 5) (_x27 : p true 0 6) (_x2 : p false 0 2) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 0 1 := fun t => c18747 h t _x2 _x31
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t h1)
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h h1 t)
  have h4 : ¬ p false 3 5 := fun t => c18706 h t _x2 _x31
  have h5 : p true 3 5 := Classical.byContradiction (fun t => c17 h h4 t)
  have h6 : ¬ p false 0 3 := fun t => c18674 h t _x2 _x31
  have h7 : p true 0 3 := Classical.byContradiction (fun t => c3 h h6 t)
  have h8 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h9 : ¬ p true 1 6 := fun t => c573 h h2 h7 h5 _x31 t _x41
  have h10 : ¬ p true 3 4 := fun t => c527 h _x27 h3 _x31 h5 t _x41
  have h11 : ¬ p true 3 6 := fun t => c529 h h2 h3 _x31 h5 t _x41
  have h12 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h9)
  have h13 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h10)
  have h14 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h11)
  exact c770 h h12 h0 _x14 h8 h13 h14
theorem c18755 (_x33 : p true 2 3) (_x14 : p false 2 5) (_x6 : ¬ p false 0 6) (_x2 : p false 0 2) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 0 1 := fun t => c18747 h t _x2 _x31
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t h1)
  have h3 : ¬ p false 3 5 := fun t => c18706 h t _x2 _x31
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c17 h h3 t)
  have h5 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h6 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h7 : ¬ p true 1 3 := fun t => c6727 h h3 _x6 t
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h7)
  have h9 : p false 2 3 := Classical.byContradiction (fun t => c18753 h t _x6 _x2 _x31)
  have h10 : ¬ p true 4 6 := fun t => c18754 h t _x14 h5 _x2 _x31
  have h11 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h10)
  have h12 : ¬ p false 1 6 := fun t => c794 h t h8 h9 _x14 h6 h11
  have h13 : p true 1 6 := Classical.byContradiction (fun t => c11 h h12 t)
  have h14 : ¬ p true 3 4 := fun t => c599 h h5 h2 t h4 _x31 h13
  have h15 : ¬ p false 3 6 := fun t => c772 h h8 h0 _x14 h6 h11 t
  have h16 : p true 3 6 := Classical.byContradiction (fun t => c18 h h15 t)
  have h17 : ¬ p true 1 4 := fun t => c591 h h5 h2 t _x31 h4 h16
  have h18 : ¬ p false 0 3 := fun t => c18674 h t _x2 _x31
  have h19 : p true 0 3 := Classical.byContradiction (fun t => c3 h h18 t)
  have h20 : ¬ p true 4 5 := fun t => c581 h h2 h19 h16 h13 _x31 t
  have h21 : ¬ p false 0 5 := fun t => c18748 h t _x6 _x2 _x31
  have h22 : p true 0 5 := Classical.byContradiction (fun t => c5 h h21 t)
  have h23 : p true 0 1 := Classical.byContradiction (fun t => c1 h h1 t)
  have h24 : ¬ p true 2 6 := fun t => c291 h h5 h23 _x31 h4 _x33 t
  have h25 : ¬ p true 2 5 := fun t => c287 h h5 h23 _x31 t _x33 h16
  have h26 : ¬ p true 1 2 := fun t => c371 h h5 h22 _x31 t _x33 h16
  have h27 : ¬ p true 0 2 := fun t => c329 h h22 t _x33 h16 h13 _x31
  exact c1497 h h27 h26 h25 h24 h17 h14 h20 h10
theorem c18756 (_x35 : ¬ p true 2 5) (_x36 : ¬ p true 2 6) (_x42 : p true 5 6) (_x33 : ¬ p true 2 3) (_x37 : ¬ p true 3 4) (_x30 : ¬ p true 1 4) (_x40 : ¬ p true 4 5) (_x39 : p true 3 6) (_x41 : ¬ p true 4 6) (_x2 : p false 0 2) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p false 0 1 := fun t => c18747 h t _x2 _x31
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t h0)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h h0 t)
  have h3 : ¬ p false 0 3 := fun t => c18674 h t _x2 _x31
  have h4 : p true 0 3 := Classical.byContradiction (fun t => c3 h h3 t)
  have h5 : p true 0 2 := Classical.byContradiction (fun t => c1492 h t _x33 _x35 _x36 _x30 _x37 _x40 _x41)
  exact c13180 h _x35 _x39 _x31 h2 _x36 h5 _x41 h4 h1 _x42 _x40
theorem c18757 (_x36 : ¬ p true 2 6) (_x42 : p true 5 6) (_x33 : ¬ p true 2 3) (_x32 : p true 1 6) (_x39 : p true 3 6) (_x41 : ¬ p true 4 6) (_x27 : p true 0 6) (_x2 : p false 0 2) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p false 0 1 := fun t => c18747 h t _x2 _x31
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t h0)
  have h2 : ¬ p false 3 5 := fun t => c18706 h t _x2 _x31
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h h2 t)
  have h4 : ¬ p true 3 4 := fun t => c599 h _x27 h1 t h3 _x31 _x32
  have h5 : ¬ p true 1 4 := fun t => c591 h _x27 h1 t _x31 h3 _x39
  have h6 : ¬ p false 0 3 := fun t => c18674 h t _x2 _x31
  have h7 : p true 0 3 := Classical.byContradiction (fun t => c3 h h6 t)
  have h8 : ¬ p true 4 5 := fun t => c581 h h1 h7 _x39 _x32 _x31 t
  have h9 : p true 2 5 := Classical.byContradiction (fun t => c18756 h t _x36 _x42 _x33 h4 h5 h8 _x39 _x41 _x2 _x31)
  have h10 : ¬ p true 1 2 := fun t => c365 h _x27 h7 h3 h9 t _x32
  have h11 : ¬ p true 0 2 := fun t => c333 h h7 t h9 _x31 _x32 _x39
  exact c1502 h h11 h10 _x33 _x36 h5 h4 h8 _x41
theorem c18758 (_x14 : p false 2 5) (_x6 : ¬ p false 0 6) (_x2 : p false 0 2) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 2 3 := Classical.byContradiction (fun t => c18753 h t _x6 _x2 _x31)
  have h2 : ¬ p false 3 5 := fun t => c18706 h t _x2 _x31
  have h3 : ¬ p true 1 3 := fun t => c6727 h h2 _x6 t
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h3)
  have h5 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h6 : ¬ p false 0 1 := fun t => c18747 h t _x2 _x31
  have h7 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t h6)
  have h8 : p true 3 5 := Classical.byContradiction (fun t => c17 h h2 t)
  have h9 : ¬ p false 0 3 := fun t => c18674 h t _x2 _x31
  have h10 : p true 0 3 := Classical.byContradiction (fun t => c3 h h9 t)
  have h11 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h12 : ¬ p true 4 6 := fun t => c18754 h t _x14 h5 _x2 _x31
  have h13 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h12)
  have h14 : ¬ p false 3 6 := fun t => c772 h h4 h0 _x14 h11 h13 t
  have h15 : ¬ p false 1 6 := fun t => c794 h t h4 h1 _x14 h11 h13
  have h16 : p true 3 6 := Classical.byContradiction (fun t => c18 h h14 t)
  have h17 : p true 1 6 := Classical.byContradiction (fun t => c11 h h15 t)
  have h18 : ¬ p true 4 5 := fun t => c581 h h7 h10 h16 h17 _x31 t
  have h19 : ¬ p true 1 4 := fun t => c591 h h5 h7 t _x31 h8 h16
  have h20 : ¬ p true 3 4 := fun t => c599 h h5 h7 t h8 _x31 h17
  have h21 : ¬ p true 2 3 := fun t => c18755 h t _x14 _x6 _x2 _x31
  have h22 : p false 2 6 := Classical.byContradiction (fun t => c17241 h h13 t _x6 h4 h6)
  have h23 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h19)
  have h24 : ¬ p false 5 6 := fun t => c800 h h23 h4 h1 h22 t h11
  have h25 : p true 5 6 := Classical.byContradiction (fun t => c21 h h24 t)
  have h26 : p true 2 6 := Classical.byContradiction (fun t => c18757 h t h25 h21 h17 h16 h12 h5 _x2 _x31)
  have h27 : ¬ p true 1 2 := fun t => c363 h h5 h10 h8 _x31 t h26
  have h28 : ¬ p true 2 5 := fun t => c17147 h h17 h18 h10 _x31 t h26 h5 h6
  have h29 : ¬ p true 0 2 := fun t => c341 h h10 t h26 h17 _x31 h8
  exact c1507 h h29 h27 h21 h28 h19 h20 h18 h12
theorem c18759 (_x32 : p true 1 6) (_x6 : ¬ p false 0 6) (_x2 : p false 0 2) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 3 5 := fun t => c18706 h t _x2 _x31
  have h2 : ¬ p true 1 3 := fun t => c6727 h h1 _x6 t
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h2)
  have h4 : ¬ p false 0 1 := fun t => c18747 h t _x2 _x31
  have h5 : ¬ p false 2 5 := fun t => c18758 h t _x6 _x2 _x31
  have h6 : p false 2 6 := Classical.byContradiction (fun t => c17286 h h5 t _x6 h3 h4)
  have h7 : p false 2 3 := Classical.byContradiction (fun t => c18753 h t _x6 _x2 _x31)
  have h8 : ¬ p false 0 4 := fun t => c17144 h t h3 h4
  have h9 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h10 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t h4)
  have h11 : p true 3 5 := Classical.byContradiction (fun t => c17 h h1 t)
  have h12 : ¬ p false 0 3 := fun t => c18674 h t _x2 _x31
  have h13 : p true 0 3 := Classical.byContradiction (fun t => c3 h h12 t)
  have h14 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h15 : ¬ p true 4 6 := fun t => c573 h h10 h13 h11 _x31 _x32 t
  have h16 : ¬ p true 3 4 := fun t => c599 h h9 h10 t h11 _x31 _x32
  have h17 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h15)
  have h18 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h16)
  have h19 : ¬ p false 1 5 := fun t => c798 h t h3 h7 h6 h17 h14
  have h20 : ¬ p false 5 6 := fun t => c788 h h3 h0 h6 t h14 h18
  exact c1070 h h4 h12 h8 _x6 h19 h5 h1 h20
theorem c18760 (_x6 : ¬ p false 0 6) (_x2 : p false 0 2) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p false 0 1 := fun t => c18747 h t _x2 _x31
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t h0)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h h0 t)
  have h3 : ¬ p false 3 5 := fun t => c18706 h t _x2 _x31
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c17 h h3 t)
  have h5 : ¬ p false 0 3 := fun t => c18674 h t _x2 _x31
  have h6 : p false 2 4 := Classical.byContradiction (fun t => c18619 h t _x2 _x31)
  have h7 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h8 : ¬ p true 1 3 := fun t => c6727 h h3 _x6 t
  have h9 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h8)
  have h10 : ¬ p false 0 4 := fun t => c17144 h t h9 h0
  have h11 : p false 2 3 := Classical.byContradiction (fun t => c18753 h t _x6 _x2 _x31)
  have h12 : ¬ p false 2 5 := fun t => c18758 h t _x6 _x2 _x31
  have h13 : p false 2 6 := Classical.byContradiction (fun t => c17286 h h12 t _x6 h9 h0)
  have h14 : ¬ p true 1 6 := fun t => c18759 h t _x6 _x2 _x31
  have h15 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h14)
  have h16 : ¬ p false 5 6 := fun t => c790 h h15 h9 h11 h6 h7 t
  have h17 : p false 1 5 := Classical.byContradiction (fun t => c1070 h h0 h5 h10 _x6 t h12 h3 h16)
  have h18 : ¬ p false 3 6 := fun t => c818 h h17 h9 t h13 h6 h7
  have h19 : ¬ p false 4 6 := fun t => c798 h h17 h9 h11 h13 t h7
  have h20 : p true 3 6 := Classical.byContradiction (fun t => c18 h h18 t)
  have h21 : p true 4 6 := Classical.byContradiction (fun t => c20 h h19 t)
  exact c529 h h1 h2 _x31 h4 h20 h21
theorem c18761 (_x32 : ¬ p true 1 6) (_x35 : p true 2 5) (_x2 : p false 0 2) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c18760 h t _x2 _x31)
  have h2 : ¬ p false 0 1 := fun t => c18747 h t _x2 _x31
  have h3 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t h2)
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1 h h2 t)
  have h5 : ¬ p false 3 5 := fun t => c18706 h t _x2 _x31
  have h6 : p true 3 5 := Classical.byContradiction (fun t => c17 h h5 t)
  have h7 : ¬ p false 0 3 := fun t => c18674 h t _x2 _x31
  have h8 : p true 0 3 := Classical.byContradiction (fun t => c3 h h7 t)
  have h9 : p false 2 4 := Classical.byContradiction (fun t => c18619 h t _x2 _x31)
  have h10 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h11 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h12 : ¬ p false 0 5 := fun t => c500 h h1 t h10 h9 h0 h11
  have h13 : ¬ p false 3 4 := fun t => c18729 h h1 t h11 h9 _x2 h10
  have h14 : p true 0 5 := Classical.byContradiction (fun t => c5 h h12 t)
  have h15 : p true 3 4 := Classical.byContradiction (fun t => c16 h h13 t)
  have h16 : ¬ p true 1 3 := fun t => c10284 h h14 t
  have h17 : ¬ p true 2 3 := fun t => c59 h h3 h4 _x31 _x35 t h15
  have h18 : ¬ p true 1 2 := fun t => c31 h h3 h4 t _x35 h6 h15
  have h19 : ¬ p true 2 4 := fun t => c61 h h8 h4 _x31 _x35 t h15
  have h20 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h16)
  have h21 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h17)
  have h22 : ¬ p false 5 6 := fun t => c790 h h11 h20 h21 h9 h10 t
  have h23 : p true 5 6 := Classical.byContradiction (fun t => c21 h h22 t)
  have h24 : ¬ p true 4 6 := fun t => c537 h h8 h4 _x31 h23 t h15
  have h25 : ¬ p true 3 6 := fun t => c535 h h3 h4 _x31 h23 t h15
  have h26 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h24)
  have h27 : ¬ p false 1 4 := fun t => c202 h h1 _x2 h21 h20 t h26
  have h28 : p true 1 4 := Classical.byContradiction (fun t => c9 h h27 t)
  have h29 : ¬ p true 0 6 := fun t => c515 h t h4 h28 h15 h6 h23
  have h30 : p true 0 2 := Classical.byContradiction (fun t => c17876 h h29 h6 _x32 h25 h28 h18 h19 h15 h8 h3 h4 t _x31)
  exact c101 h h8 h30 _x35 _x31 h28 h15
theorem c18762 (_x42 : p true 5 6) (_x20 : p false 4 6) (_x32 : p true 1 6) (_x35 : p true 2 5) (_x6 : p false 0 6) (_x25 : p true 0 4) (_x22 : p true 0 1) (_x38 : p true 3 5) (_x24 : p true 0 3) (_x13 : p false 2 4) (_x2 : p false 0 2) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p true 2 6 := fun t => c301 h _x24 _x22 _x32 t _x35 _x38
  have h2 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h1)
  have h3 : ¬ p true 3 4 := fun t => c547 h _x25 _x22 _x32 _x42 _x38 t
  have h4 : ¬ p true 1 4 := fun t => c577 h _x25 _x24 _x38 _x42 _x32 t
  have h5 : ¬ p true 2 3 := fun t => c307 h _x24 _x22 _x32 _x42 _x35 t
  have h6 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h3)
  have h7 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h4)
  have h8 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h5)
  have h9 : ¬ p false 1 3 := fun t => c190 h _x6 _x2 h0 t h6 _x20
  have h10 : ¬ p true 1 3 := fun t => c10563 h h6 h2 _x22 _x42 h7 h0 h8 _x35 _x13 _x6 t
  exact c8 h h9 h10
theorem c18763 (_x35 : p true 2 5) (_x2 : p false 0 2) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c18760 h t _x2 _x31)
  have h2 : ¬ p false 0 1 := fun t => c18747 h t _x2 _x31
  have h3 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t h2)
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1 h h2 t)
  have h5 : ¬ p false 3 5 := fun t => c18706 h t _x2 _x31
  have h6 : p true 3 5 := Classical.byContradiction (fun t => c17 h h5 t)
  have h7 : ¬ p false 0 3 := fun t => c18674 h t _x2 _x31
  have h8 : p true 0 3 := Classical.byContradiction (fun t => c3 h h7 t)
  have h9 : p false 2 4 := Classical.byContradiction (fun t => c18619 h t _x2 _x31)
  have h10 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h11 : p true 1 6 := Classical.byContradiction (fun t => c18761 h t _x35 _x2 _x31)
  have h12 : ¬ p true 4 6 := fun t => c573 h h3 h8 h6 _x31 h11 t
  have h13 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h12)
  have h14 : ¬ p false 1 5 := fun t => c434 h h1 _x2 h0 t h10 h13
  have h15 : ¬ p true 5 6 := fun t => c18762 h t h13 h11 _x35 h1 h3 h4 h6 h8 h9 _x2
  have h16 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h15)
  have h17 : ¬ p false 1 4 := fun t => c430 h h1 _x2 h0 t h10 h16
  have h18 : p true 1 4 := Classical.byContradiction (fun t => c9 h h17 t)
  have h19 : ¬ p true 2 3 := fun t => c121 h h3 h8 t _x35 _x31 h18
  have h20 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h19)
  have h21 : ¬ p true 1 3 := fun t => c11163 h h10 h16 h5 h2 h20 h0 h9 h1 t
  have h22 : ¬ p false 3 4 := fun t => c622 h h1 _x2 h20 t h10 h16
  have h23 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h21)
  have h24 : ¬ p false 3 6 := fun t => c760 h h23 h0 h9 h10 h16 t
  have h25 : ¬ p false 1 6 := fun t => c790 h t h23 h20 h9 h10 h16
  exact c1218 h h2 h17 h14 h25 h7 h22 h5 h24
theorem c18764 (_x12 : p false 2 3) (_x21 : p false 5 6) (_x20 : p false 4 6) (_x14 : p false 2 5) (_x6 : p false 0 6) (_x1 : ¬ p false 0 1) (_x17 : ¬ p false 3 5) (_x3 : ¬ p false 0 3) (_x13 : p false 2 4) (_x2 : p false 0 2) (_x19 : p false 4 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 1 5 := fun t => c434 h _x6 _x2 h0 t _x19 _x20
  have h2 : ¬ p true 1 3 := fun t => c11163 h _x19 _x21 _x17 _x1 _x12 h0 _x13 _x6 t
  have h3 : ¬ p false 3 4 := fun t => c622 h _x6 _x2 _x12 t _x19 _x21
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h2)
  have h5 : p false 3 6 := Classical.byContradiction (fun t => c16619 h _x12 _x21 h3 _x3 _x19 t _x20 _x17 h4 h1 _x14 _x1)
  exact c760 h h4 h0 _x13 _x19 _x21 h5
theorem c18765 (_x8 : p false 1 3) (_x12 : ¬ p false 2 3) (_x21 : p false 5 6) (_x20 : p false 4 6) (_x32 : p true 1 6) (_x6 : p false 0 6) (_x1 : ¬ p false 0 1) (_x17 : ¬ p false 3 5) (_x3 : ¬ p false 0 3) (_x13 : p false 2 4) (_x2 : p false 0 2) (_x19 : p false 4 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 1 4 := fun t => c430 h _x6 _x2 h0 t _x19 _x21
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c9 h h1 t)
  have h3 : ¬ p false 1 5 := fun t => c434 h _x6 _x2 h0 t _x19 _x20
  have h4 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h5 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h6 : ¬ p false 3 4 := fun t => c190 h _x6 _x2 h0 _x8 t _x20
  have h7 : ¬ p false 3 6 := fun t => c760 h _x8 h0 _x13 _x19 _x21 t
  have h8 : p false 1 6 := Classical.byContradiction (fun t => c1221 h _x1 h1 h3 t _x3 _x12 h6 _x17)
  have h9 : p true 3 6 := Classical.byContradiction (fun t => c18 h h7 t)
  have h10 : ¬ p false 0 5 := fun t => c500 h _x6 t _x19 _x13 h0 h8
  have h11 : ¬ p true 0 5 := fun t => c593 h t h4 h2 _x32 h9 h5
  exact c5 h h10 h11
theorem c18766 (_x21 : p false 5 6) (_x32 : p true 1 6) (_x2 : p false 0 2) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 3 5 := fun t => c18706 h t _x2 _x31
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h h1 t)
  have h3 : ¬ p false 0 1 := fun t => c18747 h t _x2 _x31
  have h4 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t h3)
  have h5 : ¬ p false 0 3 := fun t => c18674 h t _x2 _x31
  have h6 : p true 0 3 := Classical.byContradiction (fun t => c3 h h5 t)
  have h7 : ¬ p true 4 6 := fun t => c573 h h4 h6 h2 _x31 _x32 t
  have h8 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h7)
  have h9 : ¬ p true 2 5 := fun t => c18763 h t _x2 _x31
  have h10 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h9)
  have h11 : p false 0 6 := Classical.byContradiction (fun t => c18760 h t _x2 _x31)
  have h12 : p true 0 1 := Classical.byContradiction (fun t => c1 h h3 t)
  have h13 : p false 2 4 := Classical.byContradiction (fun t => c18619 h t _x2 _x31)
  have h14 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h15 : ¬ p false 1 4 := fun t => c430 h h11 _x2 h0 t h14 _x21
  have h16 : p true 1 4 := Classical.byContradiction (fun t => c9 h h15 t)
  have h17 : ¬ p true 5 6 := fun t => c577 h h4 h6 h2 t _x32 h16
  have h18 : ¬ p false 2 3 := fun t => c18764 h t _x21 h8 h10 h11 h3 h1 h5 h13 _x2 h14
  have h19 : p true 2 3 := Classical.byContradiction (fun t => c12 h h18 t)
  have h20 : ¬ p true 2 4 := fun t => c63 h h4 h12 _x31 h2 h19 t
  have h21 : ¬ p false 1 3 := fun t => c18765 h t h18 _x21 h8 _x32 h11 h3 h1 h5 h13 _x2 h14
  have h22 : p true 1 3 := Classical.byContradiction (fun t => c8 h h21 t)
  have h23 : ¬ p true 0 5 := fun t => c10284 h t h22
  have h24 : p false 3 6 := Classical.byContradiction (fun t => c10646 h h17 h7 h3 h18 t h1 h10 h20 h11 h22)
  have h25 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h23)
  have h26 : ¬ p false 3 4 := fun t => c636 h h25 _x2 h13 t h24 _x21
  have h27 : p false 1 6 := Classical.byContradiction (fun t => c10624 h h8 t h14 h3 h15 h26 h24 h1 h10 h13 h22)
  exact c500 h h11 h25 h14 h13 h0 h27
theorem c18767 (_x32 : p true 1 6) (_x2 : p false 0 2) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p true 2 5 := fun t => c18763 h t _x2 _x31
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h1)
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c18760 h t _x2 _x31)
  have h4 : ¬ p false 0 1 := fun t => c18747 h t _x2 _x31
  have h5 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t h4)
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c1 h h4 t)
  have h7 : ¬ p false 3 5 := fun t => c18706 h t _x2 _x31
  have h8 : p true 3 5 := Classical.byContradiction (fun t => c17 h h7 t)
  have h9 : ¬ p false 0 3 := fun t => c18674 h t _x2 _x31
  have h10 : p true 0 3 := Classical.byContradiction (fun t => c3 h h9 t)
  have h11 : ¬ p true 4 6 := fun t => c573 h h5 h10 h8 _x31 _x32 t
  have h12 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h11)
  have h13 : ¬ p false 5 6 := fun t => c18766 h t _x32 _x2 _x31
  have h14 : p true 5 6 := Classical.byContradiction (fun t => c21 h h13 t)
  have h15 : ¬ p true 3 4 := fun t => c547 h h5 h6 _x32 h14 h8 t
  have h16 : ¬ p true 1 4 := fun t => c577 h h5 h10 h8 h14 _x32 t
  have h17 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h15)
  have h18 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h16)
  have h19 : ¬ p false 1 3 := fun t => c190 h h3 _x2 h0 t h17 h12
  have h20 : ¬ p false 0 5 := fun t => c494 h h3 t h2 h0 h18 h12
  have h21 : p true 1 3 := Classical.byContradiction (fun t => c8 h h19 t)
  have h22 : p true 0 5 := Classical.byContradiction (fun t => c5 h h20 t)
  exact c10284 h h22 h21
theorem c18768 (_x41 : ¬ p true 4 6) (_x2 : p false 0 2) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c18760 h t _x2 _x31)
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c18619 h t _x2 _x31)
  have h4 : ¬ p true 1 6 := fun t => c18767 h t _x2 _x31
  have h5 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h4)
  have h6 : ¬ p false 0 5 := fun t => c500 h h1 t h2 h3 h0 h5
  have h7 : p true 0 5 := Classical.byContradiction (fun t => c5 h h6 t)
  have h8 : ¬ p true 1 3 := fun t => c10284 h h7 t
  have h9 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h8)
  have h10 : ¬ p true 2 5 := fun t => c18763 h t _x2 _x31
  have h11 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h10)
  have h12 : ¬ p false 1 4 := fun t => c454 h h1 _x2 h11 h2 t h5
  have h13 : p true 1 4 := Classical.byContradiction (fun t => c9 h h12 t)
  have h14 : ¬ p false 3 4 := fun t => c18729 h h1 t h5 h3 _x2 h2
  have h15 : p true 3 4 := Classical.byContradiction (fun t => c16 h h14 t)
  have h16 : ¬ p false 0 1 := fun t => c18747 h t _x2 _x31
  have h17 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t h16)
  have h18 : p true 0 1 := Classical.byContradiction (fun t => c1 h h16 t)
  have h19 : ¬ p false 3 5 := fun t => c18706 h t _x2 _x31
  have h20 : p true 3 5 := Classical.byContradiction (fun t => c17 h h19 t)
  have h21 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h22 : ¬ p false 3 6 := fun t => c772 h h9 h0 h11 h2 h21 t
  have h23 : ¬ p false 2 3 := fun t => c794 h h5 h9 t h11 h2 h21
  have h24 : p true 3 6 := Classical.byContradiction (fun t => c18 h h22 t)
  have h25 : p true 2 3 := Classical.byContradiction (fun t => c12 h h23 t)
  have h26 : ¬ p true 0 6 := fun t => c591 h t h17 h13 _x31 h20 h24
  have h27 : ¬ p true 2 4 := fun t => c63 h h17 h18 _x31 h20 h25 t
  have h28 : ¬ p true 0 2 := fun t => c89 h h17 t h25 h20 _x31 h13
  have h29 : ¬ p true 1 2 := fun t => c131 h h7 h17 h13 t h25 h20
  exact c16640 h h13 h29 h27 h25 h7 h4 _x41 h15 h28 h24 h26 h18
theorem c18769 (_x2 : p false 0 2) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h2 : p false 2 4 := Classical.byContradiction (fun t => c18619 h t _x2 _x31)
  have h3 : ¬ p false 0 3 := fun t => c18674 h t _x2 _x31
  have h4 : p true 0 3 := Classical.byContradiction (fun t => c3 h h3 t)
  have h5 : ¬ p false 3 5 := fun t => c18706 h t _x2 _x31
  have h6 : p true 3 5 := Classical.byContradiction (fun t => c17 h h5 t)
  have h7 : ¬ p false 0 1 := fun t => c18747 h t _x2 _x31
  have h8 : p true 0 1 := Classical.byContradiction (fun t => c1 h h7 t)
  have h9 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t h7)
  have h10 : p false 0 6 := Classical.byContradiction (fun t => c18760 h t _x2 _x31)
  have h11 : ¬ p true 1 6 := fun t => c18767 h t _x2 _x31
  have h12 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h11)
  have h13 : ¬ p false 0 5 := fun t => c500 h h10 t h1 h2 h0 h12
  have h14 : ¬ p false 3 4 := fun t => c18729 h h10 t h12 h2 _x2 h1
  have h15 : p true 0 5 := Classical.byContradiction (fun t => c5 h h13 t)
  have h16 : p true 3 4 := Classical.byContradiction (fun t => c16 h h14 t)
  have h17 : ¬ p true 1 3 := fun t => c10284 h h15 t
  have h18 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h17)
  have h19 : p true 4 6 := Classical.byContradiction (fun t => c18768 h t _x2 _x31)
  have h20 : ¬ p true 3 6 := fun t => c529 h h9 h8 _x31 h6 t h19
  have h21 : ¬ p true 5 6 := fun t => c537 h h4 h8 _x31 t h19 h16
  have h22 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h20)
  have h23 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h21)
  exact c760 h h18 h0 h2 h1 h23 h22
theorem c18770 (_x37 : p true 3 4) (_x18 : p false 3 6) (_x22 : p true 0 1) (_x26 : p true 0 5) (_x11 : p false 1 6) (_x38 : p true 3 5) (_x8 : p false 1 3) (_x41 : p true 4 6) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c2 h h1 t)
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h4 : ¬ p true 2 6 := fun t => c663 h _x26 h2 t _x41 _x37 _x38
  have h5 : ¬ p true 0 6 := fun t => c527 h t _x22 _x31 _x38 _x37 _x41
  have h6 : ¬ p true 2 4 := fun t => c65 h h2 _x22 _x31 _x38 _x37 t
  have h7 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h4)
  have h8 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h5)
  have h9 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h6)
  have h10 : ¬ p false 3 5 := fun t => c814 h _x11 _x8 t h3 h9 h7
  have h11 : ¬ p false 1 5 := fun t => c818 h t _x8 _x18 h7 h9 h3
  have h12 : ¬ p false 0 5 := fun t => c500 h h8 t h3 h9 h0 _x11
  have h13 : ¬ p false 0 4 := fun t => c254 h h8 t h9 h0 _x8 _x18
  have h14 : ¬ p false 5 6 := fun t => c760 h _x8 h0 h9 h3 t _x18
  have h15 : p true 5 6 := Classical.byContradiction (fun t => c21 h h14 t)
  have h16 : ¬ p true 0 3 := fun t => c537 h t _x22 _x31 h15 _x41 _x37
  have h17 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h16)
  have h18 : ¬ p false 1 4 := fun t => c230 h h8 h17 _x8 t h9 h7
  have h19 : ¬ p false 4 6 := fun t => c226 h h8 h17 _x8 h0 h9 t
  have h20 : ¬ p false 3 4 := fun t => c244 h h8 h17 t h9 h0 _x11
  exact c1774 h h13 h18 h20 h19 h12 h11 h10 h14
theorem c18771 (_x6 : p false 0 6) (_x17 : ¬ p false 3 5) (_x13 : p false 2 4) (_x10 : ¬ p false 1 5) (_x4 : ¬ p false 0 4) (_x21 : ¬ p false 5 6) (_x15 : p false 2 6) (_x14 : ¬ p false 2 5) (_x16 : p false 3 4) (_x11 : p false 1 6) (_x8 : p false 1 3) (_x2 : ¬ p false 0 2) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 0 3 := fun t => c244 h _x6 t _x16 _x13 h0 _x11
  have h2 : ¬ p false 0 1 := fun t => c158 h _x6 t _x8 _x16 _x13 _x15
  exact c1085 h h2 _x2 h1 _x4 _x10 _x14 _x17 _x21
theorem c18772 (_x17 : ¬ p false 3 5) (_x13 : p false 2 4) (_x2 : ¬ p false 0 2) (_x10 : ¬ p false 1 5) (_x4 : ¬ p false 0 4) (_x21 : ¬ p false 5 6) (_x15 : p false 2 6) (_x14 : ¬ p false 2 5) (_x16 : p false 3 4) (_x11 : p false 1 6) (_x8 : p false 1 3) : False := by
  have h0 : ¬ p false 0 6 := fun t => c18771 h t _x17 _x13 _x10 _x4 _x21 _x15 _x14 _x16 _x11 _x8 _x2
  have h1 : p false 0 3 := Classical.byContradiction (fun t => c1065 h _x2 t _x4 h0 _x10 _x14 _x17 _x21)
  have h2 : p false 0 1 := Classical.byContradiction (fun t => c1075 h t _x2 _x4 h0 _x10 _x14 _x17 _x21)
  exact c180 h h1 h2 _x11 _x15 _x13 _x16
theorem c18773 (_x22 : p true 0 1) (_x26 : p true 0 5) (_x25 : p true 0 4) (_x11 : p false 1 6) (_x38 : p true 3 5) (_x8 : p false 1 3) (_x41 : p true 4 6) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c2 h h1 t)
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h4 : ¬ p true 3 6 := fun t => c529 h _x25 _x22 _x31 _x38 t _x41
  have h5 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h4)
  have h6 : ¬ p true 3 4 := fun t => c18770 h t h5 _x22 _x26 _x11 _x38 _x8 _x41 _x31
  have h7 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h6)
  have h8 : ¬ p false 2 5 := fun t => c770 h _x11 h0 t h3 h7 h5
  have h9 : p true 2 5 := Classical.byContradiction (fun t => c14 h h8 t)
  have h10 : ¬ p true 2 6 := fun t => c409 h _x25 _x22 _x31 h9 t _x41
  have h11 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h10)
  have h12 : ¬ p false 5 6 := fun t => c788 h _x8 h0 h11 t h3 h7
  have h13 : ¬ p false 0 4 := fun t => c17706 h t h5 h7 _x8 h11
  have h14 : ¬ p false 1 5 := fun t => c778 h t h0 h11 h5 h7 h3
  have h15 : p true 5 6 := Classical.byContradiction (fun t => c21 h h12 t)
  have h16 : ¬ p true 2 3 := fun t => c629 h _x25 h2 t _x38 h15 _x41
  have h17 : ¬ p true 2 4 := fun t => c417 h h2 _x22 _x31 h15 _x41 t
  have h18 : ¬ p true 1 4 := fun t => c405 h h2 _x22 t _x41 h15 h9
  have h19 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h16)
  have h20 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h17)
  have h21 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h18)
  have h22 : ¬ p false 3 5 := fun t => c844 h _x11 h21 h3 t h19 h11
  exact c18772 h h22 h20 h1 h14 h13 h12 h11 h8 h7 _x11 _x8
theorem c18775 (_x35 : p true 2 5) (_x30 : ¬ p true 1 4) (_x37 : ¬ p true 3 4) (_x36 : p true 2 6) (_x28 : ¬ p true 1 2) (_x22 : ¬ p true 0 1) (_x26 : p true 0 5) (_x25 : p true 0 4) (_x32 : ¬ p true 1 6) (_x38 : p true 3 5) (_x41 : p true 4 6) (_x23 : p true 0 2) : False := by
  have h0 : ¬ p true 3 6 := fun t => c649 h _x25 _x23 _x35 _x38 t _x41
  have h1 : ¬ p true 0 3 := fun t => c693 h _x25 t _x38 _x35 _x36 _x41
  exact c8147 h h1 _x30 _x32 _x37 _x22 _x28 _x36 h0 _x25 _x41 _x26
theorem c18776 (_x15 : ¬ p false 2 6) (_x16 : p false 3 4) (_x21 : ¬ p false 5 6) (_x26 : p true 0 5) (_x25 : p true 0 4) (_x32 : ¬ p true 1 6) (_x38 : p true 3 5) (_x8 : p false 1 3) (_x41 : p true 4 6) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h2 : ¬ p true 0 1 := fun t => c18773 h t _x26 _x25 h1 _x38 _x8 _x41 _x31
  have h3 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h2)
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h5 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h6 : p true 0 2 := Classical.byContradiction (fun t => c2 h h5 t)
  have h7 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h8 : ¬ p true 2 3 := fun t => c629 h _x25 h6 t _x38 h7 _x41
  have h9 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h8)
  have h10 : ¬ p false 0 5 := fun t => c22 h t h3 h0 h9 _x16 h4
  have h11 : ¬ p true 1 2 := fun t => c437 h _x25 h6 t _x31 h7 _x41
  have h12 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h13 : ¬ p true 3 4 := fun t => c667 h _x25 h6 h12 h7 _x38 t
  have h14 : ¬ p true 1 4 := fun t => c463 h _x26 h6 h12 _x41 t _x31
  have h15 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h14)
  have h16 : ¬ p true 2 5 := fun t => c18775 h t h14 h13 h12 h11 h2 _x26 _x25 _x32 _x38 _x41 h6
  have h17 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h16)
  have h18 : ¬ p false 0 3 := fun t => c54 h t h3 h15 h4 h17 h9
  have h19 : ¬ p false 3 6 := fun t => c770 h h1 h0 h17 h4 _x16 t
  have h20 : ¬ p false 4 6 := fun t => c794 h h1 _x8 h9 h17 h4 t
  have h21 : p false 0 4 := Classical.byContradiction (fun t => c1112 h h5 h18 t h10 _x15 h19 h20 _x21)
  exact c36 h h21 h3 _x8 h9 h17 h4
theorem c18777 (_x13 : p false 2 4) (_x10 : ¬ p false 1 5) (_x4 : ¬ p false 0 4) (_x15 : p false 2 6) (_x16 : p false 3 4) (_x21 : ¬ p false 5 6) (_x11 : p false 1 6) (_x8 : p false 1 3) (_x31 : p true 1 5) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h1 : ¬ p false 2 5 := fun t => c806 h _x11 _x8 _x16 h0 t _x15
  have h2 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h3 : p false 3 5 := Classical.byContradiction (fun t => c18772 h t _x13 h2 _x10 _x4 _x21 _x15 h1 _x16 _x11 _x8)
  exact c814 h _x11 _x8 h3 h0 _x13 _x15
theorem c18778 (_x16 : p false 3 4) (_x21 : ¬ p false 5 6) (_x26 : p true 0 5) (_x25 : p true 0 4) (_x32 : ¬ p true 1 6) (_x38 : p true 3 5) (_x8 : p false 1 3) (_x41 : p true 4 6) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c2 h h1 t)
  have h3 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h4 : ¬ p true 2 3 := fun t => c629 h _x25 h2 t _x38 h3 _x41
  have h5 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h4)
  have h6 : ¬ p true 1 2 := fun t => c437 h _x25 h2 t _x31 h3 _x41
  have h7 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h8 : ¬ p true 0 1 := fun t => c18773 h t _x26 _x25 h7 _x38 _x8 _x41 _x31
  have h9 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h8)
  have h10 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h11 : ¬ p false 0 5 := fun t => c22 h t h9 h0 h5 _x16 h10
  have h12 : p false 2 6 := Classical.byContradiction (fun t => c18776 h t _x16 _x21 _x26 _x25 _x32 _x38 _x8 _x41 _x31)
  have h13 : ¬ p false 2 5 := fun t => c806 h h7 _x8 _x16 h10 t h12
  have h14 : ¬ p false 0 4 := fun t => c178 h t h9 h7 h12 h5 _x16
  have h15 : ¬ p false 1 5 := fun t => c860 h h7 t h10 _x16 h5 h12
  have h16 : ¬ p false 2 4 := fun t => c18777 h t h15 h14 h12 _x16 _x21 h7 _x8 _x31
  have h17 : p true 2 5 := Classical.byContradiction (fun t => c14 h h13 t)
  have h18 : p true 2 4 := Classical.byContradiction (fun t => c13 h h16 t)
  have h19 : ¬ p true 3 6 := fun t => c649 h _x25 h2 h17 _x38 t _x41
  have h20 : ¬ p true 0 3 := fun t => c645 h t h2 h18 _x41 h3 _x38
  have h21 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h20)
  have h22 : ¬ p false 4 6 := fun t => c152 h h21 h9 h0 h12 t _x16
  have h23 : p false 1 4 := Classical.byContradiction (fun t => c1780 h h14 t h16 h22 h11 h15 h13 _x21)
  have h24 : ¬ p false 0 6 := fun t => c170 h t h9 h23 _x16 h5 h12
  have h25 : p true 0 6 := Classical.byContradiction (fun t => c6 h h24 t)
  have h26 : ¬ p true 3 4 := fun t => c647 h h25 h2 h17 _x38 t _x41
  have h27 : ¬ p true 1 4 := fun t => c451 h h25 h2 h17 _x31 t _x41
  exact c17607 h h19 h8 h18 h26 h4 h3 _x32 h6 h27 _x41 h2
theorem c18779 (_x9 : p false 1 4) (_x4 : ¬ p false 0 4) (_x10 : ¬ p false 1 5) (_x13 : ¬ p false 2 4) (_x3 : p false 0 3) (_x18 : p false 3 6) (_x15 : p false 2 6) (_x16 : ¬ p false 3 4) (_x12 : p false 2 3) (_x21 : ¬ p false 5 6) (_x1 : p false 0 1) (_x11 : p false 1 6) (_x19 : p false 4 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 3 5 := fun t => c780 h _x9 h0 _x15 _x18 t _x19
  have h2 : ¬ p false 4 6 := fun t => c174 h _x3 _x1 _x9 t _x15 _x12
  have h3 : ¬ p false 0 5 := fun t => c578 h t _x3 _x18 _x11 _x9 _x19
  exact c1769 h _x4 _x13 _x16 h2 h3 _x10 h1 _x21
theorem c18780 (_x4 : ¬ p false 0 4) (_x10 : ¬ p false 1 5) (_x13 : ¬ p false 2 4) (_x6 : p false 0 6) (_x3 : p false 0 3) (_x18 : p false 3 6) (_x14 : ¬ p false 2 5) (_x15 : p false 2 6) (_x16 : ¬ p false 3 4) (_x12 : p false 2 3) (_x21 : ¬ p false 5 6) (_x1 : p false 0 1) (_x11 : p false 1 6) (_x8 : p false 1 3) (_x19 : p false 4 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 1 4 := fun t => c18779 h t _x4 _x10 _x13 _x3 _x18 _x15 _x16 _x12 _x21 _x1 _x11 _x19
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c1782 h _x4 h1 _x13 _x16 _x10 _x14 t _x21)
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c1785 h _x4 h1 _x13 _x16 t _x10 _x14 _x21)
  exact c378 h _x6 h3 h2 _x8 h0 _x15
theorem c18781 (_x10 : ¬ p false 1 5) (_x13 : ¬ p false 2 4) (_x6 : p false 0 6) (_x3 : p false 0 3) (_x18 : p false 3 6) (_x14 : ¬ p false 2 5) (_x15 : p false 2 6) (_x16 : ¬ p false 3 4) (_x12 : p false 2 3) (_x21 : ¬ p false 5 6) (_x1 : p false 0 1) (_x11 : p false 1 6) (_x8 : p false 1 3) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c2 h h1 t)
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h4 : p false 0 4 := Classical.byContradiction (fun t => c18780 h t _x10 _x13 _x6 _x3 _x18 _x14 _x15 _x16 _x12 _x21 _x1 _x11 _x8 h3)
  have h5 : ¬ p false 4 6 := fun t => c228 h h4 _x3 _x8 h0 _x15 t
  have h6 : ¬ p false 3 5 := fun t => c24 h h4 _x1 h0 _x12 t h3
  exact c17447 h _x21 h5 _x10 _x14 _x16 _x13 h6 _x18 h4 h2 _x15
theorem c18782 (_x10 : p false 1 5) (_x6 : p false 0 6) (_x3 : p false 0 3) (_x18 : p false 3 6) (_x14 : ¬ p false 2 5) (_x15 : p false 2 6) (_x16 : ¬ p false 3 4) (_x12 : p false 2 3) (_x21 : ¬ p false 5 6) (_x1 : p false 0 1) (_x8 : p false 1 3) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 0 5 := fun t => c368 h t _x3 _x18 _x15 h0 _x10
  have h2 : ¬ p false 3 5 := fun t => c290 h _x6 _x1 _x10 t _x12 _x15
  exact c17635 h _x18 _x21 _x15 _x3 _x12 _x16 _x1 _x6 _x14 h2 h1 _x8
theorem c18783 (_x14 : ¬ p false 2 5) (_x15 : p false 2 6) (_x16 : ¬ p false 3 4) (_x21 : ¬ p false 5 6) (_x1 : p false 0 1) (_x25 : p true 0 4) (_x11 : p false 1 6) (_x38 : p true 3 5) (_x8 : p false 1 3) (_x41 : p true 4 6) (_x31 : p true 1 5) : False := by
  have h0 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h1 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c2 h h1 t)
  have h3 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h4 : ¬ p true 2 3 := fun t => c629 h _x25 h2 t _x38 h3 _x41
  have h5 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h4)
  have h6 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h7 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h8 : ¬ p true 3 6 := fun t => c649 h _x25 h2 h7 _x38 t _x41
  have h9 : ¬ p true 0 3 := fun t => c657 h t h2 h7 h3 _x41 h0
  have h10 : ¬ p true 0 6 := fun t => c647 h t h2 h7 _x38 h0 _x41
  have h11 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h8)
  have h12 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h9)
  have h13 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h10)
  have h14 : ¬ p false 1 5 := fun t => c18782 h t h13 h12 h11 _x14 _x15 _x16 h5 _x21 _x1 _x8
  have h15 : p false 2 4 := Classical.byContradiction (fun t => c18781 h h14 t h13 h12 h11 _x14 _x15 _x16 h5 _x21 _x1 _x11 _x8 _x31)
  have h16 : ¬ p false 0 5 := fun t => c34 h t _x1 _x8 h5 h15 h6
  have h17 : ¬ p false 3 5 := fun t => c814 h _x11 _x8 t h6 h15 _x15
  exact c17635 h h11 _x21 _x15 h12 h5 _x16 _x1 h13 _x14 h17 h16 _x8
theorem c18784 (_x9 : p false 1 4) (_x21 : ¬ p false 5 6) (_x26 : p true 0 5) (_x25 : p true 0 4) (_x32 : ¬ p true 1 6) (_x38 : p true 3 5) (_x8 : p false 1 3) (_x41 : p true 4 6) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h1 : ¬ p true 0 1 := fun t => c18773 h t _x26 _x25 h0 _x38 _x8 _x41 _x31
  have h2 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h1)
  have h3 : ¬ p false 3 4 := fun t => c18778 h t _x21 _x26 _x25 _x32 _x38 _x8 _x41 _x31
  have h4 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h5 : p true 0 2 := Classical.byContradiction (fun t => c2 h h4 t)
  have h6 : p true 3 4 := Classical.byContradiction (fun t => c16 h h3 t)
  have h7 : ¬ p true 2 6 := fun t => c663 h _x26 h5 t _x41 h6 _x38
  have h8 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h7)
  have h9 : p false 2 5 := Classical.byContradiction (fun t => c18783 h t h8 h3 _x21 h2 _x25 h0 _x38 _x8 _x41 _x31)
  have h10 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h11 : ¬ p true 2 3 := fun t => c629 h _x25 h5 t _x38 h10 _x41
  have h12 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h11)
  have h13 : ¬ p true 1 3 := fun t => c10284 h _x26 t
  have h14 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h15 : ¬ p false 0 3 := fun t => c54 h t h2 _x9 h14 h9 h12
  have h16 : ¬ p false 3 6 := fun t => c820 h _x9 _x8 t h8 h9 h14
  have h17 : p true 0 3 := Classical.byContradiction (fun t => c3 h h15 t)
  have h18 : p true 3 6 := Classical.byContradiction (fun t => c18 h h16 t)
  have h19 : ¬ p true 2 4 := fun t => c645 h h17 h5 t _x41 h10 _x38
  have h20 : ¬ p true 1 4 := fun t => c583 h _x26 h17 h18 _x41 t _x31
  exact c13795 h h7 h19 h20 h18 h11 _x41 h1 _x25 _x38 _x32 h13
theorem c18785 (_x13 : p false 2 4) (_x9 : ¬ p false 1 4) (_x20 : ¬ p false 4 6) (_x4 : ¬ p false 0 4) (_x15 : p false 2 6) (_x16 : ¬ p false 3 4) (_x12 : p false 2 3) (_x21 : ¬ p false 5 6) (_x1 : p false 0 1) (_x26 : p true 0 5) (_x11 : p false 1 6) (_x8 : p false 1 3) (_x41 : p true 4 6) (_x31 : p true 1 5) : False := by
  have h0 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h2 : ¬ p false 0 5 := fun t => c34 h t _x1 _x8 _x12 _x13 h1
  have h3 : ¬ p false 3 5 := fun t => c814 h _x11 _x8 t h1 _x13 _x15
  have h4 : p false 1 5 := Classical.byContradiction (fun t => c1774 h _x4 _x9 _x16 _x20 h2 t h3 _x21)
  have h5 : ¬ p false 3 6 := fun t => c818 h h4 _x8 t _x15 _x13 h1
  have h6 : ¬ p false 0 3 := fun t => c66 h t _x1 h4 h1 _x13 _x12
  have h7 : p true 3 6 := Classical.byContradiction (fun t => c18 h h5 t)
  have h8 : p true 0 3 := Classical.byContradiction (fun t => c3 h h6 t)
  exact c583 h _x26 h8 h7 _x41 h0 _x31
theorem c18786 (_x21 : ¬ p false 5 6) (_x26 : p true 0 5) (_x25 : p true 0 4) (_x32 : ¬ p true 1 6) (_x38 : p true 3 5) (_x8 : p false 1 3) (_x41 : p true 4 6) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h1 : ¬ p true 0 1 := fun t => c18773 h t _x26 _x25 h0 _x38 _x8 _x41 _x31
  have h2 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h1)
  have h3 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h4 : p true 0 2 := Classical.byContradiction (fun t => c2 h h3 t)
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h6 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h7 : ¬ p true 2 3 := fun t => c629 h _x25 h4 t _x38 h6 _x41
  have h8 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h7)
  have h9 : ¬ p false 3 4 := fun t => c18778 h t _x21 _x26 _x25 _x32 _x38 _x8 _x41 _x31
  have h10 : p true 3 4 := Classical.byContradiction (fun t => c16 h h9 t)
  have h11 : ¬ p true 2 6 := fun t => c663 h _x26 h4 t _x41 h10 _x38
  have h12 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h11)
  have h13 : p false 2 5 := Classical.byContradiction (fun t => c18783 h t h12 h9 _x21 h2 _x25 h0 _x38 _x8 _x41 _x31)
  have h14 : ¬ p false 0 4 := fun t => c420 h t h2 h0 h12 h13 h5
  have h15 : ¬ p false 4 6 := fun t => c794 h h0 _x8 h8 h13 h5 t
  have h16 : ¬ p false 1 4 := fun t => c18784 h t _x21 _x26 _x25 _x32 _x38 _x8 _x41 _x31
  have h17 : ¬ p false 2 4 := fun t => c18785 h t h16 h15 h14 h12 h9 h8 _x21 h2 _x26 h0 _x8 _x41 _x31
  have h18 : p true 2 4 := Classical.byContradiction (fun t => c13 h h17 t)
  have h19 : ¬ p true 3 6 := fun t => c637 h _x26 h4 h18 h10 t h6
  have h20 : ¬ p true 0 3 := fun t => c645 h t h4 h18 _x41 h6 _x38
  have h21 : ¬ p true 0 6 := fun t => c635 h t h4 h18 h10 _x38 h6
  have h22 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h19)
  have h23 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h20)
  have h24 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h21)
  have h25 : ¬ p false 0 5 := fun t => c282 h t h2 _x8 h22 h12 h13
  have h26 : ¬ p false 1 5 := fun t => c288 h h23 h2 t h13 h12 h22
  have h27 : ¬ p false 3 5 := fun t => c300 h h23 h2 h0 h12 h13 t
  exact c17653 h h17 h15 h26 h24 _x21 h8 h9 h27 h25 _x8 h12
theorem c18787 (_x12 : p false 2 3) (_x10 : ¬ p false 1 5) (_x15 : p false 2 6) (_x21 : p false 5 6) (_x1 : p false 0 1) (_x26 : p true 0 5) (_x11 : p false 1 6) (_x38 : p true 3 5) (_x8 : p false 1 3) (_x41 : p true 4 6) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h2 : ¬ p false 0 4 := fun t => c392 h t _x1 h0 _x15 _x21 h1
  have h3 : ¬ p false 3 4 := fun t => c788 h _x8 h0 _x15 _x21 h1 t
  have h4 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h5 : p true 0 2 := Classical.byContradiction (fun t => c2 h h4 t)
  have h6 : ¬ p false 2 4 := fun t => c790 h _x11 _x8 _x12 t h1 _x21
  have h7 : ¬ p false 0 5 := fun t => c276 h t _x1 _x8 _x12 _x15 _x21
  have h8 : ¬ p false 1 4 := fun t => c800 h t _x8 _x12 _x15 _x21 h1
  have h9 : p true 2 4 := Classical.byContradiction (fun t => c13 h h6 t)
  have h10 : p true 1 4 := Classical.byContradiction (fun t => c9 h h8 t)
  have h11 : ¬ p true 3 6 := fun t => c643 h _x26 h5 h9 _x41 t _x38
  have h12 : ¬ p true 0 3 := fun t => c93 h t h5 h9 h10 _x31 _x38
  have h13 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h11)
  have h14 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h12)
  have h15 : ¬ p false 2 5 := fun t => c268 h h14 _x1 h0 t _x21 h13
  have h16 : ¬ p false 3 5 := fun t => c272 h h14 _x1 h0 _x15 _x21 t
  exact c1786 h h2 h8 h6 h3 h7 _x10 h15 h16
theorem c18789 (_x39 : p true 3 6) (_x17 : ¬ p false 3 5) (_x12 : ¬ p false 2 3) (_x15 : p false 2 6) (_x21 : p false 5 6) (_x26 : p true 0 5) (_x25 : p true 0 4) (_x11 : p false 1 6) (_x38 : p true 3 5) (_x8 : p false 1 3) (_x41 : p true 4 6) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c2 h h1 t)
  have h3 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h4 : ¬ p true 1 4 := fun t => c89 h _x25 h2 h3 _x38 _x31 t
  have h5 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h4)
  have h6 : ¬ p true 0 1 := fun t => c18773 h t _x26 _x25 _x11 _x38 _x8 _x41 _x31
  have h7 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h6)
  have h8 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h9 : ¬ p false 0 4 := fun t => c392 h t h7 h0 _x15 _x21 h8
  have h10 : ¬ p false 3 4 := fun t => c788 h _x8 h0 _x15 _x21 h8 t
  have h11 : ¬ p true 2 5 := fun t => c729 h _x26 _x25 _x41 _x39 h3 t
  have h12 : ¬ p true 2 4 := fun t => c643 h _x26 h2 t _x41 _x39 _x38
  have h13 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h11)
  have h14 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h12)
  have h15 : p false 0 5 := Classical.byContradiction (fun t => c14703 h h13 h1 h9 h10 _x12 t h7 _x17 _x21 h14 h5 _x8)
  exact c418 h h15 h7 _x11 _x15 h14 h8
theorem c18790 (_x39 : ¬ p true 3 6) (_x42 : ¬ p true 5 6) (_x30 : ¬ p true 1 4) (_x33 : p true 2 3) (_x28 : ¬ p true 1 2) (_x36 : ¬ p true 2 6) (_x37 : p true 3 4) (_x15 : p false 2 6) (_x22 : ¬ p true 0 1) (_x26 : p true 0 5) (_x8 : p false 1 3) (_x41 : p true 4 6) (_x19 : p false 4 5) : False := by
  have h0 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h1 : ¬ p true 1 3 := fun t => c10284 h _x26 t
  have h2 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c1410 h _x22 _x28 h1 _x30 t _x36 _x39 _x42)
  have h4 : ¬ p false 2 5 := fun t => c820 h h0 _x8 h2 _x15 t _x19
  have h5 : ¬ p true 2 5 := fun t => c731 h h3 _x26 t _x33 _x37 _x41
  exact c14 h h4 h5
theorem c18791 (_x12 : ¬ p false 2 3) (_x15 : p false 2 6) (_x21 : p false 5 6) (_x26 : p true 0 5) (_x25 : p true 0 4) (_x11 : p false 1 6) (_x38 : p true 3 5) (_x8 : p false 1 3) (_x41 : p true 4 6) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c2 h h1 t)
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h4 : ¬ p false 3 4 := fun t => c788 h _x8 h0 _x15 _x21 h3 t
  have h5 : p true 3 4 := Classical.byContradiction (fun t => c16 h h4 t)
  have h6 : ¬ p true 1 2 := fun t => c79 h _x25 h2 t _x31 _x38 h5
  have h7 : ¬ p true 2 6 := fun t => c663 h _x26 h2 t _x41 h5 _x38
  have h8 : ¬ p true 0 1 := fun t => c18773 h t _x26 _x25 _x11 _x38 _x8 _x41 _x31
  have h9 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h10 : ¬ p true 1 4 := fun t => c89 h _x25 h2 h9 _x38 _x31 t
  have h11 : ¬ p true 5 6 := fun t => c625 h _x26 h2 h9 h5 _x41 t
  have h12 : p true 3 6 := Classical.byContradiction (fun t => c18790 h t h11 h10 h9 h6 h7 h5 _x15 h8 _x26 _x8 _x41 h3)
  have h13 : ¬ p true 2 4 := fun t => c643 h _x26 h2 t _x41 h12 _x38
  have h14 : p false 3 5 := Classical.byContradiction (fun t => c18789 h h12 t _x12 _x15 _x21 _x26 _x25 _x11 _x38 _x8 _x41 _x31)
  have h15 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h13)
  exact c814 h _x11 _x8 h14 h3 h15 _x15
theorem c18792 (_x15 : p false 2 6) (_x21 : p false 5 6) (_x26 : p true 0 5) (_x25 : p true 0 4) (_x11 : p false 1 6) (_x38 : p true 3 5) (_x8 : p false 1 3) (_x41 : p true 4 6) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p true 0 1 := fun t => c18773 h t _x26 _x25 _x11 _x38 _x8 _x41 _x31
  have h1 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h0)
  have h2 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h3 : p true 0 2 := Classical.byContradiction (fun t => c2 h h2 t)
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h5 : p false 2 3 := Classical.byContradiction (fun t => c18791 h t _x15 _x21 _x26 _x25 _x11 _x38 _x8 _x41 _x31)
  have h6 : ¬ p false 2 4 := fun t => c790 h _x11 _x8 h5 t h4 _x21
  have h7 : ¬ p false 1 4 := fun t => c800 h t _x8 h5 _x15 _x21 h4
  have h8 : p false 1 5 := Classical.byContradiction (fun t => c18787 h h5 t _x15 _x21 h1 _x26 _x11 _x38 _x8 _x41 _x31)
  have h9 : p true 2 4 := Classical.byContradiction (fun t => c13 h h6 t)
  have h10 : p true 1 4 := Classical.byContradiction (fun t => c9 h h7 t)
  have h11 : ¬ p false 0 3 := fun t => c294 h t h1 h8 _x21 _x15 h5
  have h12 : ¬ p true 0 3 := fun t => c93 h t h3 h9 h10 _x31 _x38
  exact c3 h h11 h12
theorem c18793 (_x26 : p true 0 5) (_x25 : p true 0 4) (_x32 : ¬ p true 1 6) (_x38 : p true 3 5) (_x8 : p false 1 3) (_x41 : p true 4 6) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h2 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h3 : p true 0 2 := Classical.byContradiction (fun t => c2 h h2 t)
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h5 : p false 5 6 := Classical.byContradiction (fun t => c18786 h t _x26 _x25 _x32 _x38 _x8 _x41 _x31)
  have h6 : ¬ p false 2 6 := fun t => c18792 h t h5 _x26 _x25 h1 _x38 _x8 _x41 _x31
  have h7 : p true 2 6 := Classical.byContradiction (fun t => c15 h h6 t)
  have h8 : ¬ p true 2 3 := fun t => c727 h _x26 _x25 _x41 h7 t _x38
  have h9 : ¬ p true 3 4 := fun t => c663 h _x26 h3 h7 _x41 t _x38
  have h10 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h8)
  have h11 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h9)
  exact c742 h h1 h0 h10 h11 h4 h5
theorem c18794 (_x12 : p false 2 3) (_x21 : p false 5 6) (_x36 : p true 2 6) (_x25 : p true 0 4) (_x32 : ¬ p true 1 6) (_x38 : p true 3 5) (_x8 : p false 1 3) (_x41 : p true 4 6) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p true 0 5 := fun t => c18793 h t _x25 _x32 _x38 _x8 _x41 _x31
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h1)
  have h3 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h4 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h5 : p true 0 2 := Classical.byContradiction (fun t => c2 h h4 t)
  have h6 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h7 : ¬ p false 2 4 := fun t => c790 h h3 _x8 _x12 t h6 _x21
  have h8 : ¬ p true 1 3 := fun t => c5792 h _x12 t _x38 h5
  have h9 : ¬ p false 3 4 := fun t => c742 h h3 h0 _x12 t h6 _x21
  have h10 : ¬ p false 0 3 := fun t => c356 h h2 t _x12 h0 h3 _x21
  have h11 : p true 2 4 := Classical.byContradiction (fun t => c13 h h7 t)
  have h12 : p true 3 4 := Classical.byContradiction (fun t => c16 h h9 t)
  have h13 : p true 0 3 := Classical.byContradiction (fun t => c3 h h10 t)
  have h14 : ¬ p true 1 2 := fun t => c127 h _x25 h13 _x38 _x31 t h11
  have h15 : ¬ p true 5 6 := fun t => c667 h _x25 h5 _x36 t _x38 h12
  have h16 : ¬ p true 2 5 := fun t => c693 h _x25 h13 _x38 t _x36 _x41
  have h17 : ¬ p true 4 5 := fun t => c665 h h13 h5 _x36 _x41 t _x38
  have h18 : ¬ p true 1 4 := fun t => c93 h h13 h5 h11 t _x31 _x38
  exact c1339 h h14 h8 h18 _x32 h1 h16 h17 h15
theorem c18795 (_x24 : p true 0 3) (_x22 : ¬ p true 0 1) (_x28 : ¬ p true 1 2) (_x42 : ¬ p true 5 6) (_x30 : ¬ p true 1 4) (_x36 : p true 2 6) (_x26 : ¬ p true 0 5) (_x25 : p true 0 4) (_x32 : ¬ p true 1 6) (_x38 : p true 3 5) (_x41 : p true 4 6) (_x23 : p true 0 2) : False := by
  have h0 : ¬ p true 2 5 := fun t => c693 h _x25 _x24 _x38 t _x36 _x41
  have h1 : ¬ p true 4 5 := fun t => c665 h _x24 _x23 _x36 _x41 t _x38
  exact c1349 h _x22 _x28 _x30 _x32 _x26 h0 h1 _x42
theorem c18796 (_x34 : p true 2 4) (_x28 : ¬ p true 1 2) (_x21 : p false 5 6) (_x36 : p true 2 6) (_x25 : p true 0 4) (_x32 : ¬ p true 1 6) (_x38 : p true 3 5) (_x8 : p false 1 3) (_x41 : p true 4 6) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p false 2 3 := fun t => c18794 h t _x21 _x36 _x25 _x32 _x38 _x8 _x41 _x31
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c12 h h0 t)
  have h2 : ¬ p true 1 4 := fun t => c847 h _x31 t _x41 _x36 h1 _x38
  have h3 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h2)
  have h4 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h5 : p true 0 2 := Classical.byContradiction (fun t => c2 h h4 t)
  have h6 : ¬ p true 5 6 := fun t => c629 h _x25 h5 h1 _x38 t _x41
  have h7 : ¬ p true 0 5 := fun t => c18793 h t _x25 _x32 _x38 _x8 _x41 _x31
  have h8 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h9 : ¬ p true 0 1 := fun t => c63 h _x25 t _x31 _x38 h1 _x34
  have h10 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h9)
  have h11 : ¬ p true 0 3 := fun t => c18795 h t h9 _x28 h6 h2 _x36 h7 _x25 _x32 _x38 _x41 h5
  have h12 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h11)
  have h13 : ¬ p false 3 6 := fun t => c520 h h12 h10 h3 h8 _x21 t
  have h14 : ¬ p false 0 6 := fun t => c550 h t h12 _x8 h3 h8 _x21
  have h15 : p true 3 6 := Classical.byContradiction (fun t => c18 h h13 t)
  have h16 : p true 0 6 := Classical.byContradiction (fun t => c6 h h14 t)
  have h17 : ¬ p true 2 5 := fun t => c711 h h16 _x25 _x34 t _x38 h15
  have h18 : ¬ p true 4 5 := fun t => c661 h _x25 h5 _x36 h15 _x38 t
  have h19 : p true 1 3 := Classical.byContradiction (fun t => c17237 h h6 h17 _x25 h1 _x28 _x32 h2 t _x34 h15 h5 _x36 h16)
  exact c11366 h _x41 h9 h2 _x31 h18 h15 h1 _x38 _x34 h19
theorem c18797 (_x28 : ¬ p true 1 2) (_x21 : p false 5 6) (_x36 : p true 2 6) (_x25 : p true 0 4) (_x32 : ¬ p true 1 6) (_x38 : p true 3 5) (_x8 : p false 1 3) (_x41 : p true 4 6) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c2 h h1 t)
  have h3 : ¬ p false 2 3 := fun t => c18794 h t _x21 _x36 _x25 _x32 _x38 _x8 _x41 _x31
  have h4 : p true 2 3 := Classical.byContradiction (fun t => c12 h h3 t)
  have h5 : ¬ p true 5 6 := fun t => c629 h _x25 h2 h4 _x38 t _x41
  have h6 : ¬ p true 1 4 := fun t => c847 h _x31 t _x41 _x36 h4 _x38
  have h7 : ¬ p true 0 5 := fun t => c18793 h t _x25 _x32 _x38 _x8 _x41 _x31
  have h8 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h7)
  have h9 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h10 : ¬ p true 2 4 := fun t => c18796 h t _x28 _x21 _x36 _x25 _x32 _x38 _x8 _x41 _x31
  have h11 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h10)
  have h12 : ¬ p false 3 6 := fun t => c760 h _x8 h0 h11 h9 _x21 t
  have h13 : ¬ p false 0 3 := fun t => c106 h h8 t _x8 h0 h11 h9
  have h14 : p true 3 6 := Classical.byContradiction (fun t => c18 h h12 t)
  have h15 : p true 0 3 := Classical.byContradiction (fun t => c3 h h13 t)
  have h16 : ¬ p true 0 1 := fun t => c529 h _x25 t _x31 _x38 h14 _x41
  exact c18795 h h15 h16 _x28 h5 h6 _x36 h7 _x25 _x32 _x38 _x41 h2
theorem c18798 (_x21 : p false 5 6) (_x36 : p true 2 6) (_x25 : p true 0 4) (_x32 : ¬ p true 1 6) (_x38 : p true 3 5) (_x8 : p false 1 3) (_x41 : p true 4 6) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p true 0 5 := fun t => c18793 h t _x25 _x32 _x38 _x8 _x41 _x31
  have h1 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h0)
  have h2 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h3 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h4 : p true 0 2 := Classical.byContradiction (fun t => c2 h h3 t)
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h6 : ¬ p false 2 3 := fun t => c18794 h t _x21 _x36 _x25 _x32 _x38 _x8 _x41 _x31
  have h7 : p true 2 3 := Classical.byContradiction (fun t => c12 h h6 t)
  have h8 : ¬ p true 1 4 := fun t => c847 h _x31 t _x41 _x36 h7 _x38
  have h9 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h8)
  have h10 : p true 1 2 := Classical.byContradiction (fun t => c18797 h t _x21 _x36 _x25 _x32 _x38 _x8 _x41 _x31)
  have h11 : ¬ p true 3 4 := fun t => c79 h _x25 h4 h10 _x31 _x38 t
  have h12 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h11)
  have h13 : ¬ p false 0 6 := fun t => c620 h t h1 h5 h12 _x8 h2
  have h14 : ¬ p false 0 3 := fun t => c564 h h1 t h12 h9 h2 _x21
  have h15 : p true 0 6 := Classical.byContradiction (fun t => c6 h h13 t)
  have h16 : p true 0 3 := Classical.byContradiction (fun t => c3 h h14 t)
  exact c363 h h15 h16 _x38 _x31 h10 _x36
theorem c18799 (_x15 : ¬ p false 2 6) (_x25 : p true 0 4) (_x32 : ¬ p true 1 6) (_x38 : p true 3 5) (_x8 : p false 1 3) (_x41 : p true 4 6) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p true 0 5 := fun t => c18793 h t _x25 _x32 _x38 _x8 _x41 _x31
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h1)
  have h3 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h4 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h5 : p true 0 2 := Classical.byContradiction (fun t => c2 h h4 t)
  have h6 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h7 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h8 : ¬ p false 5 6 := fun t => c18798 h t h7 _x25 _x32 _x38 _x8 _x41 _x31
  have h9 : p true 5 6 := Classical.byContradiction (fun t => c21 h h8 t)
  have h10 : ¬ p true 2 3 := fun t => c629 h _x25 h5 t _x38 h9 _x41
  have h11 : ¬ p true 3 4 := fun t => c667 h _x25 h5 h7 h9 _x38 t
  have h12 : ¬ p true 1 4 := fun t => c465 h _x25 h5 h7 h9 _x31 t
  have h13 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h10)
  have h14 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h11)
  have h15 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h12)
  have h16 : ¬ p false 0 1 := fun t => c22 h h2 t h0 h13 h14 h6
  have h17 : ¬ p false 0 6 := fun t => c620 h t h2 h6 h14 _x8 h3
  have h18 : ¬ p false 0 3 := fun t => c114 h h2 t h13 h0 h15 h6
  have h19 : ¬ p false 0 4 := fun t => c17144 h t _x8 h16
  have h20 : p false 2 5 := Classical.byContradiction (fun t => c17286 h t _x15 h17 _x8 h16)
  have h21 : ¬ p false 4 6 := fun t => c17241 h t _x15 h17 _x8 h16
  have h22 : ¬ p false 3 6 := fun t => c770 h h3 h0 h20 h6 h14 t
  exact c1132 h h16 h4 h18 h19 _x15 h22 h21 h8
theorem c18801 (_x16 : p false 3 4) (_x15 : p false 2 6) (_x5 : p false 0 5) (_x25 : p true 0 4) (_x11 : p false 1 6) (_x38 : p true 3 5) (_x8 : p false 1 3) (_x41 : p true 4 6) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c2 h h1 t)
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h4 : ¬ p false 5 6 := fun t => c788 h _x8 h0 _x15 t h3 _x16
  have h5 : ¬ p false 0 6 := fun t => c620 h t _x5 h3 _x16 _x8 _x11
  have h6 : ¬ p false 2 5 := fun t => c806 h _x11 _x8 _x16 h3 t _x15
  have h7 : p true 5 6 := Classical.byContradiction (fun t => c21 h h4 t)
  have h8 : p true 0 6 := Classical.byContradiction (fun t => c6 h h5 t)
  have h9 : p true 2 5 := Classical.byContradiction (fun t => c14 h h6 t)
  have h10 : ¬ p true 2 3 := fun t => c629 h _x25 h2 t _x38 h7 _x41
  have h11 : ¬ p true 3 6 := fun t => c649 h _x25 h2 h9 _x38 t _x41
  have h12 : ¬ p true 1 4 := fun t => c451 h h8 h2 h9 _x31 t _x41
  have h13 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h10)
  have h14 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h11)
  have h15 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h12)
  have h16 : ¬ p false 0 1 := fun t => c22 h _x5 t h0 h13 _x16 h3
  have h17 : ¬ p false 1 5 := fun t => c860 h _x11 t h3 _x16 h13 _x15
  have h18 : ¬ p false 0 4 := fun t => c17706 h t h14 _x16 _x8 _x15
  have h19 : ¬ p false 3 5 := fun t => c780 h h15 h0 _x15 h14 t h3
  exact c5641 h h16 h5 h6 h19 h17 _x11 h4 h15 h18 _x16 _x15
theorem c18802 (_x30 : ¬ p true 1 4) (_x25 : p true 0 4) (_x32 : ¬ p true 1 6) (_x38 : p true 3 5) (_x8 : p false 1 3) (_x41 : p true 4 6) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c2 h h1 t)
  have h3 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h4 : ¬ p true 0 5 := fun t => c18793 h t _x25 _x32 _x38 _x8 _x41 _x31
  have h5 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h4)
  have h6 : p false 2 6 := Classical.byContradiction (fun t => c18799 h t _x25 _x32 _x38 _x8 _x41 _x31)
  have h7 : ¬ p false 3 4 := fun t => c18801 h t h6 h5 _x25 h3 _x38 _x8 _x41 _x31
  have h8 : p true 3 4 := Classical.byContradiction (fun t => c16 h h7 t)
  have h9 : ¬ p true 1 2 := fun t => c79 h _x25 h2 t _x31 _x38 h8
  have h10 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h11 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h12 : ¬ p false 0 6 := fun t => c498 h t h5 h10 h11 h0 h6
  have h13 : p true 0 6 := Classical.byContradiction (fun t => c6 h h12 t)
  have h14 : ¬ p true 0 1 := fun t => c527 h h13 t _x31 _x38 h8 _x41
  have h15 : ¬ p true 2 5 := fun t => c647 h h13 h2 t _x38 h8 _x41
  have h16 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h14)
  have h17 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h15)
  have h18 : ¬ p false 2 4 := fun t => c418 h h5 h16 h3 h6 t h10
  have h19 : ¬ p false 3 6 := fun t => c820 h h11 _x8 t h6 h17 h10
  have h20 : ¬ p false 0 3 := fun t => c352 h h5 t _x8 h3 h6 h17
  have h21 : p true 2 4 := Classical.byContradiction (fun t => c13 h h18 t)
  have h22 : p true 3 6 := Classical.byContradiction (fun t => c18 h h19 t)
  have h23 : p true 0 3 := Classical.byContradiction (fun t => c3 h h20 t)
  have h24 : p true 4 5 := Classical.byContradiction (fun t => c11759 h _x30 h9 h4 _x25 h14 _x32 h2 h23 h22 _x41 t h21)
  exact c639 h h13 h2 h21 h24 _x38 h22
theorem c18804 (_x27 : p true 0 6) (_x30 : p true 1 4) (_x37 : p true 3 4) (_x5 : p false 0 5) (_x25 : p true 0 4) (_x11 : p false 1 6) (_x38 : p true 3 5) (_x41 : p true 4 6) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c2 h h1 t)
  have h3 : ¬ p true 2 5 := fun t => c647 h _x27 h2 t _x38 _x37 _x41
  have h4 : ¬ p true 0 3 := fun t => c571 h _x27 t _x38 _x31 _x30 _x41
  have h5 : ¬ p true 3 6 := fun t => c591 h _x27 _x25 _x30 _x31 _x38 t
  have h6 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h3)
  have h7 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h4)
  have h8 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h5)
  exact c366 h _x5 h7 h8 _x11 h0 h6
theorem c18805 (_x25 : p true 0 4) (_x32 : ¬ p true 1 6) (_x38 : p true 3 5) (_x8 : p false 1 3) (_x41 : p true 4 6) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h1 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c2 h h1 t)
  have h3 : ¬ p true 0 5 := fun t => c18793 h t _x25 _x32 _x38 _x8 _x41 _x31
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h3)
  have h5 : p false 2 6 := Classical.byContradiction (fun t => c18799 h t _x25 _x32 _x38 _x8 _x41 _x31)
  have h6 : ¬ p false 3 4 := fun t => c18801 h t h5 h4 _x25 h0 _x38 _x8 _x41 _x31
  have h7 : p true 3 4 := Classical.byContradiction (fun t => c16 h h6 t)
  have h8 : p true 1 4 := Classical.byContradiction (fun t => c18802 h t _x25 _x32 _x38 _x8 _x41 _x31)
  have h9 : ¬ p true 2 3 := fun t => c89 h _x25 h2 t _x38 _x31 h8
  have h10 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h9)
  have h11 : ¬ p true 0 6 := fun t => c18804 h t h8 h7 h4 _x25 h0 _x38 _x41 _x31
  have h12 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h11)
  have h13 : ¬ p false 2 5 := fun t => c376 h h12 h4 t h10 _x8 h0
  have h14 : p true 2 5 := Classical.byContradiction (fun t => c14 h h13 t)
  have h15 : ¬ p true 0 1 := fun t => c53 h h2 t h8 h7 _x38 h14
  have h16 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h15)
  have h17 : p false 5 6 := Classical.byContradiction (fun t => c18783 h h13 h5 h6 t h16 _x25 h0 _x38 _x8 _x41 _x31)
  exact c276 h h4 h16 _x8 h10 h5 h17
theorem c18806 (_x15 : p false 2 6) (_x20 : ¬ p false 4 6) (_x21 : ¬ p false 5 6) (_x14 : ¬ p false 2 5) (_x17 : ¬ p false 3 5) (_x13 : ¬ p false 2 4) (_x16 : ¬ p false 3 4) (_x6 : p false 0 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x19 : p false 4 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 1 5 := fun t => c482 h _x6 _x4 _x19 t h0 _x15
  have h2 : ¬ p false 1 4 := fun t => c498 h _x6 _x5 _x19 t h0 _x15
  exact c1762 h h2 _x13 _x16 _x20 h1 _x14 _x17 _x21
theorem c18807 (_x6 : p false 0 6) (_x5 : p false 0 5) (_x30 : p true 1 4) (_x32 : ¬ p true 1 6) (_x38 : p true 3 5) (_x8 : p false 1 3) (_x41 : p true 4 6) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p true 0 4 := fun t => c18805 h t _x32 _x38 _x8 _x41 _x31
  have h2 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h1)
  have h3 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h4 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h5 : p true 0 2 := Classical.byContradiction (fun t => c2 h h4 t)
  have h6 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h7 : ¬ p false 3 4 := fun t => c620 h _x6 _x5 h6 t _x8 h3
  have h8 : ¬ p false 2 4 := fun t => c500 h _x6 _x5 h6 t h0 h3
  have h9 : ¬ p false 3 5 := fun t => c604 h _x6 h2 h6 t _x8 h3
  have h10 : ¬ p false 2 5 := fun t => c484 h _x6 h2 h6 t h0 h3
  have h11 : p true 2 4 := Classical.byContradiction (fun t => c13 h h8 t)
  have h12 : ¬ p true 0 3 := fun t => c93 h t h5 h11 _x30 _x31 _x38
  have h13 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h12)
  have h14 : ¬ p false 5 6 := fun t => c560 h h2 h13 _x8 h3 t h6
  have h15 : ¬ p false 4 6 := fun t => c558 h _x5 h13 _x8 h3 t h6
  have h16 : ¬ p false 2 6 := fun t => c18806 h t h15 h14 h10 h9 h8 h7 _x6 _x5 h2 h6
  have h17 : p true 2 6 := Classical.byContradiction (fun t => c15 h h16 t)
  have h18 : ¬ p true 2 3 := fun t => c847 h _x31 _x30 _x41 h17 t _x38
  have h19 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h18)
  have h20 : ¬ p false 1 4 := fun t => c114 h _x5 h13 h19 h0 t h6
  have h21 : ¬ p false 1 5 := fun t => c116 h h2 h13 h19 h0 t h6
  exact c1762 h h20 h8 h7 h15 h21 h10 h9 h14
theorem c18808 (_x27 : p true 0 6) (_x30 : p true 1 4) (_x4 : p false 0 4) (_x38 : p true 3 5) (_x8 : p false 1 3) (_x41 : p true 4 6) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c2 h h1 t)
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h4 : ¬ p true 0 3 := fun t => c571 h _x27 t _x38 _x31 _x30 _x41
  have h5 : ¬ p true 2 5 := fun t => c451 h _x27 h2 t _x31 _x30 _x41
  have h6 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h4)
  have h7 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h5)
  exact c108 h _x4 h6 _x8 h0 h7 h3
theorem c18809 (_x30 : p true 1 4) (_x32 : ¬ p true 1 6) (_x38 : p true 3 5) (_x8 : p false 1 3) (_x41 : p true 4 6) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p true 0 4 := fun t => c18805 h t _x32 _x38 _x8 _x41 _x31
  have h2 : p false 0 1 := Classical.byContradiction (fun t => c16879 h h1 t)
  have h3 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h1)
  have h4 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h5 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h6 : p true 0 2 := Classical.byContradiction (fun t => c2 h h5 t)
  have h7 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h8 : ¬ p true 0 6 := fun t => c18808 h t _x30 h3 _x38 _x8 _x41 _x31
  have h9 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h8)
  have h10 : ¬ p false 3 5 := fun t => c604 h h9 h3 h7 t _x8 h4
  have h11 : ¬ p false 2 5 := fun t => c484 h h9 h3 h7 t h0 h4
  have h12 : ¬ p false 0 5 := fun t => c18807 h h9 t _x30 _x32 _x38 _x8 _x41 _x31
  have h13 : p true 2 5 := Classical.byContradiction (fun t => c14 h h11 t)
  have h14 : p true 0 5 := Classical.byContradiction (fun t => c5 h h12 t)
  have h15 : ¬ p true 2 6 := fun t => c463 h h14 h6 t _x41 _x30 _x31
  have h16 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h15)
  have h17 : ¬ p false 5 6 := fun t => c392 h h3 h2 h0 h16 t h7
  have h18 : ¬ p false 1 5 := fun t => c482 h h9 h3 h7 t h0 h16
  have h19 : ¬ p false 3 4 := fun t => c258 h h9 h3 t _x8 h0 h16
  have h20 : p true 5 6 := Classical.byContradiction (fun t => c21 h h17 t)
  have h21 : p true 3 4 := Classical.byContradiction (fun t => c16 h h19 t)
  have h22 : ¬ p true 0 3 := fun t => c657 h t h6 h13 h20 _x41 h21
  have h23 : ¬ p true 2 3 := fun t => c625 h h14 h6 t h21 _x41 h20
  have h24 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h22)
  have h25 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h23)
  have h26 : p false 1 4 := Classical.byContradiction (fun t => c2282 h h3 t h17 h10 h24 h12 h4 h0 h18 _x8 h9 h16)
  exact c240 h h3 h24 h25 h16 h4 h26
theorem c18810 (_x37 : p true 3 4) (_x26 : p true 0 5) (_x42 : p true 5 6) (_x3 : p false 0 3) (_x9 : p false 1 4) (_x4 : p false 0 4) (_x11 : p false 1 6) (_x38 : p true 3 5) (_x41 : p true 4 6) (_x23 : p true 0 2) : False := by
  have h0 : ¬ p true 2 6 := fun t => c663 h _x26 _x23 t _x41 _x37 _x38
  have h1 : ¬ p true 2 3 := fun t => c625 h _x26 _x23 t _x37 _x41 _x42
  have h2 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h0)
  have h3 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h1)
  exact c240 h _x4 _x3 h3 h2 _x11 _x9
theorem c18811 (_x5 : ¬ p false 0 5) (_x3 : p false 0 3) (_x6 : p false 0 6) (_x32 : ¬ p true 1 6) (_x38 : p true 3 5) (_x8 : p false 1 3) (_x41 : p true 4 6) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h2 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h3 : ¬ p true 0 4 := fun t => c18805 h t _x32 _x38 _x8 _x41 _x31
  have h4 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h3)
  have h5 : ¬ p false 5 6 := fun t => c560 h h4 _x3 _x8 h2 t h1
  have h6 : p true 5 6 := Classical.byContradiction (fun t => c21 h h5 t)
  have h7 : ¬ p false 2 5 := fun t => c484 h _x6 h4 h1 t h0 h2
  have h8 : p true 2 5 := Classical.byContradiction (fun t => c14 h h7 t)
  have h9 : ¬ p false 3 5 := fun t => c604 h _x6 h4 h1 t _x8 h2
  have h10 : ¬ p true 1 4 := fun t => c18809 h t _x32 _x38 _x8 _x41 _x31
  have h11 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h10)
  have h12 : p false 0 1 := Classical.byContradiction (fun t => c16879 h h3 t)
  have h13 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h14 : p true 0 2 := Classical.byContradiction (fun t => c2 h h13 t)
  have h15 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h16 : ¬ p true 3 4 := fun t => c18810 h t h15 h6 _x3 h11 h4 h2 _x38 _x41 h14
  have h17 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h16)
  have h18 : ¬ p false 2 6 := fun t => c17623 h h17 h12 h6 _x6 h11 _x41 h8 _x8 t
  have h19 : ¬ p false 2 3 := fun t => c260 h _x6 h4 h17 t h0 h2
  have h20 : ¬ p false 2 4 := fun t => c244 h _x6 _x3 h17 t h0 h2
  have h21 : ¬ p false 1 5 := fun t => c566 h _x6 _x3 h17 h1 t h2
  exact c1520 h h13 h19 h20 h18 _x5 h21 h9 h5
theorem c18812 (_x3 : p false 0 3) (_x6 : p false 0 6) (_x32 : ¬ p true 1 6) (_x38 : p true 3 5) (_x8 : p false 1 3) (_x41 : p true 4 6) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h2 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h3 : ¬ p true 0 4 := fun t => c18805 h t _x32 _x38 _x8 _x41 _x31
  have h4 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h3)
  have h5 : ¬ p false 2 5 := fun t => c484 h _x6 h4 h1 t h0 h2
  have h6 : p true 2 5 := Classical.byContradiction (fun t => c14 h h5 t)
  have h7 : ¬ p true 1 4 := fun t => c18809 h t _x32 _x38 _x8 _x41 _x31
  have h8 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h7)
  have h9 : ¬ p false 5 6 := fun t => c560 h h4 _x3 _x8 h2 t h1
  have h10 : p true 5 6 := Classical.byContradiction (fun t => c21 h h9 t)
  have h11 : p false 0 5 := Classical.byContradiction (fun t => c18811 h t _x3 _x6 _x32 _x38 _x8 _x41 _x31)
  have h12 : ¬ p false 3 4 := fun t => c620 h _x6 h11 h1 t _x8 h2
  have h13 : ¬ p false 2 4 := fun t => c500 h _x6 h11 h1 t h0 h2
  have h14 : ¬ p false 2 6 := fun t => c498 h _x6 h11 h1 h8 h0 t
  have h15 : ¬ p false 3 6 := fun t => c618 h _x6 h11 h1 h8 _x8 t
  have h16 : ¬ p false 2 3 := fun t => c114 h h11 _x3 t h0 h8 h1
  have h17 : p true 3 4 := Classical.byContradiction (fun t => c16 h h12 t)
  have h18 : p true 2 4 := Classical.byContradiction (fun t => c13 h h13 t)
  have h19 : p true 2 6 := Classical.byContradiction (fun t => c15 h h14 t)
  have h20 : p true 3 6 := Classical.byContradiction (fun t => c18 h h15 t)
  have h21 : p true 2 3 := Classical.byContradiction (fun t => c12 h h16 t)
  exact c2988 h h10 h18 h21 _x41 h19 h20 _x38 h17 h6
theorem c18813 (_x5 : p false 0 5) (_x3 : ¬ p false 0 3) (_x14 : ¬ p false 2 5) (_x17 : ¬ p false 3 5) (_x6 : p false 0 6) (_x9 : p false 1 4) (_x11 : p false 1 6) (_x8 : p false 1 3) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h3 : ¬ p false 3 4 := fun t => c620 h _x6 _x5 h2 t _x8 _x11
  have h4 : ¬ p false 2 4 := fun t => c500 h _x6 _x5 h2 t h0 _x11
  have h5 : ¬ p false 2 6 := fun t => c498 h _x6 _x5 h2 _x9 h0 t
  have h6 : ¬ p false 3 6 := fun t => c618 h _x6 _x5 h2 _x9 _x8 t
  exact c1418 h h1 h4 _x14 h5 _x3 h3 _x17 h6
theorem c18814 (_x37 : p true 3 4) (_x26 : p true 0 5) (_x24 : p true 0 3) (_x35 : p true 2 5) (_x25 : ¬ p true 0 4) (_x41 : p true 4 6) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 0 1 := Classical.byContradiction (fun t => c16879 h _x25 t)
  have h2 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h3 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h4 : p true 0 2 := Classical.byContradiction (fun t => c2 h h3 t)
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h6 : ¬ p true 5 6 := fun t => c657 h _x24 h4 _x35 t _x41 _x37
  have h7 : ¬ p true 2 6 := fun t => c689 h _x26 _x24 _x37 _x41 t _x35
  have h8 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h6)
  have h9 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h7)
  exact c392 h h2 h1 h0 h9 h8 h5
theorem c18815 (_x6 : p false 0 6) (_x32 : ¬ p true 1 6) (_x38 : p true 3 5) (_x8 : p false 1 3) (_x41 : p true 4 6) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p true 1 4 := fun t => c18809 h t _x32 _x38 _x8 _x41 _x31
  have h2 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h1)
  have h3 : ¬ p true 0 4 := fun t => c18805 h t _x32 _x38 _x8 _x41 _x31
  have h4 : p false 0 1 := Classical.byContradiction (fun t => c16879 h h3 t)
  have h5 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h3)
  have h6 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h7 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h8 : p true 0 2 := Classical.byContradiction (fun t => c2 h h7 t)
  have h9 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h10 : ¬ p false 3 5 := fun t => c604 h _x6 h5 h9 t _x8 h6
  have h11 : ¬ p false 2 5 := fun t => c484 h _x6 h5 h9 t h0 h6
  have h12 : p true 2 5 := Classical.byContradiction (fun t => c14 h h11 t)
  have h13 : ¬ p false 0 3 := fun t => c18812 h t _x6 _x32 _x38 _x8 _x41 _x31
  have h14 : p true 0 3 := Classical.byContradiction (fun t => c3 h h13 t)
  have h15 : ¬ p false 0 5 := fun t => c18813 h t h13 h11 h10 _x6 h2 h6 _x8 _x31
  have h16 : p true 0 5 := Classical.byContradiction (fun t => c5 h h15 t)
  have h17 : ¬ p true 1 3 := fun t => c10284 h h16 t
  have h18 : ¬ p true 3 4 := fun t => c18814 h t h16 h14 h12 h3 _x41 _x31
  have h19 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h18)
  have h20 : ¬ p false 2 6 := fun t => c258 h _x6 h5 h19 _x8 h0 t
  have h21 : ¬ p false 2 3 := fun t => c260 h _x6 h5 h19 t h0 h6
  have h22 : ¬ p false 5 6 := fun t => c502 h _x6 h4 _x8 h19 h9 t
  have h23 : p true 2 6 := Classical.byContradiction (fun t => c15 h h20 t)
  have h24 : p true 2 3 := Classical.byContradiction (fun t => c12 h h21 t)
  have h25 : p true 5 6 := Classical.byContradiction (fun t => c21 h h22 t)
  have h26 : ¬ p true 4 5 := fun t => c665 h h14 h8 h23 _x41 t _x38
  have h27 : ¬ p true 2 4 := fun t => c645 h h14 h8 t _x41 h25 _x38
  have h28 : ¬ p true 0 1 := fun t => c295 h h14 t _x31 h25 h23 h24
  have h29 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h27)
  have h30 : p true 1 2 := Classical.byContradiction (fun t => c1306 h h28 t h17 _x32 h3 h27 h18 h26)
  have h31 : ¬ p false 3 6 := fun t => c146 h _x6 h4 h0 h29 h19 t
  have h32 : ¬ p true 3 6 := fun t => c317 h h14 h8 h30 _x31 h25 t
  exact c18 h h31 h32
theorem c18816 (_x34 : ¬ p true 2 4) (_x28 : ¬ p true 1 2) (_x40 : ¬ p true 4 5) (_x37 : ¬ p true 3 4) (_x36 : p true 2 6) (_x29 : ¬ p true 1 3) (_x27 : p true 0 6) (_x25 : ¬ p true 0 4) (_x32 : ¬ p true 1 6) (_x38 : p true 3 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c16879 h _x25 t)
  have h1 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h2 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h3 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h4 : p true 0 2 := Classical.byContradiction (fun t => c2 h h3 t)
  have h5 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c1306 h t _x28 _x29 _x32 _x25 _x34 _x37 _x40)
  have h7 : ¬ p true 3 6 := fun t => c293 h h4 h6 _x31 _x38 t _x36
  have h8 : ¬ p true 2 3 := fun t => c291 h _x27 h6 _x31 _x38 t _x36
  have h9 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h7)
  have h10 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h8)
  exact c182 h h1 h0 h2 h9 h10 h5
theorem c18817 (_x34 : p true 2 4) (_x16 : p false 3 4) (_x26 : p true 0 5) (_x24 : p true 0 3) (_x27 : p true 0 6) (_x11 : p false 1 6) (_x38 : p true 3 5) (_x41 : p true 4 6) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c2 h h1 t)
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h4 : ¬ p true 2 3 := fun t => c735 h _x27 _x26 _x38 t _x34 _x41
  have h5 : ¬ p true 5 6 := fun t => c645 h _x24 h2 _x34 _x41 t _x38
  have h6 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h4)
  have h7 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h5)
  exact c742 h _x11 h0 h6 _x16 h3 h7
theorem c18818 (_x36 : p true 2 6) (_x37 : ¬ p true 3 4) (_x34 : ¬ p true 2 4) (_x29 : ¬ p true 1 3) (_x24 : p true 0 3) (_x27 : p true 0 6) (_x25 : ¬ p true 0 4) (_x32 : ¬ p true 1 6) (_x38 : p true 3 5) (_x41 : p true 4 6) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c2 h h0 t)
  have h2 : ¬ p true 4 5 := fun t => c665 h _x24 h1 _x36 _x41 t _x38
  have h3 : ¬ p true 1 2 := fun t => c363 h _x27 _x24 _x38 _x31 t _x36
  exact c18816 h _x34 h3 h2 _x37 _x36 _x29 _x27 _x25 _x32 _x38 _x31
theorem c18819 (_x15 : p false 2 6) (_x16 : p false 3 4) (_x26 : p true 0 5) (_x24 : p true 0 3) (_x27 : p true 0 6) (_x25 : ¬ p true 0 4) (_x32 : ¬ p true 1 6) (_x41 : p true 4 6) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p true 1 3 := fun t => c10284 h _x26 t
  have h2 : p false 0 1 := Classical.byContradiction (fun t => c16879 h _x25 t)
  have h3 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h4 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h6 : ¬ p false 5 6 := fun t => c392 h h3 h2 h0 _x15 t h5
  have h7 : ¬ p false 2 5 := fun t => c420 h h3 h2 h4 _x15 t h5
  have h8 : ¬ p false 2 3 := fun t => c178 h h3 h2 h4 _x15 t _x16
  have h9 : ¬ p false 3 6 := fun t => c150 h h3 h2 h0 _x15 t _x16
  have h10 : p true 5 6 := Classical.byContradiction (fun t => c21 h h6 t)
  have h11 : p true 2 5 := Classical.byContradiction (fun t => c14 h h7 t)
  have h12 : p true 2 3 := Classical.byContradiction (fun t => c12 h h8 t)
  have h13 : p true 3 6 := Classical.byContradiction (fun t => c18 h h9 t)
  have h14 : ¬ p true 1 2 := fun t => c355 h _x27 _x24 h12 t _x31 h10
  have h15 : ¬ p true 0 1 := fun t => c287 h _x27 t _x31 h11 h12 h13
  exact c18731 h _x41 h15 h14 _x27 h12 h13 h1 _x26 h11 _x32 _x25 _x24
theorem c18820 (_x16 : p false 3 4) (_x26 : p true 0 5) (_x24 : p true 0 3) (_x27 : p true 0 6) (_x25 : ¬ p true 0 4) (_x32 : ¬ p true 1 6) (_x38 : p true 3 5) (_x41 : p true 4 6) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p true 1 3 := fun t => c10284 h _x26 t
  have h1 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h2 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h3 : p true 0 2 := Classical.byContradiction (fun t => c2 h h2 t)
  have h4 : ¬ p true 2 4 := fun t => c18817 h t _x16 _x26 _x24 _x27 h1 _x38 _x41 _x31
  have h5 : ¬ p false 2 6 := fun t => c18819 h t _x16 _x26 _x24 _x27 _x25 _x32 _x41 _x31
  have h6 : p true 2 6 := Classical.byContradiction (fun t => c15 h h5 t)
  have h7 : ¬ p true 3 4 := fun t => c663 h _x26 h3 h6 _x41 t _x38
  exact c18818 h h6 h7 h4 h0 _x24 _x27 _x25 _x32 _x38 _x41 _x31
theorem c18821 (_x26 : p true 0 5) (_x24 : p true 0 3) (_x27 : p true 0 6) (_x25 : ¬ p true 0 4) (_x32 : ¬ p true 1 6) (_x38 : p true 3 5) (_x41 : p true 4 6) (_x31 : p true 1 5) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c16879 h _x25 t)
  have h1 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h2 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h3 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h4 : p true 0 2 := Classical.byContradiction (fun t => c2 h h3 t)
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h6 : ¬ p false 3 4 := fun t => c18820 h t _x26 _x24 _x27 _x25 _x32 _x38 _x41 _x31
  have h7 : p true 3 4 := Classical.byContradiction (fun t => c16 h h6 t)
  have h8 : ¬ p true 2 5 := fun t => c647 h _x27 h4 t _x38 h7 _x41
  have h9 : ¬ p true 2 6 := fun t => c663 h _x26 h4 t _x41 h7 _x38
  have h10 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h8)
  have h11 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h9)
  exact c420 h h1 h0 h2 h11 h10 h5
theorem c18822 (_x15 : p false 2 6) (_x5 : p false 0 5) (_x24 : p true 0 3) (_x1 : p false 0 1) (_x4 : p false 0 4) (_x11 : p false 1 6) (_x38 : p true 3 5) (_x41 : p true 4 6) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c2 h h1 t)
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h4 : ¬ p false 5 6 := fun t => c392 h _x4 _x1 h0 _x15 t h3
  have h5 : ¬ p false 2 4 := fun t => c418 h _x5 _x1 _x11 _x15 t h3
  have h6 : p true 5 6 := Classical.byContradiction (fun t => c21 h h4 t)
  have h7 : p true 2 4 := Classical.byContradiction (fun t => c13 h h5 t)
  exact c645 h _x24 h2 h7 _x41 h6 _x38
theorem c18823 (_x34 : p true 2 4) (_x28 : ¬ p true 1 2) (_x36 : p true 2 6) (_x26 : ¬ p true 0 5) (_x24 : p true 0 3) (_x6 : ¬ p false 0 6) (_x30 : ¬ p true 1 4) (_x4 : p false 0 4) (_x32 : ¬ p true 1 6) (_x38 : p true 3 5) (_x8 : p false 1 3) (_x41 : p true 4 6) (_x23 : p true 0 2) : False := by
  have h0 : ¬ p true 4 5 := fun t => c665 h _x24 _x23 _x36 _x41 t _x38
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h2 : ¬ p true 5 6 := fun t => c645 h _x24 _x23 _x34 _x41 t _x38
  have h3 : ¬ p true 2 5 := fun t => c691 h h1 _x24 _x38 t _x34 _x41
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1349 h t _x28 _x30 _x32 _x26 h3 h0 h2)
  have h5 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h3)
  have h6 : p true 1 3 := Classical.byContradiction (fun t => c1339 h _x28 t _x30 _x32 _x26 h3 h0 h2)
  have h7 : ¬ p false 3 5 := fun t => c16760 h _x8 _x36 h6 t h1 h5 _x4 h4
  exact c6727 h h7 _x6 h6
theorem c18824 (_x3 : ¬ p false 0 3) (_x32 : ¬ p true 1 6) (_x38 : p true 3 5) (_x8 : p false 1 3) (_x41 : p true 4 6) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 0 6 := fun t => c18815 h t _x32 _x38 _x8 _x41 _x31
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c6 h h1 t)
  have h3 : ¬ p true 1 4 := fun t => c18809 h t _x32 _x38 _x8 _x41 _x31
  have h4 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h3)
  have h5 : ¬ p true 0 4 := fun t => c18805 h t _x32 _x38 _x8 _x41 _x31
  have h6 : p false 0 1 := Classical.byContradiction (fun t => c16879 h h5 t)
  have h7 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h5)
  have h8 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h9 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h10 : p true 0 2 := Classical.byContradiction (fun t => c2 h h9 t)
  have h11 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h12 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h13 : ¬ p true 0 5 := fun t => c18821 h t h12 h2 h5 _x32 _x38 _x41 _x31
  have h14 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h13)
  have h15 : ¬ p false 2 6 := fun t => c18822 h t h14 h12 h6 h7 h8 _x38 _x41 _x31
  have h16 : p true 2 6 := Classical.byContradiction (fun t => c15 h h15 t)
  have h17 : ¬ p true 1 2 := fun t => c363 h h2 h12 _x38 _x31 t h16
  have h18 : ¬ p true 2 4 := fun t => c18823 h t h17 h16 h13 h12 h1 h3 h7 _x32 _x38 _x8 _x41 h10
  have h19 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h18)
  have h20 : ¬ p false 2 3 := fun t => c34 h h14 h6 _x8 t h19 h11
  have h21 : ¬ p false 3 5 := fun t => c134 h h14 h7 h19 h0 _x8 t
  have h22 : ¬ p true 1 3 := fun t => c6727 h h21 h1 t
  have h23 : p true 3 4 := Classical.byContradiction (fun t => c18818 h h16 t h18 h22 h12 h2 h5 _x32 _x38 _x41 _x31)
  have h24 : ¬ p true 2 5 := fun t => c647 h h2 h10 t _x38 h23 _x41
  have h25 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h24)
  have h26 : p false 3 4 := Classical.byContradiction (fun t => c2090 h h8 _x3 h19 h20 t h21 h14 h4 h0 h7 h25)
  exact c138 h h14 h7 h26 _x8 h0 h25
theorem c18825 (_x5 : p false 0 5) (_x14 : ¬ p false 2 5) (_x21 : ¬ p false 5 6) (_x3 : p false 0 3) (_x6 : ¬ p false 0 6) (_x9 : p false 1 4) (_x11 : p false 1 6) (_x8 : p false 1 3) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h3 : ¬ p false 2 4 := fun t => c106 h _x5 _x3 _x8 h0 t h2
  have h4 : ¬ p false 4 6 := fun t => c558 h _x5 _x3 _x8 _x11 t h2
  have h5 : ¬ p false 2 3 := fun t => c114 h _x5 _x3 t h0 _x9 h2
  have h6 : ¬ p false 3 6 := fun t => c578 h _x5 _x3 t _x11 _x9 h2
  exact c1568 h h1 h5 h3 _x14 _x6 h6 h4 _x21
theorem c18826 (_x34 : p true 2 4) (_x26 : p true 0 5) (_x37 : ¬ p true 3 4) (_x42 : p true 5 6) (_x27 : p true 0 6) (_x30 : ¬ p true 1 4) (_x32 : ¬ p true 1 6) (_x38 : p true 3 5) (_x41 : p true 4 6) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c2 h h0 t)
  have h2 : ¬ p true 2 3 := fun t => c735 h _x27 _x26 _x38 t _x34 _x41
  have h3 : ¬ p true 1 2 := fun t => c491 h _x27 _x26 _x31 t _x34 _x41
  have h4 : ¬ p true 3 6 := fun t => c643 h _x26 h1 _x34 _x41 t _x38
  have h5 : ¬ p true 0 1 := fun t => c417 h h1 t _x31 _x42 _x41 _x34
  exact c17607 h h4 h5 _x34 _x37 h2 _x42 _x32 h3 _x30 _x41 h1
theorem c18827 (_x32 : ¬ p true 1 6) (_x38 : p true 3 5) (_x8 : p false 1 3) (_x41 : p true 4 6) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c2 h h1 t)
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h4 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h5 : ¬ p true 0 4 := fun t => c18805 h t _x32 _x38 _x8 _x41 _x31
  have h6 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h5)
  have h7 : p false 0 1 := Classical.byContradiction (fun t => c16879 h h5 t)
  have h8 : ¬ p true 1 4 := fun t => c18809 h t _x32 _x38 _x8 _x41 _x31
  have h9 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h8)
  have h10 : ¬ p false 0 6 := fun t => c18815 h t _x32 _x38 _x8 _x41 _x31
  have h11 : p true 0 6 := Classical.byContradiction (fun t => c6 h h10 t)
  have h12 : p false 0 3 := Classical.byContradiction (fun t => c18824 h t _x32 _x38 _x8 _x41 _x31)
  have h13 : ¬ p false 5 6 := fun t => c560 h h6 h12 _x8 h4 t h3
  have h14 : ¬ p false 2 5 := fun t => c108 h h6 h12 _x8 h0 t h3
  have h15 : p true 5 6 := Classical.byContradiction (fun t => c21 h h13 t)
  have h16 : p true 2 5 := Classical.byContradiction (fun t => c14 h h14 t)
  have h17 : ¬ p true 3 4 := fun t => c647 h h11 h2 h16 _x38 t _x41
  have h18 : ¬ p false 0 5 := fun t => c18825 h t h14 h13 h12 h10 h9 h4 _x8 _x31
  have h19 : p true 0 5 := Classical.byContradiction (fun t => c5 h h18 t)
  have h20 : ¬ p true 1 3 := fun t => c10284 h h19 t
  have h21 : ¬ p true 2 4 := fun t => c18826 h t h19 h17 h15 h11 h8 _x32 _x38 _x41 _x31
  have h22 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h21)
  have h23 : ¬ p false 3 6 := fun t => c246 h h6 h12 t h4 h0 h22
  have h24 : ¬ p false 2 3 := fun t => c13080 h h3 h12 t h22 _x8 h0 h6 h7 h10
  have h25 : p true 3 6 := Classical.byContradiction (fun t => c18 h h23 t)
  have h26 : p true 2 3 := Classical.byContradiction (fun t => c12 h h24 t)
  have h27 : ¬ p true 0 1 := fun t => c287 h h11 t _x31 h16 h26 h25
  have h28 : ¬ p true 1 2 := fun t => c371 h h11 h19 _x31 t h26 h25
  have h29 : ¬ p true 4 5 := fun t => c631 h h19 h2 h26 h25 _x41 t
  exact c1306 h h27 h28 h20 _x32 h5 h21 h17 h29
theorem c18828 (_x35 : p true 2 5) (_x9 : p false 1 4) (_x6 : ¬ p false 0 6) (_x13 : p false 2 4) (_x38 : p true 3 5) (_x8 : p false 1 3) (_x41 : p true 4 6) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 1 6 := Classical.byContradiction (fun t => c18827 h t _x38 _x8 _x41 _x31)
  have h2 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h3 : p true 0 2 := Classical.byContradiction (fun t => c2 h h2 t)
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h5 : ¬ p true 2 3 := fun t => c327 h h4 h3 t _x38 _x31 h1
  have h6 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h5)
  have h7 : ¬ p true 0 4 := fun t => c453 h t h3 _x35 _x31 h1 _x41
  have h8 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h7)
  have h9 : p false 0 1 := Classical.byContradiction (fun t => c16879 h h7 t)
  have h10 : ¬ p false 0 3 := fun t => c13312 h _x9 h0 t _x6 h8 h6 h9 _x13
  have h11 : p true 0 3 := Classical.byContradiction (fun t => c3 h h10 t)
  have h12 : ¬ p true 2 6 := fun t => c341 h h11 h3 t h1 _x31 _x38
  have h13 : ¬ p true 3 6 := fun t => c333 h h11 h3 _x35 _x31 h1 t
  have h14 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h12)
  have h15 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h13)
  exact c162 h h8 h9 _x8 h15 h14 _x13
theorem c18829 (_x18 : p false 3 6) (_x21 : ¬ p false 5 6) (_x5 : ¬ p false 0 5) (_x14 : p false 2 5) (_x9 : p false 1 4) (_x12 : p false 2 3) (_x32 : p true 1 6) (_x38 : p true 3 5) (_x8 : p false 1 3) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c2 h h1 t)
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h4 : ¬ p false 2 6 := fun t => c820 h _x9 _x8 _x18 t _x14 h3
  have h5 : ¬ p false 1 6 := fun t => c842 h t _x9 h3 _x14 _x12 _x18
  have h6 : ¬ p false 4 6 := fun t => c772 h _x8 h0 _x14 h3 t _x18
  have h7 : p true 2 6 := Classical.byContradiction (fun t => c15 h h4 t)
  have h8 : ¬ p true 0 3 := fun t => c341 h t h2 h7 _x32 _x31 _x38
  have h9 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h8)
  have h10 : ¬ p false 0 4 := fun t => c108 h t h9 _x8 h0 _x14 h3
  have h11 : ¬ p false 0 1 := fun t => c54 h h9 t _x9 h3 _x14 _x12
  exact c1124 h h11 h1 h10 _x5 h5 h4 h6 _x21
theorem c18830 (_x3 : p false 0 3) (_x39 : p true 3 6) (_x14 : p false 2 5) (_x9 : p false 1 4) (_x12 : p false 2 3) (_x38 : p true 3 5) (_x8 : p false 1 3) (_x41 : p true 4 6) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h2 : ¬ p false 0 4 := fun t => c108 h t _x3 _x8 h0 _x14 h1
  have h3 : ¬ p false 0 1 := fun t => c54 h _x3 t _x9 h1 _x14 _x12
  have h4 : p true 0 4 := Classical.byContradiction (fun t => c4 h h2 t)
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c1 h h3 t)
  exact c529 h h4 h5 _x31 _x38 _x39 _x41
theorem c18831 (_x25 : ¬ p true 0 4) (_x14 : p false 2 5) (_x12 : p false 2 3) (_x8 : p false 1 3) (_x19 : p false 4 5) : False := by
  have h0 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h1 : p false 0 1 := Classical.byContradiction (fun t => c16879 h _x25 t)
  exact c36 h h0 h1 _x8 _x12 _x14 _x19
theorem c18832 (_x9 : p false 1 4) (_x6 : ¬ p false 0 6) (_x13 : p false 2 4) (_x38 : p true 3 5) (_x8 : p false 1 3) (_x41 : p true 4 6) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 1 6 := Classical.byContradiction (fun t => c18827 h t _x38 _x8 _x41 _x31)
  have h2 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h3 : p true 0 2 := Classical.byContradiction (fun t => c2 h h2 t)
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h5 : ¬ p true 2 3 := fun t => c327 h h4 h3 t _x38 _x31 h1
  have h6 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h5)
  have h7 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h8 : ¬ p true 2 5 := fun t => c18828 h t _x9 _x6 _x13 _x38 _x8 _x41 _x31
  have h9 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h8)
  have h10 : p true 0 4 := Classical.byContradiction (fun t => c18831 h t h9 h6 _x8 h7)
  have h11 : ¬ p true 0 3 := fun t => c573 h h10 t _x38 _x31 h1 _x41
  have h12 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h11)
  have h13 : ¬ p true 3 6 := fun t => c18830 h h12 t h9 _x9 h6 _x38 _x8 _x41 _x31
  have h14 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h13)
  have h15 : ¬ p false 5 6 := fun t => c752 h _x9 h0 h6 h14 t h7
  have h16 : p false 0 5 := Classical.byContradiction (fun t => c18829 h h14 h15 t h9 _x9 h6 h1 _x38 _x8 _x31)
  exact c110 h h16 h12 _x8 _x9 _x13 h9
theorem c18833 (_x6 : ¬ p false 0 6) (_x26 : p true 0 5) (_x38 : p true 3 5) (_x8 : p false 1 3) (_x41 : p true 4 6) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c2 h h1 t)
  have h3 : p true 1 6 := Classical.byContradiction (fun t => c18827 h t _x38 _x8 _x41 _x31)
  have h4 : ¬ p true 2 4 := fun t => c449 h _x26 h2 t _x41 h3 _x31
  have h5 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h4)
  have h6 : ¬ p true 1 3 := fun t => c10284 h _x26 t
  have h7 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h8 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h9 : ¬ p false 1 4 := fun t => c18832 h t _x6 h5 _x38 _x8 _x41 _x31
  have h10 : p true 1 4 := Classical.byContradiction (fun t => c9 h h9 t)
  have h11 : ¬ p false 0 4 := fun t => c18808 h h8 h10 t _x38 _x8 _x41 _x31
  have h12 : ¬ p true 2 6 := fun t => c463 h _x26 h2 t _x41 h10 _x31
  have h13 : ¬ p true 3 4 := fun t => c617 h h8 _x26 _x38 t h10 h3
  have h14 : ¬ p true 0 3 := fun t => c571 h h8 t _x38 _x31 h10 _x41
  have h15 : ¬ p true 2 5 := fun t => c451 h h8 h2 t _x31 h10 _x41
  have h16 : p true 0 4 := Classical.byContradiction (fun t => c4 h h11 t)
  have h17 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h12)
  have h18 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h13)
  have h19 : ¬ p true 3 6 := fun t => c593 h _x26 h16 h10 h3 t _x38
  have h20 : ¬ p false 5 6 := fun t => c788 h _x8 h0 h17 t h7 h18
  have h21 : p true 1 2 := Classical.byContradiction (fun t => c1440 h t h4 h15 h12 h14 h6 h13 h19)
  have h22 : p true 5 6 := Classical.byContradiction (fun t => c21 h h20 t)
  exact c437 h h16 h2 h21 _x31 h22 _x41
theorem c18834 (_x30 : p true 1 4) (_x25 : p true 0 4) (_x14 : p false 2 5) (_x26 : p true 0 5) (_x38 : p true 3 5) (_x8 : p false 1 3) (_x41 : p true 4 6) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c18833 h t _x26 _x38 _x8 _x41 _x31)
  have h2 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h3 : p true 0 2 := Classical.byContradiction (fun t => c2 h h2 t)
  have h4 : p true 1 6 := Classical.byContradiction (fun t => c18827 h t _x38 _x8 _x41 _x31)
  have h5 : ¬ p true 2 4 := fun t => c449 h _x26 h3 t _x41 h4 _x31
  have h6 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h5)
  have h7 : ¬ p true 0 3 := fun t => c573 h _x25 t _x38 _x31 h4 _x41
  have h8 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h7)
  have h9 : ¬ p false 4 6 := fun t => c226 h h1 h8 _x8 h0 h6 t
  have h10 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h11 : ¬ p false 0 5 := fun t => c106 h t h8 _x8 h0 h6 h10
  have h12 : ¬ p false 5 6 := fun t => c346 h h1 h8 _x8 h0 _x14 t
  have h13 : ¬ p false 0 4 := fun t => c108 h t h8 _x8 h0 _x14 h10
  have h14 : ¬ p true 2 6 := fun t => c463 h _x26 h3 t _x41 _x30 _x31
  have h15 : ¬ p true 3 6 := fun t => c593 h _x26 _x25 _x30 h4 t _x38
  have h16 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h14)
  have h17 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h15)
  have h18 : ¬ p false 1 5 := fun t => c350 h h1 h8 _x8 t _x14 h16
  have h19 : ¬ p false 3 4 := fun t => c686 h h1 h8 t h10 _x14 h16
  have h20 : ¬ p false 3 5 := fun t => c694 h h1 h8 t h10 h6 h16
  exact c18628 h h20 h12 h17 h19 h4 h13 h18 h11 h9 h16 h8 h6
theorem c18835 (_x25 : p true 0 4) (_x14 : p false 2 5) (_x26 : p true 0 5) (_x38 : p true 3 5) (_x8 : p false 1 3) (_x41 : p true 4 6) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c18833 h t _x26 _x38 _x8 _x41 _x31)
  have h2 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h3 : p true 0 2 := Classical.byContradiction (fun t => c2 h h2 t)
  have h4 : p true 1 6 := Classical.byContradiction (fun t => c18827 h t _x38 _x8 _x41 _x31)
  have h5 : ¬ p true 2 4 := fun t => c449 h _x26 h3 t _x41 h4 _x31
  have h6 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h5)
  have h7 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h8 : ¬ p true 0 3 := fun t => c573 h _x25 t _x38 _x31 h4 _x41
  have h9 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h8)
  have h10 : ¬ p false 0 4 := fun t => c108 h t h9 _x8 h0 _x14 h7
  have h11 : ¬ p false 5 6 := fun t => c346 h h1 h9 _x8 h0 _x14 t
  have h12 : ¬ p false 0 5 := fun t => c106 h t h9 _x8 h0 h6 h7
  have h13 : ¬ p false 4 6 := fun t => c226 h h1 h9 _x8 h0 h6 t
  have h14 : p true 5 6 := Classical.byContradiction (fun t => c21 h h11 t)
  have h15 : ¬ p true 2 3 := fun t => c629 h _x25 h3 t _x38 h14 _x41
  have h16 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h15)
  have h17 : ¬ p true 1 4 := fun t => c18834 h t _x25 _x14 _x26 _x38 _x8 _x41 _x31
  have h18 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h17)
  have h19 : ¬ p false 2 6 := fun t => c230 h h1 h9 _x8 h18 h6 t
  have h20 : ¬ p false 0 1 := fun t => c54 h h9 t h18 h7 _x14 h16
  have h21 : ¬ p false 3 6 := fun t => c18829 h t h11 h12 _x14 h18 h16 h4 _x38 _x8 _x31
  exact c1122 h h20 h2 h10 h12 h19 h21 h13 h11
theorem c18836 (_x14 : p false 2 5) (_x26 : p true 0 5) (_x38 : p true 3 5) (_x8 : p false 1 3) (_x41 : p true 4 6) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c18833 h t _x26 _x38 _x8 _x41 _x31)
  have h2 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h3 : p true 0 2 := Classical.byContradiction (fun t => c2 h h2 t)
  have h4 : p true 1 6 := Classical.byContradiction (fun t => c18827 h t _x38 _x8 _x41 _x31)
  have h5 : ¬ p true 2 4 := fun t => c449 h _x26 h3 t _x41 h4 _x31
  have h6 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h5)
  have h7 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h8 : ¬ p true 0 4 := fun t => c18835 h t _x14 _x26 _x38 _x8 _x41 _x31
  have h9 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h8)
  have h10 : ¬ p false 2 3 := fun t => c18831 h h8 _x14 t _x8 h7
  have h11 : ¬ p false 3 6 := fun t => c254 h h1 h9 h6 h0 _x8 t
  have h12 : p true 2 3 := Classical.byContradiction (fun t => c12 h h10 t)
  have h13 : p true 3 6 := Classical.byContradiction (fun t => c18 h h11 t)
  exact c329 h _x26 h3 h12 h13 h4 _x31
theorem c18837 (_x26 : p true 0 5) (_x38 : p true 3 5) (_x8 : p false 1 3) (_x41 : p true 4 6) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 1 6 := Classical.byContradiction (fun t => c18827 h t _x38 _x8 _x41 _x31)
  have h2 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h3 : p true 0 2 := Classical.byContradiction (fun t => c2 h h2 t)
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h5 : ¬ p true 2 4 := fun t => c449 h _x26 h3 t _x41 h1 _x31
  have h6 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h5)
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c18833 h t _x26 _x38 _x8 _x41 _x31)
  have h8 : ¬ p false 2 5 := fun t => c18836 h t _x26 _x38 _x8 _x41 _x31
  have h9 : p true 2 5 := Classical.byContradiction (fun t => c14 h h8 t)
  have h10 : ¬ p true 0 4 := fun t => c453 h t h3 h9 _x31 h1 _x41
  have h11 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h10)
  have h12 : p false 0 1 := Classical.byContradiction (fun t => c16879 h h10 t)
  have h13 : ¬ p false 3 6 := fun t => c254 h h7 h11 h6 h0 _x8 t
  have h14 : p true 3 6 := Classical.byContradiction (fun t => c18 h h13 t)
  have h15 : ¬ p true 2 3 := fun t => c329 h _x26 h3 t h14 h1 _x31
  have h16 : ¬ p true 0 3 := fun t => c333 h t h3 h9 _x31 h1 h14
  have h17 : ¬ p true 0 1 := fun t => c305 h h3 t h1 h14 _x38 h9
  have h18 : ¬ p true 1 2 := fun t => c319 h _x26 h3 t h1 h14 _x38
  have h19 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h15)
  have h20 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h16)
  have h21 : ¬ p false 1 6 := fun t => c256 h h7 h11 h6 h19 _x8 t
  have h22 : ¬ p false 4 6 := fun t => c154 h h7 h12 _x8 h19 h6 t
  have h23 : ¬ p false 3 5 := fun t => c24 h h11 h12 h0 h19 t h4
  have h24 : ¬ p false 0 5 := fun t => c34 h t h12 _x8 h19 h6 h4
  have h25 : ¬ p false 1 5 := fun t => c116 h h11 h20 h19 h0 t h4
  have h26 : p false 2 6 := Classical.byContradiction (fun t => c1882 h h24 h25 h8 h23 h21 t h13 h22)
  have h27 : ¬ p false 3 4 := fun t => c258 h h7 h11 t _x8 h0 h26
  have h28 : ¬ p false 1 4 := fun t => c252 h h7 h11 t _x8 h19 h26
  have h29 : p true 3 4 := Classical.byContradiction (fun t => c16 h h27 t)
  have h30 : p true 1 4 := Classical.byContradiction (fun t => c9 h h28 t)
  have h31 : ¬ p true 0 6 := fun t => c617 h t _x26 _x38 h29 h30 h1
  have h32 : ¬ p true 2 6 := fun t => c839 h h1 h30 h29 _x38 h9 t
  exact c955 h h17 h16 h10 h31 h18 h15 h5 h32
theorem c18838 (_x13 : p false 2 4) (_x6 : p false 0 6) (_x4 : p false 0 4) (_x35 : p true 2 5) (_x5 : p false 0 5) (_x32 : p true 1 6) (_x8 : p false 1 3) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c2 h h1 t)
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h4 : ¬ p false 0 3 := fun t => c106 h _x5 t _x8 h0 _x13 h3
  have h5 : ¬ p false 3 6 := fun t => c254 h _x6 _x4 _x13 h0 _x8 t
  have h6 : p true 0 3 := Classical.byContradiction (fun t => c3 h h4 t)
  have h7 : p true 3 6 := Classical.byContradiction (fun t => c18 h h5 t)
  exact c333 h h6 h2 _x35 _x31 _x32 h7
theorem c18839 (_x34 : p true 2 4) (_x35 : p true 2 5) (_x38 : p true 3 5) (_x8 : p false 1 3) (_x41 : p true 4 6) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c2 h h1 t)
  have h3 : p true 1 6 := Classical.byContradiction (fun t => c18827 h t _x38 _x8 _x41 _x31)
  have h4 : ¬ p true 0 4 := fun t => c453 h t h2 _x35 _x31 h3 _x41
  have h5 : p false 0 1 := Classical.byContradiction (fun t => c16879 h h4 t)
  have h6 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h4)
  have h7 : ¬ p true 0 5 := fun t => c18837 h t _x38 _x8 _x41 _x31
  have h8 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h7)
  have h9 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h10 : ¬ p true 2 3 := fun t => c855 h h3 _x31 _x38 t _x34 _x41
  have h11 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h10)
  have h12 : ¬ p false 3 4 := fun t => c22 h h8 h5 h0 h11 t h9
  have h13 : p true 3 4 := Classical.byContradiction (fun t => c16 h h12 t)
  have h14 : ¬ p true 3 6 := fun t => c853 h h3 _x31 _x35 _x34 h13 t
  have h15 : ¬ p true 2 6 := fun t => c857 h h3 _x31 _x38 h13 _x34 t
  have h16 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h14)
  have h17 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h15)
  exact c17446 h h11 h16 h6 h8 h2 _x8 h17
theorem c18840 (_x35 : p true 2 5) (_x38 : p true 3 5) (_x8 : p false 1 3) (_x41 : p true 4 6) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p true 0 5 := fun t => c18837 h t _x38 _x8 _x41 _x31
  have h1 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h0)
  have h2 : p true 1 6 := Classical.byContradiction (fun t => c18827 h t _x38 _x8 _x41 _x31)
  have h3 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h4 : p true 0 2 := Classical.byContradiction (fun t => c2 h h3 t)
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h6 : ¬ p true 0 4 := fun t => c453 h t h4 _x35 _x31 h2 _x41
  have h7 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h6)
  have h8 : p false 0 1 := Classical.byContradiction (fun t => c16879 h h6 t)
  have h9 : ¬ p true 2 4 := fun t => c18839 h t _x35 _x38 _x8 _x41 _x31
  have h10 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h9)
  have h11 : ¬ p false 2 3 := fun t => c34 h h1 h8 _x8 t h10 h5
  have h12 : ¬ p false 0 6 := fun t => c18838 h h10 t h7 _x35 h1 h2 _x8 _x31
  have h13 : p true 2 3 := Classical.byContradiction (fun t => c12 h h11 t)
  have h14 : p true 0 6 := Classical.byContradiction (fun t => c6 h h12 t)
  exact c327 h h14 h4 h13 _x38 _x31 h2
theorem c18841 (_x24 : p true 0 3) (_x38 : p true 3 5) (_x8 : p false 1 3) (_x41 : p true 4 6) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p true 2 5 := fun t => c18840 h t _x38 _x8 _x41 _x31
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h1)
  have h3 : ¬ p true 0 5 := fun t => c18837 h t _x38 _x8 _x41 _x31
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h3)
  have h5 : p true 1 6 := Classical.byContradiction (fun t => c18827 h t _x38 _x8 _x41 _x31)
  have h6 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h7 : p true 0 2 := Classical.byContradiction (fun t => c2 h h6 t)
  have h8 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h9 : ¬ p true 0 4 := fun t => c573 h t _x24 _x38 _x31 h5 _x41
  have h10 : ¬ p true 2 6 := fun t => c341 h _x24 h7 t h5 _x31 _x38
  have h11 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h9)
  have h12 : p false 0 1 := Classical.byContradiction (fun t => c16879 h h9 t)
  have h13 : ¬ p false 2 3 := fun t => c18831 h h9 h2 t _x8 h8
  have h14 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h10)
  have h15 : ¬ p false 3 4 := fun t => c138 h h4 h11 t _x8 h0 h2
  have h16 : ¬ p false 3 6 := fun t => c282 h h4 h12 _x8 t h14 h2
  have h17 : p true 2 3 := Classical.byContradiction (fun t => c12 h h13 t)
  have h18 : p true 3 4 := Classical.byContradiction (fun t => c16 h h15 t)
  have h19 : p true 3 6 := Classical.byContradiction (fun t => c18 h h16 t)
  have h20 : ¬ p true 0 6 := fun t => c327 h t h7 h17 _x38 _x31 h5
  have h21 : ¬ p true 2 4 := fun t => c855 h h5 _x31 _x38 h17 t _x41
  have h22 : ¬ p true 1 2 := fun t => c201 h _x24 h7 t h5 _x41 h18
  exact c10786 h h9 h1 _x31 h19 h22 h18 h10 _x41 h12 h21 h20 h3
theorem c18842 (_x37 : p true 3 4) (_x33 : ¬ p true 2 3) (_x34 : p true 2 4) (_x25 : p true 0 4) (_x24 : ¬ p true 0 3) (_x35 : ¬ p true 2 5) (_x26 : ¬ p true 0 5) (_x32 : p true 1 6) (_x38 : p true 3 5) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c2 h h0 t)
  have h2 : ¬ p true 0 6 := fun t => c599 h t _x25 _x37 _x38 _x31 _x32
  have h3 : ¬ p true 1 2 := fun t => c79 h _x25 h1 t _x31 _x38 _x37
  have h4 : ¬ p true 2 6 := fun t => c857 h _x32 _x31 _x38 _x37 _x34 t
  have h5 : ¬ p true 0 1 := fun t => c65 h h1 t _x31 _x38 _x37 _x34
  exact c949 h h5 _x24 _x26 h2 h3 _x33 _x35 h4
theorem c18843 (_x38 : p true 3 5) (_x8 : p false 1 3) (_x41 : p true 4 6) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c2 h h1 t)
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h4 : p true 1 6 := Classical.byContradiction (fun t => c18827 h t _x38 _x8 _x41 _x31)
  have h5 : ¬ p true 0 5 := fun t => c18837 h t _x38 _x8 _x41 _x31
  have h6 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h5)
  have h7 : ¬ p true 2 5 := fun t => c18840 h t _x38 _x8 _x41 _x31
  have h8 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h7)
  have h9 : ¬ p true 0 3 := fun t => c18841 h t _x38 _x8 _x41 _x31
  have h10 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h9)
  have h11 : ¬ p false 0 4 := fun t => c108 h t h10 _x8 h0 h8 h3
  have h12 : ¬ p false 2 4 := fun t => c106 h h6 h10 _x8 h0 t h3
  have h13 : p true 0 4 := Classical.byContradiction (fun t => c4 h h11 t)
  have h14 : p true 2 4 := Classical.byContradiction (fun t => c13 h h12 t)
  have h15 : ¬ p true 2 3 := fun t => c855 h h4 _x31 _x38 t h14 _x41
  have h16 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h15)
  have h17 : ¬ p true 1 3 := fun t => c5792 h h16 t _x38 h2
  have h18 : ¬ p true 3 4 := fun t => c18842 h t h15 h14 h13 h9 h7 h5 h4 _x38 _x31
  have h19 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h18)
  have h20 : ¬ p false 0 1 := fun t => c32 h h10 t h0 h8 h3 h19
  have h21 : p true 0 1 := Classical.byContradiction (fun t => c1 h h20 t)
  have h22 : ¬ p true 3 6 := fun t => c529 h h13 h21 _x31 _x38 t _x41
  have h23 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h22)
  have h24 : ¬ p true 0 6 := fun t => c18529 h h2 h22 h17 h21 h13 h9 h15 t h4 _x41 h14 _x31
  have h25 : ¬ p false 0 6 := fun t => c374 h t h6 h8 h0 _x8 h23
  exact c6 h h25 h24
theorem c18844 (_x16 : p false 3 4) (_x6 : p false 0 6) (_x5 : p false 0 5) (_x34 : p true 2 4) (_x12 : p false 2 3) (_x4 : ¬ p false 0 4) (_x14 : p false 2 5) (_x8 : p false 1 3) (_x41 : p true 4 6) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p true 3 5 := fun t => c18843 h t _x8 _x41 _x31
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h1)
  have h3 : ¬ p false 2 6 := fun t => c378 h _x6 _x5 h2 _x8 h0 t
  have h4 : ¬ p false 1 6 := fun t => c376 h _x6 _x5 _x14 _x12 _x8 t
  have h5 : ¬ p false 3 6 := fun t => c374 h _x6 _x5 _x14 h0 _x8 t
  have h6 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h7 : p true 0 2 := Classical.byContradiction (fun t => c2 h h6 t)
  have h8 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h9 : ¬ p false 0 1 := fun t => c22 h _x5 t h0 _x12 _x16 h8
  have h10 : ¬ p false 4 6 := fun t => c730 h _x6 _x5 _x14 _x12 _x16 t
  have h11 : p true 0 1 := Classical.byContradiction (fun t => c1 h h9 t)
  have h12 : p false 0 3 := Classical.byContradiction (fun t => c1136 h h9 h6 t _x4 h4 h3 h5 h10)
  have h13 : ¬ p true 5 6 := fun t => c417 h h7 h11 _x31 t _x41 _x34
  have h14 : ¬ p false 5 6 := fun t => c346 h _x6 h12 _x8 h0 _x14 t
  exact c21 h h14 h13
theorem c18845 (_x27 : ¬ p true 0 6) (_x34 : p true 2 4) (_x12 : p false 2 3) (_x4 : ¬ p false 0 4) (_x32 : p true 1 6) (_x35 : ¬ p true 2 5) (_x8 : p false 1 3) (_x41 : p true 4 6) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c2 h h1 t)
  have h3 : ¬ p true 0 5 := fun t => c449 h t h2 _x34 _x41 _x32 _x31
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h3)
  have h5 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h6 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h7 : ¬ p true 3 5 := fun t => c18843 h t _x8 _x41 _x31
  have h8 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h7)
  have h9 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h10 : ¬ p false 3 6 := fun t => c374 h h9 h4 h6 h0 _x8 t
  have h11 : ¬ p false 2 6 := fun t => c378 h h9 h4 h8 _x8 h0 t
  have h12 : p true 3 6 := Classical.byContradiction (fun t => c18 h h10 t)
  have h13 : p true 2 6 := Classical.byContradiction (fun t => c15 h h11 t)
  have h14 : ¬ p true 4 5 := fun t => c461 h h5 h2 h13 _x32 _x31 t
  have h15 : ¬ p true 1 3 := fun t => c11779 h h14 _x27 t
  have h16 : ¬ p false 3 4 := fun t => c18844 h t h9 h4 _x34 _x12 _x4 h6 _x8 _x41 _x31
  have h17 : p true 3 4 := Classical.byContradiction (fun t => c16 h h16 t)
  have h18 : ¬ p true 1 2 := fun t => c199 h h5 h2 t _x32 h12 h17
  have h19 : ¬ p true 0 1 := fun t => c185 h h2 t _x32 h12 h17 _x34
  have h20 : p true 1 4 := Classical.byContradiction (fun t => c1361 h h19 h18 h15 t h3 _x35 h7 h14)
  have h21 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h19)
  have h22 : ¬ p true 5 6 := fun t => c465 h h5 h2 h13 t _x31 h20
  have h23 : ¬ p false 5 6 := fun t => c274 h h9 h21 _x8 _x12 h6 t
  exact c21 h h23 h22
theorem c18846 (_x18 : ¬ p false 3 6) (_x22 : ¬ p true 0 1) (_x16 : ¬ p false 3 4) (_x27 : p true 0 6) (_x26 : ¬ p true 0 5) (_x34 : p true 2 4) (_x12 : p false 2 3) (_x4 : ¬ p false 0 4) (_x32 : p true 1 6) (_x35 : ¬ p true 2 5) (_x38 : ¬ p true 3 5) (_x8 : p false 1 3) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h3 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h4 : ¬ p false 2 4 := fun t => c34 h h1 h3 _x8 _x12 t h2
  have h5 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h6 : p true 0 2 := Classical.byContradiction (fun t => c2 h h5 t)
  have h7 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h8 : ¬ p true 1 3 := fun t => c215 h _x27 h6 _x34 h7 t _x32
  have h9 : ¬ p true 4 5 := fun t => c447 h _x27 h6 _x34 t _x31 _x32
  have h10 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h11 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h12 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h13 : ¬ p true 1 2 := fun t => c199 h h10 h6 t _x32 h12 h7
  have h14 : p true 1 4 := Classical.byContradiction (fun t => c1361 h _x22 h13 h8 t _x26 _x35 _x38 h9)
  have h15 : ¬ p true 0 3 := fun t => c213 h t h6 _x34 h14 _x32 h12
  have h16 : ¬ p true 5 6 := fun t => c443 h _x27 h6 _x34 h14 _x31 t
  have h17 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h15)
  have h18 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h16)
  have h19 : ¬ p false 1 4 := fun t => c114 h h1 h17 _x12 h0 t h2
  have h20 : ¬ p false 2 6 := fun t => c348 h h1 h17 _x8 h0 t h18
  have h21 : ¬ p false 1 6 := fun t => c356 h h1 h17 _x12 h0 t h18
  have h22 : ¬ p false 0 6 := fun t => c262 h t h3 h0 _x12 h11 h18
  exact c1836 h _x4 h19 h4 _x16 h22 h21 h20 _x18
theorem c18847 (_x22 : ¬ p true 0 1) (_x16 : ¬ p false 3 4) (_x34 : p true 2 4) (_x12 : p false 2 3) (_x4 : ¬ p false 0 4) (_x32 : p true 1 6) (_x35 : ¬ p true 2 5) (_x8 : p false 1 3) (_x41 : p true 4 6) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c2 h h1 t)
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c18845 h t _x34 _x12 _x4 _x32 _x35 _x8 _x41 _x31)
  have h4 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h5 : ¬ p true 1 3 := fun t => c215 h h3 h2 _x34 h4 t _x32
  have h6 : ¬ p true 4 5 := fun t => c447 h h3 h2 _x34 t _x31 _x32
  have h7 : ¬ p true 0 5 := fun t => c449 h t h2 _x34 _x41 _x32 _x31
  have h8 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h7)
  have h9 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h10 : ¬ p true 3 5 := fun t => c18843 h t _x8 _x41 _x31
  have h11 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h12 : p false 3 6 := Classical.byContradiction (fun t => c18846 h t _x22 _x16 h3 h7 _x34 _x12 _x4 _x32 _x35 h10 _x8 _x31)
  have h13 : ¬ p false 5 6 := fun t => c264 h h8 h11 h0 _x12 h12 t
  have h14 : p true 5 6 := Classical.byContradiction (fun t => c21 h h13 t)
  have h15 : ¬ p true 1 4 := fun t => c443 h h3 h2 _x34 t _x31 h14
  have h16 : ¬ p true 1 2 := fun t => c437 h h9 h2 t _x31 h14 _x41
  exact c1361 h _x22 h16 h5 h15 h7 _x35 h10 h6
theorem c18848 (_x16 : ¬ p false 3 4) (_x34 : p true 2 4) (_x33 : ¬ p true 2 3) (_x4 : ¬ p false 0 4) (_x32 : p true 1 6) (_x35 : ¬ p true 2 5) (_x8 : p false 1 3) (_x41 : p true 4 6) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c2 h h1 t)
  have h3 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c18845 h t _x34 h3 _x4 _x32 _x35 _x8 _x41 _x31)
  have h5 : ¬ p true 4 5 := fun t => c447 h h4 h2 _x34 t _x31 _x32
  have h6 : ¬ p true 0 5 := fun t => c449 h t h2 _x34 _x41 _x32 _x31
  have h7 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h6)
  have h8 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h9 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h10 : ¬ p true 3 5 := fun t => c18843 h t _x8 _x41 _x31
  have h11 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h10)
  have h12 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h13 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h14 : ¬ p true 1 3 := fun t => c215 h h4 h2 _x34 h13 t _x32
  have h15 : p true 0 1 := Classical.byContradiction (fun t => c18847 h t _x16 _x34 h3 _x4 _x32 _x35 _x8 _x41 _x31)
  have h16 : ¬ p true 5 6 := fun t => c417 h h2 h15 _x31 t _x41 _x34
  have h17 : ¬ p true 3 6 := fun t => c185 h h2 h15 _x32 t h13 _x34
  have h18 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h16)
  have h19 : p true 0 3 := Classical.byContradiction (fun t => c12348 h h16 _x33 _x32 h2 h5 h6 h17 h8 t _x41 h14)
  have h20 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h17)
  have h21 : ¬ p false 1 4 := fun t => c752 h t h0 h3 h20 h18 h12
  have h22 : ¬ p true 2 6 := fun t => c181 h h19 h15 _x32 t _x34 h13
  have h23 : ¬ p false 4 6 := fun t => c18599 h _x32 h4 h15 h8 h10 h11 h19 h13 t _x34 _x31
  have h24 : ¬ p false 0 6 := fun t => c374 h t h7 h9 h0 _x8 h20
  have h25 : ¬ p false 2 4 := fun t => c760 h _x8 h0 t h12 h18 h20
  have h26 : ¬ p false 0 1 := fun t => c264 h h7 t h0 h3 h20 h18
  have h27 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h22)
  have h28 : p false 0 3 := Classical.byContradiction (fun t => c1030 h h26 h1 t h24 h21 h25 _x16 h23)
  exact c348 h h7 h28 _x8 h0 h27 h18
theorem c18849 (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) (_x30 : p true 1 4) (_x36 : p true 2 6) (_x22 : p true 0 1) (_x27 : p true 0 6) (_x34 : p true 2 4) (_x33 : ¬ p true 2 3) (_x25 : p true 0 4) (_x32 : p true 1 6) (_x8 : p false 1 3) (_x41 : p true 4 6) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c2 h h0 t)
  have h2 : ¬ p true 3 6 := fun t => c185 h h1 _x22 _x32 t _x37 _x34
  have h3 : ¬ p true 0 3 := fun t => c181 h t _x22 _x32 _x36 _x34 _x37
  exact c18532 h _x29 h2 _x37 _x22 _x30 _x25 h3 _x33 _x8 _x27 _x32 _x41 _x34 _x31
theorem c18850 (_x29 : ¬ p true 1 3) (_x30 : p true 1 4) (_x36 : p true 2 6) (_x22 : p true 0 1) (_x27 : p true 0 6) (_x34 : p true 2 4) (_x33 : ¬ p true 2 3) (_x25 : p true 0 4) (_x32 : p true 1 6) (_x35 : ¬ p true 2 5) (_x8 : p false 1 3) (_x41 : p true 4 6) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c2 h h0 t)
  have h2 : ¬ p true 5 6 := fun t => c417 h h1 _x22 _x31 t _x41 _x34
  have h3 : ¬ p true 4 5 := fun t => c447 h _x27 h1 _x34 t _x31 _x32
  have h4 : ¬ p true 0 5 := fun t => c449 h t h1 _x34 _x41 _x32 _x31
  have h5 : ¬ p true 3 4 := fun t => c18849 h t _x29 _x30 _x36 _x22 _x27 _x34 _x33 _x25 _x32 _x8 _x41 _x31
  have h6 : p true 0 3 := Classical.byContradiction (fun t => c14460 h h3 _x35 _x29 _x22 _x34 h1 h4 _x30 t _x27 h5)
  have h7 : p true 3 6 := Classical.byContradiction (fun t => c1688 h _x29 _x33 h5 t h4 _x35 h3 h2)
  exact c213 h h6 h1 _x34 _x30 _x32 h7
theorem c18851 (_x30 : p true 1 4) (_x36 : p true 2 6) (_x22 : p true 0 1) (_x27 : p true 0 6) (_x34 : p true 2 4) (_x33 : ¬ p true 2 3) (_x25 : p true 0 4) (_x32 : p true 1 6) (_x35 : ¬ p true 2 5) (_x8 : p false 1 3) (_x41 : p true 4 6) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c2 h h0 t)
  have h2 : ¬ p true 5 6 := fun t => c417 h h1 _x22 _x31 t _x41 _x34
  have h3 : ¬ p true 4 5 := fun t => c447 h _x27 h1 _x34 t _x31 _x32
  have h4 : ¬ p true 0 5 := fun t => c449 h t h1 _x34 _x41 _x32 _x31
  have h5 : p true 1 3 := Classical.byContradiction (fun t => c18850 h t _x30 _x36 _x22 _x27 _x34 _x33 _x25 _x32 _x35 _x8 _x41 _x31)
  have h6 : ¬ p true 3 4 := fun t => c219 h _x25 h1 _x36 _x32 h5 t
  have h7 : ¬ p true 0 3 := fun t => c233 h _x25 t h5 _x32 _x36 _x34
  have h8 : ¬ p true 3 6 := fun t => c211 h _x27 h1 _x34 _x30 h5 t
  exact c1693 h h7 _x33 h6 h8 h4 _x35 h3 h2
theorem c18852 (_x34 : p true 2 4) (_x33 : ¬ p true 2 3) (_x4 : ¬ p false 0 4) (_x32 : p true 1 6) (_x35 : ¬ p true 2 5) (_x8 : p false 1 3) (_x41 : p true 4 6) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h3 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h4 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h5 : p true 0 2 := Classical.byContradiction (fun t => c2 h h4 t)
  have h6 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h7 : ¬ p true 0 5 := fun t => c449 h t h5 _x34 _x41 _x32 _x31
  have h8 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h7)
  have h9 : p true 0 6 := Classical.byContradiction (fun t => c18845 h t _x34 h1 _x4 _x32 _x35 _x8 _x41 _x31)
  have h10 : p false 3 4 := Classical.byContradiction (fun t => c18848 h t _x34 _x33 _x4 _x32 _x35 _x8 _x41 _x31)
  have h11 : ¬ p false 0 1 := fun t => c22 h h8 t h0 h1 h10 h6
  have h12 : p true 0 1 := Classical.byContradiction (fun t => c1 h h11 t)
  have h13 : ¬ p true 5 6 := fun t => c417 h h5 h12 _x31 t _x41 _x34
  have h14 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h13)
  have h15 : ¬ p false 2 6 := fun t => c788 h _x8 h0 t h14 h6 h10
  have h16 : ¬ p false 1 6 := fun t => c742 h t h0 h1 h10 h6 h14
  have h17 : ¬ p false 4 6 := fun t => c776 h _x8 h0 h3 h14 t h10
  have h18 : p true 2 6 := Classical.byContradiction (fun t => c15 h h15 t)
  have h19 : ¬ p true 1 4 := fun t => c18851 h t h18 h12 h9 _x34 _x33 h2 _x32 _x35 _x8 _x41 _x31
  have h20 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h19)
  have h21 : ¬ p false 0 3 := fun t => c114 h h8 t h1 h0 h20 h6
  have h22 : ¬ p false 3 6 := fun t => c752 h h20 h0 h1 t h14 h6
  exact c1136 h h11 h4 h21 _x4 h16 h15 h22 h17
theorem c18853 (_x15 : ¬ p false 2 6) (_x1 : ¬ p false 0 1) (_x27 : p true 0 6) (_x13 : p false 2 4) (_x12 : p false 2 3) (_x4 : ¬ p false 0 4) (_x32 : p true 1 6) (_x14 : p false 2 5) (_x17 : p false 3 5) (_x8 : p false 1 3) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h3 : ¬ p false 4 6 := fun t => c17238 h _x17 _x14 h2 h1 t _x15 _x27 _x8 _x1
  have h4 : p false 5 6 := Classical.byContradiction (fun t => c17266 h _x13 t h1 _x17 h2 h3 _x15 _x8 _x1)
  have h5 : ¬ p false 3 6 := fun t => c760 h _x8 h0 _x13 h2 h4 t
  have h6 : ¬ p false 1 6 := fun t => c790 h t _x8 _x12 _x13 h2 h4
  have h7 : p false 0 3 := Classical.byContradiction (fun t => c17277 h _x13 t _x32 h4 h1 _x17 h2 h3 _x15 _x8 _x1)
  have h8 : p false 0 5 := Classical.byContradiction (fun t => c1126 h _x1 h1 _x4 t h6 _x15 h5 h3)
  exact c106 h h8 h7 _x8 h0 _x13 h2
theorem c18854 (_x18 : ¬ p false 3 6) (_x3 : ¬ p false 0 3) (_x15 : p false 2 6) (_x1 : ¬ p false 0 1) (_x22 : p true 0 1) (_x27 : p true 0 6) (_x34 : ¬ p true 2 4) (_x4 : ¬ p false 0 4) (_x32 : p true 1 6) (_x8 : p false 1 3) (_x41 : p true 4 6) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h2 : ¬ p true 3 5 := fun t => c18843 h t _x8 _x41 _x31
  have h3 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h2)
  have h4 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h6 : ¬ p false 1 6 := fun t => c814 h t _x8 h3 h5 h4 _x15
  have h7 : ¬ p false 4 6 := fun t => c784 h _x8 h0 _x15 t h5 h3
  have h8 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h9 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h10 : p true 0 2 := Classical.byContradiction (fun t => c2 h h9 t)
  have h11 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h12 : p false 5 6 := Classical.byContradiction (fun t => c1133 h _x1 h9 _x3 _x4 h6 _x18 h7 t)
  have h13 : ¬ p true 4 5 := fun t => c533 h h1 _x22 _x31 t _x41 h11
  have h14 : ¬ p false 3 4 := fun t => c788 h _x8 h0 _x15 h12 h5 t
  have h15 : ¬ p false 1 4 := fun t => c816 h t _x8 h3 h12 _x15 h4
  have h16 : p true 3 4 := Classical.byContradiction (fun t => c16 h h14 t)
  have h17 : p true 1 4 := Classical.byContradiction (fun t => c9 h h15 t)
  have h18 : ¬ p true 0 5 := fun t => c569 h t h1 h16 _x41 _x32 _x31
  have h19 : ¬ p true 5 6 := fun t => c537 h h1 _x22 _x31 t _x41 h16
  have h20 : p true 2 6 := Classical.byContradiction (fun t => c18695 h _x34 h16 h18 t h17 h19 h2 h13 _x32 h11 h8 _x27)
  exact c221 h h1 h10 h20 _x32 h17 h16
theorem c18855 (_x3 : ¬ p false 0 3) (_x15 : p false 2 6) (_x1 : ¬ p false 0 1) (_x22 : p true 0 1) (_x27 : p true 0 6) (_x34 : ¬ p true 2 4) (_x4 : ¬ p false 0 4) (_x32 : p true 1 6) (_x14 : p false 2 5) (_x8 : p false 1 3) (_x41 : p true 4 6) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h3 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h4 : p true 0 2 := Classical.byContradiction (fun t => c2 h h3 t)
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h6 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h7 : p false 3 6 := Classical.byContradiction (fun t => c18854 h t _x3 _x15 _x1 _x22 _x27 _x34 _x4 _x32 _x8 _x41 _x31)
  have h8 : ¬ p false 5 6 := fun t => c760 h _x8 h0 h1 h5 t h7
  have h9 : ¬ p false 1 4 := fun t => c820 h t _x8 h7 _x15 _x14 h5
  have h10 : p true 5 6 := Classical.byContradiction (fun t => c21 h h8 t)
  have h11 : p true 1 4 := Classical.byContradiction (fun t => c9 h h9 t)
  have h12 : ¬ p true 1 3 := fun t => c557 h h2 h6 t _x31 h10 _x41
  have h13 : ¬ p true 1 2 := fun t => c437 h h2 h4 t _x31 h10 _x41
  have h14 : ¬ p true 3 4 := fun t => c537 h h6 _x22 _x31 h10 _x41 t
  have h15 : ¬ p true 2 6 := fun t => c465 h h2 h4 t h10 _x31 h11
  have h16 : ¬ p true 3 6 := fun t => c585 h h2 h6 t h10 _x31 h11
  exact c17525 h _x32 h13 h11 h14 h16 h10 h6 _x34 h2 h4 h12 h15
theorem c18856 (_x18 : p false 3 6) (_x26 : p true 0 5) (_x15 : p false 2 6) (_x22 : p true 0 1) (_x34 : ¬ p true 2 4) (_x25 : p true 0 4) (_x32 : p true 1 6) (_x35 : ¬ p true 2 5) (_x8 : p false 1 3) (_x41 : p true 4 6) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p true 1 3 := fun t => c10284 h _x26 t
  have h2 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h3 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h4 : ¬ p true 3 5 := fun t => c18843 h t _x8 _x41 _x31
  have h5 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h6 : p true 0 2 := Classical.byContradiction (fun t => c2 h h5 t)
  have h7 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h8 : ¬ p false 5 6 := fun t => c760 h _x8 h0 h2 h7 t _x18
  have h9 : ¬ p false 1 4 := fun t => c820 h t _x8 _x18 _x15 h3 h7
  have h10 : p true 5 6 := Classical.byContradiction (fun t => c21 h h8 t)
  have h11 : p true 1 4 := Classical.byContradiction (fun t => c9 h h9 t)
  have h12 : ¬ p true 1 2 := fun t => c437 h _x25 h6 t _x31 h10 _x41
  have h13 : ¬ p true 2 6 := fun t => c465 h _x25 h6 t h10 _x31 h11
  have h14 : ¬ p true 3 6 := fun t => c17556 h t h11 _x35 _x32 h12 _x25 _x22 _x34 _x41 _x26 h1 h13 _x31
  have h15 : ¬ p true 0 3 := fun t => c17545 h h10 _x34 h14 _x41 h11 _x25 _x22 t h6 h1 h13 _x31
  exact c1439 h h12 _x34 _x35 h13 h15 h1 h4 h14
theorem c18857 (_x1 : ¬ p false 0 1) (_x22 : p true 0 1) (_x27 : p true 0 6) (_x33 : ¬ p true 2 3) (_x4 : ¬ p false 0 4) (_x32 : p true 1 6) (_x35 : ¬ p true 2 5) (_x8 : p false 1 3) (_x41 : p true 4 6) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p true 2 4 := fun t => c18852 h t _x33 _x4 _x32 _x35 _x8 _x41 _x31
  have h2 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h1)
  have h3 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h4 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h5 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h6 : ¬ p true 3 5 := fun t => c18843 h t _x8 _x41 _x31
  have h7 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h6)
  have h8 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h9 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h10 : p false 2 6 := Classical.byContradiction (fun t => c18853 h t _x1 _x27 h2 h3 _x4 _x32 h5 h7 _x8 _x31)
  have h11 : ¬ p false 4 6 := fun t => c784 h _x8 h0 h10 t h9 h7
  have h12 : ¬ p false 1 6 := fun t => c814 h t _x8 h7 h9 h2 h10
  have h13 : p false 0 3 := Classical.byContradiction (fun t => c18855 h t h10 _x1 _x22 _x27 h1 _x4 _x32 h5 _x8 _x41 _x31)
  have h14 : ¬ p false 0 5 := fun t => c106 h t h13 _x8 h0 h2 h9
  have h15 : p true 0 5 := Classical.byContradiction (fun t => c5 h h14 t)
  have h16 : ¬ p false 3 6 := fun t => c18856 h t h15 h10 _x22 h1 h4 _x32 _x35 _x8 _x41 _x31
  have h17 : p true 3 6 := Classical.byContradiction (fun t => c18 h h16 t)
  have h18 : p false 5 6 := Classical.byContradiction (fun t => c1123 h _x1 h8 _x4 h14 h12 h16 h11 t)
  have h19 : ¬ p true 3 4 := fun t => c601 h h15 h4 t h17 _x32 _x31
  have h20 : ¬ p false 3 4 := fun t => c788 h _x8 h0 h10 h18 h9 t
  exact c16 h h20 h19
theorem c18858 (_x15 : p false 2 6) (_x3 : ¬ p false 0 3) (_x5 : ¬ p false 0 5) (_x22 : p true 0 1) (_x34 : ¬ p true 2 4) (_x4 : ¬ p false 0 4) (_x32 : p true 1 6) (_x35 : ¬ p true 2 5) (_x8 : p false 1 3) (_x41 : p true 4 6) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h2 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h3 : ¬ p true 3 4 := fun t => c569 h h1 h2 t _x41 _x32 _x31
  have h4 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h3)
  have h5 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h6 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h7 : ¬ p true 3 5 := fun t => c18843 h t _x8 _x41 _x31
  have h8 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h7)
  have h9 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h10 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h11 : ¬ p false 4 6 := fun t => c784 h _x8 h0 _x15 t h10 h8
  have h12 : ¬ p false 1 6 := fun t => c814 h t _x8 h8 h10 h5 _x15
  have h13 : ¬ p false 3 6 := fun t => c18856 h t h1 _x15 _x22 _x34 h6 _x32 _x35 _x8 _x41 _x31
  have h14 : ¬ p false 5 6 := fun t => c788 h _x8 h0 _x15 t h10 h4
  exact c1113 h h9 _x3 _x4 _x5 h12 h13 h11 h14
theorem c18859 (_x21 : ¬ p false 5 6) (_x18 : ¬ p false 3 6) (_x15 : ¬ p false 2 6) (_x3 : ¬ p false 0 3) (_x5 : ¬ p false 0 5) (_x12 : p false 2 3) (_x4 : ¬ p false 0 4) (_x17 : p false 3 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h3 : p false 4 6 := Classical.byContradiction (fun t => c1112 h h1 _x3 _x4 _x5 _x15 _x18 t _x21)
  have h4 : p false 1 6 := Classical.byContradiction (fun t => c1115 h h1 _x3 _x4 _x5 t _x15 _x18 _x21)
  exact c746 h h4 h0 _x12 _x17 h2 h3
theorem c18860 (_x18 : ¬ p false 3 6) (_x15 : ¬ p false 2 6) (_x16 : p false 3 4) (_x3 : ¬ p false 0 3) (_x5 : ¬ p false 0 5) (_x13 : p false 2 4) (_x12 : p false 2 3) (_x4 : ¬ p false 0 4) (_x14 : p false 2 5) (_x17 : p false 3 5) (_x8 : p false 1 3) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h3 : p false 5 6 := Classical.byContradiction (fun t => c18859 h t _x18 _x15 _x3 _x5 _x12 _x4 _x17 _x31)
  have h4 : ¬ p false 4 6 := fun t => c776 h _x8 h0 _x14 h3 t _x16
  have h5 : ¬ p false 1 6 := fun t => c790 h t _x8 _x12 _x13 h2 h3
  exact c1116 h h1 _x3 _x4 _x5 h5 _x15 _x18 h4
theorem c18861 (_x22 : p true 0 1) (_x27 : p true 0 6) (_x33 : ¬ p true 2 3) (_x4 : ¬ p false 0 4) (_x32 : p true 1 6) (_x35 : ¬ p true 2 5) (_x8 : p false 1 3) (_x41 : p true 4 6) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p true 2 4 := fun t => c18852 h t _x33 _x4 _x32 _x35 _x8 _x41 _x31
  have h2 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h1)
  have h3 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h4 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h5 : ¬ p true 3 5 := fun t => c18843 h t _x8 _x41 _x31
  have h6 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h5)
  have h7 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h8 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h9 : p false 0 1 := Classical.byContradiction (fun t => c18857 h t _x22 _x27 _x33 _x4 _x32 _x35 _x8 _x41 _x31)
  have h10 : ¬ p false 0 5 := fun t => c34 h t h9 _x8 h3 h2 h8
  have h11 : ¬ p false 0 3 := fun t => c28 h t h9 h0 h2 h8 h6
  have h12 : p true 0 5 := Classical.byContradiction (fun t => c5 h h10 t)
  have h13 : p true 0 3 := Classical.byContradiction (fun t => c3 h h11 t)
  have h14 : ¬ p true 3 4 := fun t => c569 h h12 h13 t _x41 _x32 _x31
  have h15 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h14)
  have h16 : ¬ p false 2 6 := fun t => c18858 h t h11 h10 _x22 h1 _x4 _x32 _x35 _x8 _x41 _x31
  have h17 : p false 3 6 := Classical.byContradiction (fun t => c18860 h t h16 h15 h11 h10 h2 h3 _x4 h4 h6 _x8 _x31)
  have h18 : ¬ p false 5 6 := fun t => c760 h _x8 h0 h2 h8 t h17
  have h19 : ¬ p false 1 6 := fun t => c758 h t h0 h2 h8 h6 h17
  have h20 : ¬ p false 4 6 := fun t => c772 h _x8 h0 h4 h8 t h17
  exact c1114 h h7 h11 _x4 h10 h19 h16 h20 h18
theorem c18862 (_x15 : ¬ p false 2 6) (_x16 : p false 3 4) (_x3 : ¬ p false 0 3) (_x5 : ¬ p false 0 5) (_x13 : p false 2 4) (_x12 : p false 2 3) (_x4 : ¬ p false 0 4) (_x14 : p false 2 5) (_x17 : p false 3 5) (_x8 : p false 1 3) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h3 : p false 3 6 := Classical.byContradiction (fun t => c18860 h t _x15 _x16 _x3 _x5 _x13 _x12 _x4 _x14 _x17 _x8 _x31)
  have h4 : ¬ p false 5 6 := fun t => c760 h _x8 h0 _x13 h2 t h3
  have h5 : ¬ p false 1 6 := fun t => c758 h t h0 _x13 h2 _x17 h3
  have h6 : ¬ p false 4 6 := fun t => c772 h _x8 h0 _x14 h2 t h3
  exact c1114 h h1 _x3 _x4 _x5 h5 _x15 h6 h4
theorem c18863 (_x1 : p false 0 1) (_x33 : ¬ p true 2 3) (_x4 : ¬ p false 0 4) (_x32 : p true 1 6) (_x35 : ¬ p true 2 5) (_x8 : p false 1 3) (_x41 : p true 4 6) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p true 2 4 := fun t => c18852 h t _x33 _x4 _x32 _x35 _x8 _x41 _x31
  have h2 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h1)
  have h3 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h4 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h5 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h6 : ¬ p true 3 5 := fun t => c18843 h t _x8 _x41 _x31
  have h7 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h6)
  have h8 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h9 : p true 0 2 := Classical.byContradiction (fun t => c2 h h8 t)
  have h10 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h11 : ¬ p false 0 5 := fun t => c34 h t _x1 _x8 h3 h2 h10
  have h12 : ¬ p false 0 3 := fun t => c28 h t _x1 h0 h2 h10 h7
  have h13 : p true 0 5 := Classical.byContradiction (fun t => c5 h h11 t)
  have h14 : p true 0 3 := Classical.byContradiction (fun t => c3 h h12 t)
  have h15 : ¬ p true 1 3 := fun t => c10284 h h13 t
  have h16 : ¬ p true 3 4 := fun t => c569 h h13 h14 t _x41 _x32 _x31
  have h17 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h16)
  have h18 : p false 2 6 := Classical.byContradiction (fun t => c18862 h t h17 h12 h11 h2 h3 _x4 h5 h7 _x8 _x31)
  have h19 : ¬ p false 4 6 := fun t => c784 h _x8 h0 h18 t h10 h7
  have h20 : ¬ p false 1 6 := fun t => c814 h t _x8 h7 h10 h2 h18
  have h21 : ¬ p false 5 6 := fun t => c788 h _x8 h0 h18 t h10 h17
  have h22 : p false 3 6 := Classical.byContradiction (fun t => c1113 h h8 h12 _x4 h11 h20 t h19 h21)
  have h23 : p true 5 6 := Classical.byContradiction (fun t => c21 h h21 t)
  have h24 : ¬ p false 1 4 := fun t => c820 h t _x8 h22 h18 h5 h10
  have h25 : ¬ p true 1 2 := fun t => c437 h h4 h9 t _x31 h23 _x41
  have h26 : p true 1 4 := Classical.byContradiction (fun t => c9 h h24 t)
  have h27 : ¬ p true 2 6 := fun t => c465 h h4 h9 t h23 _x31 h26
  have h28 : ¬ p true 3 6 := fun t => c585 h h4 h14 t h23 _x31 h26
  exact c17554 h h28 h16 _x35 h25 h26 _x32 h4 h23 h1 h9 h15 h27
theorem c18864 (_x15 : p false 2 6) (_x33 : ¬ p true 2 3) (_x4 : ¬ p false 0 4) (_x32 : p true 1 6) (_x35 : ¬ p true 2 5) (_x8 : p false 1 3) (_x41 : p true 4 6) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 0 1 := fun t => c18863 h t _x33 _x4 _x32 _x35 _x8 _x41 _x31
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h h1 t)
  have h3 : ¬ p true 0 6 := fun t => c18861 h h2 t _x33 _x4 _x32 _x35 _x8 _x41 _x31
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h3)
  have h5 : ¬ p true 2 4 := fun t => c18852 h t _x33 _x4 _x32 _x35 _x8 _x41 _x31
  have h6 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h5)
  have h7 : ¬ p true 3 5 := fun t => c18843 h t _x8 _x41 _x31
  have h8 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h7)
  have h9 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h10 : ¬ p false 0 5 := fun t => c378 h h4 t h8 _x8 h0 _x15
  have h11 : ¬ p false 0 3 := fun t => c694 h h4 t h8 h9 h6 _x15
  exact c18858 h _x15 h11 h10 h2 h5 _x4 _x32 _x35 _x8 _x41 _x31
theorem c18865 (_x3 : ¬ p false 0 3) (_x5 : ¬ p false 0 5) (_x15 : ¬ p false 2 6) (_x13 : p false 2 4) (_x12 : p false 2 3) (_x4 : ¬ p false 0 4) (_x32 : p true 1 6) (_x14 : p false 2 5) (_x8 : p false 1 3) (_x41 : p true 4 6) (_x31 : p true 1 5) : False := by
  have h0 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h1 : ¬ p true 3 5 := fun t => c18843 h t _x8 _x41 _x31
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h1)
  have h3 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h4 : ¬ p false 3 4 := fun t => c18862 h _x15 t _x3 _x5 _x13 _x12 _x4 _x14 h2 _x8 _x31
  have h5 : ¬ p true 3 4 := fun t => c569 h h0 h3 t _x41 _x32 _x31
  exact c16 h h4 h5
theorem c18866 (_x3 : p false 0 3) (_x15 : ¬ p false 2 6) (_x6 : p false 0 6) (_x1 : ¬ p false 0 1) (_x13 : p false 2 4) (_x14 : p false 2 5) (_x17 : p false 3 5) (_x8 : p false 1 3) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h3 : ¬ p false 4 6 := fun t => c690 h _x6 _x3 _x17 _x14 _x13 t
  have h4 : ¬ p false 5 6 := fun t => c346 h _x6 _x3 _x8 h0 _x14 t
  exact c17266 h _x13 h4 h1 _x17 h2 h3 _x15 _x8 _x1
theorem c18867 (_x33 : ¬ p true 2 3) (_x4 : ¬ p false 0 4) (_x32 : p true 1 6) (_x35 : ¬ p true 2 5) (_x8 : p false 1 3) (_x41 : p true 4 6) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h2 : ¬ p true 3 5 := fun t => c18843 h t _x8 _x41 _x31
  have h3 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h2)
  have h4 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h5 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h6 : ¬ p true 2 4 := fun t => c18852 h t _x33 _x4 _x32 _x35 _x8 _x41 _x31
  have h7 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h6)
  have h8 : ¬ p false 0 1 := fun t => c18863 h t _x33 _x4 _x32 _x35 _x8 _x41 _x31
  have h9 : p true 0 1 := Classical.byContradiction (fun t => c1 h h8 t)
  have h10 : ¬ p true 0 6 := fun t => c18861 h h9 t _x33 _x4 _x32 _x35 _x8 _x41 _x31
  have h11 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h10)
  have h12 : ¬ p false 2 6 := fun t => c18864 h t _x33 _x4 _x32 _x35 _x8 _x41 _x31
  have h13 : ¬ p false 0 3 := fun t => c18866 h t h12 h11 h8 h7 h1 h3 _x8 _x31
  have h14 : p false 0 5 := Classical.byContradiction (fun t => c18865 h h13 t h12 h7 h5 _x4 _x32 h1 _x8 _x41 _x31)
  have h15 : ¬ p false 3 6 := fun t => c374 h h11 h14 h1 h0 _x8 t
  have h16 : ¬ p false 1 6 := fun t => c376 h h11 h14 h1 h5 _x8 t
  have h17 : ¬ p false 4 6 := fun t => c734 h h11 h14 h3 h5 h7 t
  exact c1136 h h8 h4 h13 _x4 h16 h12 h15 h17
theorem c18868 (_x5 : p false 0 5) (_x15 : ¬ p false 2 6) (_x13 : p false 2 4) (_x4 : ¬ p false 0 4) (_x32 : p true 1 6) (_x35 : ¬ p true 2 5) (_x8 : p false 1 3) (_x41 : p true 4 6) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c2 h h1 t)
  have h3 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h5 : ¬ p true 4 5 := fun t => c461 h h3 h2 h4 _x32 _x31 t
  have h6 : p true 2 3 := Classical.byContradiction (fun t => c18867 h t _x4 _x32 _x35 _x8 _x41 _x31)
  have h7 : ¬ p true 1 3 := fun t => c205 h h3 h2 h6 t _x32 _x41
  have h8 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h9 : ¬ p true 3 5 := fun t => c18843 h t _x8 _x41 _x31
  have h10 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h9)
  have h11 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h12 : ¬ p false 0 3 := fun t => c106 h _x5 t _x8 h0 _x13 h11
  have h13 : p true 0 3 := Classical.byContradiction (fun t => c3 h h12 t)
  have h14 : ¬ p true 0 5 := fun t => c361 h t h13 h6 h4 _x32 _x31
  have h15 : ¬ p true 1 2 := fun t => c237 h h3 h13 h6 t _x32 _x41
  have h16 : ¬ p true 1 4 := fun t => c241 h h3 h13 h6 h4 _x32 t
  have h17 : p true 0 1 := Classical.byContradiction (fun t => c1361 h t h15 h7 h16 h14 _x35 h9 h5)
  have h18 : ¬ p true 5 6 := fun t => c295 h h13 h17 _x31 t h4 h6
  have h19 : ¬ p true 3 4 := fun t => c189 h h2 h17 _x32 _x41 t h6
  have h20 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h18)
  have h21 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h19)
  have h22 : ¬ p false 4 6 := fun t => c776 h _x8 h0 h8 h20 t h21
  have h23 : ¬ p false 3 6 := fun t => c760 h _x8 h0 _x13 h11 h20 t
  have h24 : ¬ p false 1 6 := fun t => c754 h t h0 _x13 h21 h10 h20
  have h25 : ¬ p false 0 1 := fun t => c26 h _x5 t h0 _x13 h21 h10
  exact c1136 h h25 h1 h12 _x4 h24 _x15 h23 h22
theorem c18869 (_x15 : ¬ p false 2 6) (_x13 : p false 2 4) (_x4 : ¬ p false 0 4) (_x32 : p true 1 6) (_x35 : ¬ p true 2 5) (_x8 : p false 1 3) (_x41 : p true 4 6) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c18867 h t _x4 _x32 _x35 _x8 _x41 _x31)
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h3 : ¬ p true 3 5 := fun t => c18843 h t _x8 _x41 _x31
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h3)
  have h5 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h6 : p true 0 2 := Classical.byContradiction (fun t => c2 h h5 t)
  have h7 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h8 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h9 : ¬ p false 0 5 := fun t => c18868 h t _x15 _x13 _x4 _x32 _x35 _x8 _x41 _x31
  have h10 : p true 0 5 := Classical.byContradiction (fun t => c5 h h9 t)
  have h11 : ¬ p true 1 4 := fun t => c463 h h10 h6 h8 _x41 t _x31
  have h12 : ¬ p true 3 6 := fun t => c329 h h10 h6 h1 t _x32 _x31
  have h13 : ¬ p true 0 3 := fun t => c361 h h10 t h1 h8 _x32 _x31
  have h14 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h11)
  have h15 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h12)
  have h16 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h13)
  have h17 : ¬ p false 0 1 := fun t => c48 h h16 t h14 _x13 h2 h4
  have h18 : ¬ p false 5 6 := fun t => c760 h _x8 h0 _x13 h7 t h15
  have h19 : ¬ p false 1 6 := fun t => c758 h t h0 _x13 h7 h4 h15
  have h20 : ¬ p false 4 6 := fun t => c772 h _x8 h0 h2 h7 t h15
  exact c1124 h h17 h5 _x4 h9 h19 _x15 h20 h18
theorem c18870 (_x26 : p true 0 5) (_x34 : ¬ p true 2 4) (_x4 : ¬ p false 0 4) (_x32 : p true 1 6) (_x35 : ¬ p true 2 5) (_x8 : p false 1 3) (_x41 : p true 4 6) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h2 : p false 2 6 := Classical.byContradiction (fun t => c18869 h t h1 _x4 _x32 _x35 _x8 _x41 _x31)
  have h3 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h4 : p true 0 2 := Classical.byContradiction (fun t => c2 h h3 t)
  have h5 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h6 : p true 2 3 := Classical.byContradiction (fun t => c18867 h t _x4 _x32 _x35 _x8 _x41 _x31)
  have h7 : ¬ p true 1 3 := fun t => c205 h h5 h4 h6 t _x32 _x41
  have h8 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h9 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h10 : ¬ p true 3 6 := fun t => c329 h _x26 h4 h6 t _x32 _x31
  have h11 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h10)
  have h12 : ¬ p false 5 6 := fun t => c760 h _x8 h0 h1 h9 t h11
  have h13 : ¬ p false 1 4 := fun t => c820 h t _x8 h11 h2 h8 h9
  have h14 : p true 5 6 := Classical.byContradiction (fun t => c21 h h12 t)
  have h15 : p true 1 4 := Classical.byContradiction (fun t => c9 h h13 t)
  have h16 : ¬ p true 3 4 := fun t => c625 h _x26 h4 h6 t _x41 h14
  have h17 : ¬ p true 1 2 := fun t => c437 h h5 h4 t _x31 h14 _x41
  have h18 : p true 2 6 := Classical.byContradiction (fun t => c17554 h h10 h16 _x35 h17 h15 _x32 h5 h14 _x34 h4 h7 t)
  exact c465 h h5 h4 h18 h14 _x31 h15
theorem c18871 (_x1 : ¬ p false 0 1) (_x27 : p true 0 6) (_x3 : ¬ p false 0 3) (_x15 : p false 2 6) (_x34 : ¬ p true 2 4) (_x4 : ¬ p false 0 4) (_x32 : p true 1 6) (_x14 : p false 2 5) (_x8 : p false 1 3) (_x41 : p true 4 6) (_x31 : p true 1 5) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  exact c18855 h _x3 _x15 _x1 h0 _x27 _x34 _x4 _x32 _x14 _x8 _x41 _x31
theorem c18872 (_x34 : ¬ p true 2 4) (_x4 : ¬ p false 0 4) (_x32 : p true 1 6) (_x35 : ¬ p true 2 5) (_x8 : p false 1 3) (_x41 : p true 4 6) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c2 h h1 t)
  have h3 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h4 : p true 2 3 := Classical.byContradiction (fun t => c18867 h t _x4 _x32 _x35 _x8 _x41 _x31)
  have h5 : ¬ p true 1 3 := fun t => c205 h h3 h2 h4 t _x32 _x41
  have h6 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h7 : ¬ p true 3 5 := fun t => c18843 h t _x8 _x41 _x31
  have h8 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h7)
  have h9 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h10 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h11 : p false 2 6 := Classical.byContradiction (fun t => c18869 h t h10 _x4 _x32 _x35 _x8 _x41 _x31)
  have h12 : ¬ p true 0 5 := fun t => c18870 h t _x34 _x4 _x32 _x35 _x8 _x41 _x31
  have h13 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h12)
  have h14 : ¬ p false 0 3 := fun t => c106 h h13 t _x8 h0 h10 h9
  have h15 : ¬ p false 0 6 := fun t => c378 h t h13 h8 _x8 h0 h11
  have h16 : p true 0 3 := Classical.byContradiction (fun t => c3 h h14 t)
  have h17 : p true 0 6 := Classical.byContradiction (fun t => c6 h h15 t)
  have h18 : ¬ p true 1 2 := fun t => c237 h h3 h16 h4 t _x32 _x41
  have h19 : p false 0 1 := Classical.byContradiction (fun t => c18871 h t h17 h14 h11 _x34 _x4 _x32 h6 _x8 _x41 _x31)
  have h20 : ¬ p false 3 4 := fun t => c26 h h13 h19 h0 h10 t h8
  have h21 : p true 3 4 := Classical.byContradiction (fun t => c16 h h20 t)
  have h22 : ¬ p true 0 1 := fun t => c189 h h2 t _x32 _x41 h21 h4
  have h23 : ¬ p true 4 5 := fun t => c567 h h17 h16 h21 t _x31 _x32
  have h24 : ¬ p true 1 4 := fun t => c207 h h17 h2 h4 h21 t _x32
  exact c1361 h h22 h18 h5 h24 h12 _x35 h7 h23
theorem c18873 (_x24 : p true 0 3) (_x40 : ¬ p true 4 5) (_x27 : p true 0 6) (_x26 : ¬ p true 0 5) (_x34 : p true 2 4) (_x29 : ¬ p true 1 3) (_x33 : p true 2 3) (_x25 : p true 0 4) (_x32 : p true 1 6) (_x35 : ¬ p true 2 5) (_x38 : ¬ p true 3 5) (_x41 : p true 4 6) : False := by
  have h0 : ¬ p true 1 4 := fun t => c239 h _x27 _x24 _x33 _x34 t _x32
  have h1 : ¬ p true 0 1 := fun t => c187 h _x24 t _x32 _x41 _x34 _x33
  have h2 : ¬ p true 1 2 := fun t => c237 h _x25 _x24 _x33 t _x32 _x41
  exact c1361 h h1 h2 _x29 h0 _x26 _x35 _x38 _x40
theorem c18874 (_x15 : p false 2 6) (_x4 : ¬ p false 0 4) (_x32 : p true 1 6) (_x35 : ¬ p true 2 5) (_x8 : p false 1 3) (_x41 : p true 4 6) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c2 h h1 t)
  have h3 : p true 2 4 := Classical.byContradiction (fun t => c18872 h t _x4 _x32 _x35 _x8 _x41 _x31)
  have h4 : ¬ p true 0 5 := fun t => c449 h t h2 h3 _x41 _x32 _x31
  have h5 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h4)
  have h6 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h7 : p true 2 3 := Classical.byContradiction (fun t => c18867 h t _x4 _x32 _x35 _x8 _x41 _x31)
  have h8 : ¬ p true 1 3 := fun t => c205 h h6 h2 h7 t _x32 _x41
  have h9 : ¬ p true 3 5 := fun t => c18843 h t _x8 _x41 _x31
  have h10 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h9)
  have h11 : ¬ p false 0 6 := fun t => c378 h t h5 h10 _x8 h0 _x15
  have h12 : p true 0 6 := Classical.byContradiction (fun t => c6 h h11 t)
  have h13 : ¬ p true 4 5 := fun t => c447 h h12 h2 h3 t _x31 _x32
  have h14 : ¬ p true 0 3 := fun t => c18873 h t h13 h12 h4 h3 h8 h7 h6 _x32 _x35 h9 _x41
  have h15 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h14)
  have h16 : ¬ p false 5 6 := fun t => c348 h h5 h15 _x8 h0 _x15 t
  have h17 : ¬ p true 1 2 := fun t => c17936 h h3 _x41 h6 h15 h12 t _x8 _x15 _x31
  have h18 : p true 5 6 := Classical.byContradiction (fun t => c21 h h16 t)
  have h19 : ¬ p true 1 4 := fun t => c443 h h12 h2 h3 t _x31 h18
  have h20 : ¬ p true 0 1 := fun t => c417 h h2 t _x31 h18 _x41 h3
  exact c1361 h h20 h17 h8 h19 h4 _x35 h9 h13
theorem c18875 (_x27 : p true 0 6) (_x37 : p true 3 4) (_x22 : ¬ p true 0 1) (_x40 : ¬ p true 4 5) (_x26 : ¬ p true 0 5) (_x29 : ¬ p true 1 3) (_x33 : p true 2 3) (_x25 : p true 0 4) (_x32 : p true 1 6) (_x35 : ¬ p true 2 5) (_x38 : ¬ p true 3 5) (_x23 : p true 0 2) : False := by
  have h0 : ¬ p true 1 2 := fun t => c261 h _x27 _x25 _x37 _x33 t _x32
  have h1 : ¬ p true 1 4 := fun t => c207 h _x27 _x23 _x33 _x37 t _x32
  exact c1361 h _x22 h0 _x29 h1 _x26 _x35 _x38 _x40
theorem c18876 (_x22 : ¬ p true 0 1) (_x3 : p false 0 3) (_x40 : ¬ p true 4 5) (_x26 : ¬ p true 0 5) (_x34 : p true 2 4) (_x29 : ¬ p true 1 3) (_x33 : p true 2 3) (_x25 : p true 0 4) (_x32 : p true 1 6) (_x35 : ¬ p true 2 5) (_x38 : ¬ p true 3 5) (_x8 : p false 1 3) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h3 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h4 : p true 0 2 := Classical.byContradiction (fun t => c2 h h3 t)
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h6 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h7 : ¬ p false 3 4 := fun t => c32 h _x3 h6 h0 h1 h5 t
  have h8 : p true 3 4 := Classical.byContradiction (fun t => c16 h h7 t)
  have h9 : ¬ p true 0 6 := fun t => c18875 h t h8 _x22 _x40 _x26 _x29 _x33 _x25 _x32 _x35 _x38 h4
  have h10 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h9)
  have h11 : ¬ p false 3 6 := fun t => c266 h h10 h6 h0 h1 h2 t
  have h12 : ¬ p false 5 6 := fun t => c346 h h10 _x3 _x8 h0 h1 t
  have h13 : p true 3 6 := Classical.byContradiction (fun t => c18 h h11 t)
  have h14 : p true 5 6 := Classical.byContradiction (fun t => c21 h h12 t)
  have h15 : ¬ p true 1 4 := fun t => c829 h _x31 t _x34 _x33 h13 h14
  have h16 : ¬ p true 1 2 := fun t => c199 h _x25 h4 t _x32 h13 h8
  exact c1361 h _x22 h16 _x29 h15 _x26 _x35 _x38 _x40
theorem c18877 (_x22 : p true 0 1) (_x40 : ¬ p true 4 5) (_x34 : p true 2 4) (_x33 : p true 2 3) (_x25 : p true 0 4) (_x32 : p true 1 6) (_x35 : ¬ p true 2 5) (_x41 : p true 4 6) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c2 h h0 t)
  have h2 : ¬ p true 0 5 := fun t => c449 h t h1 _x34 _x41 _x32 _x31
  have h3 : ¬ p true 1 3 := fun t => c205 h _x25 h1 _x33 t _x32 _x41
  have h4 : ¬ p true 5 6 := fun t => c417 h h1 _x22 _x31 t _x41 _x34
  have h5 : ¬ p true 3 6 := fun t => c183 h _x25 _x22 _x32 t _x33 _x34
  have h6 : ¬ p true 3 4 := fun t => c189 h h1 _x22 _x32 _x41 t _x33
  have h7 : ¬ p true 0 3 := fun t => c187 h t _x22 _x32 _x41 _x34 _x33
  exact c1698 h h7 h3 h6 h5 h2 _x35 _x40 h4
theorem c18878 (_x4 : ¬ p false 0 4) (_x32 : p true 1 6) (_x35 : ¬ p true 2 5) (_x8 : p false 1 3) (_x41 : p true 4 6) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p true 3 5 := fun t => c18843 h t _x8 _x41 _x31
  have h1 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c2 h h1 t)
  have h3 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h4 : p true 2 3 := Classical.byContradiction (fun t => c18867 h t _x4 _x32 _x35 _x8 _x41 _x31)
  have h5 : ¬ p true 1 3 := fun t => c205 h h3 h2 h4 t _x32 _x41
  have h6 : p true 2 4 := Classical.byContradiction (fun t => c18872 h t _x4 _x32 _x35 _x8 _x41 _x31)
  have h7 : ¬ p true 0 5 := fun t => c449 h t h2 h6 _x41 _x32 _x31
  have h8 : ¬ p false 2 6 := fun t => c18874 h t _x4 _x32 _x35 _x8 _x41 _x31
  have h9 : p true 2 6 := Classical.byContradiction (fun t => c15 h h8 t)
  have h10 : ¬ p true 4 5 := fun t => c461 h h3 h2 h9 _x32 _x31 t
  have h11 : ¬ p true 0 1 := fun t => c18877 h t h10 h6 h4 h3 _x32 _x35 _x41 _x31
  have h12 : ¬ p false 0 3 := fun t => c18876 h h11 t h10 h7 h6 h5 h4 h3 _x32 _x35 h0 _x8 _x31
  have h13 : p true 0 3 := Classical.byContradiction (fun t => c3 h h12 t)
  have h14 : ¬ p true 1 2 := fun t => c237 h h3 h13 h4 t _x32 _x41
  have h15 : ¬ p true 1 4 := fun t => c241 h h3 h13 h4 h9 _x32 t
  exact c1361 h h11 h14 h5 h15 h7 _x35 h0 h10
theorem c18879 (_x40 : ¬ p true 4 5) (_x25 : p true 0 4) (_x26 : ¬ p true 0 5) (_x28 : ¬ p true 1 2) (_x34 : p true 2 4) (_x33 : p true 2 3) (_x24 : p true 0 3) (_x1 : p false 0 1) (_x32 : p true 1 6) (_x35 : ¬ p true 2 5) (_x38 : ¬ p true 3 5) (_x41 : p true 4 6) (_x23 : p true 0 2) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p true 0 1 := fun t => c187 h _x24 t _x32 _x41 _x34 _x33
  have h2 : ¬ p true 1 3 := fun t => c217 h _x24 _x23 _x34 _x41 _x32 t
  have h3 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h5 : ¬ p true 0 6 := fun t => c18873 h _x24 _x40 t _x26 _x34 h2 _x33 _x25 _x32 _x35 _x38 _x41
  have h6 : p true 1 4 := Classical.byContradiction (fun t => c1361 h h1 _x28 h2 t _x26 _x35 _x38 _x40)
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h5)
  have h8 : ¬ p true 3 6 := fun t => c209 h _x25 _x23 _x33 t _x32 h6
  have h9 : ¬ p false 3 6 := fun t => c266 h h7 _x1 h0 h3 h4 t
  exact c18 h h9 h8
theorem c18880 (_x40 : p true 4 5) (_x5 : p false 0 5) (_x29 : ¬ p true 1 3) (_x34 : p true 2 4) (_x33 : p true 2 3) (_x37 : p true 3 4) (_x4 : p false 0 4) (_x32 : p true 1 6) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c2 h h0 t)
  have h2 : ¬ p true 3 6 := fun t => c859 h _x32 _x31 _x40 _x34 _x33 t
  have h3 : ¬ p true 2 6 := fun t => c861 h _x32 _x31 _x40 _x37 _x33 t
  have h4 : ¬ p false 3 6 := fun t => c17451 h t _x4 _x5 h1 _x29 h3 _x40 _x31
  exact c18 h h4 h2
theorem c18881 (_x32 : p true 1 6) (_x35 : ¬ p true 2 5) (_x8 : p false 1 3) (_x41 : p true 4 6) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h2 : ¬ p true 3 5 := fun t => c18843 h t _x8 _x41 _x31
  have h3 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h2)
  have h4 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h5 : p true 0 2 := Classical.byContradiction (fun t => c2 h h4 t)
  have h6 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h7 : p false 0 4 := Classical.byContradiction (fun t => c18878 h t _x32 _x35 _x8 _x41 _x31)
  have h8 : p false 0 1 := Classical.byContradiction (fun t => c17144 h h7 _x8 t)
  have h9 : ¬ p false 0 3 := fun t => c108 h h7 t _x8 h0 h1 h6
  have h10 : ¬ p false 3 4 := fun t => c30 h h7 h8 h0 h1 h3 t
  have h11 : ¬ p false 2 3 := fun t => c24 h h7 h8 h0 t h3 h6
  have h12 : ¬ p false 2 4 := fun t => c42 h h7 h8 _x8 h3 h1 t
  have h13 : p true 0 3 := Classical.byContradiction (fun t => c3 h h9 t)
  have h14 : p true 3 4 := Classical.byContradiction (fun t => c16 h h10 t)
  have h15 : p true 2 3 := Classical.byContradiction (fun t => c12 h h11 t)
  have h16 : p true 2 4 := Classical.byContradiction (fun t => c13 h h12 t)
  have h17 : ¬ p true 1 3 := fun t => c217 h h13 h5 h16 _x41 _x32 t
  have h18 : ¬ p true 0 1 := fun t => c187 h h13 t _x32 _x41 h16 h15
  have h19 : ¬ p true 1 2 := fun t => c201 h h13 h5 t _x32 _x41 h14
  have h20 : ¬ p true 0 5 := fun t => c569 h t h13 h14 _x41 _x32 _x31
  have h21 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h20)
  have h22 : ¬ p true 4 5 := fun t => c18880 h t h21 h17 h16 h15 h14 h7 _x32 _x31
  have h23 : p true 1 4 := Classical.byContradiction (fun t => c1361 h h18 h19 h17 t h20 _x35 h2 h22)
  have h24 : ¬ p true 0 6 := fun t => c239 h t h13 h15 h16 h23 _x32
  have h25 : ¬ p true 3 6 := fun t => c213 h h13 h5 h16 h23 _x32 t
  have h26 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h24)
  have h27 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h25)
  exact c266 h h26 h8 h0 h1 h3 h27
theorem c18882 (_x28 : ¬ p true 1 2) (_x40 : ¬ p true 4 5) (_x29 : ¬ p true 1 3) (_x26 : ¬ p true 0 5) (_x39 : p true 3 6) (_x33 : p true 2 3) (_x32 : ¬ p true 1 6) (_x35 : ¬ p true 2 5) (_x38 : ¬ p true 3 5) (_x41 : p true 4 6) (_x23 : p true 0 2) : False := by
  have h0 : p true 1 4 := Classical.byContradiction (fun t => c1341 h _x28 _x29 t _x32 _x26 _x35 _x38 _x40)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1356 h t _x28 _x29 _x32 _x26 _x35 _x38 _x40)
  exact c177 h _x23 h1 h0 _x41 _x39 _x33
theorem c18883 (_x29 : ¬ p true 1 3) (_x20 : ¬ p false 4 6) (_x26 : ¬ p true 0 5) (_x34 : p true 2 4) (_x39 : p true 3 6) (_x33 : p true 2 3) (_x37 : p true 3 4) (_x24 : p true 0 3) (_x15 : ¬ p false 2 6) (_x4 : p false 0 4) (_x32 : ¬ p true 1 6) (_x35 : ¬ p true 2 5) (_x38 : ¬ p true 3 5) (_x41 : p true 4 6) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h3 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h4 : ¬ p false 0 6 := fun t => c484 h t _x4 h1 h2 h0 h3
  have h5 : p true 0 6 := Classical.byContradiction (fun t => c6 h h4 t)
  have h6 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h7 : p true 0 2 := Classical.byContradiction (fun t => c2 h h6 t)
  have h8 : ¬ p true 4 5 := fun t => c17461 h _x24 _x41 _x33 _x34 h5 _x39 h7 _x29 t _x31
  have h9 : p true 1 2 := Classical.byContradiction (fun t => c18882 h t h8 _x29 _x26 _x39 _x33 _x32 _x35 _x38 _x41 h7)
  have h10 : ¬ p true 1 4 := fun t => c197 h _x24 h7 h9 t _x41 _x39
  have h11 : ¬ p true 5 6 := fun t => c317 h _x24 h7 h9 _x31 t _x39
  exact c14571 h _x15 h11 _x20 h5 _x4 _x24 h10 _x37 _x29 h9
theorem c18884 (_x26 : ¬ p true 0 5) (_x4 : p false 0 4) (_x35 : ¬ p true 2 5) (_x8 : p false 1 3) (_x41 : p true 4 6) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h2 : ¬ p true 3 5 := fun t => c18843 h t _x8 _x41 _x31
  have h3 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h2)
  have h4 : p false 0 1 := Classical.byContradiction (fun t => c17144 h _x4 _x8 t)
  have h5 : ¬ p false 2 4 := fun t => c42 h _x4 h4 _x8 h3 h1 t
  have h6 : p true 2 4 := Classical.byContradiction (fun t => c13 h h5 t)
  have h7 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h8 : ¬ p true 1 6 := fun t => c18881 h t _x35 _x8 _x41 _x31
  have h9 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h8)
  have h10 : ¬ p false 3 6 := fun t => c540 h _x4 h4 h9 t h3 h7
  have h11 : p true 3 6 := Classical.byContradiction (fun t => c18 h h10 t)
  have h12 : ¬ p false 2 6 := fun t => c420 h _x4 h4 h9 t h1 h7
  have h13 : p true 2 6 := Classical.byContradiction (fun t => c15 h h12 t)
  have h14 : ¬ p false 0 6 := fun t => c484 h t _x4 h7 h1 h0 h9
  have h15 : p true 0 6 := Classical.byContradiction (fun t => c6 h h14 t)
  have h16 : ¬ p false 2 3 := fun t => c24 h _x4 h4 h0 t h3 h7
  have h17 : p true 2 3 := Classical.byContradiction (fun t => c12 h h16 t)
  have h18 : ¬ p false 3 4 := fun t => c30 h _x4 h4 h0 h1 h3 t
  have h19 : p true 3 4 := Classical.byContradiction (fun t => c16 h h18 t)
  have h20 : ¬ p false 0 3 := fun t => c108 h _x4 t _x8 h0 h1 h7
  have h21 : p true 0 3 := Classical.byContradiction (fun t => c3 h h20 t)
  have h22 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h23 : p true 0 2 := Classical.byContradiction (fun t => c2 h h22 t)
  have h24 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h25 : ¬ p false 4 6 := fun t => c606 h h24 _x4 t h9 _x8 h3
  have h26 : p true 1 3 := Classical.byContradiction (fun t => c18883 h t h25 _x26 h6 h11 h17 h19 h21 h12 _x4 h8 _x35 h2 _x41 _x31)
  have h27 : ¬ p true 4 5 := fun t => c555 h h15 h21 h26 _x31 t _x41
  have h28 : ¬ p true 5 6 := fun t => c323 h h15 h23 h17 h26 _x31 t
  have h29 : ¬ p true 1 4 := fun t => c225 h h21 h23 h13 _x41 t h26
  have h30 : ¬ p true 0 1 := fun t => c161 h h23 t h26 h19 _x41 h13
  have h31 : ¬ p true 1 2 := fun t => c227 h h15 h21 h26 t h6 _x41
  exact c1349 h h30 h31 h29 h8 _x26 _x35 h27 h28
theorem c18885 (_x4 : p false 0 4) (_x35 : ¬ p true 2 5) (_x8 : p false 1 3) (_x41 : p true 4 6) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p true 1 6 := fun t => c18881 h t _x35 _x8 _x41 _x31
  have h2 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h1)
  have h3 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h4 : ¬ p true 3 5 := fun t => c18843 h t _x8 _x41 _x31
  have h5 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h4)
  have h6 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h7 : p true 0 2 := Classical.byContradiction (fun t => c2 h h6 t)
  have h8 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h9 : p false 0 1 := Classical.byContradiction (fun t => c17144 h _x4 _x8 t)
  have h10 : ¬ p false 0 3 := fun t => c108 h _x4 t _x8 h0 h3 h8
  have h11 : ¬ p false 3 4 := fun t => c30 h _x4 h9 h0 h3 h5 t
  have h12 : ¬ p false 2 3 := fun t => c24 h _x4 h9 h0 t h5 h8
  have h13 : ¬ p false 0 6 := fun t => c484 h t _x4 h8 h3 h0 h2
  have h14 : ¬ p false 2 6 := fun t => c420 h _x4 h9 h2 t h3 h8
  have h15 : ¬ p false 3 6 := fun t => c540 h _x4 h9 h2 t h5 h8
  have h16 : ¬ p false 2 4 := fun t => c42 h _x4 h9 _x8 h5 h3 t
  have h17 : p true 0 3 := Classical.byContradiction (fun t => c3 h h10 t)
  have h18 : p true 3 4 := Classical.byContradiction (fun t => c16 h h11 t)
  have h19 : p true 2 3 := Classical.byContradiction (fun t => c12 h h12 t)
  have h20 : p true 0 6 := Classical.byContradiction (fun t => c6 h h13 t)
  have h21 : p true 2 6 := Classical.byContradiction (fun t => c15 h h14 t)
  have h22 : p true 3 6 := Classical.byContradiction (fun t => c18 h h15 t)
  have h23 : p true 2 4 := Classical.byContradiction (fun t => c13 h h16 t)
  have h24 : p true 0 5 := Classical.byContradiction (fun t => c18884 h t _x4 _x35 _x8 _x41 _x31)
  have h25 : ¬ p true 1 3 := fun t => c10284 h h24 t
  have h26 : ¬ p true 1 4 := fun t => c119 h h24 h17 h19 h23 t _x31
  have h27 : ¬ p true 1 2 := fun t => c369 h h24 h17 h22 h21 t _x31
  exact c17029 h h24 h1 h25 h23 h26 h7 h27 h18 h22 h20 h17 h21
theorem c18887 (_x6 : p false 0 6) (_x12 : p false 2 3) (_x11 : p false 1 6) (_x5 : p false 0 5) (_x17 : p false 3 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  exact c380 h _x6 _x5 _x17 _x12 h0 _x11
theorem c18888 (_x18 : p false 3 6) (_x3 : p false 0 3) (_x14 : p false 2 5) (_x5 : p false 0 5) (_x11 : p false 1 6) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  exact c366 h _x5 _x3 _x18 _x11 h0 _x14
theorem c18889 (_x10 : p false 1 5) (_x8 : ¬ p false 1 3) (_x4 : ¬ p false 0 4) (_x3 : ¬ p false 0 3) (_x20 : ¬ p false 4 6) (_x19 : ¬ p false 4 5) (_x6 : p false 0 6) (_x13 : ¬ p false 2 4) (_x12 : ¬ p false 2 3) (_x2 : p false 0 2) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  exact c2158 h _x8 _x12 _x13 h0 _x20 _x19 _x10 _x3 _x4 _x6 _x2
theorem c18890 (_x10 : p false 1 5) (_x20 : p false 4 6) (_x12 : p false 2 3) (_x21 : p false 5 6) (_x16 : p false 3 4) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  exact c744 h _x10 h0 _x12 _x16 _x20 _x21
theorem c18891 (_x10 : p false 1 5) (_x18 : p false 3 6) (_x21 : p false 5 6) (_x13 : p false 2 4) (_x16 : p false 3 4) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  exact c756 h _x10 h0 _x13 _x16 _x18 _x21
theorem c18892 (_x20 : p false 4 6) (_x6 : p false 0 6) (_x14 : p false 2 5) (_x1 : p false 0 1) (_x19 : p false 4 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  exact c386 h _x6 _x1 h0 _x14 _x19 _x20
theorem c18893 (_x10 : p false 1 5) (_x20 : p false 4 6) (_x19 : p false 4 5) (_x6 : p false 0 6) (_x2 : p false 0 2) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  exact c434 h _x6 _x2 h0 _x10 _x19 _x20
theorem c18894 (_x20 : p false 4 6) (_x9 : p false 1 4) (_x12 : p false 2 3) (_x6 : p false 0 6) (_x3 : p false 0 3) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  exact c234 h _x6 _x3 _x12 h0 _x9 _x20
theorem c18895 (_x18 : p false 3 6) (_x21 : p false 5 6) (_x9 : p false 1 4) (_x19 : p false 4 5) (_x12 : p false 2 3) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  exact c752 h _x9 h0 _x12 _x18 _x21 _x19
theorem c18896 (_x10 : p false 1 5) (_x5 : p false 0 5) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x8 : p false 1 3) (_x14 : p false 2 5) (_x12 : p false 2 3) (_x1 : p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  exact c2023 h _x8 _x1 _x14 _x3 _x5 _x12 h0 _x10 _x2
theorem c18897 (_x18 : p false 3 6) (_x21 : p false 5 6) (_x1 : p false 0 1) (_x12 : p false 2 3) (_x5 : p false 0 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  exact c264 h _x5 _x1 h0 _x12 _x18 _x21
theorem c18898 (_x1 : p false 0 1) (_x16 : p false 3 4) (_x3 : p false 0 3) (_x14 : p false 2 5) (_x19 : p false 4 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  exact c32 h _x3 _x1 h0 _x14 _x19 _x16
theorem c18899 (_x12 : p false 2 3) (_x4 : p false 0 4) (_x1 : p false 0 1) (_x17 : p false 3 5) (_x19 : p false 4 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  exact c24 h _x4 _x1 h0 _x12 _x17 _x19
theorem c18900 (_x17 : ¬ p false 3 5) (_x3 : p false 0 3) (_x14 : ¬ p false 2 5) (_x5 : ¬ p false 0 5) (_x4 : ¬ p false 0 4) (_x13 : ¬ p false 2 4) (_x9 : ¬ p false 1 4) (_x2 : p false 0 2) (_x11 : p false 1 6) (_x21 : ¬ p false 5 6) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  exact c2261 h _x13 _x4 _x9 _x21 _x17 _x3 _x2 _x5 _x11 h0 _x14
theorem c18901 (_x18 : ¬ p false 3 6) (_x5 : p false 0 5) (_x3 : p false 0 3) (_x19 : ¬ p false 4 5) (_x11 : ¬ p false 1 6) (_x6 : ¬ p false 0 6) (_x16 : ¬ p false 3 4) (_x13 : ¬ p false 2 4) (_x4 : ¬ p false 0 4) (_x8 : p false 1 3) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  exact c2017 h _x18 _x4 _x16 _x19 _x11 _x13 _x6 _x8 _x3 _x5 h0
theorem c18902 (_x20 : p false 4 6) (_x6 : p false 0 6) (_x14 : p false 2 5) (_x9 : p false 1 4) (_x5 : p false 0 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  exact c494 h _x6 _x5 _x14 h0 _x9 _x20
theorem c18903 (_x20 : p false 4 6) (_x21 : p false 5 6) (_x1 : p false 0 1) (_x4 : p false 0 4) (_x14 : p false 2 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  exact c388 h _x4 _x1 h0 _x14 _x21 _x20
theorem c18905 (_x10 : p false 1 5) (_x9 : p false 1 4) (_x11 : ¬ p false 1 6) (_x4 : p false 0 4) (_x1 : p false 0 1) (_x12 : p false 2 3) (_x5 : p false 0 5) (_x14 : p false 2 5) (_x6 : ¬ p false 0 6) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  exact c2057 h _x12 _x6 _x11 _x10 _x1 _x5 _x9 h0 _x4 _x14
theorem c18906 (_x20 : p false 4 6) (_x21 : p false 5 6) (_x5 : p false 0 5) (_x13 : p false 2 4) (_x1 : p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  exact c384 h _x5 _x1 h0 _x13 _x20 _x21
theorem c18907 (_x20 : p false 4 6) (_x15 : p false 2 6) (_x5 : p false 0 5) (_x19 : p false 4 5) (_x1 : p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  exact c390 h _x5 _x1 h0 _x15 _x20 _x19
theorem c18908 (_x18 : p false 3 6) (_x15 : p false 2 6) (_x17 : p false 3 5) (_x5 : p false 0 5) (_x1 : p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  exact c270 h _x5 _x1 h0 _x15 _x18 _x17
theorem c18909 (_x20 : p false 4 6) (_x10 : p false 1 5) (_x15 : p false 2 6) (_x5 : p false 0 5) (_x4 : p false 0 4) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  exact c488 h _x5 _x4 _x20 _x15 h0 _x10
theorem c18910 (_x9 : ¬ p false 1 4) (_x5 : p false 0 5) (_x18 : ¬ p false 3 6) (_x4 : ¬ p false 0 4) (_x3 : p false 0 3) (_x16 : ¬ p false 3 4) (_x11 : ¬ p false 1 6) (_x6 : ¬ p false 0 6) (_x19 : ¬ p false 4 5) (_x8 : p false 1 3) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  exact c2013 h _x18 _x11 _x4 _x9 _x19 _x16 _x6 _x8 _x3 _x5 h0
theorem c18911 (_x6 : p false 0 6) (_x15 : p false 2 6) (_x8 : p false 1 3) (_x5 : p false 0 5) (_x17 : p false 3 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  exact c378 h _x6 _x5 _x17 _x8 h0 _x15
theorem c18912 (_x9 : p false 1 4) (_x6 : p false 0 6) (_x15 : p false 2 6) (_x19 : p false 4 5) (_x5 : p false 0 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  exact c498 h _x6 _x5 _x19 _x9 h0 _x15
theorem c18913 (_x21 : p false 5 6) (_x15 : p false 2 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x9 : p false 1 4) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  exact c468 h _x5 _x4 _x9 h0 _x15 _x21
theorem c18914 (_x5 : p false 0 5) (_x20 : p false 4 6) (_x19 : p false 4 5) (_x11 : p false 1 6) (_x2 : p false 0 2) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  exact c438 h _x5 _x2 h0 _x11 _x20 _x19
theorem c18915 (_x18 : p false 3 6) (_x6 : p false 0 6) (_x14 : p false 2 5) (_x8 : p false 1 3) (_x5 : p false 0 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  exact c374 h _x6 _x5 _x14 h0 _x8 _x18
theorem c18916 (_x9 : p false 1 4) (_x5 : p false 0 5) (_x20 : p false 4 6) (_x21 : p false 5 6) (_x2 : p false 0 2) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  exact c432 h _x5 _x2 h0 _x9 _x20 _x21
theorem c18917 (_x5 : p false 0 5) (_x18 : p false 3 6) (_x2 : p false 0 2) (_x8 : p false 1 3) (_x21 : p false 5 6) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  exact c312 h _x5 _x2 h0 _x8 _x18 _x21
theorem c18918 (_x10 : p false 1 5) (_x6 : p false 0 6) (_x5 : p false 0 5) (_x18 : p false 3 6) (_x12 : p false 2 3) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  exact c370 h _x6 _x5 _x10 h0 _x12 _x18
theorem c18919 (_x9 : p false 1 4) (_x12 : p false 2 3) (_x3 : p false 0 3) (_x5 : p false 0 5) (_x19 : p false 4 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  exact c114 h _x5 _x3 _x12 h0 _x9 _x19
theorem c18920 (_x21 : p false 5 6) (_x3 : p false 0 3) (_x11 : p false 1 6) (_x12 : p false 2 3) (_x5 : p false 0 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  exact c356 h _x5 _x3 _x12 h0 _x11 _x21
end A5.SevenCert
