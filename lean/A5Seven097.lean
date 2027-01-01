import A5Seven096
namespace A5.SevenCert
variable {p : Coloring} (h : Bad p)
include h
theorem c20920 (_x20 : p false 4 6) (_x12 : ¬ p false 2 3) (_x13 : ¬ p false 2 4) (_x17 : p false 3 5) (_x8 : ¬ p false 1 3) (_x6 : p false 0 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h3 : ¬ p false 1 4 := fun t => c20918 h t _x8 _x6
  have h4 : p true 1 4 := Classical.byContradiction (fun t => c9 h h3 t)
  have h5 : ¬ p false 0 2 := fun t => c20904 h t _x8 _x6
  have h6 : p true 1 3 := Classical.byContradiction (fun t => c8 h _x8 t)
  have h7 : ¬ p true 0 5 := fun t => c10284 h t h6
  have h8 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h7)
  have h9 : ¬ p false 0 1 := fun t => c526 h _x6 t h0 _x17 h1 _x20
  have h10 : ¬ p false 2 6 := fun t => c19018 h h0 _x20 t _x17 h1
  have h11 : p true 2 6 := Classical.byContradiction (fun t => c15 h h10 t)
  have h12 : p false 1 6 := Classical.byContradiction (fun t => c1180 h h9 _x8 h3 t h5 _x12 _x13 h10)
  have h13 : p false 0 3 := Classical.byContradiction (fun t => c18613 h t h4 h11 h6 h2)
  exact c568 h h8 h13 h1 _x20 h12 h0
theorem c20921 (_x12 : ¬ p false 2 3) (_x13 : ¬ p false 2 4) (_x17 : p false 3 5) (_x8 : ¬ p false 1 3) (_x6 : p false 0 6) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : ¬ p false 1 4 := fun t => c20918 h t _x8 _x6
  have h3 : p true 1 4 := Classical.byContradiction (fun t => c9 h h2 t)
  have h4 : ¬ p false 0 2 := fun t => c20904 h t _x8 _x6
  have h5 : p true 0 2 := Classical.byContradiction (fun t => c2 h h4 t)
  have h6 : p true 1 3 := Classical.byContradiction (fun t => c8 h _x8 t)
  have h7 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h8 : ¬ p false 4 6 := fun t => c20920 h t _x12 _x13 _x17 _x8 _x6
  have h9 : p true 4 6 := Classical.byContradiction (fun t => c20 h h8 t)
  have h10 : ¬ p true 0 6 := fun t => c203 h t h5 h7 h6 h3 h9
  have h11 : ¬ p true 1 6 := fun t => c20919 h h9 t h7 h3 h5 h6
  have h12 : p false 0 3 := Classical.byContradiction (fun t => c11931 h t h10 h6)
  have h13 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h11)
  have h14 : ¬ p false 2 6 := fun t => c19016 h h1 _x6 _x17 h12 t
  have h15 : ¬ p false 2 5 := fun t => c19017 h _x6 h12 h13 t _x17
  have h16 : ¬ p false 0 4 := fun t => c598 h _x6 t h0 _x17 h1 h13
  have h17 : ¬ p false 4 5 := fun t => c566 h _x6 h12 h0 t h1 h13
  exact c1469 h h4 _x12 h15 h14 h16 h2 h17 h8
theorem c20922 (_x13 : ¬ p false 2 4) (_x17 : p false 3 5) (_x8 : ¬ p false 1 3) (_x6 : p false 0 6) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : ¬ p false 1 4 := fun t => c20918 h t _x8 _x6
  have h3 : p true 1 4 := Classical.byContradiction (fun t => c9 h h2 t)
  have h4 : ¬ p false 0 2 := fun t => c20904 h t _x8 _x6
  have h5 : p true 0 2 := Classical.byContradiction (fun t => c2 h h4 t)
  have h6 : p true 1 3 := Classical.byContradiction (fun t => c8 h _x8 t)
  have h7 : ¬ p true 0 5 := fun t => c10284 h t h6
  have h8 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h7)
  have h9 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h10 : p false 2 3 := Classical.byContradiction (fun t => c20921 h t _x13 _x17 _x8 _x6)
  have h11 : ¬ p false 3 6 := fun t => c18918 h h1 _x6 h8 t h10
  have h12 : ¬ p false 0 4 := fun t => c18927 h h1 h0 h10 h8 t
  have h13 : ¬ p false 1 6 := fun t => c18887 h _x6 h10 t h8 _x17
  have h14 : p true 3 6 := Classical.byContradiction (fun t => c18 h h11 t)
  have h15 : p true 0 4 := Classical.byContradiction (fun t => c4 h h12 t)
  have h16 : p true 1 6 := Classical.byContradiction (fun t => c11 h h13 t)
  have h17 : ¬ p false 4 6 := fun t => c20910 h _x17 t h14 h6 _x6
  have h18 : ¬ p true 0 6 := fun t => c211 h t h5 h9 h3 h6 h14
  have h19 : ¬ p true 0 3 := fun t => c213 h t h5 h9 h3 h16 h14
  have h20 : ¬ p true 2 5 := fun t => c20129 h h6 t _x17 h18 h3 h14
  have h21 : ¬ p true 2 3 := fun t => c209 h h15 h5 t h14 h16 h3
  have h22 : ¬ p true 2 6 := fun t => c223 h h15 h5 t h14 h6 h3
  have h23 : p true 4 6 := Classical.byContradiction (fun t => c20 h h17 t)
  exact c17426 h h14 h20 h23 h21 h15 h19 h18 h5 h6 h22
theorem c20923 (_x17 : p false 3 5) (_x8 : ¬ p false 1 3) (_x6 : p false 0 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h2 : ¬ p false 1 4 := fun t => c20918 h t _x8 _x6
  have h3 : p true 1 4 := Classical.byContradiction (fun t => c9 h h2 t)
  have h4 : ¬ p false 0 2 := fun t => c20904 h t _x8 _x6
  have h5 : p true 0 2 := Classical.byContradiction (fun t => c2 h h4 t)
  have h6 : p true 1 3 := Classical.byContradiction (fun t => c8 h _x8 t)
  have h7 : ¬ p true 0 5 := fun t => c10284 h t h6
  have h8 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h7)
  have h9 : p false 2 4 := Classical.byContradiction (fun t => c20922 h t _x17 _x8 _x6)
  have h10 : ¬ p false 0 3 := fun t => c18922 h h0 h1 h9 t h8
  have h11 : ¬ p false 4 6 := fun t => c18928 h h0 t _x6 h9 h8
  have h12 : ¬ p false 2 6 := fun t => c736 h _x6 h8 _x17 h1 h9 t
  have h13 : p true 0 3 := Classical.byContradiction (fun t => c3 h h10 t)
  have h14 : p true 4 6 := Classical.byContradiction (fun t => c20 h h11 t)
  have h15 : p true 2 6 := Classical.byContradiction (fun t => c15 h h12 t)
  exact c225 h h13 h5 h15 h14 h3 h6
theorem c20924 (_x8 : ¬ p false 1 3) (_x6 : p false 0 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p true 1 3 := Classical.byContradiction (fun t => c8 h _x8 t)
  have h2 : ¬ p true 0 5 := fun t => c10284 h t h1
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  have h4 : ¬ p false 0 2 := fun t => c20904 h t _x8 _x6
  have h5 : p true 0 2 := Classical.byContradiction (fun t => c2 h h4 t)
  have h6 : ¬ p false 1 4 := fun t => c20918 h t _x8 _x6
  have h7 : p true 1 4 := Classical.byContradiction (fun t => c9 h h6 t)
  have h8 : ¬ p false 3 5 := fun t => c20923 h t _x8 _x6
  have h9 : p true 3 5 := Classical.byContradiction (fun t => c17 h h8 t)
  have h10 : p true 0 6 := Classical.byContradiction (fun t => c11418 h h8 t h1)
  have h11 : p false 2 4 := Classical.byContradiction (fun t => c13058 h h6 t h1 h8)
  have h12 : ¬ p false 2 3 := fun t => c5792 h t h1 h9 h5
  have h13 : ¬ p false 4 6 := fun t => c18928 h h0 t _x6 h11 h3
  have h14 : p true 2 3 := Classical.byContradiction (fun t => c12 h h12 t)
  have h15 : p true 4 6 := Classical.byContradiction (fun t => c20 h h13 t)
  exact c203 h h10 h5 h14 h1 h7 h15
theorem c20925 (_x23 : p true 0 2) (_x17 : ¬ p false 3 5) (_x30 : p true 1 4) (_x41 : p true 4 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c11418 h _x17 t _x29)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : ¬ p false 2 3 := fun t => c5792 h t _x29 h1 _x23
  have h3 : ¬ p true 2 3 := fun t => c203 h h0 _x23 t _x29 _x30 _x41
  exact c12 h h2 h3
theorem c20926 (_x17 : ¬ p false 3 5) (_x30 : p true 1 4) (_x29 : p true 1 3) (_x6 : p false 0 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c20924 h t _x6)
  have h3 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h3)
  have h5 : ¬ p false 4 6 := fun t => c610 h _x6 h4 h0 h2 h1 t
  have h6 : p true 4 6 := Classical.byContradiction (fun t => c20 h h5 t)
  have h7 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h8 : p true 0 6 := Classical.byContradiction (fun t => c11418 h _x17 t _x29)
  have h9 : ¬ p true 0 2 := fun t => c20925 h t _x17 _x30 h6 _x29
  have h10 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h9)
  have h11 : ¬ p false 2 4 := fun t => c94 h h4 h10 t h1 h2 h0
  have h12 : ¬ p false 4 5 := fun t => c18933 h h4 h1 h10 h2 t
  have h13 : p false 1 4 := Classical.byContradiction (fun t => c13058 h t h11 _x29 _x17)
  have h14 : p true 4 5 := Classical.byContradiction (fun t => c19 h h12 t)
  have h15 : ¬ p false 3 6 := fun t => c18947 h h13 _x6 h10 t h1
  have h16 : ¬ p false 2 3 := fun t => c86 h h4 h10 t h1 h13 h0
  have h17 : p true 3 6 := Classical.byContradiction (fun t => c18 h h15 t)
  have h18 : p true 2 3 := Classical.byContradiction (fun t => c12 h h16 t)
  have h19 : ¬ p true 5 6 := fun t => c2371 h _x30 h8 h7 h17 h14 h6 t
  have h20 : ¬ p false 0 3 := fun t => c20899 h t h8 h18 h17 h13 h10
  have h21 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h19)
  have h22 : p false 0 4 := Classical.byContradiction (fun t => c1618 h h20 h16 _x17 h15 t h11 h12 h5)
  exact c594 h _x6 h22 h1 h2 h0 h21
theorem c20927 (_x2 : p false 0 2) (_x30 : p true 1 4) (_x29 : p true 1 3) (_x6 : p false 0 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c20924 h t _x6)
  have h3 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h3)
  have h5 : p false 3 5 := Classical.byContradiction (fun t => c20926 h t _x30 _x29 _x6)
  have h6 : ¬ p false 2 6 := fun t => c18911 h _x6 t h2 h4 h5
  have h7 : p true 2 6 := Classical.byContradiction (fun t => c15 h h6 t)
  have h8 : ¬ p false 2 4 := fun t => c94 h h4 _x2 t h1 h2 h0
  have h9 : ¬ p false 4 5 := fun t => c18933 h h4 h1 _x2 h2 t
  have h10 : ¬ p false 3 6 := fun t => c19013 h h0 _x6 t h5 _x2
  have h11 : ¬ p false 5 6 := fun t => c18976 h t _x6 h5 _x2 h2
  have h12 : ¬ p false 0 4 := fun t => c18994 h h0 h1 _x2 h5 t
  have h13 : ¬ p false 1 4 := fun t => c18932 h h5 h1 t _x2 h4
  have h14 : p true 4 5 := Classical.byContradiction (fun t => c19 h h9 t)
  have h15 : p true 3 6 := Classical.byContradiction (fun t => c18 h h10 t)
  have h16 : p false 1 6 := Classical.byContradiction (fun t => c1827 h h12 h13 h8 h9 t h6 h10 h11)
  have h17 : ¬ p true 2 5 := fun t => c821 h _x30 _x29 h15 h7 t h14
  have h18 : ¬ p false 2 5 := fun t => c334 h _x6 _x2 t h5 h2 h16
  exact c14 h h18 h17
theorem c20928 (_x4 : ¬ p false 0 4) (_x9 : ¬ p false 1 4) (_x30 : p true 1 4) (_x29 : p true 1 3) (_x6 : p false 0 6) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c20924 h t _x6)
  have h3 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h3)
  have h5 : ¬ p false 4 6 := fun t => c610 h _x6 h4 h1 h2 h0 t
  have h6 : p true 4 6 := Classical.byContradiction (fun t => c20 h h5 t)
  have h7 : p false 3 5 := Classical.byContradiction (fun t => c20926 h t _x30 _x29 _x6)
  have h8 : ¬ p false 2 6 := fun t => c18911 h _x6 t h2 h4 h7
  have h9 : p true 2 6 := Classical.byContradiction (fun t => c15 h h8 t)
  have h10 : ¬ p false 0 2 := fun t => c20927 h t _x30 _x29 _x6
  have h11 : p true 0 2 := Classical.byContradiction (fun t => c2 h h10 t)
  have h12 : ¬ p true 0 3 := fun t => c225 h t h11 h9 h6 _x30 _x29
  have h13 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h12)
  have h14 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h15 : ¬ p true 3 6 := fun t => c223 h h14 h11 h9 t _x29 _x30
  have h16 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h15)
  have h17 : ¬ p false 2 3 := fun t => c18918 h h1 _x6 h4 h16 t
  have h18 : p true 2 3 := Classical.byContradiction (fun t => c12 h h17 t)
  have h19 : ¬ p false 0 1 := fun t => c20459 h _x4 h17 _x6 h13 h8 h7 _x9 t h2 h16
  have h20 : ¬ p true 0 1 := fun t => c157 h h14 t _x29 h18 h9 h6
  exact c1 h h19 h20
theorem c20929 (_x4 : p false 0 4) (_x30 : p true 1 4) (_x29 : p true 1 3) (_x6 : p false 0 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h2 : ¬ p false 0 2 := fun t => c20927 h t _x30 _x29 _x6
  have h3 : p true 0 2 := Classical.byContradiction (fun t => c2 h h2 t)
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c20926 h t _x30 _x29 _x6)
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c20924 h t _x6)
  have h6 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h7 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h6)
  have h8 : ¬ p false 4 6 := fun t => c610 h _x6 h7 h0 h5 h1 t
  have h9 : p true 4 6 := Classical.byContradiction (fun t => c20 h h8 t)
  have h10 : ¬ p false 2 3 := fun t => c18927 h h0 h1 t h7 _x4
  have h11 : ¬ p false 1 6 := fun t => c598 h _x6 _x4 h1 h4 h0 t
  have h12 : p true 2 3 := Classical.byContradiction (fun t => c12 h h10 t)
  have h13 : p true 1 6 := Classical.byContradiction (fun t => c11 h h11 t)
  exact c20919 h h9 h13 h12 _x30 h3 _x29
theorem c20930 (_x30 : p true 1 4) (_x29 : p true 1 3) (_x6 : p false 0 6) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c20924 h t _x6)
  have h5 : p false 3 5 := Classical.byContradiction (fun t => c20926 h t _x30 _x29 _x6)
  have h6 : ¬ p false 2 6 := fun t => c18911 h _x6 t h4 h3 h5
  have h7 : p true 2 6 := Classical.byContradiction (fun t => c15 h h6 t)
  have h8 : ¬ p false 0 2 := fun t => c20927 h t _x30 _x29 _x6
  have h9 : p true 0 2 := Classical.byContradiction (fun t => c2 h h8 t)
  have h10 : ¬ p false 0 4 := fun t => c20929 h t _x30 _x29 _x6
  have h11 : p true 0 4 := Classical.byContradiction (fun t => c4 h h10 t)
  have h12 : p false 1 4 := Classical.byContradiction (fun t => c20928 h h10 t _x30 _x29 _x6)
  have h13 : ¬ p true 3 6 := fun t => c223 h h11 h9 h7 t _x29 _x30
  have h14 : ¬ p false 3 6 := fun t => c612 h _x6 h3 h1 h12 h0 t
  exact c18 h h14 h13
theorem c20931 (_x17 : p false 3 5) (_x29 : p true 1 3) (_x6 : p false 0 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h2 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  have h4 : ¬ p true 1 4 := fun t => c20930 h t _x29 _x6
  have h5 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h4)
  have h6 : ¬ p false 3 6 := fun t => c612 h _x6 h3 h0 h5 h1 t
  have h7 : p true 3 6 := Classical.byContradiction (fun t => c18 h h6 t)
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c20924 h t _x6)
  have h9 : ¬ p false 4 6 := fun t => c610 h _x6 h3 h0 h8 h1 t
  have h10 : p true 4 6 := Classical.byContradiction (fun t => c20 h h9 t)
  have h11 : ¬ p false 2 6 := fun t => c18911 h _x6 t h8 h3 _x17
  have h12 : ¬ p false 0 2 := fun t => c18932 h _x17 h1 h5 t h3
  have h13 : ¬ p false 1 6 := fun t => c616 h _x6 h3 _x17 h1 h5 t
  have h14 : p true 0 2 := Classical.byContradiction (fun t => c2 h h12 t)
  have h15 : p true 1 6 := Classical.byContradiction (fun t => c11 h h13 t)
  have h16 : ¬ p false 2 4 := fun t => c20917 h t h13 _x17 h9 h11 h6 h5 h12 _x29
  have h17 : ¬ p true 4 5 := fun t => c20908 h h11 h13 h9 t h6 h5 h12 _x29
  have h18 : p true 2 4 := Classical.byContradiction (fun t => c13 h h16 t)
  have h19 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h17)
  have h20 : ¬ p true 0 1 := fun t => c165 h h14 t _x29 h7 h10 h18
  have h21 : ¬ p true 0 3 := fun t => c217 h t h14 h18 h10 h15 _x29
  have h22 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h20)
  have h23 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h21)
  have h24 : ¬ p false 5 6 := fun t => c502 h _x6 h22 h8 h1 h19 t
  have h25 : ¬ p false 2 3 := fun t => c18939 h t h1 h3 h19 h22
  have h26 : ¬ p false 2 5 := fun t => c19031 h h1 h5 h3 h23 t
  exact c1567 h h12 h25 h16 h26 h13 h6 h9 h24
theorem c20932 (_x23 : p true 0 2) (_x29 : p true 1 3) (_x6 : p false 0 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h2 : ¬ p false 3 5 := fun t => c20931 h t _x29 _x6
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c11418 h h2 t _x29)
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c17 h h2 t)
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c20924 h t _x6)
  have h6 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h7 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h6)
  have h8 : ¬ p false 4 6 := fun t => c610 h _x6 h7 h0 h5 h1 t
  have h9 : p true 4 6 := Classical.byContradiction (fun t => c20 h h8 t)
  have h10 : ¬ p true 4 5 := fun t => c20905 h h2 h9 t _x23 _x29
  have h11 : ¬ p false 2 3 := fun t => c5792 h t _x29 h4 _x23
  have h12 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h10)
  have h13 : p true 2 3 := Classical.byContradiction (fun t => c12 h h11 t)
  have h14 : ¬ p false 1 6 := fun t => c620 h _x6 h7 h12 h1 h5 t
  have h15 : p true 1 6 := Classical.byContradiction (fun t => c11 h h14 t)
  have h16 : ¬ p true 2 5 := fun t => c335 h h3 _x23 t h4 _x29 h15
  have h17 : ¬ p true 0 4 := fun t => c205 h t _x23 h13 _x29 h15 h9
  have h18 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h16)
  have h19 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h17)
  exact c19000 h h1 h7 h19 h18 h5
theorem c20933 (_x29 : p true 1 3) (_x6 : p false 0 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c20924 h t _x6)
  have h3 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h3)
  have h5 : ¬ p false 4 6 := fun t => c610 h _x6 h4 h0 h2 h1 t
  have h6 : ¬ p true 1 4 := fun t => c20930 h t _x29 _x6
  have h7 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h6)
  have h8 : ¬ p false 3 6 := fun t => c612 h _x6 h4 h0 h7 h1 t
  have h9 : p true 3 6 := Classical.byContradiction (fun t => c18 h h8 t)
  have h10 : ¬ p false 3 5 := fun t => c20931 h t _x29 _x6
  have h11 : p true 3 5 := Classical.byContradiction (fun t => c17 h h10 t)
  have h12 : p true 0 6 := Classical.byContradiction (fun t => c11418 h h10 t _x29)
  have h13 : ¬ p true 0 2 := fun t => c20932 h t _x29 _x6
  have h14 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h13)
  have h15 : ¬ p false 2 4 := fun t => c94 h h4 h14 t h1 h2 h0
  have h16 : ¬ p false 4 5 := fun t => c18933 h h4 h1 h14 h2 t
  have h17 : ¬ p false 2 3 := fun t => c86 h h4 h14 t h1 h7 h0
  have h18 : p true 2 4 := Classical.byContradiction (fun t => c13 h h15 t)
  have h19 : p true 4 5 := Classical.byContradiction (fun t => c19 h h16 t)
  have h20 : p true 2 3 := Classical.byContradiction (fun t => c12 h h17 t)
  have h21 : ¬ p false 0 3 := fun t => c20899 h t h12 h20 h9 h7 h14
  have h22 : p true 0 3 := Classical.byContradiction (fun t => c3 h h21 t)
  have h23 : p false 0 4 := Classical.byContradiction (fun t => c1618 h h21 h17 h10 h8 t h15 h16 h5)
  have h24 : ¬ p true 2 6 := fun t => c695 h h12 h22 h11 h19 h18 t
  have h25 : ¬ p false 2 6 := fun t => c18964 h h1 t h23 _x6 h2
  exact c15 h h25 h24
theorem c20934 (_x4 : p false 0 4) (_x33 : p true 2 3) (_x5 : p false 0 5) (_x23 : ¬ p true 0 2) (_x38 : p true 3 5) (_x6 : p false 0 6) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c20924 h t _x6)
  have h4 : ¬ p false 4 5 := fun t => c18933 h _x5 h0 h2 h3 t
  have h5 : p true 4 5 := Classical.byContradiction (fun t => c19 h h4 t)
  have h6 : ¬ p false 2 4 := fun t => c94 h _x5 h2 t h0 h3 h1
  have h7 : p true 2 4 := Classical.byContradiction (fun t => c13 h h6 t)
  have h8 : ¬ p false 4 6 := fun t => c18962 h t _x6 h3 h0 h2
  have h9 : p true 4 6 := Classical.byContradiction (fun t => c20 h h8 t)
  have h10 : ¬ p true 1 3 := fun t => c20933 h t _x6
  have h11 : p false 0 1 := Classical.byContradiction (fun t => c17144 h _x4 h3 t)
  have h12 : ¬ p false 0 3 := fun t => c4881 h _x4 t h11 h2
  have h13 : ¬ p false 2 6 := fun t => c18964 h h0 t _x4 _x6 h3
  have h14 : ¬ p false 2 5 := fun t => c98 h _x4 h2 t h1 h3 h0
  have h15 : p true 0 3 := Classical.byContradiction (fun t => c3 h h12 t)
  have h16 : p true 2 6 := Classical.byContradiction (fun t => c15 h h13 t)
  have h17 : p true 2 5 := Classical.byContradiction (fun t => c14 h h14 t)
  have h18 : ¬ p true 0 4 := fun t => c12544 h _x38 h14 h13 t h2 h11 h8
  have h19 : ¬ p true 0 5 := fun t => c679 h t h15 _x33 h16 h9 h5
  have h20 : ¬ p true 0 6 := fun t => c695 h t h15 _x38 h5 h7 h16
  have h21 : ¬ p true 3 6 := fun t => c3016 h h10 h19 _x23 h20 h18 _x38 h7 t h9 h5 h17 _x33
  have h22 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h21)
  have h23 : ¬ p false 1 4 := fun t => c612 h _x6 _x5 h1 t h0 h22
  have h24 : ¬ p false 1 6 := fun t => c600 h _x5 _x4 h0 h22 t h1
  have h25 : p true 1 4 := Classical.byContradiction (fun t => c9 h h23 t)
  have h26 : p true 1 6 := Classical.byContradiction (fun t => c11 h h24 t)
  exact c845 h h26 h25 h5 _x38 _x33 h16
theorem c20935 (_x18 : p false 3 6) (_x30 : p true 1 4) (_x27 : ¬ p true 0 6) (_x33 : p true 2 3) (_x5 : p false 0 5) (_x23 : ¬ p true 0 2) (_x38 : p true 3 5) (_x6 : p false 0 6) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : ¬ p true 1 5 := fun t => c19482 h t
  have h3 : ¬ p false 0 4 := fun t => c20934 h t _x33 _x5 _x23 _x38 _x6
  have h4 : p true 0 4 := Classical.byContradiction (fun t => c4 h h3 t)
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c20924 h t _x6)
  have h6 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h7 : ¬ p false 2 4 := fun t => c94 h _x5 h6 t h0 h5 h1
  have h8 : p true 2 4 := Classical.byContradiction (fun t => c13 h h7 t)
  have h9 : ¬ p false 4 6 := fun t => c18962 h t _x6 h5 h0 h6
  have h10 : p true 4 6 := Classical.byContradiction (fun t => c20 h h9 t)
  have h11 : ¬ p true 1 3 := fun t => c20933 h t _x6
  have h12 : ¬ p false 2 5 := fun t => c18915 h _x18 _x6 t h5 _x5
  have h13 : ¬ p false 5 6 := fun t => c18917 h _x5 _x18 h6 h5 t
  have h14 : ¬ p false 2 6 := fun t => c342 h _x5 h6 t _x18 h5 h1
  have h15 : p true 2 5 := Classical.byContradiction (fun t => c14 h h12 t)
  have h16 : ¬ p false 0 1 := fun t => c12544 h _x38 h12 h14 h4 h6 t h9
  have h17 : p true 5 6 := Classical.byContradiction (fun t => c21 h h13 t)
  have h18 : p true 2 6 := Classical.byContradiction (fun t => c15 h h14 t)
  have h19 : ¬ p true 0 3 := fun t => c693 h h4 t _x38 h15 h18 h10
  have h20 : p true 0 1 := Classical.byContradiction (fun t => c1 h h16 t)
  have h21 : ¬ p true 1 2 := fun t => c389 h h4 h20 t h15 h17 h10
  have h22 : ¬ p true 1 6 := fun t => c827 h t _x30 h8 _x33 _x38 h17
  have h23 : ¬ p true 0 5 := fun t => c727 h t h4 h10 h18 _x33 _x38
  exact c899 h _x23 h19 h23 _x27 h21 h11 h2 h22
theorem c20936 (_x36 : p true 2 6) (_x3 : p false 0 3) (_x39 : p true 3 6) (_x30 : p true 1 4) (_x27 : ¬ p true 0 6) (_x25 : p true 0 4) (_x33 : p true 2 3) (_x40 : p true 4 5) (_x23 : ¬ p true 0 2) (_x38 : p true 3 5) (_x6 : p false 0 6) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h1 : ¬ p true 1 5 := fun t => c19482 h t
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c20924 h t _x6)
  have h3 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h4 : ¬ p false 4 6 := fun t => c18962 h t _x6 h2 h0 h3
  have h5 : p true 4 6 := Classical.byContradiction (fun t => c20 h h4 t)
  have h6 : ¬ p true 1 3 := fun t => c20933 h t _x6
  have h7 : ¬ p true 0 5 := fun t => c727 h t _x25 h5 _x36 _x33 _x38
  have h8 : ¬ p true 1 6 := fun t => c845 h t _x30 _x40 _x38 _x33 _x36
  have h9 : ¬ p true 1 2 := fun t => c781 h _x30 t _x36 _x39 _x38 _x40
  have h10 : p true 0 3 := Classical.byContradiction (fun t => c899 h _x23 t h7 _x27 h9 h6 h1 h8)
  have h11 : ¬ p true 5 6 := fun t => c681 h _x25 h10 _x33 _x36 t _x40
  have h12 : ¬ p true 2 5 := fun t => c693 h _x25 h10 _x38 t _x36 h5
  have h13 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h11)
  have h14 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h12)
  exact c18974 h h13 _x6 h14 h2 _x3
theorem c20937 (_x9 : ¬ p false 1 4) (_x27 : ¬ p true 0 6) (_x12 : ¬ p false 2 3) (_x5 : p false 0 5) (_x23 : ¬ p true 0 2) (_x17 : ¬ p false 3 5) (_x6 : p false 0 6) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : ¬ p true 1 5 := fun t => c19482 h t
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h4 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h5 : ¬ p false 0 4 := fun t => c20934 h t h4 _x5 _x23 h3 _x6
  have h6 : p true 0 4 := Classical.byContradiction (fun t => c4 h h5 t)
  have h7 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c20924 h t _x6)
  have h9 : ¬ p false 4 5 := fun t => c18933 h _x5 h0 h7 h8 t
  have h10 : p true 4 5 := Classical.byContradiction (fun t => c19 h h9 t)
  have h11 : ¬ p false 2 4 := fun t => c94 h _x5 h7 t h0 h8 h1
  have h12 : p true 2 4 := Classical.byContradiction (fun t => c13 h h11 t)
  have h13 : ¬ p false 4 6 := fun t => c18962 h t _x6 h8 h0 h7
  have h14 : p true 4 6 := Classical.byContradiction (fun t => c20 h h13 t)
  have h15 : ¬ p true 1 3 := fun t => c20933 h t _x6
  have h16 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h17 : ¬ p false 3 6 := fun t => c20935 h t h16 _x27 h4 _x5 _x23 h3 _x6
  have h18 : p true 3 6 := Classical.byContradiction (fun t => c18 h h17 t)
  have h19 : p false 0 3 := Classical.byContradiction (fun t => c1617 h t _x12 _x17 h17 _x9 h11 h9 h13)
  have h20 : ¬ p true 2 6 := fun t => c20936 h t h19 h18 h16 _x27 h6 h4 h10 _x23 h3 _x6
  have h21 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h20)
  have h22 : ¬ p false 5 6 := fun t => c344 h h19 h7 h21 t h1 h8
  have h23 : ¬ p false 2 5 := fun t => c350 h _x6 h19 h8 h1 t h21
  have h24 : p true 5 6 := Classical.byContradiction (fun t => c21 h h22 t)
  have h25 : p true 2 5 := Classical.byContradiction (fun t => c14 h h23 t)
  have h26 : ¬ p true 0 3 := fun t => c705 h h6 t h18 h24 h25 h12
  have h27 : ¬ p true 1 6 := fun t => c827 h t h16 h12 h4 h3 h24
  have h28 : ¬ p true 1 2 := fun t => c749 h h16 t h4 h3 h24 h14
  exact c3024 h _x23 h27 h2 _x27 h28 h15 h26 h18 h14 h25 h4
theorem c20938 (_x27 : ¬ p true 0 6) (_x12 : ¬ p false 2 3) (_x5 : p false 0 5) (_x23 : ¬ p true 0 2) (_x17 : ¬ p false 3 5) (_x6 : p false 0 6) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : ¬ p true 1 5 := fun t => c19482 h t
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h4 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h5 : ¬ p false 0 4 := fun t => c20934 h t h4 _x5 _x23 h3 _x6
  have h6 : p true 0 4 := Classical.byContradiction (fun t => c4 h h5 t)
  have h7 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c20924 h t _x6)
  have h9 : ¬ p false 4 5 := fun t => c18933 h _x5 h0 h7 h8 t
  have h10 : p true 4 5 := Classical.byContradiction (fun t => c19 h h9 t)
  have h11 : ¬ p false 2 4 := fun t => c94 h _x5 h7 t h0 h8 h1
  have h12 : p true 2 4 := Classical.byContradiction (fun t => c13 h h11 t)
  have h13 : ¬ p false 4 6 := fun t => c18962 h t _x6 h8 h0 h7
  have h14 : p true 4 6 := Classical.byContradiction (fun t => c20 h h13 t)
  have h15 : ¬ p true 1 3 := fun t => c20933 h t _x6
  have h16 : p false 1 4 := Classical.byContradiction (fun t => c20937 h t _x27 _x12 _x5 _x23 _x17 _x6)
  have h17 : ¬ p false 3 6 := fun t => c612 h _x6 _x5 h1 h16 h0 t
  have h18 : p true 3 6 := Classical.byContradiction (fun t => c18 h h17 t)
  have h19 : p false 0 3 := Classical.byContradiction (fun t => c1618 h t _x12 _x17 h17 h5 h11 h9 h13)
  have h20 : ¬ p false 2 6 := fun t => c19032 h h16 h0 h19 _x6 t
  have h21 : ¬ p false 2 5 := fun t => c100 h h19 h7 t h1 h16 h0
  have h22 : p true 2 6 := Classical.byContradiction (fun t => c15 h h20 t)
  have h23 : p true 2 5 := Classical.byContradiction (fun t => c14 h h21 t)
  have h24 : ¬ p false 0 1 := fun t => c12544 h h3 h21 h20 h6 h7 t h13
  have h25 : ¬ p true 0 5 := fun t => c727 h t h6 h14 h22 h4 h3
  have h26 : ¬ p true 1 4 := fun t => c20936 h h22 h19 h18 t _x27 h6 h4 h10 _x23 h3 _x6
  have h27 : ¬ p true 0 3 := fun t => c693 h h6 t h3 h23 h22 h14
  have h28 : p true 0 1 := Classical.byContradiction (fun t => c1 h h24 t)
  have h29 : p true 1 6 := Classical.byContradiction (fun t => c897 h _x23 h27 h25 _x27 h15 h26 h2 t)
  exact c183 h h6 h28 h29 h18 h4 h12
theorem c20939 (_x12 : ¬ p false 2 3) (_x5 : p false 0 5) (_x23 : ¬ p true 0 2) (_x17 : ¬ p false 3 5) (_x6 : p false 0 6) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c20924 h t _x6)
  have h4 : ¬ p false 4 5 := fun t => c18933 h _x5 h0 h2 h3 t
  have h5 : p true 4 5 := Classical.byContradiction (fun t => c19 h h4 t)
  have h6 : ¬ p false 2 4 := fun t => c94 h _x5 h2 t h0 h3 h1
  have h7 : p true 2 4 := Classical.byContradiction (fun t => c13 h h6 t)
  have h8 : ¬ p false 4 6 := fun t => c18962 h t _x6 h3 h0 h2
  have h9 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h10 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h11 : ¬ p false 0 4 := fun t => c20934 h t h10 _x5 _x23 h9 _x6
  have h12 : p true 0 4 := Classical.byContradiction (fun t => c4 h h11 t)
  have h13 : p true 0 6 := Classical.byContradiction (fun t => c20938 h t _x12 _x5 _x23 _x17 _x6)
  have h14 : ¬ p true 2 6 := fun t => c725 h h13 h12 h5 h9 h10 t
  have h15 : ¬ p true 5 6 := fun t => c707 h h13 h12 h7 h10 h9 t
  have h16 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h14)
  have h17 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h15)
  have h18 : ¬ p false 3 6 := fun t => c342 h _x5 h2 h16 t h3 h1
  have h19 : ¬ p false 0 3 := fun t => c344 h t h2 h16 h17 h1 h3
  have h20 : ¬ p false 1 4 := fun t => c19855 h _x5 _x12 h6 h4 h17 _x17 h19 h3 h2 h16 t
  exact c1617 h h19 _x12 _x17 h18 h20 h6 h4 h8
theorem c20940 (_x5 : p false 0 5) (_x23 : ¬ p true 0 2) (_x17 : ¬ p false 3 5) (_x6 : p false 0 6) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c20924 h t _x6)
  have h3 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h4 : ¬ p false 4 6 := fun t => c18962 h t _x6 h2 h0 h3
  have h5 : p true 4 6 := Classical.byContradiction (fun t => c20 h h4 t)
  have h6 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h7 : ¬ p true 1 3 := fun t => c20933 h t _x6
  have h8 : ¬ p false 2 4 := fun t => c94 h _x5 h3 t h0 h2 h1
  have h9 : ¬ p false 4 5 := fun t => c18933 h _x5 h0 h3 h2 t
  have h10 : p true 2 4 := Classical.byContradiction (fun t => c13 h h8 t)
  have h11 : p true 4 5 := Classical.byContradiction (fun t => c19 h h9 t)
  have h12 : p false 2 3 := Classical.byContradiction (fun t => c20939 h t _x5 _x23 _x17 _x6)
  have h13 : ¬ p false 3 6 := fun t => c18918 h h1 _x6 _x5 t h12
  have h14 : ¬ p false 2 6 := fun t => c372 h _x6 _x5 h1 h2 h12 t
  have h15 : ¬ p false 5 6 := fun t => c322 h _x6 h3 h12 h2 h1 t
  have h16 : ¬ p false 1 4 := fun t => c86 h _x5 h3 h12 h0 t h1
  have h17 : ¬ p false 0 4 := fun t => c18927 h h1 h0 h12 _x5 t
  have h18 : p true 3 6 := Classical.byContradiction (fun t => c18 h h13 t)
  have h19 : p true 2 6 := Classical.byContradiction (fun t => c15 h h14 t)
  have h20 : p true 5 6 := Classical.byContradiction (fun t => c21 h h15 t)
  have h21 : p false 1 6 := Classical.byContradiction (fun t => c1827 h h17 h16 h8 h9 t h14 h13 h15)
  have h22 : p true 1 4 := Classical.byContradiction (fun t => c9 h h16 t)
  have h23 : p true 0 4 := Classical.byContradiction (fun t => c4 h h17 t)
  have h24 : ¬ p true 0 5 := fun t => c713 h t h23 h10 h19 h18 h6
  have h25 : ¬ p true 0 3 := fun t => c697 h h23 t h6 h20 h19 h10
  have h26 : ¬ p false 2 5 := fun t => c376 h _x6 _x5 t h12 h2 h21
  have h27 : ¬ p true 0 6 := fun t => c2371 h h22 t h6 h18 h11 h5 h20
  have h28 : ¬ p true 1 2 := fun t => c781 h h22 t h19 h18 h6 h11
  have h29 : ¬ p false 0 1 := fun t => c20185 h h26 h25 _x17 h23 h14 _x23 t h27 h10 h22 h18
  have h30 : p true 2 5 := Classical.byContradiction (fun t => c14 h h26 t)
  have h31 : ¬ p true 0 1 := fun t => c20224 h h11 h19 h24 h28 _x23 h20 h23 t h30 h27 h7 h22 h18
  exact c1 h h29 h31
theorem c20941 (_x25 : p true 0 4) (_x36 : p true 2 6) (_x39 : p true 3 6) (_x30 : p true 1 4) (_x26 : p true 0 5) (_x2 : p false 0 2) (_x38 : p true 3 5) (_x6 : p false 0 6) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c20924 h t _x6)
  have h2 : ¬ p true 2 4 := fun t => c713 h _x26 _x25 t _x36 _x39 _x38
  have h3 : ¬ p true 1 6 := fun t => c593 h _x26 _x25 _x30 t _x39 _x38
  have h4 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h2)
  have h5 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h3)
  exact c214 h _x6 _x2 h4 h0 h1 h5
theorem c20942 (_x15 : ¬ p false 2 6) (_x18 : ¬ p false 3 6) (_x30 : p true 1 4) (_x12 : p false 2 3) (_x23 : ¬ p true 0 2) (_x17 : ¬ p false 3 5) (_x6 : p false 0 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c20924 h t _x6)
  have h4 : ¬ p false 4 6 := fun t => c18962 h t _x6 h3 h1 h2
  have h5 : p true 4 6 := Classical.byContradiction (fun t => c20 h h4 t)
  have h6 : ¬ p false 0 5 := fun t => c20940 h t _x23 _x17 _x6
  have h7 : p true 0 5 := Classical.byContradiction (fun t => c5 h h6 t)
  have h8 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h9 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h10 : ¬ p true 0 1 := fun t => c523 h h7 t _x30 h5 h9 h8
  have h11 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h10)
  have h12 : ¬ p false 4 5 := fun t => c68 h h2 h11 h0 t h1 _x12
  have h13 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h14 : ¬ p true 0 4 := fun t => c20941 h t h13 h9 _x30 h7 h2 h8 _x6
  have h15 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h14)
  have h16 : ¬ p false 2 5 := fun t => c18225 h h2 h14 _x18 _x17 h5 h6 h3 h11 t h1 h13 h12
  have h17 : ¬ p false 1 6 := fun t => c18959 h h1 h15 _x12 t _x6
  exact c1867 h h6 h16 _x17 h12 h17 _x15 _x18 h4
theorem c20943 (_x18 : ¬ p false 3 6) (_x9 : ¬ p false 1 4) (_x12 : p false 2 3) (_x23 : ¬ p true 0 2) (_x17 : ¬ p false 3 5) (_x6 : p false 0 6) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : ¬ p true 1 5 := fun t => c19482 h t
  have h3 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h4 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c20924 h t _x6)
  have h6 : ¬ p false 5 6 := fun t => c322 h _x6 h4 _x12 h5 h1 t
  have h7 : p true 5 6 := Classical.byContradiction (fun t => c21 h h6 t)
  have h8 : ¬ p false 0 5 := fun t => c20940 h t _x23 _x17 _x6
  have h9 : p true 0 5 := Classical.byContradiction (fun t => c5 h h8 t)
  have h10 : ¬ p false 4 6 := fun t => c18962 h t _x6 h5 h0 h4
  have h11 : p true 4 6 := Classical.byContradiction (fun t => c20 h h10 t)
  have h12 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h13 : ¬ p true 1 3 := fun t => c20933 h t _x6
  have h14 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h15 : ¬ p true 0 1 := fun t => c523 h h9 t h3 h11 h14 h12
  have h16 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h15)
  have h17 : p false 2 6 := Classical.byContradiction (fun t => c20942 h t _x18 h3 _x12 _x23 _x17 _x6)
  have h18 : ¬ p false 0 4 := fun t => c18964 h h0 h17 t _x6 h5
  have h19 : ¬ p false 2 4 := fun t => c158 h _x6 h16 h5 h0 t h17
  have h20 : p true 0 4 := Classical.byContradiction (fun t => c4 h h18 t)
  have h21 : p true 2 4 := Classical.byContradiction (fun t => c13 h h19 t)
  have h22 : p false 2 5 := Classical.byContradiction (fun t => c17914 h h8 h16 h6 _x9 h19 h10 _x6 h18 h0 t h5 h17)
  have h23 : ¬ p true 1 6 := fun t => c593 h h9 h20 h3 t h14 h12
  have h24 : ¬ p true 2 6 := fun t => c20941 h h20 t h14 h3 h9 h4 h12 _x6
  have h25 : ¬ p true 2 3 := fun t => c709 h h9 h20 h21 t h14 h7
  have h26 : ¬ p false 0 3 := fun t => c350 h _x6 t h5 h1 h22 h17
  have h27 : p true 2 5 := Classical.byContradiction (fun t => c1199 h h15 h13 h2 h23 _x23 h25 t h24)
  have h28 : p true 0 3 := Classical.byContradiction (fun t => c3 h h26 t)
  exact c703 h h9 h28 h14 h11 h21 h27
theorem c20944 (_x15 : p false 2 6) (_x14 : ¬ p false 2 5) (_x9 : ¬ p false 1 4) (_x21 : ¬ p false 5 6) (_x23 : ¬ p true 0 2) (_x17 : ¬ p false 3 5) (_x6 : p false 0 6) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h1 : ¬ p true 3 4 := fun t => c20878 h t
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h3 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h4 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h5 : ¬ p false 0 5 := fun t => c20940 h t _x23 _x17 _x6
  have h6 : p true 0 5 := Classical.byContradiction (fun t => c5 h h5 t)
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c20924 h t _x6)
  have h8 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h9 : ¬ p false 4 6 := fun t => c18962 h t _x6 h7 h0 h8
  have h10 : p true 4 6 := Classical.byContradiction (fun t => c20 h h9 t)
  have h11 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h12 : ¬ p true 1 3 := fun t => c20933 h t _x6
  have h13 : ¬ p false 0 4 := fun t => c18964 h h0 _x15 t _x6 h7
  have h14 : p true 0 4 := Classical.byContradiction (fun t => c4 h h13 t)
  have h15 : p false 2 4 := Classical.byContradiction (fun t => c1778 h h13 _x9 t h9 h5 _x14 _x17 _x21)
  have h16 : ¬ p false 1 6 := fun t => c214 h _x6 h8 h15 h0 h7 t
  have h17 : ¬ p false 0 1 := fun t => c158 h _x6 t h7 h0 h15 _x15
  have h18 : p true 1 6 := Classical.byContradiction (fun t => c11 h h16 t)
  have h19 : p true 0 1 := Classical.byContradiction (fun t => c1 h h17 t)
  have h20 : ¬ p true 2 6 := fun t => c473 h h6 h14 h3 h18 t h2
  have h21 : ¬ p true 0 3 := fun t => c577 h h14 t h11 h4 h18 h3
  have h22 : ¬ p true 1 2 := fun t => c487 h h6 h14 h10 h18 t h2
  have h23 : ¬ p true 2 4 := fun t => c423 h h6 h19 h18 h10 t h2
  exact c16396 h h1 h21 h22 _x23 h20 h3 h6 h23 h10 h12 h19
theorem c20945 (_x9 : ¬ p false 1 4) (_x12 : p false 2 3) (_x23 : ¬ p true 0 2) (_x17 : ¬ p false 3 5) (_x6 : p false 0 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c20924 h t _x6)
  have h4 : ¬ p false 5 6 := fun t => c322 h _x6 h2 _x12 h3 h0 t
  have h5 : ¬ p false 0 5 := fun t => c20940 h t _x23 _x17 _x6
  have h6 : p true 0 5 := Classical.byContradiction (fun t => c5 h h5 t)
  have h7 : ¬ p false 4 6 := fun t => c18962 h t _x6 h3 h1 h2
  have h8 : p true 4 6 := Classical.byContradiction (fun t => c20 h h7 t)
  have h9 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h10 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h11 : p false 3 6 := Classical.byContradiction (fun t => c20943 h t _x9 _x12 _x23 _x17 _x6)
  have h12 : ¬ p false 2 5 := fun t => c330 h _x6 h2 t h0 h3 h11
  have h13 : p true 2 5 := Classical.byContradiction (fun t => c14 h h12 t)
  have h14 : ¬ p false 2 6 := fun t => c20944 h t h12 _x9 h4 _x23 _x17 _x6
  have h15 : p true 2 6 := Classical.byContradiction (fun t => c15 h h14 t)
  have h16 : ¬ p true 0 1 := fun t => c403 h h6 t h10 h8 h15 h13
  have h17 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h16)
  have h18 : ¬ p false 4 5 := fun t => c68 h h2 h17 h0 t h1 _x12
  have h19 : ¬ p false 2 4 := fun t => c18958 h h1 _x6 h17 t h11
  have h20 : ¬ p true 0 4 := fun t => c12544 h h9 h12 h14 t h2 h17 h7
  have h21 : p true 4 5 := Classical.byContradiction (fun t => c19 h h18 t)
  have h22 : p true 2 4 := Classical.byContradiction (fun t => c13 h h19 t)
  have h23 : p false 0 4 := Classical.byContradiction (fun t => c1778 h t _x9 h19 h7 h5 h12 _x17 h4)
  have h24 : ¬ p true 1 6 := fun t => c3064 h h20 _x23 h9 t h15 h21 h22 h8 h13 h10
  have h25 : ¬ p false 1 6 := fun t => c18959 h h1 h23 _x12 t _x6
  exact c11 h h25 h24
theorem c20946 (_x25 : ¬ p true 0 4) (_x15 : ¬ p false 2 6) (_x11 : ¬ p false 1 6) (_x18 : ¬ p false 3 6) (_x12 : p false 2 3) (_x5 : ¬ p false 0 5) (_x20 : ¬ p false 4 6) (_x2 : p false 0 2) (_x17 : ¬ p false 3 5) (_x8 : p false 1 3) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h3 : p false 0 1 := Classical.byContradiction (fun t => c16879 h _x25 t)
  have h4 : ¬ p false 4 5 := fun t => c84 h h2 _x2 _x12 _x8 h1 t
  have h5 : ¬ p false 2 5 := fun t => c58 h h2 h3 h1 t _x12 h0
  exact c1867 h _x5 h5 _x17 h4 _x11 _x15 _x18 _x20
theorem c20947 (_x4 : p false 0 4) (_x13 : p false 2 4) (_x25 : p true 0 4) (_x36 : p true 2 6) (_x9 : p false 1 4) (_x12 : p false 2 3) (_x2 : p false 0 2) (_x38 : p true 3 5) (_x8 : p false 1 3) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h2 : p false 0 1 := Classical.byContradiction (fun t => c17144 h _x4 _x8 t)
  have h3 : ¬ p false 4 5 := fun t => c84 h _x4 _x2 _x12 _x8 h0 t
  have h4 : ¬ p false 2 5 := fun t => c58 h _x4 h2 h0 t _x12 h1
  exact c18184 h _x38 _x9 _x8 h2 _x2 _x25 _x13 h4 h1 _x36 h3
theorem c20948 (_x14 : ¬ p false 2 5) (_x4 : ¬ p false 0 4) (_x25 : p true 0 4) (_x15 : ¬ p false 2 6) (_x11 : ¬ p false 1 6) (_x18 : ¬ p false 3 6) (_x21 : ¬ p false 5 6) (_x5 : ¬ p false 0 5) (_x20 : ¬ p false 4 6) (_x2 : p false 0 2) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c1867 h _x5 _x14 _x17 t _x11 _x15 _x18 _x20)
  have h4 : ¬ p false 0 1 := fun t => c12544 h h2 _x14 _x15 _x25 _x2 t _x20
  have h5 : ¬ p false 0 3 := fun t => c18952 h h0 h1 h3 _x2 t
  exact c1117 h h4 h5 _x4 _x5 _x15 _x18 _x20 _x21
theorem c20949 (_x15 : ¬ p false 2 6) (_x12 : p false 2 3) (_x23 : ¬ p true 0 2) (_x17 : ¬ p false 3 5) (_x6 : p false 0 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h2 : ¬ p true 1 5 := fun t => c19482 h t
  have h3 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h4 : p false 1 4 := Classical.byContradiction (fun t => c20945 h t _x12 _x23 _x17 _x6)
  have h5 : ¬ p false 1 6 := fun t => c206 h _x6 h3 _x12 h1 h4 t
  have h6 : p true 1 6 := Classical.byContradiction (fun t => c11 h h5 t)
  have h7 : ¬ p false 3 6 := fun t => c18947 h h4 _x6 h3 t h1
  have h8 : p true 3 6 := Classical.byContradiction (fun t => c18 h h7 t)
  have h9 : p false 1 3 := Classical.byContradiction (fun t => c20924 h t _x6)
  have h10 : ¬ p false 5 6 := fun t => c322 h _x6 h3 _x12 h9 h0 t
  have h11 : ¬ p false 0 5 := fun t => c20940 h t _x23 _x17 _x6
  have h12 : p true 0 5 := Classical.byContradiction (fun t => c5 h h11 t)
  have h13 : ¬ p false 4 6 := fun t => c18962 h t _x6 h9 h1 h3
  have h14 : p true 4 6 := Classical.byContradiction (fun t => c20 h h13 t)
  have h15 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h16 : ¬ p true 1 3 := fun t => c20933 h t _x6
  have h17 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h18 : ¬ p true 1 4 := fun t => c20942 h _x15 h7 t _x12 _x23 _x17 _x6
  have h19 : p true 0 4 := Classical.byContradiction (fun t => c20946 h t _x15 h5 h7 _x12 h11 h13 h3 _x17 h9)
  have h20 : ¬ p true 2 4 := fun t => c713 h h12 h19 t h17 h8 h15
  have h21 : ¬ p true 2 3 := fun t => c727 h h12 h19 h14 h17 t h15
  have h22 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h20)
  have h23 : ¬ p false 0 4 := fun t => c20947 h t h22 h19 h17 h4 _x12 h3 h15 h9
  have h24 : p false 2 5 := Classical.byContradiction (fun t => c20948 h t h23 h19 _x15 h5 h7 h10 h11 h13 h3 _x17)
  have h25 : ¬ p false 0 3 := fun t => c100 h t h3 h24 h0 h4 h1
  have h26 : p false 0 1 := Classical.byContradiction (fun t => c8639 h h10 h5 h24 _x15 h25 h23 t h11 h4 _x12 h0)
  have h27 : p true 0 3 := Classical.byContradiction (fun t => c3 h h25 t)
  have h28 : ¬ p false 4 5 := fun t => c68 h h3 h26 h0 t h1 _x12
  have h29 : ¬ p true 2 5 := fun t => c693 h h19 h27 h15 t h17 h14
  have h30 : p true 4 5 := Classical.byContradiction (fun t => c19 h h28 t)
  have h31 : p true 0 1 := Classical.byContradiction (fun t => c1211 h t h16 h18 h2 _x23 h21 h20 h29)
  exact c541 h h19 h31 h6 h8 h15 h30
theorem c20950 (_x12 : p false 2 3) (_x23 : ¬ p true 0 2) (_x17 : ¬ p false 3 5) (_x6 : p false 0 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h2 : ¬ p false 0 5 := fun t => c20940 h t _x23 _x17 _x6
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c20924 h t _x6)
  have h4 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h5 : ¬ p false 4 6 := fun t => c18962 h t _x6 h3 h1 h4
  have h6 : ¬ p false 5 6 := fun t => c322 h _x6 h4 _x12 h3 h0 t
  have h7 : p false 1 4 := Classical.byContradiction (fun t => c20945 h t _x12 _x23 _x17 _x6)
  have h8 : ¬ p false 3 6 := fun t => c18947 h h7 _x6 h4 t h1
  have h9 : ¬ p false 1 6 := fun t => c206 h _x6 h4 _x12 h1 h7 t
  have h10 : p false 2 6 := Classical.byContradiction (fun t => c20949 h t _x12 _x23 _x17 _x6)
  have h11 : ¬ p false 0 4 := fun t => c18964 h h1 h10 t _x6 h3
  have h12 : ¬ p false 0 1 := fun t => c170 h _x6 t h7 h1 _x12 h10
  have h13 : ¬ p false 0 3 := fun t => c19032 h h7 h1 t _x6 h10
  exact c1118 h h12 h13 h11 h2 h9 h8 h5 h6
theorem c20951 (_x11 : ¬ p false 1 6) (_x1 : ¬ p false 0 1) (_x15 : p false 2 6) (_x9 : p false 1 4) (_x33 : p true 2 3) (_x5 : ¬ p false 0 5) (_x2 : p false 0 2) (_x6 : p false 0 6) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : ¬ p false 0 3 := fun t => c19032 h _x9 h0 t _x6 _x15
  have h4 : p true 0 3 := Classical.byContradiction (fun t => c3 h h3 t)
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c20924 h t _x6)
  have h6 : ¬ p false 0 4 := fun t => c18964 h h0 _x15 t _x6 h5
  have h7 : ¬ p false 3 6 := fun t => c18947 h _x9 _x6 _x2 t h0
  have h8 : ¬ p false 4 6 := fun t => c18962 h t _x6 h5 h0 _x2
  have h9 : p true 4 6 := Classical.byContradiction (fun t => c20 h h8 t)
  have h10 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h11 : p false 5 6 := Classical.byContradiction (fun t => c1118 h _x1 h3 h6 _x5 _x11 h7 h8 t)
  have h12 : ¬ p true 2 4 := fun t => c187 h h4 h2 h10 h9 t _x33
  have h13 : ¬ p false 2 4 := fun t => c442 h _x6 _x2 t _x9 h1 h11
  exact c13 h h13 h12
theorem c20952 (_x11 : p false 1 6) (_x14 : p false 2 5) (_x15 : p false 2 6) (_x9 : p false 1 4) (_x12 : ¬ p false 2 3) (_x2 : p false 0 2) (_x6 : p false 0 6) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h1 : ¬ p false 0 3 := fun t => c19032 h _x9 h0 t _x6 _x15
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c20924 h t _x6)
  have h3 : ¬ p false 0 4 := fun t => c18964 h h0 _x15 t _x6 h2
  have h4 : ¬ p false 3 6 := fun t => c18947 h _x9 _x6 _x2 t h0
  have h5 : ¬ p false 4 6 := fun t => c18962 h t _x6 h2 h0 _x2
  have h6 : ¬ p false 2 4 := fun t => c214 h _x6 _x2 t h0 h2 _x11
  exact c13888 h _x14 h4 _x9 h1 _x12 h5 h3 h6 _x11 _x15 h0 h2
theorem c20953 (_x15 : p false 2 6) (_x9 : p false 1 4) (_x23 : ¬ p true 0 2) (_x17 : ¬ p false 3 5) (_x6 : p false 0 6) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h1 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h2 : ¬ p false 3 6 := fun t => c18947 h _x9 _x6 h1 t h0
  have h3 : p true 3 6 := Classical.byContradiction (fun t => c18 h h2 t)
  have h4 : ¬ p false 2 3 := fun t => c20950 h t _x23 _x17 _x6
  have h5 : p true 2 3 := Classical.byContradiction (fun t => c12 h h4 t)
  have h6 : ¬ p false 0 5 := fun t => c20940 h t _x23 _x17 _x6
  have h7 : p true 0 5 := Classical.byContradiction (fun t => c5 h h6 t)
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c20924 h t _x6)
  have h9 : ¬ p false 4 6 := fun t => c18962 h t _x6 h8 h0 h1
  have h10 : p true 4 6 := Classical.byContradiction (fun t => c20 h h9 t)
  have h11 : ¬ p false 0 4 := fun t => c18964 h h0 _x15 t _x6 h8
  have h12 : ¬ p false 0 3 := fun t => c19032 h _x9 h0 t _x6 _x15
  have h13 : p true 0 4 := Classical.byContradiction (fun t => c4 h h11 t)
  have h14 : ¬ p true 2 5 := fun t => c729 h h7 h13 h10 h3 h5 t
  have h15 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h14)
  have h16 : ¬ p false 1 6 := fun t => c20952 h t h15 _x15 _x9 h4 h1 _x6
  have h17 : p false 0 1 := Classical.byContradiction (fun t => c20951 h h16 t _x15 _x9 h5 h6 h1 _x6)
  have h18 : ¬ p false 2 4 := fun t => c158 h _x6 h17 h8 h0 t _x15
  have h19 : ¬ p false 4 5 := fun t => c40 h h1 h17 h8 h0 t h15
  exact c1618 h h12 h4 _x17 h2 h11 h18 h19 h9
theorem c20954 (_x9 : p false 1 4) (_x23 : ¬ p true 0 2) (_x17 : ¬ p false 3 5) (_x6 : p false 0 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h2 : ¬ p true 3 4 := fun t => c20878 h t
  have h3 : ¬ p true 1 5 := fun t => c19482 h t
  have h4 : ¬ p false 2 3 := fun t => c20950 h t _x23 _x17 _x6
  have h5 : p true 2 3 := Classical.byContradiction (fun t => c12 h h4 t)
  have h6 : ¬ p false 0 5 := fun t => c20940 h t _x23 _x17 _x6
  have h7 : p true 0 5 := Classical.byContradiction (fun t => c5 h h6 t)
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c20924 h t _x6)
  have h9 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h10 : ¬ p false 4 6 := fun t => c18962 h t _x6 h8 h1 h9
  have h11 : p true 4 6 := Classical.byContradiction (fun t => c20 h h10 t)
  have h12 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h13 : ¬ p true 1 3 := fun t => c20933 h t _x6
  have h14 : ¬ p false 3 6 := fun t => c18947 h _x9 _x6 h9 t h1
  have h15 : p true 3 6 := Classical.byContradiction (fun t => c18 h h14 t)
  have h16 : ¬ p false 2 6 := fun t => c20953 h t _x9 _x23 _x17 _x6
  have h17 : p true 2 6 := Classical.byContradiction (fun t => c15 h h16 t)
  have h18 : ¬ p true 0 4 := fun t => c727 h h7 t h11 h17 h5 h12
  have h19 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h18)
  have h20 : ¬ p false 0 3 := fun t => c17407 h h18 t h9
  have h21 : ¬ p false 2 5 := fun t => c98 h h19 h9 t h0 h8 h1
  have h22 : p true 0 3 := Classical.byContradiction (fun t => c3 h h20 t)
  have h23 : p true 2 5 := Classical.byContradiction (fun t => c14 h h21 t)
  have h24 : ¬ p true 4 5 := fun t => c679 h h7 h22 h5 h17 h11 t
  have h25 : ¬ p true 2 4 := fun t => c703 h h7 h22 h15 h11 t h23
  have h26 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h25)
  have h27 : ¬ p false 1 6 := fun t => c214 h _x6 h9 h26 h1 h8 t
  have h28 : p true 1 6 := Classical.byContradiction (fun t => c11 h h27 t)
  have h29 : ¬ p true 0 1 := fun t => c299 h h7 t h28 h17 h5 h12
  have h30 : ¬ p true 1 2 := fun t => c367 h h7 h22 h15 h28 t h23
  exact c1311 h h29 h30 h13 h3 h18 h25 h2 h24
theorem c20955 (_x36 : p true 2 6) (_x39 : p true 3 6) (_x30 : p true 1 4) (_x33 : p true 2 3) (_x26 : p true 0 5) (_x2 : p false 0 2) (_x38 : p true 3 5) (_x6 : p false 0 6) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : ¬ p true 3 4 := fun t => c20878 h t
  have h3 : ¬ p true 1 5 := fun t => c19482 h t
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c20924 h t _x6)
  have h5 : ¬ p false 4 6 := fun t => c18962 h t _x6 h4 h0 _x2
  have h6 : p true 4 6 := Classical.byContradiction (fun t => c20 h h5 t)
  have h7 : ¬ p true 0 1 := fun t => c523 h _x26 t _x30 h6 _x39 _x38
  have h8 : ¬ p true 1 3 := fun t => c20933 h t _x6
  have h9 : ¬ p true 0 4 := fun t => c727 h _x26 t h6 _x36 _x33 _x38
  have h10 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h9)
  have h11 : ¬ p false 0 3 := fun t => c17407 h h9 t _x2
  have h12 : ¬ p false 2 5 := fun t => c98 h h10 _x2 t h1 h4 h0
  have h13 : p true 0 3 := Classical.byContradiction (fun t => c3 h h11 t)
  have h14 : p true 2 5 := Classical.byContradiction (fun t => c14 h h12 t)
  have h15 : ¬ p true 4 5 := fun t => c679 h _x26 h13 _x33 _x36 h6 t
  have h16 : ¬ p true 2 4 := fun t => c703 h _x26 h13 _x39 h6 t h14
  have h17 : ¬ p true 1 2 := fun t => c769 h _x30 t h14 _x38 _x39 h6
  exact c1311 h h7 h17 h8 h3 h9 h16 h2 h15
theorem c20956 (_x18 : ¬ p false 3 6) (_x23 : ¬ p true 0 2) (_x17 : ¬ p false 3 5) (_x6 : p false 0 6) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : ¬ p false 1 4 := fun t => c20954 h t _x23 _x17 _x6
  have h3 : p true 1 4 := Classical.byContradiction (fun t => c9 h h2 t)
  have h4 : ¬ p false 2 3 := fun t => c20950 h t _x23 _x17 _x6
  have h5 : p true 2 3 := Classical.byContradiction (fun t => c12 h h4 t)
  have h6 : ¬ p false 0 5 := fun t => c20940 h t _x23 _x17 _x6
  have h7 : p true 0 5 := Classical.byContradiction (fun t => c5 h h6 t)
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c20924 h t _x6)
  have h9 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h10 : ¬ p false 4 6 := fun t => c18962 h t _x6 h8 h0 h9
  have h11 : p true 4 6 := Classical.byContradiction (fun t => c20 h h10 t)
  have h12 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h13 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h14 : ¬ p true 0 1 := fun t => c523 h h7 t h3 h11 h13 h12
  have h15 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h14)
  have h16 : ¬ p true 2 6 := fun t => c20955 h t h13 h3 h5 h7 h9 h12 _x6
  have h17 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h16)
  have h18 : ¬ p false 0 4 := fun t => c18964 h h0 h17 t _x6 h8
  have h19 : ¬ p false 2 4 := fun t => c158 h _x6 h15 h8 h0 t h17
  have h20 : p true 0 4 := Classical.byContradiction (fun t => c4 h h18 t)
  have h21 : p false 0 3 := Classical.byContradiction (fun t => c1620 h t h4 _x17 _x18 h18 h2 h19 h10)
  have h22 : ¬ p true 2 5 := fun t => c729 h h7 h20 h11 h13 h5 t
  have h23 : ¬ p false 2 5 := fun t => c350 h _x6 h21 h8 h1 t h17
  exact c14 h h23 h22
theorem c20957 (_x15 : p false 2 6) (_x23 : ¬ p true 0 2) (_x17 : ¬ p false 3 5) (_x6 : p false 0 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h2 : ¬ p true 1 5 := fun t => c19482 h t
  have h3 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c20924 h t _x6)
  have h5 : p false 3 6 := Classical.byContradiction (fun t => c20956 h t _x23 _x17 _x6)
  have h6 : ¬ p false 2 5 := fun t => c330 h _x6 h3 t h0 h4 h5
  have h7 : p true 2 5 := Classical.byContradiction (fun t => c14 h h6 t)
  have h8 : ¬ p false 1 4 := fun t => c20954 h t _x23 _x17 _x6
  have h9 : p true 1 4 := Classical.byContradiction (fun t => c9 h h8 t)
  have h10 : ¬ p false 2 3 := fun t => c20950 h t _x23 _x17 _x6
  have h11 : p true 2 3 := Classical.byContradiction (fun t => c12 h h10 t)
  have h12 : ¬ p false 0 5 := fun t => c20940 h t _x23 _x17 _x6
  have h13 : p true 0 5 := Classical.byContradiction (fun t => c5 h h12 t)
  have h14 : ¬ p false 4 6 := fun t => c18962 h t _x6 h4 h1 h3
  have h15 : p true 4 6 := Classical.byContradiction (fun t => c20 h h14 t)
  have h16 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h17 : ¬ p true 1 3 := fun t => c20933 h t _x6
  have h18 : ¬ p false 4 5 := fun t => c18953 h h0 h5 h1 _x15 t
  have h19 : ¬ p false 0 4 := fun t => c18964 h h1 _x15 t _x6 h4
  have h20 : p false 5 6 := Classical.byContradiction (fun t => c20944 h _x15 h6 h8 t _x23 _x17 _x6)
  have h21 : p true 4 5 := Classical.byContradiction (fun t => c19 h h18 t)
  have h22 : p true 0 4 := Classical.byContradiction (fun t => c4 h h19 t)
  have h23 : ¬ p false 0 3 := fun t => c344 h t h3 _x15 h20 h0 h4
  have h24 : ¬ p false 2 4 := fun t => c18891 h h0 h5 h20 t h1
  have h25 : ¬ p true 2 6 := fun t => c727 h h13 h22 h15 t h11 h16
  have h26 : ¬ p true 3 6 := fun t => c729 h h13 h22 h15 t h11 h7
  have h27 : ¬ p true 1 2 := fun t => c131 h h13 h22 h9 t h11 h16
  have h28 : p true 0 3 := Classical.byContradiction (fun t => c3 h h23 t)
  have h29 : p true 2 4 := Classical.byContradiction (fun t => c13 h h24 t)
  have h30 : ¬ p true 5 6 := fun t => c677 h h22 h28 h11 h7 t h15
  have h31 : ¬ p true 0 1 := fun t => c49 h h28 t h9 h29 h7 h16
  have h32 : ¬ p true 0 6 := fun t => c675 h t h28 h11 h7 h21 h15
  exact c1405 h h31 h27 h17 h2 h32 h25 h26 h30
theorem c20958 (_x23 : ¬ p true 0 2) (_x17 : ¬ p false 3 5) (_x6 : p false 0 6) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c20924 h t _x6)
  have h4 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h5 : ¬ p false 4 6 := fun t => c18962 h t _x6 h3 h0 h4
  have h6 : p true 4 6 := Classical.byContradiction (fun t => c20 h h5 t)
  have h7 : ¬ p false 0 5 := fun t => c20940 h t _x23 _x17 _x6
  have h8 : p true 0 5 := Classical.byContradiction (fun t => c5 h h7 t)
  have h9 : ¬ p false 2 3 := fun t => c20950 h t _x23 _x17 _x6
  have h10 : p true 2 3 := Classical.byContradiction (fun t => c12 h h9 t)
  have h11 : p false 3 6 := Classical.byContradiction (fun t => c20956 h t _x23 _x17 _x6)
  have h12 : ¬ p false 2 6 := fun t => c20957 h t _x23 _x17 _x6
  have h13 : p true 2 6 := Classical.byContradiction (fun t => c15 h h12 t)
  have h14 : ¬ p true 0 4 := fun t => c727 h h8 t h6 h13 h10 h2
  have h15 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h14)
  have h16 : ¬ p false 0 3 := fun t => c17407 h h14 t h4
  have h17 : ¬ p false 4 5 := fun t => c602 h _x6 h15 t h1 h3 h11
  have h18 : p true 0 3 := Classical.byContradiction (fun t => c3 h h16 t)
  have h19 : p true 4 5 := Classical.byContradiction (fun t => c19 h h17 t)
  exact c679 h h8 h18 h10 h13 h6 h19
theorem c20959 (_x4 : p false 0 4) (_x2 : p false 0 2) (_x36 : p true 2 6) (_x18 : p false 3 6) (_x17 : ¬ p false 3 5) (_x6 : p false 0 6) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c20924 h t _x6)
  have h3 : ¬ p false 4 6 := fun t => c18962 h t _x6 h2 h0 _x2
  have h4 : p true 4 6 := Classical.byContradiction (fun t => c20 h h3 t)
  have h5 : p true 0 2 := Classical.byContradiction (fun t => c20958 h t _x17 _x6)
  have h6 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h7 : p false 0 1 := Classical.byContradiction (fun t => c17144 h _x4 h2 t)
  have h8 : ¬ p false 0 3 := fun t => c4881 h _x4 t h7 _x2
  have h9 : ¬ p false 4 5 := fun t => c602 h _x6 _x4 t h1 h2 _x18
  have h10 : p true 0 3 := Classical.byContradiction (fun t => c3 h h8 t)
  have h11 : p true 4 5 := Classical.byContradiction (fun t => c19 h h9 t)
  exact c665 h h10 h5 _x36 h4 h11 h6
theorem c20960 (_x2 : p false 0 2) (_x15 : ¬ p false 2 6) (_x18 : p false 3 6) (_x17 : ¬ p false 3 5) (_x6 : p false 0 6) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h3 : p true 0 2 := Classical.byContradiction (fun t => c20958 h t _x17 _x6)
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c20924 h t _x6)
  have h6 : ¬ p false 4 6 := fun t => c18962 h t _x6 h5 h0 _x2
  have h7 : ¬ p false 1 4 := fun t => c18947 h t _x6 _x2 _x18 h0
  have h8 : ¬ p false 2 5 := fun t => c330 h _x6 _x2 t h1 h5 _x18
  have h9 : p true 4 6 := Classical.byContradiction (fun t => c20 h h6 t)
  have h10 : p true 1 4 := Classical.byContradiction (fun t => c9 h h7 t)
  have h11 : p true 2 5 := Classical.byContradiction (fun t => c14 h h8 t)
  have h12 : ¬ p false 0 4 := fun t => c20959 h t _x2 h2 _x18 _x17 _x6
  have h13 : p true 0 4 := Classical.byContradiction (fun t => c4 h h12 t)
  have h14 : ¬ p false 0 1 := fun t => c12544 h h4 h8 _x15 h13 _x2 t h6
  have h15 : ¬ p true 0 3 := fun t => c693 h h13 t h4 h11 h2 h9
  have h16 : p true 0 1 := Classical.byContradiction (fun t => c1 h h14 t)
  have h17 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h15)
  have h18 : ¬ p true 5 6 := fun t => c405 h h3 h16 h10 h9 t h11
  have h19 : ¬ p false 5 6 := fun t => c18982 h h1 h17 _x18 t _x2
  exact c21 h h19 h18
theorem c20961 (_x35 : p true 2 5) (_x30 : p true 1 4) (_x22 : p true 0 1) (_x24 : ¬ p true 0 3) (_x41 : p true 4 6) (_x3 : p false 0 3) (_x25 : p true 0 4) (_x36 : p true 2 6) (_x17 : ¬ p false 3 5) (_x6 : p false 0 6) : False := by
  have h0 : ¬ p true 3 4 := fun t => c20878 h t
  have h1 : ¬ p true 1 5 := fun t => c19482 h t
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h3 : p true 0 2 := Classical.byContradiction (fun t => c20958 h t _x17 _x6)
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h5 : ¬ p true 1 3 := fun t => c20933 h t _x6
  have h6 : ¬ p true 3 6 := fun t => c649 h _x25 h3 _x35 h4 t _x41
  have h7 : ¬ p true 5 6 := fun t => c405 h h3 _x22 _x30 _x41 t _x35
  have h8 : ¬ p true 0 5 := fun t => c403 h t _x22 _x30 _x41 _x36 _x35
  have h9 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h7)
  have h10 : p true 4 5 := Classical.byContradiction (fun t => c1699 h _x24 h5 h0 h6 h8 h1 t h7)
  have h11 : ¬ p false 2 3 := fun t => c18977 h h2 h9 _x6 _x3 t
  have h12 : ¬ p true 2 3 := fun t => c57 h h3 _x22 _x30 h10 h4 t
  exact c12 h h11 h12
theorem c20962 (_x14 : p false 2 5) (_x20 : ¬ p false 4 6) (_x1 : ¬ p false 0 1) (_x41 : p true 4 6) (_x3 : p false 0 3) (_x4 : ¬ p false 0 4) (_x2 : ¬ p false 0 2) (_x15 : ¬ p false 2 6) (_x18 : p false 3 6) (_x38 : p true 3 5) (_x6 : p false 0 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c20924 h t _x6)
  have h4 : ¬ p false 0 5 := fun t => c18915 h _x18 _x6 _x14 h3 t
  have h5 : ¬ p false 5 6 := fun t => c18974 h t _x6 _x14 h3 _x3
  have h6 : p true 0 5 := Classical.byContradiction (fun t => c5 h h4 t)
  have h7 : p false 1 6 := Classical.byContradiction (fun t => c1124 h _x1 _x2 _x4 h4 t _x15 _x20 h5)
  have h8 : ¬ p true 2 3 := fun t => c727 h h6 h1 _x41 h2 t _x38
  have h9 : ¬ p false 2 3 := fun t => c358 h _x6 _x3 t _x14 h0 h7
  exact c12 h h9 h8
theorem c20963 (_x20 : ¬ p false 4 6) (_x1 : ¬ p false 0 1) (_x24 : ¬ p true 0 3) (_x41 : p true 4 6) (_x3 : p false 0 3) (_x4 : ¬ p false 0 4) (_x15 : ¬ p false 2 6) (_x18 : p false 3 6) (_x17 : ¬ p false 3 5) (_x6 : p false 0 6) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : ¬ p true 1 5 := fun t => c19482 h t
  have h3 : ¬ p true 3 4 := fun t => c20878 h t
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h5 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h6 : ¬ p false 0 2 := fun t => c20960 h t _x15 _x18 _x17 _x6
  have h7 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h8 : p true 0 2 := Classical.byContradiction (fun t => c20958 h t _x17 _x6)
  have h9 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h10 : ¬ p false 2 5 := fun t => c20962 h t _x20 _x1 _x41 _x3 _x4 h6 _x15 _x18 h9 _x6
  have h11 : p true 2 5 := Classical.byContradiction (fun t => c14 h h10 t)
  have h12 : ¬ p true 3 6 := fun t => c649 h h5 h8 h11 h9 t _x41
  have h13 : ¬ p true 1 4 := fun t => c20961 h h11 t h4 _x24 _x41 _x3 h5 h7 _x17 _x6
  have h14 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h13)
  have h15 : ¬ p false 0 5 := fun t => c612 h _x6 t h1 h14 h0 _x18
  have h16 : ¬ p false 5 6 := fun t => c562 h _x6 _x3 h0 h14 h1 t
  have h17 : p true 0 5 := Classical.byContradiction (fun t => c5 h h15 t)
  have h18 : p false 1 6 := Classical.byContradiction (fun t => c1124 h _x1 h6 _x4 h15 t _x15 _x20 h16)
  have h19 : p true 5 6 := Classical.byContradiction (fun t => c21 h h16 t)
  have h20 : ¬ p true 2 3 := fun t => c727 h h17 h5 _x41 h7 t h9
  have h21 : ¬ p true 1 2 := fun t => c14254 h h10 _x24 _x20 h17 h5 h19 _x15 h3 t
  have h22 : ¬ p false 4 5 := fun t => c566 h _x6 _x3 h0 t h1 h18
  have h23 : p true 1 6 := Classical.byContradiction (fun t => c1240 h h21 h13 h2 t _x24 h20 h3 h12)
  have h24 : p true 4 5 := Classical.byContradiction (fun t => c19 h h22 t)
  exact c425 h h8 h4 h23 _x41 h24 h11
theorem c20964 (_x1 : ¬ p false 0 1) (_x24 : ¬ p true 0 3) (_x41 : p true 4 6) (_x3 : p false 0 3) (_x4 : ¬ p false 0 4) (_x15 : ¬ p false 2 6) (_x18 : p false 3 6) (_x17 : ¬ p false 3 5) (_x6 : p false 0 6) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h1 : ¬ p true 1 5 := fun t => c19482 h t
  have h2 : ¬ p true 3 4 := fun t => c20878 h t
  have h3 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h4 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h5 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h6 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c20924 h t _x6)
  have h8 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h9 : p false 4 6 := Classical.byContradiction (fun t => c20963 h t _x1 _x24 _x41 _x3 _x4 _x15 _x18 _x17 _x6)
  have h10 : ¬ p false 2 4 := fun t => c18961 h h9 _x6 t _x3 h7
  have h11 : ¬ p false 0 5 := fun t => c610 h _x6 t h3 h7 h0 h9
  have h12 : ¬ p false 4 5 := fun t => c554 h _x6 _x3 h7 h3 t h9
  have h13 : p true 2 4 := Classical.byContradiction (fun t => c13 h h10 t)
  have h14 : p true 0 5 := Classical.byContradiction (fun t => c5 h h11 t)
  have h15 : p true 4 5 := Classical.byContradiction (fun t => c19 h h12 t)
  have h16 : ¬ p true 3 6 := fun t => c713 h h14 h4 h13 h5 t h6
  have h17 : ¬ p true 2 3 := fun t => c727 h h14 h4 _x41 h5 t h6
  have h18 : ¬ p true 1 2 := fun t => c391 h h14 h8 t h5 _x41 h15
  have h19 : ¬ p true 1 6 := fun t => c419 h h14 h8 t h5 h13 h15
  have h20 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h17)
  have h21 : p true 1 4 := Classical.byContradiction (fun t => c1240 h h18 t h1 h19 _x24 h17 h2 h16)
  have h22 : ¬ p false 5 6 := fun t => c18977 h h3 t _x6 _x3 h20
  have h23 : ¬ p true 5 6 := fun t => c397 h h14 h8 h21 h13 h5 t
  exact c21 h h22 h23
theorem c20965 (_x22 : p true 0 1) (_x28 : ¬ p true 1 2) (_x26 : p true 0 5) (_x33 : ¬ p true 2 3) (_x42 : p true 5 6) (_x39 : ¬ p true 3 6) (_x40 : p true 4 5) (_x34 : p true 2 4) (_x24 : ¬ p true 0 3) (_x36 : p true 2 6) (_x23 : p true 0 2) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : ¬ p true 3 4 := fun t => c20878 h t
  have h2 : ¬ p true 1 6 := fun t => c419 h _x26 _x22 t _x36 _x34 _x40
  have h3 : ¬ p true 1 4 := fun t => c401 h _x23 _x22 t _x40 _x42 _x36
  exact c1240 h _x28 h3 h0 h2 _x24 _x33 h1 _x39
theorem c20966 (_x28 : ¬ p true 1 2) (_x26 : p true 0 5) (_x23 : p true 0 2) (_x33 : ¬ p true 2 3) (_x42 : p true 5 6) (_x39 : ¬ p true 3 6) (_x40 : p true 4 5) (_x34 : p true 2 4) (_x24 : ¬ p true 0 3) (_x36 : p true 2 6) : False := by
  have h0 : ¬ p true 3 4 := fun t => c20878 h t
  have h1 : ¬ p true 1 5 := fun t => c19482 h t
  have h2 : ¬ p true 0 1 := fun t => c20965 h t _x28 _x26 _x33 _x42 _x39 _x40 _x34 _x24 _x36 _x23
  have h3 : p true 1 4 := Classical.byContradiction (fun t => c1260 h h2 _x28 t h1 _x24 _x33 h0 _x39)
  have h4 : p true 1 6 := Classical.byContradiction (fun t => c1250 h h2 _x28 h1 t _x24 _x33 h0 _x39)
  exact c445 h _x26 _x23 _x34 h3 h4 _x42
theorem c20967 (_x42 : p true 5 6) (_x1 : p false 0 1) (_x24 : ¬ p true 0 3) (_x41 : p true 4 6) (_x25 : p true 0 4) (_x15 : ¬ p false 2 6) (_x18 : p false 3 6) (_x17 : ¬ p false 3 5) (_x6 : p false 0 6) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : ¬ p true 3 4 := fun t => c20878 h t
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h5 : p true 0 2 := Classical.byContradiction (fun t => c20958 h t _x17 _x6)
  have h6 : ¬ p false 4 5 := fun t => c530 h _x6 _x1 h1 t h0 _x18
  have h7 : p true 4 5 := Classical.byContradiction (fun t => c19 h h6 t)
  have h8 : ¬ p true 3 6 := fun t => c661 h _x25 h5 h4 t h3 h7
  have h9 : ¬ p false 2 4 := fun t => c18958 h h0 _x6 _x1 t _x18
  have h10 : p true 2 4 := Classical.byContradiction (fun t => c13 h h9 t)
  have h11 : ¬ p true 2 3 := fun t => c629 h _x25 h5 t h3 _x42 _x41
  have h12 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h11)
  have h13 : ¬ p false 0 5 := fun t => c18918 h h1 _x6 t _x18 h12
  have h14 : ¬ p false 4 6 := fun t => c18963 h t h0 _x1 h12 _x6
  have h15 : ¬ p false 2 5 := fun t => c286 h _x6 _x1 h1 t h12 _x18
  have h16 : p true 0 5 := Classical.byContradiction (fun t => c5 h h13 t)
  have h17 : ¬ p true 1 2 := fun t => c14254 h h15 _x24 h14 h16 _x25 _x42 _x15 h2 t
  exact c20966 h h17 h16 h5 h11 _x42 h8 h7 h10 _x24 h4
theorem c20968 (_x24 : ¬ p true 0 3) (_x41 : p true 4 6) (_x3 : p false 0 3) (_x4 : ¬ p false 0 4) (_x15 : ¬ p false 2 6) (_x18 : p false 3 6) (_x17 : ¬ p false 3 5) (_x6 : p false 0 6) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h3 : ¬ p false 0 2 := fun t => c20960 h t _x15 _x18 _x17 _x6
  have h4 : p false 0 1 := Classical.byContradiction (fun t => c20964 h t _x24 _x41 _x3 _x4 _x15 _x18 _x17 _x6)
  have h5 : ¬ p false 4 5 := fun t => c530 h _x6 h4 h1 t h0 _x18
  have h6 : ¬ p true 5 6 := fun t => c20967 h t h4 _x24 _x41 h2 _x15 _x18 _x17 _x6
  have h7 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h6)
  have h8 : ¬ p false 2 3 := fun t => c18977 h h1 h7 _x6 _x3 t
  have h9 : ¬ p false 1 4 := fun t => c562 h _x6 _x3 h0 t h1 h7
  have h10 : ¬ p false 2 5 := fun t => c18984 h _x18 h7 t _x3 h4
  have h11 : ¬ p false 4 6 := fun t => c536 h _x3 h4 h1 h7 t h0
  exact c1469 h h3 h8 h10 _x15 _x4 h9 h5 h11
theorem c20969 (_x41 : p true 4 6) (_x3 : p false 0 3) (_x4 : ¬ p false 0 4) (_x15 : ¬ p false 2 6) (_x18 : p false 3 6) (_x17 : ¬ p false 3 5) (_x6 : p false 0 6) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h3 : ¬ p false 0 2 := fun t => c20960 h t _x15 _x18 _x17 _x6
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h5 : p true 0 2 := Classical.byContradiction (fun t => c20958 h t _x17 _x6)
  have h6 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c20924 h t _x6)
  have h8 : p true 0 3 := Classical.byContradiction (fun t => c20968 h t _x41 _x3 _x4 _x15 _x18 _x17 _x6)
  have h9 : ¬ p true 4 5 := fun t => c665 h h8 h5 h4 _x41 t h6
  have h10 : ¬ p true 2 5 := fun t => c693 h h2 h8 h6 t h4 _x41
  have h11 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h9)
  have h12 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h10)
  have h13 : ¬ p false 0 1 := fun t => c530 h _x6 t h1 h11 h0 _x18
  have h14 : ¬ p false 4 6 := fun t => c554 h _x6 _x3 h7 h1 h11 t
  exact c20962 h h12 h14 h13 _x41 _x3 _x4 h3 _x15 _x18 h6 _x6
theorem c20971 (_x21 : p false 5 6) (_x20 : p false 4 6) (_x3 : p false 0 3) (_x17 : ¬ p false 3 5) (_x6 : p false 0 6) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c20924 h t _x6)
  have h3 : ¬ p false 4 5 := fun t => c554 h _x6 _x3 h2 h1 t _x20
  have h4 : p true 4 5 := Classical.byContradiction (fun t => c19 h h3 t)
  have h5 : p true 0 2 := Classical.byContradiction (fun t => c20958 h t _x17 _x6)
  have h6 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h7 : ¬ p false 2 3 := fun t => c18977 h h1 _x21 _x6 _x3 t
  have h8 : ¬ p false 1 4 := fun t => c562 h _x6 _x3 h0 t h1 _x21
  have h9 : ¬ p false 0 1 := fun t => c536 h _x3 t h1 _x21 _x20 h0
  have h10 : p true 2 3 := Classical.byContradiction (fun t => c12 h h7 t)
  have h11 : p true 1 4 := Classical.byContradiction (fun t => c9 h h8 t)
  have h12 : p true 0 1 := Classical.byContradiction (fun t => c1 h h9 t)
  exact c57 h h5 h12 h11 h4 h6 h10
theorem c20972 (_x3 : p false 0 3) (_x4 : ¬ p false 0 4) (_x15 : ¬ p false 2 6) (_x18 : p false 3 6) (_x17 : ¬ p false 3 5) (_x6 : p false 0 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h2 : ¬ p false 0 2 := fun t => c20960 h t _x15 _x18 _x17 _x6
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h4 : p true 0 2 := Classical.byContradiction (fun t => c20958 h t _x17 _x6)
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c20924 h t _x6)
  have h6 : ¬ p true 4 6 := fun t => c20969 h t _x3 _x4 _x15 _x18 _x17 _x6
  have h7 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h6)
  have h8 : ¬ p false 2 4 := fun t => c18961 h h7 _x6 t _x3 h5
  have h9 : ¬ p false 0 5 := fun t => c610 h _x6 t h0 h5 h1 h7
  have h10 : ¬ p false 4 5 := fun t => c554 h _x6 _x3 h5 h0 t h7
  have h11 : p true 4 5 := Classical.byContradiction (fun t => c19 h h10 t)
  have h12 : ¬ p false 5 6 := fun t => c20971 h t h7 _x3 _x17 _x6
  have h13 : p true 5 6 := Classical.byContradiction (fun t => c21 h h12 t)
  have h14 : ¬ p false 0 1 := fun t => c18103 h h9 h7 h12 _x15 t h8 h2 _x6 h1 h10
  have h15 : p false 2 3 := Classical.byContradiction (fun t => c1518 h h2 t h8 _x15 h9 _x17 h10 h12)
  have h16 : p true 0 1 := Classical.byContradiction (fun t => c1 h h14 t)
  have h17 : ¬ p false 1 4 := fun t => c18894 h h7 t h15 _x6 _x3
  have h18 : ¬ p true 1 4 := fun t => c401 h h4 h16 t h11 h13 h3
  exact c9 h h17 h18
theorem c20973 (_x42 : p true 5 6) (_x40 : p true 4 5) (_x20 : p false 4 6) (_x4 : ¬ p false 0 4) (_x15 : ¬ p false 2 6) (_x18 : p false 3 6) (_x17 : ¬ p false 3 5) (_x6 : p false 0 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 0 3 := fun t => c20972 h t _x4 _x15 _x18 _x17 _x6
  have h2 : p true 0 3 := Classical.byContradiction (fun t => c3 h h1 t)
  have h3 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h4 : ¬ p false 0 2 := fun t => c20960 h t _x15 _x18 _x17 _x6
  have h5 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h6 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c20924 h t _x6)
  have h8 : ¬ p true 2 4 := fun t => c697 h h3 h2 h6 _x42 h5 t
  have h9 : ¬ p true 2 3 := fun t => c681 h h3 h2 t h5 _x42 _x40
  have h10 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h8)
  have h11 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h9)
  have h12 : ¬ p false 2 5 := fun t => c822 h h0 h7 _x18 _x20 h10 t
  have h13 : ¬ p false 5 6 := fun t => c792 h h0 h7 h11 h10 _x20 t
  have h14 : ¬ p false 0 1 := fun t => c154 h _x6 t h7 h11 h10 _x20
  have h15 : ¬ p false 4 5 := fun t => c18954 h h0 _x20 t _x18 h11
  exact c1082 h h14 h4 h1 _x4 h12 _x17 h15 h13
theorem c20974 (_x40 : p true 4 5) (_x41 : ¬ p true 4 6) (_x4 : ¬ p false 0 4) (_x15 : ¬ p false 2 6) (_x18 : p false 3 6) (_x17 : ¬ p false 3 5) (_x6 : p false 0 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h2 : ¬ p true 1 5 := fun t => c19482 h t
  have h3 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h4 : ¬ p false 0 3 := fun t => c20972 h t _x4 _x15 _x18 _x17 _x6
  have h5 : p true 0 3 := Classical.byContradiction (fun t => c3 h h4 t)
  have h6 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h7 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h8 : p true 0 2 := Classical.byContradiction (fun t => c20958 h t _x17 _x6)
  have h9 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h10 : ¬ p true 1 3 := fun t => c20933 h t _x6
  have h11 : ¬ p true 3 6 := fun t => c661 h h6 h8 h7 t h9 _x40
  have h12 : ¬ p true 5 6 := fun t => c20973 h t _x40 h3 _x4 _x15 _x18 _x17 _x6
  have h13 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h12)
  have h14 : ¬ p false 2 3 := fun t => c18890 h h0 h3 t h13 h1
  have h15 : ¬ p false 2 4 := fun t => c18891 h h0 _x18 h13 t h1
  have h16 : p true 2 3 := Classical.byContradiction (fun t => c12 h h14 t)
  have h17 : p true 2 4 := Classical.byContradiction (fun t => c13 h h15 t)
  have h18 : ¬ p true 0 6 := fun t => c725 h t h6 _x40 h9 h16 h7
  have h19 : p true 0 1 := Classical.byContradiction (fun t => c20559 h t h5 _x41 h12 _x40 h18 h9 h10 h8 h11)
  have h20 : ¬ p true 1 2 := fun t => c29 h h5 h19 t h17 _x40 h9
  have h21 : ¬ p true 1 4 := fun t => c57 h h8 h19 t _x40 h9 h16
  exact c1388 h h20 h10 h21 h2 h18 h11 _x41 h12
theorem c20975 (_x41 : ¬ p true 4 6) (_x4 : ¬ p false 0 4) (_x15 : ¬ p false 2 6) (_x18 : p false 3 6) (_x17 : ¬ p false 3 5) (_x6 : p false 0 6) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : ¬ p true 3 4 := fun t => c20878 h t
  have h3 : ¬ p true 1 5 := fun t => c19482 h t
  have h4 : ¬ p false 0 3 := fun t => c20972 h t _x4 _x15 _x18 _x17 _x6
  have h5 : p true 0 3 := Classical.byContradiction (fun t => c3 h h4 t)
  have h6 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h7 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h8 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h9 : ¬ p true 1 3 := fun t => c20933 h t _x6
  have h10 : p false 1 3 := Classical.byContradiction (fun t => c20924 h t _x6)
  have h11 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h12 : ¬ p false 0 5 := fun t => c610 h _x6 t h1 h10 h0 h11
  have h13 : p true 0 5 := Classical.byContradiction (fun t => c5 h h12 t)
  have h14 : ¬ p true 4 5 := fun t => c20974 h t _x41 _x4 _x15 _x18 _x17 _x6
  have h15 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h14)
  have h16 : ¬ p false 0 1 := fun t => c530 h _x6 t h1 h15 h0 _x18
  have h17 : ¬ p false 2 3 := fun t => c18954 h h1 h11 h15 _x18 t
  have h18 : ¬ p false 2 5 := fun t => c18956 h h11 _x18 h10 h15 t
  have h19 : p true 0 1 := Classical.byContradiction (fun t => c1 h h16 t)
  have h20 : p false 2 4 := Classical.byContradiction (fun t => c932 h h16 h4 _x4 h12 h17 t h18 _x15)
  have h21 : p true 2 3 := Classical.byContradiction (fun t => c12 h h17 t)
  have h22 : ¬ p true 1 6 := fun t => c299 h h13 h19 t h7 h21 h8
  have h23 : ¬ p false 5 6 := fun t => c18988 h _x18 t h15 h20 h10
  have h24 : p true 5 6 := Classical.byContradiction (fun t => c21 h h23 t)
  have h25 : ¬ p true 2 4 := fun t => c697 h h6 h5 h8 h24 h7 t
  have h26 : ¬ p true 1 2 := fun t => c273 h h5 h19 t h7 h24 h8
  exact c1287 h h26 h9 h3 h22 h25 h2 h14 _x41
theorem c20976 (_x4 : ¬ p false 0 4) (_x15 : ¬ p false 2 6) (_x18 : p false 3 6) (_x17 : ¬ p false 3 5) (_x6 : p false 0 6) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h1 : ¬ p true 3 4 := fun t => c20878 h t
  have h2 : ¬ p true 1 5 := fun t => c19482 h t
  have h3 : ¬ p false 0 2 := fun t => c20960 h t _x15 _x18 _x17 _x6
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h5 : p true 0 2 := Classical.byContradiction (fun t => c20958 h t _x17 _x6)
  have h6 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h7 : ¬ p true 1 3 := fun t => c20933 h t _x6
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c20924 h t _x6)
  have h9 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h10 : ¬ p false 0 3 := fun t => c20972 h t _x4 _x15 _x18 _x17 _x6
  have h11 : p true 0 3 := Classical.byContradiction (fun t => c3 h h10 t)
  have h12 : p true 4 6 := Classical.byContradiction (fun t => c20975 h t _x4 _x15 _x18 _x17 _x6)
  have h13 : ¬ p true 4 5 := fun t => c665 h h11 h5 h4 h12 t h6
  have h14 : ¬ p true 2 5 := fun t => c693 h h9 h11 h6 t h4 h12
  have h15 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h13)
  have h16 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h14)
  have h17 : ¬ p false 0 5 := fun t => c18915 h _x18 _x6 h16 h8 t
  have h18 : ¬ p false 4 6 := fun t => c18956 h t _x18 h8 h15 h16
  have h19 : ¬ p false 1 6 := fun t => c18957 h _x18 h0 t h15 h16
  have h20 : p true 0 5 := Classical.byContradiction (fun t => c5 h h17 t)
  have h21 : ¬ p false 2 4 := fun t => c19718 h _x15 h18 h3 h15 h17 h10 _x4 h19 h8 t
  have h22 : ¬ p true 2 3 := fun t => c727 h h20 h9 h12 h4 t h6
  have h23 : p true 2 4 := Classical.byContradiction (fun t => c13 h h21 t)
  have h24 : ¬ p true 5 6 := fun t => c697 h h9 h11 h6 t h4 h23
  have h25 : ¬ p true 3 6 := fun t => c713 h h20 h9 h23 h4 t h6
  exact c1687 h h7 h22 h1 h25 h2 h14 h13 h24
theorem c20977 (_x12 : p false 2 3) (_x4 : p false 0 4) (_x18 : p false 3 6) (_x23 : p true 0 2) (_x6 : p false 0 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c20924 h t _x6)
  have h3 : ¬ p false 5 6 := fun t => c594 h _x6 _x4 h1 h2 h0 t
  have h4 : p true 5 6 := Classical.byContradiction (fun t => c21 h h3 t)
  have h5 : ¬ p false 2 4 := fun t => c18965 h _x18 _x6 _x4 h2 t
  have h6 : p true 2 4 := Classical.byContradiction (fun t => c13 h h5 t)
  have h7 : ¬ p false 0 5 := fun t => c18918 h h0 _x6 t _x18 _x12
  have h8 : ¬ p false 1 6 := fun t => c18959 h h1 _x4 _x12 t _x6
  have h9 : ¬ p false 1 4 := fun t => c18966 h _x18 t _x6 _x4 _x12
  have h10 : p true 0 5 := Classical.byContradiction (fun t => c5 h h7 t)
  have h11 : p true 1 6 := Classical.byContradiction (fun t => c11 h h8 t)
  have h12 : p true 1 4 := Classical.byContradiction (fun t => c9 h h9 t)
  exact c445 h h10 _x23 h6 h12 h11 h4
theorem c20978 (_x15 : ¬ p false 2 6) (_x18 : p false 3 6) (_x17 : ¬ p false 3 5) (_x6 : p false 0 6) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c20958 h t _x17 _x6)
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c20924 h t _x6)
  have h5 : ¬ p false 0 2 := fun t => c20960 h t _x15 _x18 _x17 _x6
  have h6 : p false 0 4 := Classical.byContradiction (fun t => c20976 h t _x15 _x18 _x17 _x6)
  have h7 : ¬ p false 2 4 := fun t => c18965 h _x18 _x6 h6 h4 t
  have h8 : ¬ p false 5 6 := fun t => c594 h _x6 h6 h0 h4 h1 t
  have h9 : ¬ p false 4 5 := fun t => c602 h _x6 h6 t h1 h4 _x18
  have h10 : p true 2 4 := Classical.byContradiction (fun t => c13 h h7 t)
  have h11 : p true 5 6 := Classical.byContradiction (fun t => c21 h h8 t)
  have h12 : ¬ p false 2 3 := fun t => c20977 h t h6 _x18 h2 _x6
  have h13 : p true 2 3 := Classical.byContradiction (fun t => c12 h h12 t)
  have h14 : p false 0 5 := Classical.byContradiction (fun t => c1518 h h5 h12 h7 _x15 t _x17 h9 h8)
  have h15 : ¬ p false 1 4 := fun t => c612 h _x6 h14 h1 t h0 _x18
  have h16 : ¬ p false 1 6 := fun t => c600 h h14 h6 h0 _x18 t h1
  have h17 : p true 1 4 := Classical.byContradiction (fun t => c9 h h15 t)
  have h18 : p true 1 6 := Classical.byContradiction (fun t => c11 h h16 t)
  exact c827 h h18 h17 h10 h13 h3 h11
theorem c20980 (_x30 : ¬ p true 1 4) (_x27 : ¬ p true 0 6) (_x34 : p true 2 4) (_x39 : ¬ p true 3 6) (_x41 : ¬ p true 4 6) (_x42 : p true 5 6) (_x40 : p true 4 5) (_x15 : p false 2 6) (_x38 : p true 3 5) (_x6 : p false 0 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h2 : ¬ p true 1 5 := fun t => c19482 h t
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c20924 h t _x6)
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h5 : ¬ p false 2 5 := fun t => c808 h h0 h3 h1 h4 _x15 t
  have h6 : p true 2 5 := Classical.byContradiction (fun t => c14 h h5 t)
  have h7 : ¬ p false 0 4 := fun t => c18964 h h1 _x15 t _x6 h3
  have h8 : p true 0 4 := Classical.byContradiction (fun t => c4 h h7 t)
  have h9 : ¬ p true 1 3 := fun t => c20933 h t _x6
  have h10 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h11 : ¬ p false 0 3 := fun t => c19032 h h10 h1 t _x6 _x15
  have h12 : p true 0 3 := Classical.byContradiction (fun t => c3 h h11 t)
  have h13 : ¬ p true 2 6 := fun t => c697 h h8 h12 _x38 _x42 t _x34
  have h14 : p true 0 1 := Classical.byContradiction (fun t => c14718 h h6 _x38 _x27 h2 h4 t _x42 _x34 h8 h12 _x30 h9)
  have h15 : p true 1 2 := Classical.byContradiction (fun t => c1391 h t h9 _x30 h2 _x27 h13 _x39 _x41)
  exact c29 h h12 h14 h15 _x34 _x40 _x38
theorem c20981 (_x34 : p true 2 4) (_x39 : ¬ p true 3 6) (_x41 : ¬ p true 4 6) (_x33 : p true 2 3) (_x42 : p true 5 6) (_x40 : p true 4 5) (_x15 : p false 2 6) (_x38 : p true 3 5) (_x6 : p false 0 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 1 5 := fun t => c19482 h t
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c20924 h t _x6)
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h5 : ¬ p false 0 5 := fun t => c610 h _x6 t h0 h3 h2 h4
  have h6 : p true 0 5 := Classical.byContradiction (fun t => c5 h h5 t)
  have h7 : ¬ p false 0 4 := fun t => c18964 h h2 _x15 t _x6 h3
  have h8 : p true 0 4 := Classical.byContradiction (fun t => c4 h h7 t)
  have h9 : ¬ p true 1 3 := fun t => c20933 h t _x6
  have h10 : ¬ p true 0 6 := fun t => c707 h t h8 _x34 _x33 _x38 _x42
  have h11 : p true 1 4 := Classical.byContradiction (fun t => c20980 h t h10 _x34 _x39 _x41 _x42 _x40 _x15 _x38 _x6)
  have h12 : ¬ p true 0 1 := fun t => c47 h h6 t h11 _x34 _x33 _x38
  have h13 : ¬ p true 1 2 := fun t => c131 h h6 h8 h11 t _x33 _x38
  have h14 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h12)
  have h15 : p true 2 6 := Classical.byContradiction (fun t => c1406 h h12 h13 h9 h1 h10 t _x39 _x41)
  have h16 : ¬ p false 0 3 := fun t => c19036 h h4 _x15 h14 h2 t
  have h17 : ¬ p true 0 3 := fun t => c681 h h8 t _x33 h15 _x42 _x40
  exact c3 h h16 h17
theorem c20982 (_x33 : p true 2 3) (_x42 : p true 5 6) (_x18 : p false 3 6) (_x17 : ¬ p false 3 5) (_x6 : p false 0 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c20924 h t _x6)
  have h3 : p false 2 6 := Classical.byContradiction (fun t => c20978 h t _x18 _x17 _x6)
  have h4 : ¬ p false 0 4 := fun t => c18964 h h1 h3 t _x6 h2
  have h5 : p true 0 4 := Classical.byContradiction (fun t => c4 h h4 t)
  have h6 : ¬ p false 4 5 := fun t => c18953 h h0 _x18 h1 h3 t
  have h7 : p true 4 5 := Classical.byContradiction (fun t => c19 h h6 t)
  have h8 : p true 0 2 := Classical.byContradiction (fun t => c20958 h t _x17 _x6)
  have h9 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h10 : ¬ p true 4 6 := fun t => c629 h h5 h8 _x33 h9 _x42 t
  have h11 : ¬ p true 3 6 := fun t => c633 h h5 h8 _x33 t _x42 h7
  have h12 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h10)
  have h13 : ¬ p false 0 2 := fun t => c18962 h h12 _x6 h2 h1 t
  have h14 : ¬ p false 2 5 := fun t => c808 h h0 h2 h1 h12 h3 t
  have h15 : ¬ p true 2 4 := fun t => c20981 h t h11 h10 _x33 _x42 h7 h3 h9 _x6
  have h16 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h15)
  have h17 : ¬ p false 0 1 := fun t => c158 h _x6 t h2 h1 h16 h3
  have h18 : ¬ p false 0 3 := fun t => c18961 h h12 _x6 h16 t h2
  exact c18197 h _x17 h3 h13 h2 h18 _x6 h17 h16 h14 h1 h6
theorem c20983 (_x20 : p false 4 6) (_x13 : p false 2 4) (_x18 : p false 3 6) (_x17 : ¬ p false 3 5) (_x6 : p false 0 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c20924 h t _x6)
  have h3 : p false 2 6 := Classical.byContradiction (fun t => c20978 h t _x18 _x17 _x6)
  have h4 : ¬ p false 5 6 := fun t => c804 h h0 h2 h1 _x13 h3 t
  have h5 : ¬ p false 0 1 := fun t => c158 h _x6 t h2 h1 _x13 h3
  have h6 : ¬ p false 0 4 := fun t => c18964 h h1 h3 t _x6 h2
  have h7 : ¬ p false 4 5 := fun t => c18953 h h0 _x18 h1 h3 t
  have h8 : ¬ p false 0 2 := fun t => c18962 h _x20 _x6 h2 h1 t
  have h9 : ¬ p false 2 5 := fun t => c808 h h0 h2 h1 _x20 h3 t
  have h10 : ¬ p false 0 3 := fun t => c18961 h _x20 _x6 _x13 t h2
  exact c1082 h h5 h8 h10 h6 h9 _x17 h7 h4
theorem c20984 (_x3 : ¬ p false 0 3) (_x13 : p false 2 4) (_x18 : p false 3 6) (_x17 : ¬ p false 3 5) (_x6 : p false 0 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h2 : ¬ p false 4 6 := fun t => c20983 h t _x13 _x18 _x17 _x6
  have h3 : p true 4 6 := Classical.byContradiction (fun t => c20 h h2 t)
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c20924 h t _x6)
  have h5 : p false 2 6 := Classical.byContradiction (fun t => c20978 h t _x18 _x17 _x6)
  have h6 : ¬ p false 0 1 := fun t => c158 h _x6 t h4 h1 _x13 h5
  have h7 : p true 0 1 := Classical.byContradiction (fun t => c1 h h6 t)
  have h8 : ¬ p false 5 6 := fun t => c804 h h0 h4 h1 _x13 h5 t
  have h9 : ¬ p false 4 5 := fun t => c18953 h h0 _x18 h1 h5 t
  have h10 : p true 4 5 := Classical.byContradiction (fun t => c19 h h9 t)
  have h11 : ¬ p false 0 4 := fun t => c18964 h h1 h5 t _x6 h4
  have h12 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h13 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h14 : ¬ p true 1 6 := fun t => c545 h h13 h7 t h3 h10 h12
  have h15 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h14)
  have h16 : ¬ p false 2 5 := fun t => c852 h h15 h0 t _x13 h1 _x18
  have h17 : ¬ p false 0 2 := fun t => c214 h _x6 t _x13 h1 h4 h15
  exact c1082 h h6 h17 _x3 h11 h16 _x17 h9 h8
theorem c20985 (_x13 : p false 2 4) (_x42 : p true 5 6) (_x18 : p false 3 6) (_x17 : ¬ p false 3 5) (_x6 : p false 0 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c20924 h t _x6)
  have h3 : p false 2 6 := Classical.byContradiction (fun t => c20978 h t _x18 _x17 _x6)
  have h4 : ¬ p false 0 4 := fun t => c18964 h h1 h3 t _x6 h2
  have h5 : p true 0 4 := Classical.byContradiction (fun t => c4 h h4 t)
  have h6 : p true 0 2 := Classical.byContradiction (fun t => c20958 h t _x17 _x6)
  have h7 : p false 0 3 := Classical.byContradiction (fun t => c20984 h t _x13 _x18 _x17 _x6)
  have h8 : ¬ p false 1 4 := fun t => c19032 h t h1 h7 _x6 h3
  have h9 : ¬ p false 2 5 := fun t => c350 h _x6 h7 h2 h0 t h3
  have h10 : ¬ p false 1 6 := fun t => c18960 h h1 _x6 h7 _x13 t
  have h11 : p true 1 4 := Classical.byContradiction (fun t => c9 h h8 t)
  have h12 : p true 2 5 := Classical.byContradiction (fun t => c14 h h9 t)
  have h13 : p true 1 6 := Classical.byContradiction (fun t => c11 h h10 t)
  exact c457 h h5 h6 h12 _x42 h13 h11
theorem c20986 (_x3 : p false 0 3) (_x42 : p true 5 6) (_x18 : p false 3 6) (_x17 : ¬ p false 3 5) (_x6 : p false 0 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h2 : ¬ p true 3 4 := fun t => c20878 h t
  have h3 : ¬ p false 2 4 := fun t => c20985 h t _x42 _x18 _x17 _x6
  have h4 : p true 2 4 := Classical.byContradiction (fun t => c13 h h3 t)
  have h5 : ¬ p true 2 3 := fun t => c20982 h t _x42 _x18 _x17 _x6
  have h6 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h5)
  have h7 : ¬ p false 0 5 := fun t => c18918 h h0 _x6 t _x18 h6
  have h8 : p true 0 5 := Classical.byContradiction (fun t => c5 h h7 t)
  have h9 : p false 2 6 := Classical.byContradiction (fun t => c20978 h t _x18 _x17 _x6)
  have h10 : ¬ p false 4 5 := fun t => c18953 h h0 _x18 h1 h9 t
  have h11 : p true 4 5 := Classical.byContradiction (fun t => c19 h h10 t)
  have h12 : p false 1 3 := Classical.byContradiction (fun t => c20924 h t _x6)
  have h13 : ¬ p false 0 4 := fun t => c18964 h h1 h9 t _x6 h12
  have h14 : p true 0 2 := Classical.byContradiction (fun t => c20958 h t _x17 _x6)
  have h15 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h16 : ¬ p true 1 3 := fun t => c20933 h t _x6
  have h17 : ¬ p false 1 4 := fun t => c19032 h t h1 _x3 _x6 h9
  have h18 : ¬ p false 2 5 := fun t => c350 h _x6 _x3 h12 h0 t h9
  have h19 : ¬ p false 5 6 := fun t => c18977 h h0 t _x6 _x3 h6
  have h20 : p true 1 4 := Classical.byContradiction (fun t => c9 h h17 t)
  have h21 : p true 2 5 := Classical.byContradiction (fun t => c14 h h18 t)
  have h22 : p false 4 6 := Classical.byContradiction (fun t => c1778 h h13 h17 h3 t h7 h18 _x17 h19)
  have h23 : ¬ p true 1 6 := fun t => c445 h h8 h14 h4 h20 t _x42
  have h24 : ¬ p false 0 1 := fun t => c18963 h h22 h1 t h6 _x6
  have h25 : p true 0 1 := Classical.byContradiction (fun t => c1 h h24 t)
  have h26 : ¬ p true 2 6 := fun t => c401 h h14 h25 h20 h11 _x42 t
  have h27 : ¬ p true 4 6 := fun t => c405 h h14 h25 h20 t _x42 h21
  exact c7163 h h21 h27 h2 h23 h5 h26 h4 h16 _x42 h25 h20 h15
theorem c20987 (_x42 : p true 5 6) (_x18 : p false 3 6) (_x17 : ¬ p false 3 5) (_x6 : p false 0 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c20924 h t _x6)
  have h3 : p false 2 6 := Classical.byContradiction (fun t => c20978 h t _x18 _x17 _x6)
  have h4 : ¬ p false 0 4 := fun t => c18964 h h1 h3 t _x6 h2
  have h5 : ¬ p false 4 5 := fun t => c18953 h h0 _x18 h1 h3 t
  have h6 : p true 0 2 := Classical.byContradiction (fun t => c20958 h t _x17 _x6)
  have h7 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h8 : ¬ p true 2 3 := fun t => c20982 h t _x42 _x18 _x17 _x6
  have h9 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h8)
  have h10 : ¬ p false 2 4 := fun t => c20985 h t _x42 _x18 _x17 _x6
  have h11 : p true 2 4 := Classical.byContradiction (fun t => c13 h h10 t)
  have h12 : ¬ p false 0 3 := fun t => c20986 h t _x42 _x18 _x17 _x6
  have h13 : p true 0 3 := Classical.byContradiction (fun t => c3 h h12 t)
  have h14 : ¬ p true 4 6 := fun t => c645 h h13 h6 h11 t _x42 h7
  have h15 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h14)
  have h16 : ¬ p false 0 2 := fun t => c18962 h h15 _x6 h2 h1 t
  have h17 : ¬ p false 2 5 := fun t => c808 h h0 h2 h1 h15 h3 t
  have h18 : ¬ p false 5 6 := fun t => c18890 h h0 h15 h9 t h1
  have h19 : ¬ p false 0 1 := fun t => c18963 h h15 h1 t h9 _x6
  exact c1082 h h19 h16 h12 h4 h17 _x17 h5 h18
theorem c20988 (_x36 : ¬ p true 2 6) (_x28 : ¬ p true 1 2) (_x30 : ¬ p true 1 4) (_x26 : p true 0 5) (_x41 : ¬ p true 4 6) (_x34 : p true 2 4) (_x42 : ¬ p true 5 6) (_x40 : p true 4 5) (_x29 : ¬ p true 1 3) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : ¬ p true 1 5 := fun t => c19482 h t
  have h3 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h5 : ¬ p false 2 3 := fun t => c18890 h h1 h4 t h3 h0
  have h6 : p true 2 3 := Classical.byContradiction (fun t => c12 h h5 t)
  have h7 : p true 0 6 := Classical.byContradiction (fun t => c1389 h _x28 _x29 _x30 h2 t _x36 _x41 _x42)
  have h8 : p true 3 6 := Classical.byContradiction (fun t => c1387 h _x28 _x29 _x30 h2 _x36 t _x41 _x42)
  exact c739 h h7 _x26 _x40 _x34 h6 h8
theorem c20989 (_x22 : p true 0 1) (_x26 : p true 0 5) (_x41 : ¬ p true 4 6) (_x24 : p true 0 3) (_x34 : p true 2 4) (_x42 : ¬ p true 5 6) (_x25 : p true 0 4) (_x40 : p true 4 5) (_x23 : p true 0 2) (_x38 : p true 3 5) (_x29 : ¬ p true 1 3) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h3 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h4 : ¬ p false 2 3 := fun t => c18890 h h1 h3 t h2 h0
  have h5 : p true 2 3 := Classical.byContradiction (fun t => c12 h h4 t)
  have h6 : ¬ p true 1 4 := fun t => c57 h _x23 _x22 t _x40 _x38 h5
  have h7 : ¬ p true 1 2 := fun t => c25 h _x25 _x22 t h5 _x38 _x40
  have h8 : p true 2 6 := Classical.byContradiction (fun t => c20988 h t h7 h6 _x26 _x41 _x34 _x42 _x40 _x29)
  have h9 : ¬ p true 3 6 := fun t => c661 h _x25 _x23 h8 t _x38 _x40
  have h10 : ¬ p true 0 6 := fun t => c725 h t _x25 _x40 _x38 h5 h8
  exact c20693 h _x42 h6 h7 h5 _x24 _x26 _x40 h10 _x29 h9
theorem c20990 (_x30 : ¬ p true 1 4) (_x22 : ¬ p true 0 1) (_x33 : p true 2 3) (_x35 : p true 2 5) (_x24 : p true 0 3) (_x42 : ¬ p true 5 6) (_x25 : p true 0 4) (_x40 : p true 4 5) (_x23 : p true 0 2) (_x38 : p true 3 5) (_x29 : ¬ p true 1 3) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c14705 h _x35 _x40 _x29 _x23 h0 _x33 _x22 _x38 _x42 t _x25 _x30)
  have h2 : ¬ p true 0 6 := fun t => c725 h t _x25 _x40 _x38 _x33 h1
  exact c14760 h _x40 _x23 h2 h0 _x38 h1 _x22 _x42 _x25 _x24 _x30 _x29
theorem c20991 (_x36 : p true 2 6) (_x28 : ¬ p true 1 2) (_x22 : ¬ p true 0 1) (_x41 : ¬ p true 4 6) (_x42 : ¬ p true 5 6) (_x25 : p true 0 4) (_x40 : p true 4 5) (_x23 : p true 0 2) (_x38 : p true 3 5) (_x29 : ¬ p true 1 3) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : ¬ p true 1 5 := fun t => c19482 h t
  have h3 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h5 : ¬ p false 2 3 := fun t => c18890 h h1 h4 t h3 h0
  have h6 : p true 2 3 := Classical.byContradiction (fun t => c12 h h5 t)
  have h7 : ¬ p true 3 6 := fun t => c661 h _x25 _x23 _x36 t _x38 _x40
  have h8 : ¬ p true 0 6 := fun t => c725 h t _x25 _x40 _x38 h6 _x36
  exact c1403 h _x22 _x28 _x29 h2 h8 h7 _x41 _x42
theorem c20992 (_x41 : ¬ p true 4 6) (_x35 : p true 2 5) (_x24 : p true 0 3) (_x18 : p false 3 6) (_x17 : ¬ p false 3 5) (_x6 : p false 0 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h2 : ¬ p true 1 5 := fun t => c19482 h t
  have h3 : ¬ p true 5 6 := fun t => c20987 h t _x18 _x17 _x6
  have h4 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h3)
  have h5 : ¬ p false 2 4 := fun t => c18891 h h0 _x18 h4 t h1
  have h6 : p true 2 4 := Classical.byContradiction (fun t => c13 h h5 t)
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c20924 h t _x6)
  have h8 : p false 2 6 := Classical.byContradiction (fun t => c20978 h t _x18 _x17 _x6)
  have h9 : ¬ p false 0 4 := fun t => c18964 h h1 h8 t _x6 h7
  have h10 : p true 0 4 := Classical.byContradiction (fun t => c4 h h9 t)
  have h11 : ¬ p false 4 5 := fun t => c18953 h h0 _x18 h1 h8 t
  have h12 : p true 4 5 := Classical.byContradiction (fun t => c19 h h11 t)
  have h13 : p true 0 2 := Classical.byContradiction (fun t => c20958 h t _x17 _x6)
  have h14 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h15 : ¬ p true 1 3 := fun t => c20933 h t _x6
  have h16 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h17 : ¬ p false 0 5 := fun t => c610 h _x6 t h0 h7 h1 h16
  have h18 : ¬ p false 2 3 := fun t => c18890 h h0 h16 t h4 h1
  have h19 : p true 0 5 := Classical.byContradiction (fun t => c5 h h17 t)
  have h20 : p true 2 3 := Classical.byContradiction (fun t => c12 h h18 t)
  have h21 : ¬ p true 0 1 := fun t => c20989 h t h19 _x41 _x24 h6 h3 h10 h12 h13 h14 h15
  have h22 : p true 1 4 := Classical.byContradiction (fun t => c20990 h t h21 h20 _x35 _x24 h3 h10 h12 h13 h14 h15)
  have h23 : ¬ p true 1 2 := fun t => c131 h h19 h10 h22 t h20 h14
  have h24 : ¬ p true 2 6 := fun t => c20991 h t h23 h21 _x41 h3 h10 h12 h13 h14 h15
  have h25 : p true 3 6 := Classical.byContradiction (fun t => c1402 h h21 h23 h15 h2 h24 t _x41 h3)
  have h26 : p true 0 6 := Classical.byContradiction (fun t => c1404 h h21 h23 h15 h2 t h24 _x41 h3)
  exact c723 h h26 h10 h12 _x35 h20 h25
theorem c20993 (_x30 : p true 1 4) (_x33 : p true 2 3) (_x27 : ¬ p true 0 6) (_x36 : ¬ p true 2 6) (_x39 : ¬ p true 3 6) (_x35 : p true 2 5) (_x24 : p true 0 3) (_x42 : ¬ p true 5 6) (_x40 : p true 4 5) (_x23 : p true 0 2) (_x38 : p true 3 5) (_x29 : ¬ p true 1 3) : False := by
  have h0 : ¬ p true 0 1 := fun t => c57 h _x23 t _x30 _x40 _x38 _x33
  exact c20418 h _x42 h0 _x24 _x35 _x27 _x36 _x38 _x30 _x29 _x23 _x39
theorem c20994 (_x33 : p true 2 3) (_x27 : ¬ p true 0 6) (_x36 : ¬ p true 2 6) (_x39 : ¬ p true 3 6) (_x35 : p true 2 5) (_x24 : p true 0 3) (_x42 : ¬ p true 5 6) (_x25 : p true 0 4) (_x40 : p true 4 5) (_x23 : p true 0 2) (_x38 : p true 3 5) (_x29 : ¬ p true 1 3) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : ¬ p true 1 4 := fun t => c20993 h t _x33 _x27 _x36 _x39 _x35 _x24 _x42 _x40 _x23 _x38 _x29
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c14705 h _x35 _x40 _x29 _x23 h0 _x33 t _x38 _x42 _x36 _x25 h1)
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c1390 h t _x29 h1 h0 _x27 _x36 _x39 _x42)
  exact c25 h _x25 h2 h3 _x33 _x38 _x40
theorem c20995 (_x35 : p true 2 5) (_x24 : p true 0 3) (_x18 : p false 3 6) (_x17 : ¬ p false 3 5) (_x6 : p false 0 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h2 : ¬ p true 5 6 := fun t => c20987 h t _x18 _x17 _x6
  have h3 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h2)
  have h4 : ¬ p false 2 4 := fun t => c18891 h h0 _x18 h3 t h1
  have h5 : p true 2 4 := Classical.byContradiction (fun t => c13 h h4 t)
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c20924 h t _x6)
  have h7 : p false 2 6 := Classical.byContradiction (fun t => c20978 h t _x18 _x17 _x6)
  have h8 : ¬ p false 0 4 := fun t => c18964 h h1 h7 t _x6 h6
  have h9 : p true 0 4 := Classical.byContradiction (fun t => c4 h h8 t)
  have h10 : ¬ p false 4 5 := fun t => c18953 h h0 _x18 h1 h7 t
  have h11 : p true 4 5 := Classical.byContradiction (fun t => c19 h h10 t)
  have h12 : p true 0 2 := Classical.byContradiction (fun t => c20958 h t _x17 _x6)
  have h13 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h14 : ¬ p true 1 3 := fun t => c20933 h t _x6
  have h15 : p true 4 6 := Classical.byContradiction (fun t => c20992 h t _x35 _x24 _x18 _x17 _x6)
  have h16 : ¬ p true 3 6 := fun t => c649 h h9 h12 _x35 h13 t h15
  have h17 : ¬ p true 2 6 := fun t => c665 h _x24 h12 t h15 h11 h13
  have h18 : ¬ p true 0 6 := fun t => c691 h t _x24 h13 _x35 h5 h15
  have h19 : ¬ p true 2 3 := fun t => c20994 h t h18 h17 h16 _x35 _x24 h2 h9 h11 h12 h13 h14
  have h20 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h19)
  have h21 : ¬ p false 1 4 := fun t => c836 h h0 t h1 h20 h7 h3
  have h22 : p true 1 4 := Classical.byContradiction (fun t => c9 h h21 t)
  have h23 : ¬ p true 0 1 := fun t => c49 h _x24 t h22 h5 _x35 h13
  exact c20418 h h2 h23 _x24 _x35 h18 h17 h13 h22 h14 h12 h16
theorem c20996 (_x3 : ¬ p false 0 3) (_x18 : p false 3 6) (_x17 : ¬ p false 3 5) (_x6 : p false 0 6) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : ¬ p true 1 5 := fun t => c19482 h t
  have h3 : ¬ p true 5 6 := fun t => c20987 h t _x18 _x17 _x6
  have h4 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h3)
  have h5 : ¬ p false 2 4 := fun t => c18891 h h1 _x18 h4 t h0
  have h6 : p true 2 4 := Classical.byContradiction (fun t => c13 h h5 t)
  have h7 : p false 2 6 := Classical.byContradiction (fun t => c20978 h t _x18 _x17 _x6)
  have h8 : ¬ p false 4 5 := fun t => c18953 h h1 _x18 h0 h7 t
  have h9 : p true 4 5 := Classical.byContradiction (fun t => c19 h h8 t)
  have h10 : p true 0 2 := Classical.byContradiction (fun t => c20958 h t _x17 _x6)
  have h11 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h12 : ¬ p true 1 3 := fun t => c20933 h t _x6
  have h13 : p false 1 3 := Classical.byContradiction (fun t => c20924 h t _x6)
  have h14 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h15 : ¬ p true 2 5 := fun t => c20995 h t h14 _x18 _x17 _x6
  have h16 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h15)
  have h17 : ¬ p false 0 5 := fun t => c18915 h _x18 _x6 h16 h13 t
  have h18 : ¬ p false 0 2 := fun t => c330 h _x6 t h16 h1 h13 _x18
  have h19 : ¬ p false 4 6 := fun t => c808 h h1 h13 h0 t h7 h16
  have h20 : ¬ p false 1 4 := fun t => c840 h h1 t h0 _x18 h7 h16
  have h21 : p true 0 5 := Classical.byContradiction (fun t => c5 h h17 t)
  have h22 : p true 4 6 := Classical.byContradiction (fun t => c20 h h19 t)
  have h23 : p true 1 4 := Classical.byContradiction (fun t => c9 h h20 t)
  have h24 : p false 0 1 := Classical.byContradiction (fun t => c1034 h t h18 _x3 h17 h20 h5 h8 h19)
  have h25 : ¬ p true 3 6 := fun t => c643 h h21 h10 h6 h22 t h11
  have h26 : ¬ p true 2 6 := fun t => c665 h h14 h10 t h22 h9 h11
  have h27 : ¬ p true 1 2 := fun t => c77 h h14 h10 t h23 h9 h11
  have h28 : ¬ p false 2 3 := fun t => c274 h _x6 h24 h13 t h16 h4
  have h29 : p true 2 3 := Classical.byContradiction (fun t => c12 h h28 t)
  have h30 : ¬ p true 0 6 := fun t => c735 h t h21 h11 h29 h6 h22
  have h31 : ¬ p true 0 1 := fun t => c47 h h21 t h23 h6 h29 h11
  exact c1405 h h31 h27 h12 h2 h30 h26 h25 h3
theorem c20997 (_x18 : p false 3 6) (_x17 : ¬ p false 3 5) (_x6 : p false 0 6) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : ¬ p true 1 5 := fun t => c19482 h t
  have h3 : p true 0 2 := Classical.byContradiction (fun t => c20958 h t _x17 _x6)
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h5 : ¬ p true 1 3 := fun t => c20933 h t _x6
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c20924 h t _x6)
  have h7 : p false 2 6 := Classical.byContradiction (fun t => c20978 h t _x18 _x17 _x6)
  have h8 : ¬ p false 0 4 := fun t => c18964 h h0 h7 t _x6 h6
  have h9 : p true 0 4 := Classical.byContradiction (fun t => c4 h h8 t)
  have h10 : ¬ p true 5 6 := fun t => c20987 h t _x18 _x17 _x6
  have h11 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h10)
  have h12 : ¬ p false 2 4 := fun t => c18891 h h1 _x18 h11 t h0
  have h13 : p true 2 4 := Classical.byContradiction (fun t => c13 h h12 t)
  have h14 : p false 0 3 := Classical.byContradiction (fun t => c20996 h t _x18 _x17 _x6)
  have h15 : ¬ p false 1 4 := fun t => c19032 h t h0 h14 _x6 h7
  have h16 : ¬ p false 0 5 := fun t => c18923 h h1 _x18 h14 t h7
  have h17 : ¬ p false 2 3 := fun t => c18977 h h1 h11 _x6 h14 t
  have h18 : ¬ p false 4 6 := fun t => c20971 h h11 t h14 _x17 _x6
  have h19 : p true 1 4 := Classical.byContradiction (fun t => c9 h h15 t)
  have h20 : p true 0 5 := Classical.byContradiction (fun t => c5 h h16 t)
  have h21 : p true 2 3 := Classical.byContradiction (fun t => c12 h h17 t)
  have h22 : p true 4 6 := Classical.byContradiction (fun t => c20 h h18 t)
  have h23 : ¬ p true 3 6 := fun t => c643 h h20 h3 h13 h22 t h4
  have h24 : ¬ p true 0 6 := fun t => c735 h t h20 h4 h21 h13 h22
  have h25 : ¬ p true 2 6 := fun t => c727 h h20 h9 h22 t h21 h4
  have h26 : ¬ p true 0 1 := fun t => c47 h h20 t h19 h13 h21 h4
  have h27 : ¬ p true 1 2 := fun t => c131 h h20 h9 h19 t h21 h4
  exact c1405 h h26 h27 h5 h2 h24 h25 h23 h10
theorem c20998 (_x30 : p true 1 4) (_x33 : p true 2 3) (_x41 : p true 4 6) (_x21 : p false 5 6) (_x17 : ¬ p false 3 5) (_x6 : p false 0 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c20924 h t _x6)
  have h3 : ¬ p false 3 6 := fun t => c20997 h t _x17 _x6
  have h4 : p true 3 6 := Classical.byContradiction (fun t => c18 h h3 t)
  have h5 : p true 0 2 := Classical.byContradiction (fun t => c20958 h t _x17 _x6)
  have h6 : ¬ p false 0 4 := fun t => c594 h _x6 t h1 h2 h0 _x21
  have h7 : p true 0 4 := Classical.byContradiction (fun t => c4 h h6 t)
  have h8 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h9 : ¬ p true 2 5 := fun t => c649 h h7 h5 t h8 h4 _x41
  have h10 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h9)
  have h11 : ¬ p false 4 6 := fun t => c18978 h t _x21 h2 h1 h10
  have h12 : ¬ p false 0 3 := fun t => c18974 h _x21 _x6 h10 h2 t
  have h13 : ¬ p true 0 1 := fun t => c177 h h5 t _x30 _x41 h4 _x33
  have h14 : ¬ p true 1 6 := fun t => c209 h h7 h5 _x33 h4 t _x30
  have h15 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h13)
  have h16 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h14)
  have h17 : ¬ p false 4 5 := fun t => c502 h _x6 h15 h2 h1 t _x21
  have h18 : ¬ p false 2 3 := fun t => c274 h _x6 h15 h2 t h10 _x21
  exact c17793 h h16 h18 h17 h12 _x21 h3 _x17 _x6 h11 h15 h10
theorem c20999 (_x1 : p false 0 1) (_x41 : p true 4 6) (_x21 : p false 5 6) (_x34 : p true 2 4) (_x17 : ¬ p false 3 5) (_x6 : p false 0 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c20924 h t _x6)
  have h3 : ¬ p false 3 6 := fun t => c20997 h t _x17 _x6
  have h4 : p true 3 6 := Classical.byContradiction (fun t => c18 h h3 t)
  have h5 : p true 0 2 := Classical.byContradiction (fun t => c20958 h t _x17 _x6)
  have h6 : ¬ p false 0 4 := fun t => c594 h _x6 t h1 h2 h0 _x21
  have h7 : p true 0 4 := Classical.byContradiction (fun t => c4 h h6 t)
  have h8 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h9 : ¬ p true 2 5 := fun t => c649 h h7 h5 t h8 h4 _x41
  have h10 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h9)
  have h11 : ¬ p false 4 6 := fun t => c18978 h t _x21 h2 h1 h10
  have h12 : ¬ p false 0 3 := fun t => c18974 h _x21 _x6 h10 h2 t
  have h13 : ¬ p true 0 5 := fun t => c643 h t h5 _x34 _x41 h4 h8
  have h14 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h13)
  have h15 : ¬ p false 4 5 := fun t => c502 h _x6 _x1 h2 h1 t _x21
  have h16 : p false 2 4 := Classical.byContradiction (fun t => c19823 h h11 t h15 h6 h10 _x21 h12 _x1 h2 _x6 _x17 h5 _x34 h4)
  exact c38 h h14 _x1 h2 h1 h16 h10
theorem c21000 (_x33 : p true 2 3) (_x41 : p true 4 6) (_x21 : p false 5 6) (_x34 : p true 2 4) (_x17 : ¬ p false 3 5) (_x6 : p false 0 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h2 : ¬ p false 0 1 := fun t => c20999 h t _x41 _x21 _x34 _x17 _x6
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h h2 t)
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c20924 h t _x6)
  have h5 : ¬ p false 3 6 := fun t => c20997 h t _x17 _x6
  have h6 : p true 3 6 := Classical.byContradiction (fun t => c18 h h5 t)
  have h7 : p true 0 2 := Classical.byContradiction (fun t => c20958 h t _x17 _x6)
  have h8 : ¬ p false 0 4 := fun t => c594 h _x6 t h1 h4 h0 _x21
  have h9 : p true 0 4 := Classical.byContradiction (fun t => c4 h h8 t)
  have h10 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h11 : ¬ p true 2 5 := fun t => c649 h h9 h7 t h10 h6 _x41
  have h12 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h11)
  have h13 : ¬ p false 0 3 := fun t => c18974 h _x21 _x6 h12 h4 t
  have h14 : p true 0 3 := Classical.byContradiction (fun t => c3 h h13 t)
  have h15 : ¬ p false 4 6 := fun t => c18978 h t _x21 h4 h1 h12
  have h16 : ¬ p true 0 5 := fun t => c643 h t h7 _x34 _x41 h6 h10
  have h17 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h16)
  have h18 : ¬ p true 1 4 := fun t => c20998 h t _x33 _x41 _x21 _x17 _x6
  have h19 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h18)
  have h20 : ¬ p true 1 6 := fun t => c187 h h14 h3 t _x41 _x34 _x33
  have h21 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h20)
  have h22 : ¬ p false 4 5 := fun t => c620 h _x6 h17 t h1 h4 h21
  have h23 : ¬ p false 2 3 := fun t => c376 h _x6 h17 h12 t h4 h21
  have h24 : ¬ p false 2 4 := fun t => c496 h _x6 h17 h12 t h19 h21
  exact c1618 h h13 h23 _x17 h5 h8 h24 h22 h15
theorem c21001 (_x41 : p true 4 6) (_x21 : p false 5 6) (_x34 : p true 2 4) (_x17 : ¬ p false 3 5) (_x6 : p false 0 6) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c20924 h t _x6)
  have h3 : ¬ p false 0 4 := fun t => c594 h _x6 t h0 h2 h1 _x21
  have h4 : p true 0 4 := Classical.byContradiction (fun t => c4 h h3 t)
  have h5 : ¬ p false 3 6 := fun t => c20997 h t _x17 _x6
  have h6 : p true 3 6 := Classical.byContradiction (fun t => c18 h h5 t)
  have h7 : p true 0 2 := Classical.byContradiction (fun t => c20958 h t _x17 _x6)
  have h8 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h9 : ¬ p true 2 5 := fun t => c649 h h4 h7 t h8 h6 _x41
  have h10 : ¬ p true 0 5 := fun t => c643 h t h7 _x34 _x41 h6 h8
  have h11 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h9)
  have h12 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h10)
  have h13 : ¬ p false 0 3 := fun t => c18974 h _x21 _x6 h11 h2 t
  have h14 : ¬ p false 4 6 := fun t => c18978 h t _x21 h2 h0 h11
  have h15 : ¬ p false 0 1 := fun t => c20999 h t _x41 _x21 _x34 _x17 _x6
  have h16 : ¬ p true 2 3 := fun t => c21000 h t _x41 _x21 _x34 _x17 _x6
  have h17 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h16)
  have h18 : ¬ p false 2 6 := fun t => c372 h _x6 h12 h1 h2 h17 t
  have h19 : ¬ p false 0 2 := fun t => c322 h _x6 t h17 h2 h1 _x21
  have h20 : ¬ p false 1 6 := fun t => c376 h _x6 h12 h11 h17 h2 t
  exact c1136 h h15 h19 h13 h3 h20 h18 h5 h14
theorem c21002 (_x42 : ¬ p true 5 6) (_x34 : p true 2 4) (_x17 : ¬ p false 3 5) (_x6 : p false 0 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h2 : ¬ p false 3 6 := fun t => c20997 h t _x17 _x6
  have h3 : p true 3 6 := Classical.byContradiction (fun t => c18 h h2 t)
  have h4 : p true 0 2 := Classical.byContradiction (fun t => c20958 h t _x17 _x6)
  have h5 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h6 : ¬ p true 1 3 := fun t => c20933 h t _x6
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c20924 h t _x6)
  have h8 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h9 : ¬ p false 0 4 := fun t => c594 h _x6 t h1 h7 h0 h8
  have h10 : p true 0 4 := Classical.byContradiction (fun t => c4 h h9 t)
  have h11 : ¬ p true 4 6 := fun t => c21001 h t h8 _x34 _x17 _x6
  have h12 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h11)
  have h13 : ¬ p false 0 5 := fun t => c610 h _x6 t h0 h7 h1 h12
  have h14 : ¬ p false 2 3 := fun t => c18890 h h0 h12 t h8 h1
  have h15 : ¬ p false 0 3 := fun t => c20971 h h8 h12 t _x17 _x6
  have h16 : ¬ p false 2 5 := fun t => c18978 h h12 h8 h7 h1 t
  have h17 : p true 0 5 := Classical.byContradiction (fun t => c5 h h13 t)
  have h18 : p true 2 3 := Classical.byContradiction (fun t => c12 h h14 t)
  have h19 : p true 0 3 := Classical.byContradiction (fun t => c3 h h15 t)
  have h20 : p true 2 5 := Classical.byContradiction (fun t => c14 h h16 t)
  have h21 : ¬ p true 2 6 := fun t => c713 h h17 h10 _x34 t h3 h5
  have h22 : ¬ p true 0 6 := fun t => c711 h t h10 _x34 h20 h5 h3
  have h23 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h21)
  have h24 : ¬ p false 4 5 := fun t => c18989 h h8 h1 t h23 h7
  have h25 : p true 4 5 := Classical.byContradiction (fun t => c19 h h24 t)
  have h26 : ¬ p true 0 1 := fun t => c20989 h t h17 h11 h19 _x34 _x42 h10 h25 h4 h5 h6
  have h27 : ¬ p true 1 4 := fun t => c20162 h h25 h9 h15 h23 _x17 h4 h26 h22 _x34 t h3
  exact c20990 h h27 h26 h18 h20 h19 _x42 h10 h25 h4 h5 h6
theorem c21003 (_x21 : p false 5 6) (_x20 : p false 4 6) (_x42 : p true 5 6) (_x34 : p true 2 4) (_x39 : p true 3 6) (_x6 : p false 0 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c20924 h t _x6)
  have h3 : ¬ p false 0 5 := fun t => c610 h _x6 t h0 h2 h1 _x20
  have h4 : p true 0 5 := Classical.byContradiction (fun t => c5 h h3 t)
  have h5 : ¬ p false 0 4 := fun t => c594 h _x6 t h1 h2 h0 _x21
  have h6 : ¬ p false 2 3 := fun t => c18890 h h0 _x20 t _x21 h1
  have h7 : p true 0 4 := Classical.byContradiction (fun t => c4 h h5 t)
  have h8 : p true 2 3 := Classical.byContradiction (fun t => c12 h h6 t)
  exact c709 h h4 h7 _x34 h8 _x39 _x42
theorem c21004 (_x25 : p true 0 4) (_x19 : p false 4 5) (_x26 : p true 0 5) (_x20 : p false 4 6) (_x42 : p true 5 6) (_x34 : p true 2 4) (_x39 : p true 3 6) (_x38 : p true 3 5) (_x8 : p false 1 3) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 2 3 := fun t => c709 h _x26 _x25 _x34 t _x39 _x42
  have h2 : ¬ p true 2 6 := fun t => c713 h _x26 _x25 _x34 t _x39 _x38
  have h3 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h1)
  have h4 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h2)
  exact c798 h h0 _x8 h3 h4 _x20 _x19
theorem c21005 (_x24 : p true 0 3) (_x41 : ¬ p true 4 6) (_x34 : p true 2 4) (_x17 : ¬ p false 3 5) (_x6 : p false 0 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h2 : ¬ p true 3 4 := fun t => c20878 h t
  have h3 : ¬ p true 1 5 := fun t => c19482 h t
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c20924 h t _x6)
  have h5 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h6 : ¬ p false 0 5 := fun t => c610 h _x6 t h0 h4 h1 h5
  have h7 : p true 0 5 := Classical.byContradiction (fun t => c5 h h6 t)
  have h8 : p true 5 6 := Classical.byContradiction (fun t => c21002 h t _x34 _x17 _x6)
  have h9 : ¬ p false 3 6 := fun t => c20997 h t _x17 _x6
  have h10 : p true 3 6 := Classical.byContradiction (fun t => c18 h h9 t)
  have h11 : p true 0 2 := Classical.byContradiction (fun t => c20958 h t _x17 _x6)
  have h12 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h13 : ¬ p true 1 3 := fun t => c20933 h t _x6
  have h14 : ¬ p true 4 5 := fun t => c641 h _x24 h11 _x34 t h8 h10
  have h15 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h14)
  have h16 : ¬ p true 0 4 := fun t => c21004 h t h15 h7 h5 h8 _x34 h10 h12 h4
  have h17 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h16)
  have h18 : p false 0 1 := Classical.byContradiction (fun t => c16879 h h16 t)
  have h19 : ¬ p false 2 6 := fun t => c18964 h h1 t h17 _x6 h4
  have h20 : ¬ p false 2 3 := fun t => c18963 h h5 h1 h18 t _x6
  have h21 : ¬ p false 2 5 := fun t => c18892 h h5 _x6 t h18 h15
  have h22 : p true 2 6 := Classical.byContradiction (fun t => c15 h h19 t)
  have h23 : p true 2 3 := Classical.byContradiction (fun t => c12 h h20 t)
  have h24 : p true 2 5 := Classical.byContradiction (fun t => c14 h h21 t)
  have h25 : ¬ p true 0 1 := fun t => c19709 h t _x24 h16 h8 h23 _x41 h14 h7 h12 h11 h13 h22 h10
  have h26 : p true 1 2 := Classical.byContradiction (fun t => c1308 h h25 t h13 h3 h16 h2 h14 _x41)
  have h27 : p true 1 6 := Classical.byContradiction (fun t => c1293 h h25 h13 h3 t h16 h2 h14 _x41)
  exact c367 h h7 _x24 h10 h27 h26 h24
theorem c21006 (_x4 : p false 0 4) (_x19 : ¬ p false 4 5) (_x13 : ¬ p false 2 4) (_x21 : ¬ p false 5 6) (_x20 : p false 4 6) (_x6 : p false 0 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c20924 h t _x6)
  have h3 : ¬ p false 0 2 := fun t => c18962 h _x20 _x6 h2 h1 t
  have h4 : ¬ p false 0 5 := fun t => c610 h _x6 t h0 h2 h1 _x20
  have h5 : p false 0 1 := Classical.byContradiction (fun t => c17144 h _x4 h2 t)
  have h6 : ¬ p false 2 6 := fun t => c18964 h h1 t _x4 _x6 h2
  exact c18103 h h4 _x20 _x21 h6 h5 _x13 h3 _x6 h1 _x19
theorem c21007 (_x41 : ¬ p true 4 6) (_x34 : p true 2 4) (_x17 : ¬ p false 3 5) (_x6 : p false 0 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 3 4 := fun t => c20878 h t
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h3 : p true 5 6 := Classical.byContradiction (fun t => c21002 h t _x34 _x17 _x6)
  have h4 : ¬ p false 3 6 := fun t => c20997 h t _x17 _x6
  have h5 : p true 3 6 := Classical.byContradiction (fun t => c18 h h4 t)
  have h6 : p true 0 2 := Classical.byContradiction (fun t => c20958 h t _x17 _x6)
  have h7 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h8 : ¬ p true 1 3 := fun t => c20933 h t _x6
  have h9 : p false 1 3 := Classical.byContradiction (fun t => c20924 h t _x6)
  have h10 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h11 : ¬ p false 0 5 := fun t => c610 h _x6 t h0 h9 h2 h10
  have h12 : p true 0 5 := Classical.byContradiction (fun t => c5 h h11 t)
  have h13 : ¬ p false 5 6 := fun t => c21003 h t h10 h3 _x34 h5 _x6
  have h14 : ¬ p true 0 3 := fun t => c21005 h t _x41 _x34 _x17 _x6
  have h15 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h14)
  have h16 : ¬ p false 2 4 := fun t => c18961 h h10 _x6 t h15 h9
  have h17 : ¬ p false 4 5 := fun t => c554 h _x6 h15 h9 h0 t h10
  have h18 : p true 4 5 := Classical.byContradiction (fun t => c19 h h17 t)
  have h19 : ¬ p true 0 6 := fun t => c639 h t h6 _x34 h18 h7 h5
  have h20 : ¬ p false 0 4 := fun t => c21006 h t h17 h16 h13 h10 _x6
  have h21 : p true 0 4 := Classical.byContradiction (fun t => c4 h h20 t)
  have h22 : ¬ p true 2 3 := fun t => c633 h h21 h6 t h5 h3 h18
  have h23 : ¬ p true 2 6 := fun t => c713 h h12 h21 _x34 t h5 h7
  have h24 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h22)
  have h25 : p true 1 6 := Classical.byContradiction (fun t => c1761 h h14 h8 h22 h1 h19 t h23 _x41)
  have h26 : ¬ p false 0 1 := fun t => c18963 h h10 h2 t h24 _x6
  have h27 : ¬ p true 0 1 := fun t => c429 h h6 t h25 h3 h18 _x34
  exact c1 h h26 h27
theorem c21008 (_x25 : p true 0 4) (_x34 : p true 2 4) (_x17 : ¬ p false 3 5) (_x6 : p false 0 6) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : ¬ p true 3 4 := fun t => c20878 h t
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h4 : p true 0 2 := Classical.byContradiction (fun t => c20958 h t _x17 _x6)
  have h5 : ¬ p false 3 6 := fun t => c20997 h t _x17 _x6
  have h6 : p true 3 6 := Classical.byContradiction (fun t => c18 h h5 t)
  have h7 : p true 4 6 := Classical.byContradiction (fun t => c21007 h t _x34 _x17 _x6)
  have h8 : ¬ p true 0 5 := fun t => c643 h t h4 _x34 h7 h6 h3
  have h9 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h8)
  have h10 : p true 5 6 := Classical.byContradiction (fun t => c21002 h t _x34 _x17 _x6)
  have h11 : ¬ p true 0 3 := fun t => c645 h t h4 _x34 h7 h10 h3
  have h12 : ¬ p true 1 3 := fun t => c20933 h t _x6
  have h13 : p false 1 3 := Classical.byContradiction (fun t => c20924 h t _x6)
  have h14 : ¬ p true 2 3 := fun t => c629 h _x25 h4 t h3 h10 h7
  have h15 : ¬ p true 2 5 := fun t => c649 h _x25 h4 t h3 h6 h7
  have h16 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h14)
  have h17 : p true 4 5 := Classical.byContradiction (fun t => c1711 h h11 h12 h14 h1 h8 h0 h15 t)
  have h18 : ¬ p false 2 6 := fun t => c372 h _x6 h9 h2 h13 h16 t
  have h19 : ¬ p true 2 6 := fun t => c661 h _x25 h4 t h6 h3 h17
  exact c15 h h18 h19
theorem c21009 (_x34 : p true 2 4) (_x17 : ¬ p false 3 5) (_x6 : p false 0 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h2 : ¬ p false 3 6 := fun t => c20997 h t _x17 _x6
  have h3 : p true 3 6 := Classical.byContradiction (fun t => c18 h h2 t)
  have h4 : p true 0 2 := Classical.byContradiction (fun t => c20958 h t _x17 _x6)
  have h5 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h6 : ¬ p true 1 3 := fun t => c20933 h t _x6
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c20924 h t _x6)
  have h8 : p true 5 6 := Classical.byContradiction (fun t => c21002 h t _x34 _x17 _x6)
  have h9 : p true 4 6 := Classical.byContradiction (fun t => c21007 h t _x34 _x17 _x6)
  have h10 : ¬ p true 0 3 := fun t => c645 h t h4 _x34 h9 h8 h5
  have h11 : ¬ p true 0 5 := fun t => c643 h t h4 _x34 h9 h3 h5
  have h12 : ¬ p false 5 6 := fun t => c21001 h h9 t _x34 _x17 _x6
  have h13 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h10)
  have h14 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h11)
  have h15 : ¬ p false 4 6 := fun t => c610 h _x6 h14 h0 h7 h1 t
  have h16 : ¬ p false 2 4 := fun t => c18922 h h0 h1 t h13 h14
  have h17 : ¬ p true 0 4 := fun t => c21008 h t _x34 _x17 _x6
  have h18 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h17)
  have h19 : ¬ p false 0 2 := fun t => c17407 h h17 h13 t
  have h20 : ¬ p false 2 3 := fun t => c18927 h h0 h1 t h14 h18
  have h21 : ¬ p false 2 5 := fun t => c19000 h h1 h14 h18 t h7
  have h22 : p true 2 3 := Classical.byContradiction (fun t => c12 h h20 t)
  have h23 : p false 1 6 := Classical.byContradiction (fun t => c1567 h h19 h20 h16 h21 t h2 h15 h12)
  have h24 : p true 2 5 := Classical.byContradiction (fun t => c14 h h21 t)
  have h25 : ¬ p false 4 5 := fun t => c620 h _x6 h14 t h1 h7 h23
  have h26 : ¬ p true 4 5 := fun t => c3025 h h6 h10 h18 h5 h8 _x34 h3 h9 t h1 h24 h22
  exact c19 h h25 h26
theorem c21010 (_x5 : p false 0 5) (_x4 : p false 0 4) (_x41 : p true 4 6) (_x42 : p true 5 6) (_x17 : ¬ p false 3 5) (_x6 : p false 0 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h2 : ¬ p true 3 4 := fun t => c20878 h t
  have h3 : ¬ p true 1 5 := fun t => c19482 h t
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c20924 h t _x6)
  have h5 : ¬ p false 2 6 := fun t => c18964 h h1 t _x4 _x6 h4
  have h6 : p true 2 6 := Classical.byContradiction (fun t => c15 h h5 t)
  have h7 : ¬ p true 2 4 := fun t => c21009 h t _x17 _x6
  have h8 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h7)
  have h9 : p true 0 2 := Classical.byContradiction (fun t => c20958 h t _x17 _x6)
  have h10 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h11 : ¬ p true 1 3 := fun t => c20933 h t _x6
  have h12 : ¬ p false 0 3 := fun t => c18922 h h0 h1 h8 t _x5
  have h13 : ¬ p false 2 3 := fun t => c136 h _x5 _x4 h8 t h4 h0
  have h14 : ¬ p false 2 5 := fun t => c19000 h h1 _x5 _x4 t h4
  have h15 : p true 0 3 := Classical.byContradiction (fun t => c3 h h12 t)
  have h16 : p true 2 3 := Classical.byContradiction (fun t => c12 h h13 t)
  have h17 : p true 2 5 := Classical.byContradiction (fun t => c14 h h14 t)
  have h18 : ¬ p true 4 5 := fun t => c665 h h15 h9 h6 _x41 t h10
  have h19 : ¬ p true 0 4 := fun t => c629 h t h9 h16 h10 _x42 _x41
  have h20 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h18)
  have h21 : ¬ p false 1 6 := fun t => c620 h _x6 _x5 h20 h1 h4 t
  have h22 : p true 1 6 := Classical.byContradiction (fun t => c11 h h21 t)
  have h23 : ¬ p true 0 1 := fun t => c301 h h15 t h22 h6 h17 h10
  have h24 : ¬ p true 1 2 := fun t => c321 h h15 h9 t h22 _x42 h10
  exact c1311 h h23 h24 h11 h3 h19 h7 h2 h18
theorem c21011 (_x32 : p true 1 6) (_x35 : p true 2 5) (_x24 : p true 0 3) (_x40 : ¬ p true 4 5) (_x25 : ¬ p true 0 4) (_x36 : p true 2 6) (_x42 : p true 5 6) (_x34 : ¬ p true 2 4) (_x23 : p true 0 2) (_x38 : p true 3 5) (_x29 : ¬ p true 1 3) : False := by
  have h0 : ¬ p true 3 4 := fun t => c20878 h t
  have h1 : ¬ p true 1 5 := fun t => c19482 h t
  have h2 : ¬ p true 0 1 := fun t => c301 h _x24 t _x32 _x36 _x35 _x38
  have h3 : ¬ p true 1 2 := fun t => c321 h _x24 _x23 t _x32 _x42 _x38
  exact c1311 h h2 h3 _x29 h1 _x25 _x34 h0 _x40
theorem c21012 (_x32 : ¬ p true 1 6) (_x24 : p true 0 3) (_x40 : ¬ p true 4 5) (_x25 : ¬ p true 0 4) (_x36 : p true 2 6) (_x42 : p true 5 6) (_x34 : ¬ p true 2 4) (_x38 : p true 3 5) (_x29 : ¬ p true 1 3) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : ¬ p true 3 4 := fun t => c20878 h t
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c1291 h t _x29 h0 _x32 _x25 _x34 h1 _x40)
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1296 h t _x29 h0 _x32 _x25 _x34 h1 _x40)
  exact c273 h _x24 h3 h2 _x36 _x42 _x38
theorem c21013 (_x24 : p true 0 3) (_x40 : ¬ p true 4 5) (_x25 : ¬ p true 0 4) (_x33 : p true 2 3) (_x36 : p true 2 6) (_x42 : p true 5 6) (_x34 : ¬ p true 2 4) (_x23 : p true 0 2) (_x38 : p true 3 5) (_x29 : ¬ p true 1 3) : False := by
  have h0 : ¬ p true 3 4 := fun t => c20878 h t
  have h1 : ¬ p true 1 5 := fun t => c19482 h t
  have h2 : p true 1 6 := Classical.byContradiction (fun t => c21012 h t _x24 _x40 _x25 _x36 _x42 _x34 _x38 _x29)
  have h3 : ¬ p true 0 1 := fun t => c309 h _x23 t h2 _x42 _x38 _x33
  have h4 : ¬ p true 1 2 := fun t => c321 h _x24 _x23 t h2 _x42 _x38
  exact c1311 h h3 h4 _x29 h1 _x25 _x34 h0 _x40
theorem c21014 (_x33 : p true 2 3) (_x4 : p false 0 4) (_x41 : p true 4 6) (_x42 : p true 5 6) (_x17 : ¬ p false 3 5) (_x6 : p false 0 6) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : ¬ p true 3 4 := fun t => c20878 h t
  have h3 : ¬ p true 1 5 := fun t => c19482 h t
  have h4 : ¬ p false 0 5 := fun t => c21010 h t _x4 _x41 _x42 _x17 _x6
  have h5 : p true 0 5 := Classical.byContradiction (fun t => c5 h h4 t)
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c20924 h t _x6)
  have h7 : ¬ p false 2 6 := fun t => c18964 h h0 t _x4 _x6 h6
  have h8 : p true 2 6 := Classical.byContradiction (fun t => c15 h h7 t)
  have h9 : ¬ p true 2 4 := fun t => c21009 h t _x17 _x6
  have h10 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h9)
  have h11 : ¬ p false 3 6 := fun t => c20997 h t _x17 _x6
  have h12 : p true 3 6 := Classical.byContradiction (fun t => c18 h h11 t)
  have h13 : p true 0 2 := Classical.byContradiction (fun t => c20958 h t _x17 _x6)
  have h14 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h15 : ¬ p true 1 3 := fun t => c20933 h t _x6
  have h16 : ¬ p true 0 4 := fun t => c629 h t h13 _x33 h14 _x42 _x41
  have h17 : ¬ p true 4 5 := fun t => c631 h h5 h13 _x33 h12 _x41 t
  have h18 : ¬ p true 0 3 := fun t => c21013 h t h17 h16 _x33 h8 _x42 h9 h13 h14 h15
  have h19 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h18)
  have h20 : ¬ p false 1 6 := fun t => c16335 h h10 h19 _x41 _x6 t h1 h6 h8 _x4
  have h21 : ¬ p false 2 5 := fun t => c112 h _x4 h19 h6 h1 t h10
  have h22 : p true 1 6 := Classical.byContradiction (fun t => c11 h h20 t)
  have h23 : p true 2 5 := Classical.byContradiction (fun t => c14 h h21 t)
  have h24 : ¬ p true 0 1 := fun t => c12101 h h23 h18 h16 h17 h8 h22 h5 _x33 t _x41 h15
  have h25 : ¬ p true 1 2 := fun t => c319 h h5 h13 t h22 h12 h14
  exact c1311 h h24 h25 h15 h3 h16 h9 h2 h17
theorem c21015 (_x4 : p false 0 4) (_x41 : p true 4 6) (_x42 : p true 5 6) (_x17 : ¬ p false 3 5) (_x6 : p false 0 6) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : ¬ p true 3 4 := fun t => c20878 h t
  have h3 : ¬ p true 1 5 := fun t => c19482 h t
  have h4 : ¬ p true 2 4 := fun t => c21009 h t _x17 _x6
  have h5 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h4)
  have h6 : ¬ p false 3 6 := fun t => c20997 h t _x17 _x6
  have h7 : p true 3 6 := Classical.byContradiction (fun t => c18 h h6 t)
  have h8 : p true 0 2 := Classical.byContradiction (fun t => c20958 h t _x17 _x6)
  have h9 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h10 : ¬ p true 1 3 := fun t => c20933 h t _x6
  have h11 : p false 1 3 := Classical.byContradiction (fun t => c20924 h t _x6)
  have h12 : p false 0 1 := Classical.byContradiction (fun t => c17144 h _x4 h11 t)
  have h13 : ¬ p false 2 6 := fun t => c18964 h h0 t _x4 _x6 h11
  have h14 : p true 2 6 := Classical.byContradiction (fun t => c15 h h13 t)
  have h15 : ¬ p false 0 5 := fun t => c21010 h t _x4 _x41 _x42 _x17 _x6
  have h16 : p true 0 5 := Classical.byContradiction (fun t => c5 h h15 t)
  have h17 : ¬ p true 2 3 := fun t => c21014 h t _x4 _x41 _x42 _x17 _x6
  have h18 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h17)
  have h19 : ¬ p false 1 6 := fun t => c18959 h h0 _x4 h18 t _x6
  have h20 : ¬ p false 2 5 := fun t => c58 h _x4 h12 h1 t h18 h0
  have h21 : ¬ p false 4 6 := fun t => c154 h _x6 h12 h11 h18 h5 t
  have h22 : ¬ p true 1 2 := fun t => c12657 h h16 h9 h7 h18 _x4 h8 _x41 t h11 _x6
  have h23 : p true 1 6 := Classical.byContradiction (fun t => c11 h h19 t)
  have h24 : p false 4 5 := Classical.byContradiction (fun t => c1867 h h15 h20 _x17 t h19 h13 h6 h21)
  have h25 : p true 2 5 := Classical.byContradiction (fun t => c14 h h20 t)
  have h26 : ¬ p true 0 1 := fun t => c305 h h8 t h23 h7 h9 h25
  have h27 : ¬ p false 0 3 := fun t => c19012 h h1 t h18 _x4 h24
  have h28 : ¬ p true 0 4 := fun t => c649 h t h8 h25 h9 h7 _x41
  have h29 : p true 4 5 := Classical.byContradiction (fun t => c1311 h h26 h22 h10 h3 h28 h4 h2 t)
  have h30 : p true 0 3 := Classical.byContradiction (fun t => c3 h h27 t)
  exact c665 h h30 h8 h14 _x41 h29 h9
theorem c21016 (_x40 : p true 4 5) (_x41 : p true 4 6) (_x42 : p true 5 6) (_x17 : ¬ p false 3 5) (_x6 : p false 0 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h2 : ¬ p true 1 5 := fun t => c19482 h t
  have h3 : ¬ p false 3 6 := fun t => c20997 h t _x17 _x6
  have h4 : p true 3 6 := Classical.byContradiction (fun t => c18 h h3 t)
  have h5 : p true 0 2 := Classical.byContradiction (fun t => c20958 h t _x17 _x6)
  have h6 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h7 : ¬ p false 0 4 := fun t => c21015 h t _x41 _x42 _x17 _x6
  have h8 : p true 0 4 := Classical.byContradiction (fun t => c4 h h7 t)
  have h9 : ¬ p true 2 5 := fun t => c649 h h8 h5 t h6 h4 _x41
  have h10 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h9)
  have h11 : ¬ p true 2 3 := fun t => c629 h h8 h5 t h6 _x42 _x41
  have h12 : ¬ p true 2 4 := fun t => c21009 h t _x17 _x6
  have h13 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h12)
  have h14 : ¬ p true 1 3 := fun t => c20933 h t _x6
  have h15 : p false 1 3 := Classical.byContradiction (fun t => c20924 h t _x6)
  have h16 : ¬ p true 2 6 := fun t => c661 h h8 h5 t h4 h6 _x40
  have h17 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h16)
  have h18 : ¬ p false 0 3 := fun t => c350 h _x6 t h15 h0 h10 h17
  have h19 : ¬ p false 0 1 := fun t => c158 h _x6 t h15 h1 h13 h17
  have h20 : p true 0 3 := Classical.byContradiction (fun t => c3 h h18 t)
  have h21 : p true 0 1 := Classical.byContradiction (fun t => c1 h h19 t)
  have h22 : ¬ p true 1 4 := fun t => c525 h h20 h21 t _x41 _x42 h6
  have h23 : ¬ p true 1 6 := fun t => c541 h h8 h21 t h4 h6 _x40
  exact c1187 h h14 h22 h2 h23 h11 h12 h9 h16
theorem c21017 (_x15 : p false 2 6) (_x19 : p false 4 5) (_x14 : p false 2 5) (_x12 : p false 2 3) (_x4 : ¬ p false 0 4) (_x13 : p false 2 4) (_x6 : p false 0 6) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c20924 h t _x6)
  have h3 : ¬ p false 4 6 := fun t => c808 h h1 h2 h0 t _x15 _x14
  have h4 : ¬ p false 0 3 := fun t => c350 h _x6 t h2 h1 _x14 _x15
  have h5 : ¬ p false 0 5 := fun t => c372 h _x6 t h1 h2 _x12 _x15
  have h6 : ¬ p false 0 1 := fun t => c158 h _x6 t h2 h0 _x13 _x15
  have h7 : p false 1 6 := Classical.byContradiction (fun t => c12252 h _x13 t _x19 _x4 h0 h5 h4 _x15 h1 h6 h3 h2)
  exact c860 h h7 h1 _x19 h0 _x12 _x15
theorem c21018 (_x11 : p false 1 6) (_x9 : p false 1 4) (_x1 : ¬ p false 0 1) (_x3 : ¬ p false 0 3) (_x15 : ¬ p false 2 6) (_x19 : p false 4 5) (_x14 : p false 2 5) (_x12 : p false 2 3) (_x4 : ¬ p false 0 4) (_x6 : p false 0 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c20924 h t _x6)
  have h3 : ¬ p false 0 5 := fun t => c620 h _x6 t _x19 h1 h2 _x11
  have h4 : ¬ p false 4 6 := fun t => c850 h _x11 h0 _x14 _x12 h1 t
  exact c12300 h _x12 _x9 _x3 _x11 _x4 _x15 h1 _x14 _x19 h3 _x1 h4
theorem c21019 (_x5 : ¬ p false 0 5) (_x11 : ¬ p false 1 6) (_x1 : ¬ p false 0 1) (_x3 : ¬ p false 0 3) (_x15 : ¬ p false 2 6) (_x12 : p false 2 3) (_x4 : ¬ p false 0 4) (_x18 : ¬ p false 3 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h2 : p false 5 6 := Classical.byContradiction (fun t => c1120 h _x1 _x3 _x4 _x5 _x11 _x15 _x18 t)
  have h3 : p false 4 6 := Classical.byContradiction (fun t => c1121 h _x1 _x3 _x4 _x5 _x11 _x15 _x18 t)
  exact c18890 h h0 h3 _x12 h2 h1
theorem c21020 (_x1 : ¬ p false 0 1) (_x3 : ¬ p false 0 3) (_x24 : p true 0 3) (_x41 : p true 4 6) (_x42 : p true 5 6) (_x17 : ¬ p false 3 5) (_x6 : p false 0 6) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : ¬ p true 2 4 := fun t => c21009 h t _x17 _x6
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h2)
  have h4 : ¬ p false 0 4 := fun t => c21015 h t _x41 _x42 _x17 _x6
  have h5 : p true 0 2 := Classical.byContradiction (fun t => c20958 h t _x17 _x6)
  have h6 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h7 : p true 0 4 := Classical.byContradiction (fun t => c4 h h4 t)
  have h8 : ¬ p true 2 3 := fun t => c629 h h7 h5 t h6 _x42 _x41
  have h9 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h8)
  have h10 : ¬ p false 3 6 := fun t => c20997 h t _x17 _x6
  have h11 : p true 3 6 := Classical.byContradiction (fun t => c18 h h10 t)
  have h12 : ¬ p true 2 5 := fun t => c649 h h7 h5 t h6 h11 _x41
  have h13 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h12)
  have h14 : ¬ p true 4 5 := fun t => c21016 h t _x41 _x42 _x17 _x6
  have h15 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h14)
  have h16 : ¬ p false 2 6 := fun t => c21017 h t h15 h13 h9 h4 h3 _x6
  have h17 : p false 1 3 := Classical.byContradiction (fun t => c20924 h t _x6)
  have h18 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h19 : ¬ p true 1 4 := fun t => c525 h _x24 h18 t _x41 _x42 h6
  have h20 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h19)
  have h21 : ¬ p false 1 6 := fun t => c21018 h t h20 _x1 _x3 h16 h15 h13 h9 h4 _x6
  have h22 : p false 0 5 := Classical.byContradiction (fun t => c21019 h t h21 _x1 _x3 h16 h9 h4 h10)
  have h23 : ¬ p false 4 6 := fun t => c610 h _x6 h22 h1 h17 h0 t
  have h24 : ¬ p false 0 2 := fun t => c94 h h22 t h3 h0 h17 h1
  exact c20907 h h13 h16 h9 h21 h23 h10 h20 h24 h22
theorem c21021 (_x1 : p false 0 1) (_x41 : p true 4 6) (_x42 : p true 5 6) (_x17 : ¬ p false 3 5) (_x6 : p false 0 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h2 : ¬ p true 2 4 := fun t => c21009 h t _x17 _x6
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h2)
  have h4 : ¬ p false 0 4 := fun t => c21015 h t _x41 _x42 _x17 _x6
  have h5 : p true 0 2 := Classical.byContradiction (fun t => c20958 h t _x17 _x6)
  have h6 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h7 : p true 0 4 := Classical.byContradiction (fun t => c4 h h4 t)
  have h8 : ¬ p true 2 3 := fun t => c629 h h7 h5 t h6 _x42 _x41
  have h9 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h8)
  have h10 : ¬ p false 3 6 := fun t => c20997 h t _x17 _x6
  have h11 : p true 3 6 := Classical.byContradiction (fun t => c18 h h10 t)
  have h12 : ¬ p true 2 5 := fun t => c649 h h7 h5 t h6 h11 _x41
  have h13 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h12)
  have h14 : ¬ p true 4 5 := fun t => c21016 h t _x41 _x42 _x17 _x6
  have h15 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h14)
  have h16 : ¬ p false 2 6 := fun t => c21017 h t h15 h13 h9 h4 h3 _x6
  have h17 : p false 1 3 := Classical.byContradiction (fun t => c20924 h t _x6)
  have h18 : ¬ p false 5 6 := fun t => c502 h _x6 _x1 h17 h1 h15 t
  have h19 : ¬ p false 4 6 := fun t => c154 h _x6 _x1 h17 h9 h3 t
  have h20 : ¬ p false 0 5 := fun t => c3881 h h17 h3 h11 h9 h6 _x41 _x42 h13 t _x1
  exact c14249 h _x1 h15 h13 h19 h3 h4 h20 h18 h0 h16 h1 h17
theorem c21022 (_x3 : p false 0 3) (_x1 : ¬ p false 0 1) (_x15 : ¬ p false 2 6) (_x19 : p false 4 5) (_x12 : p false 2 3) (_x4 : ¬ p false 0 4) (_x13 : p false 2 4) (_x6 : p false 0 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c20924 h t _x6)
  have h3 : ¬ p false 5 6 := fun t => c18977 h h0 t _x6 _x3 _x12
  have h4 : ¬ p false 0 5 := fun t => c18922 h h0 h1 _x13 _x3 t
  have h5 : ¬ p false 4 6 := fun t => c18670 h t _x1 h2 _x15 _x3 _x13
  have h6 : ¬ p false 1 6 := fun t => c18960 h h1 _x6 _x3 _x13 t
  have h7 : ¬ p false 0 2 := fun t => c18952 h h0 h1 _x19 t _x3
  exact c1124 h _x1 h7 _x4 h4 h6 _x15 h5 h3
theorem c21023 (_x41 : p true 4 6) (_x42 : p true 5 6) (_x17 : ¬ p false 3 5) (_x6 : p false 0 6) : False := by
  have h0 : ¬ p true 2 4 := fun t => c21009 h t _x17 _x6
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h0)
  have h2 : ¬ p false 3 6 := fun t => c20997 h t _x17 _x6
  have h3 : p true 3 6 := Classical.byContradiction (fun t => c18 h h2 t)
  have h4 : p true 0 2 := Classical.byContradiction (fun t => c20958 h t _x17 _x6)
  have h5 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h6 : ¬ p false 0 4 := fun t => c21015 h t _x41 _x42 _x17 _x6
  have h7 : p true 0 4 := Classical.byContradiction (fun t => c4 h h6 t)
  have h8 : ¬ p true 2 3 := fun t => c629 h h7 h4 t h5 _x42 _x41
  have h9 : ¬ p true 2 5 := fun t => c649 h h7 h4 t h5 h3 _x41
  have h10 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h8)
  have h11 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h9)
  have h12 : ¬ p true 4 5 := fun t => c21016 h t _x41 _x42 _x17 _x6
  have h13 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h12)
  have h14 : ¬ p false 2 6 := fun t => c21017 h t h13 h11 h10 h6 h1 _x6
  have h15 : ¬ p false 0 1 := fun t => c21021 h t _x41 _x42 _x17 _x6
  have h16 : ¬ p false 0 3 := fun t => c21022 h t h15 h14 h13 h10 h6 h1 _x6
  have h17 : p true 0 3 := Classical.byContradiction (fun t => c3 h h16 t)
  exact c21020 h h15 h16 h17 _x41 _x42 _x17 _x6
theorem c21024 (_x14 : p false 2 5) (_x20 : p false 4 6) (_x17 : ¬ p false 3 5) (_x6 : p false 0 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c20924 h t _x6)
  have h3 : ¬ p true 2 4 := fun t => c21009 h t _x17 _x6
  have h4 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h3)
  have h5 : ¬ p false 0 3 := fun t => c18961 h _x20 _x6 h4 t h2
  have h6 : ¬ p false 0 2 := fun t => c18962 h _x20 _x6 h2 h1 t
  have h7 : ¬ p false 0 5 := fun t => c610 h _x6 t h0 h2 h1 _x20
  have h8 : ¬ p false 3 6 := fun t => c20997 h t _x17 _x6
  have h9 : p true 3 6 := Classical.byContradiction (fun t => c18 h h8 t)
  have h10 : p true 0 2 := Classical.byContradiction (fun t => c20958 h t _x17 _x6)
  have h11 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h12 : ¬ p false 0 1 := fun t => c406 h _x6 t h0 _x14 h4 _x20
  have h13 : ¬ p false 5 6 := fun t => c18978 h _x20 t h2 h1 _x14
  have h14 : ¬ p false 2 6 := fun t => c808 h h0 h2 h1 _x20 t _x14
  have h15 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t h12)
  have h16 : p true 2 6 := Classical.byContradiction (fun t => c15 h h14 t)
  have h17 : p true 4 5 := Classical.byContradiction (fun t => c17022 h h13 h7 h6 h1 h8 h5 t _x14 h14 h2 h12)
  exact c661 h h15 h10 h16 h9 h11 h17
theorem c21025 (_x1 : ¬ p false 0 1) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x24 : p true 0 3) (_x26 : p true 0 5) (_x41 : ¬ p true 4 6) (_x34 : ¬ p true 2 4) (_x39 : p true 3 6) (_x38 : p true 3 5) (_x29 : ¬ p true 1 3) : False := by
  have h0 : ¬ p true 3 4 := fun t => c20878 h t
  have h1 : ¬ p true 1 5 := fun t => c19482 h t
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h4 : ¬ p true 1 6 := fun t => c301 h _x24 h2 t _x36 _x35 _x38
  have h5 : ¬ p true 1 2 := fun t => c271 h _x26 h2 t _x36 _x39 _x38
  have h6 : ¬ p true 4 5 := fun t => c701 h h3 _x24 _x39 _x36 _x35 t
  exact c1287 h h5 _x29 h1 h4 _x34 h0 h6 _x41
theorem c21026 (_x22 : p true 0 1) (_x40 : ¬ p true 4 5) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x24 : p true 0 3) (_x26 : p true 0 5) (_x41 : ¬ p true 4 6) (_x34 : ¬ p true 2 4) (_x39 : p true 3 6) (_x38 : p true 3 5) (_x29 : ¬ p true 1 3) : False := by
  have h0 : ¬ p true 3 4 := fun t => c20878 h t
  have h1 : ¬ p true 1 5 := fun t => c19482 h t
  have h2 : ¬ p true 1 6 := fun t => c301 h _x24 _x22 t _x36 _x35 _x38
  have h3 : ¬ p true 1 2 := fun t => c271 h _x26 _x22 t _x36 _x39 _x38
  exact c1287 h h3 _x29 h1 h2 _x34 h0 _x40 _x41
theorem c21027 (_x40 : ¬ p true 4 5) (_x36 : p true 2 6) (_x42 : p true 5 6) (_x17 : ¬ p false 3 5) (_x6 : p false 0 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h2 : ¬ p true 3 4 := fun t => c20878 h t
  have h3 : ¬ p true 1 5 := fun t => c19482 h t
  have h4 : ¬ p true 2 4 := fun t => c21009 h t _x17 _x6
  have h5 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h4)
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c20924 h t _x6)
  have h7 : ¬ p true 4 6 := fun t => c21023 h t _x42 _x17 _x6
  have h8 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h7)
  have h9 : ¬ p true 1 3 := fun t => c20933 h t _x6
  have h10 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h11 : ¬ p false 3 6 := fun t => c20997 h t _x17 _x6
  have h12 : p true 3 6 := Classical.byContradiction (fun t => c18 h h11 t)
  have h13 : ¬ p false 0 5 := fun t => c610 h _x6 t h0 h6 h1 h8
  have h14 : p true 0 5 := Classical.byContradiction (fun t => c5 h h13 t)
  have h15 : ¬ p false 0 3 := fun t => c18961 h h8 _x6 h5 t h6
  have h16 : p true 0 3 := Classical.byContradiction (fun t => c3 h h15 t)
  have h17 : ¬ p false 2 5 := fun t => c21024 h t h8 _x17 _x6
  have h18 : p true 2 5 := Classical.byContradiction (fun t => c14 h h17 t)
  have h19 : p false 0 1 := Classical.byContradiction (fun t => c21025 h t _x36 h18 h16 h14 h7 h4 h12 h10 h9)
  have h20 : ¬ p false 2 3 := fun t => c154 h _x6 h19 h6 t h5 h8
  have h21 : p true 2 3 := Classical.byContradiction (fun t => c12 h h20 t)
  have h22 : p true 0 2 := Classical.byContradiction (fun t => c20958 h t _x17 _x6)
  have h23 : p true 0 4 := Classical.byContradiction (fun t => c21013 h h16 _x40 t h21 _x36 _x42 h4 h22 h10 h9)
  have h24 : ¬ p true 0 1 := fun t => c21026 h t _x40 _x36 h18 h16 h14 h7 h4 h12 h10 h9
  have h25 : p true 1 2 := Classical.byContradiction (fun t => c1307 h h24 t h9 h3 h4 h2 _x40 h7)
  have h26 : p true 1 6 := Classical.byContradiction (fun t => c13440 h h23 h3 h24 h12 h16 h10 _x42 h19 t _x36 h22 h8 _x6 h2 h9)
  exact c367 h h14 h16 h12 h26 h25 h18
theorem c21028 (_x22 : ¬ p true 0 1) (_x25 : ¬ p true 0 4) (_x35 : p true 2 5) (_x24 : p true 0 3) (_x26 : p true 0 5) (_x41 : ¬ p true 4 6) (_x34 : ¬ p true 2 4) (_x39 : p true 3 6) (_x29 : ¬ p true 1 3) : False := by
  have h0 : ¬ p true 3 4 := fun t => c20878 h t
  have h1 : ¬ p true 1 5 := fun t => c19482 h t
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c1310 h _x22 t _x29 h1 _x25 _x34 h0 _x41)
  have h3 : p true 1 6 := Classical.byContradiction (fun t => c1295 h _x22 _x29 h1 t _x25 _x34 h0 _x41)
  exact c367 h _x26 _x24 _x39 h3 h2 _x35
theorem c21029 (_x36 : p true 2 6) (_x42 : p true 5 6) (_x17 : ¬ p false 3 5) (_x6 : p false 0 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h2 : ¬ p true 3 4 := fun t => c20878 h t
  have h3 : ¬ p true 1 5 := fun t => c19482 h t
  have h4 : ¬ p true 4 6 := fun t => c21023 h t _x42 _x17 _x6
  have h5 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h4)
  have h6 : ¬ p false 2 5 := fun t => c21024 h t h5 _x17 _x6
  have h7 : p true 2 5 := Classical.byContradiction (fun t => c14 h h6 t)
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c20924 h t _x6)
  have h9 : ¬ p true 2 4 := fun t => c21009 h t _x17 _x6
  have h10 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h9)
  have h11 : ¬ p false 0 3 := fun t => c18961 h h5 _x6 h10 t h8
  have h12 : p true 0 3 := Classical.byContradiction (fun t => c3 h h11 t)
  have h13 : ¬ p false 0 5 := fun t => c610 h _x6 t h0 h8 h1 h5
  have h14 : p true 0 5 := Classical.byContradiction (fun t => c5 h h13 t)
  have h15 : ¬ p false 3 6 := fun t => c20997 h t _x17 _x6
  have h16 : p true 3 6 := Classical.byContradiction (fun t => c18 h h15 t)
  have h17 : p true 0 2 := Classical.byContradiction (fun t => c20958 h t _x17 _x6)
  have h18 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h19 : ¬ p true 1 3 := fun t => c20933 h t _x6
  have h20 : p false 0 1 := Classical.byContradiction (fun t => c21025 h t _x36 h7 h12 h14 h4 h9 h16 h18 h19)
  have h21 : ¬ p false 2 3 := fun t => c154 h _x6 h20 h8 t h10 h5
  have h22 : p true 2 3 := Classical.byContradiction (fun t => c12 h h21 t)
  have h23 : p true 4 5 := Classical.byContradiction (fun t => c21027 h t _x36 _x42 _x17 _x6)
  have h24 : ¬ p true 0 4 := fun t => c633 h t h17 h22 h16 _x42 h23
  have h25 : p true 0 1 := Classical.byContradiction (fun t => c21028 h t h24 h7 h12 h14 h4 h9 h16 h19)
  have h26 : ¬ p true 1 2 := fun t => c271 h h14 h25 t _x36 h16 h18
  exact c16432 h h4 h9 h3 h2 h26 h16 h18 h14 h12 h19 h7 h24 h25
theorem c21030 (_x42 : p true 5 6) (_x17 : ¬ p false 3 5) (_x6 : p false 0 6) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : ¬ p true 3 4 := fun t => c20878 h t
  have h3 : ¬ p true 1 5 := fun t => c19482 h t
  have h4 : ¬ p true 2 4 := fun t => c21009 h t _x17 _x6
  have h5 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h4)
  have h6 : ¬ p false 3 6 := fun t => c20997 h t _x17 _x6
  have h7 : p true 3 6 := Classical.byContradiction (fun t => c18 h h6 t)
  have h8 : p true 0 2 := Classical.byContradiction (fun t => c20958 h t _x17 _x6)
  have h9 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h10 : ¬ p true 1 3 := fun t => c20933 h t _x6
  have h11 : p false 1 3 := Classical.byContradiction (fun t => c20924 h t _x6)
  have h12 : ¬ p true 4 6 := fun t => c21023 h t _x42 _x17 _x6
  have h13 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h12)
  have h14 : ¬ p false 0 2 := fun t => c18962 h h13 _x6 h11 h0 t
  have h15 : ¬ p false 0 3 := fun t => c18961 h h13 _x6 h5 t h11
  have h16 : p true 0 3 := Classical.byContradiction (fun t => c3 h h15 t)
  have h17 : ¬ p false 2 5 := fun t => c21024 h t h13 _x17 _x6
  have h18 : p true 2 5 := Classical.byContradiction (fun t => c14 h h17 t)
  have h19 : ¬ p true 2 6 := fun t => c21029 h t _x42 _x17 _x6
  have h20 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h19)
  have h21 : ¬ p false 0 4 := fun t => c18964 h h0 h20 t _x6 h11
  have h22 : ¬ p false 5 6 := fun t => c804 h h1 h11 h0 h5 h20 t
  have h23 : ¬ p false 0 1 := fun t => c158 h _x6 t h11 h0 h5 h20
  have h24 : p false 4 5 := Classical.byContradiction (fun t => c2460 h h21 h15 h14 t _x17 h22 h17 h20 h0 h5 h11)
  have h25 : p true 0 4 := Classical.byContradiction (fun t => c4 h h21 t)
  have h26 : p true 0 1 := Classical.byContradiction (fun t => c1 h h23 t)
  have h27 : ¬ p false 2 3 := fun t => c798 h h1 h11 t h20 h13 h24
  have h28 : ¬ p true 1 6 := fun t => c305 h h8 h26 t h7 h9 h18
  have h29 : ¬ p true 1 2 := fun t => c269 h h16 h26 t h18 _x42 h7
  have h30 : p true 2 3 := Classical.byContradiction (fun t => c12 h h27 t)
  have h31 : p true 4 5 := Classical.byContradiction (fun t => c1287 h h29 h10 h3 h28 h4 h2 t h12)
  exact c633 h h25 h8 h30 h7 _x42 h31
theorem c21031 (_x41 : ¬ p true 4 6) (_x17 : ¬ p false 3 5) (_x6 : p false 0 6) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : ¬ p true 5 6 := fun t => c21030 h t _x17 _x6
  have h3 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h2)
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c20924 h t _x6)
  have h5 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h6 : ¬ p true 2 4 := fun t => c21009 h t _x17 _x6
  have h7 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h6)
  have h8 : ¬ p false 2 6 := fun t => c804 h h1 h4 h0 h7 t h3
  have h9 : p true 2 6 := Classical.byContradiction (fun t => c15 h h8 t)
  have h10 : ¬ p false 3 6 := fun t => c20997 h t _x17 _x6
  have h11 : p true 3 6 := Classical.byContradiction (fun t => c18 h h10 t)
  have h12 : p true 0 2 := Classical.byContradiction (fun t => c20958 h t _x17 _x6)
  have h13 : ¬ p false 0 4 := fun t => c594 h _x6 t h0 h4 h1 h3
  have h14 : p true 0 4 := Classical.byContradiction (fun t => c4 h h13 t)
  have h15 : ¬ p true 4 5 := fun t => c661 h h14 h12 h9 h11 h5 t
  have h16 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h15)
  have h17 : ¬ p false 0 1 := fun t => c502 h _x6 t h4 h0 h16 h3
  have h18 : ¬ p true 1 3 := fun t => c20933 h t _x6
  have h19 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h20 : ¬ p false 0 5 := fun t => c610 h _x6 t h1 h4 h0 h19
  have h21 : ¬ p false 0 3 := fun t => c18961 h h19 _x6 h7 t h4
  have h22 : ¬ p false 2 5 := fun t => c21024 h t h19 _x17 _x6
  have h23 : p true 0 5 := Classical.byContradiction (fun t => c5 h h20 t)
  have h24 : p true 0 3 := Classical.byContradiction (fun t => c3 h h21 t)
  have h25 : p true 2 5 := Classical.byContradiction (fun t => c14 h h22 t)
  exact c21025 h h17 h9 h25 h24 h23 _x41 h6 h11 h5 h18
theorem c21032 (_x17 : ¬ p false 3 5) (_x6 : p false 0 6) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c20924 h t _x6)
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h4 : p true 0 2 := Classical.byContradiction (fun t => c20958 h t _x17 _x6)
  have h5 : ¬ p false 3 6 := fun t => c20997 h t _x17 _x6
  have h6 : p true 3 6 := Classical.byContradiction (fun t => c18 h h5 t)
  have h7 : ¬ p true 2 4 := fun t => c21009 h t _x17 _x6
  have h8 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h7)
  have h9 : ¬ p true 5 6 := fun t => c21030 h t _x17 _x6
  have h10 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h9)
  have h11 : ¬ p false 0 4 := fun t => c594 h _x6 t h0 h2 h1 h10
  have h12 : ¬ p false 2 6 := fun t => c804 h h1 h2 h0 h8 t h10
  have h13 : p true 0 4 := Classical.byContradiction (fun t => c4 h h11 t)
  have h14 : p true 2 6 := Classical.byContradiction (fun t => c15 h h12 t)
  have h15 : ¬ p true 4 5 := fun t => c661 h h13 h4 h14 h6 h3 t
  have h16 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h15)
  have h17 : ¬ p false 0 1 := fun t => c502 h _x6 t h2 h0 h16 h10
  have h18 : p true 4 6 := Classical.byContradiction (fun t => c21031 h t _x17 _x6)
  have h19 : ¬ p true 2 5 := fun t => c649 h h13 h4 t h3 h6 h18
  have h20 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h19)
  have h21 : ¬ p false 4 6 := fun t => c18978 h t h10 h2 h0 h20
  have h22 : ¬ p false 1 6 := fun t => c802 h t h2 h0 h8 h20 h10
  have h23 : ¬ p false 0 3 := fun t => c18974 h h10 _x6 h20 h2 t
  have h24 : p false 0 2 := Classical.byContradiction (fun t => c17356 h h0 h23 h8 h10 h1 t h20 h21 h12 h2 h17)
  have h25 : p false 0 5 := Classical.byContradiction (fun t => c1121 h h17 h23 h11 t h22 h12 h5 h21)
  exact c94 h h25 h24 h8 h0 h2 h1
theorem c21033 (_x5 : p false 0 5) (_x3 : ¬ p false 0 3) (_x20 : ¬ p false 4 6) (_x1 : ¬ p false 0 1) (_x13 : p false 2 4) (_x14 : p false 2 5) (_x6 : p false 0 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c20924 h t _x6)
  have h3 : ¬ p false 0 4 := fun t => c17144 h t h2 _x1
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c21032 h t _x6)
  have h5 : ¬ p false 3 6 := fun t => c18915 h t _x6 _x14 h2 _x5
  have h6 : ¬ p false 0 2 := fun t => c94 h _x5 t _x13 h1 h2 h0
  have h7 : ¬ p false 2 6 := fun t => c18911 h _x6 t h2 _x5 h4
  have h8 : ¬ p false 5 6 := fun t => c17356 h h1 _x3 _x13 t h0 h6 _x14 _x20 h7 h2 _x1
  exact c1132 h _x1 h6 _x3 h3 h7 h5 _x20 h8
theorem c21039 (_x1 : p false 0 1) (_x13 : p false 2 4) (_x14 : p false 2 5) (_x6 : p false 0 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c21032 h t _x6)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c20924 h t _x6)
  have h4 : ¬ p false 0 2 := fun t => c64 h t _x1 h0 h2 h1 _x13
  have h5 : ¬ p false 0 5 := fun t => c18931 h h1 _x1 h2 _x13 t
  have h6 : ¬ p false 4 6 := fun t => c526 h _x6 _x1 h0 h2 h1 t
  have h7 : ¬ p false 3 6 := fun t => c18958 h h1 _x6 _x1 _x13 t
  have h8 : ¬ p false 2 6 := fun t => c158 h _x6 _x1 h3 h1 _x13 t
  have h9 : ¬ p false 0 3 := fun t => c60 h t _x1 h0 _x14 _x13 h1
  have h10 : ¬ p false 0 4 := fun t => c18995 h t h1 h2 _x14 _x1
  have h11 : p false 1 6 := Classical.byContradiction (fun t => c1116 h h4 h9 h10 h5 t h8 h7 h6)
  have h12 : p false 5 6 := Classical.byContradiction (fun t => c1112 h h4 h9 h10 h5 h8 h7 h6 t)
  exact c18979 h h12 h1 h11 _x13 h2
theorem c21040 (_x2 : ¬ p false 0 2) (_x15 : ¬ p false 2 6) (_x5 : ¬ p false 0 5) (_x3 : ¬ p false 0 3) (_x20 : ¬ p false 4 6) (_x1 : ¬ p false 0 1) (_x13 : p false 2 4) (_x14 : p false 2 5) (_x8 : p false 1 3) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : ¬ p false 0 4 := fun t => c17144 h t _x8 _x1
  have h3 : ¬ p false 5 6 := fun t => c17356 h h0 _x3 _x13 t h1 _x2 _x14 _x20 _x15 _x8 _x1
  have h4 : p false 1 6 := Classical.byContradiction (fun t => c1124 h _x1 _x2 h2 _x5 t _x15 _x20 h3)
  have h5 : p false 3 6 := Classical.byContradiction (fun t => c1117 h _x1 _x3 h2 _x5 _x15 t _x20 h3)
  exact c852 h h4 h1 _x14 _x13 h0 h5
theorem c21041 (_x15 : ¬ p false 2 6) (_x3 : ¬ p false 0 3) (_x20 : ¬ p false 4 6) (_x13 : p false 2 4) (_x14 : p false 2 5) (_x6 : p false 0 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h2 : ¬ p false 0 1 := fun t => c21039 h t _x13 _x14 _x6
  have h3 : ¬ p false 0 5 := fun t => c21033 h t _x3 _x20 h2 _x13 _x14 _x6
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c21032 h t _x6)
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c20924 h t _x6)
  have h6 : p false 0 2 := Classical.byContradiction (fun t => c21040 h t _x15 h3 _x3 _x20 h2 _x13 _x14 h5)
  have h7 : ¬ p false 5 6 := fun t => c18976 h t _x6 h4 h6 h5
  exact c17298 h h0 _x13 h1 _x3 h7 h6 _x14 _x20 _x15 h5 h2
theorem c21042 (_x3 : ¬ p false 0 3) (_x20 : ¬ p false 4 6) (_x13 : p false 2 4) (_x14 : p false 2 5) (_x39 : p true 3 6) (_x6 : p false 0 6) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c20924 h t _x6)
  have h3 : ¬ p false 0 1 := fun t => c21039 h t _x13 _x14 _x6
  have h4 : ¬ p false 0 4 := fun t => c17144 h t h2 h3
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c1 h h3 t)
  have h6 : p false 3 5 := Classical.byContradiction (fun t => c21032 h t _x6)
  have h7 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h8 : ¬ p false 0 5 := fun t => c21033 h t _x3 _x20 h3 _x13 _x14 _x6
  have h9 : p false 2 6 := Classical.byContradiction (fun t => c21041 h t _x3 _x20 _x13 _x14 _x6)
  have h10 : ¬ p false 5 6 := fun t => c804 h h1 h2 h0 _x13 h9 t
  have h11 : ¬ p false 1 6 := fun t => c856 h t h1 h6 h0 _x13 h9
  have h12 : p true 5 6 := Classical.byContradiction (fun t => c21 h h10 t)
  have h13 : ¬ p false 4 5 := fun t => c12252 h _x13 h11 t h4 h0 h8 _x3 h9 h1 h3 _x20 h2
  have h14 : p false 3 6 := Classical.byContradiction (fun t => c1118 h h3 _x3 h4 h8 h11 t _x20 h10)
  have h15 : p true 4 5 := Classical.byContradiction (fun t => c19 h h13 t)
  have h16 : ¬ p false 1 4 := fun t => c840 h h1 t h0 h14 h9 _x14
  have h17 : ¬ p true 1 4 := fun t => c521 h h7 h5 t h15 h12 _x39
  exact c9 h h16 h17
theorem c21043 (_x20 : ¬ p false 4 6) (_x13 : p false 2 4) (_x14 : p false 2 5) (_x39 : p true 3 6) (_x41 : p true 4 6) (_x6 : p false 0 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c20924 h t _x6)
  have h3 : ¬ p false 0 1 := fun t => c21039 h t _x13 _x14 _x6
  have h4 : ¬ p false 0 4 := fun t => c17144 h t h2 h3
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c1 h h3 t)
  have h6 : p false 3 5 := Classical.byContradiction (fun t => c21032 h t _x6)
  have h7 : ¬ p true 1 3 := fun t => c20933 h t _x6
  have h8 : p false 0 3 := Classical.byContradiction (fun t => c21042 h t _x20 _x13 _x14 _x39 _x6)
  have h9 : ¬ p false 2 6 := fun t => c19016 h h0 _x6 h6 h8 t
  have h10 : ¬ p false 5 6 := fun t => c18974 h t _x6 _x14 h2 h8
  have h11 : ¬ p false 0 5 := fun t => c18922 h h0 h1 _x13 h8 t
  have h12 : ¬ p false 1 6 := fun t => c18960 h h1 _x6 h8 _x13 t
  have h13 : p true 2 6 := Classical.byContradiction (fun t => c15 h h9 t)
  have h14 : p true 5 6 := Classical.byContradiction (fun t => c21 h h10 t)
  have h15 : p true 0 5 := Classical.byContradiction (fun t => c5 h h11 t)
  have h16 : p true 1 6 := Classical.byContradiction (fun t => c11 h h12 t)
  have h17 : p false 0 2 := Classical.byContradiction (fun t => c1124 h h3 t h4 h11 h12 h9 _x20 h10)
  have h18 : ¬ p false 1 4 := fun t => c100 h h8 h17 _x14 h0 t h1
  have h19 : ¬ p false 4 5 := fun t => c18952 h h0 h1 t h17 h8
  have h20 : p true 1 4 := Classical.byContradiction (fun t => c9 h h18 t)
  have h21 : p true 4 5 := Classical.byContradiction (fun t => c19 h h19 t)
  have h22 : ¬ p true 0 2 := fun t => c17289 h t _x13 h8 h14 h6 h17 h21 _x41 h13 h5
  have h23 : ¬ p true 0 3 := fun t => c521 h t h5 h20 h21 h14 _x39
  exact c16549 h h15 h20 h23 h22 h21 h16 _x41 _x39 h13 h7 h5
theorem c21044 (_x13 : p false 2 4) (_x14 : p false 2 5) (_x39 : p true 3 6) (_x41 : p true 4 6) (_x6 : p false 0 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c21032 h t _x6)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c20924 h t _x6)
  have h4 : ¬ p false 0 1 := fun t => c21039 h t _x13 _x14 _x6
  have h5 : p false 4 6 := Classical.byContradiction (fun t => c21043 h t _x13 _x14 _x39 _x41 _x6)
  have h6 : ¬ p false 0 5 := fun t => c610 h _x6 t h0 h3 h1 h5
  have h7 : ¬ p false 3 6 := fun t => c19014 h h0 h5 t _x13 h2
  have h8 : ¬ p false 0 2 := fun t => c18962 h h5 _x6 h3 h1 t
  have h9 : ¬ p false 2 6 := fun t => c19018 h h0 h5 t h2 h1
  have h10 : ¬ p false 0 3 := fun t => c18961 h h5 _x6 _x13 t h3
  exact c16899 h h5 h10 h2 h7 h6 _x14 h8 h1 h9 h3 h4
theorem c21045 (_x20 : p false 4 6) (_x1 : ¬ p false 0 1) (_x34 : p true 2 4) (_x14 : p false 2 5) (_x6 : p false 0 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c20924 h t _x6)
  have h3 : ¬ p false 0 4 := fun t => c17144 h t h2 _x1
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h5 : p false 3 5 := Classical.byContradiction (fun t => c21032 h t _x6)
  have h6 : ¬ p false 0 5 := fun t => c610 h _x6 t h0 h2 h1 _x20
  have h7 : ¬ p false 0 2 := fun t => c18962 h _x20 _x6 h2 h1 t
  have h8 : ¬ p false 2 6 := fun t => c19018 h h0 _x20 t h5 h1
  have h9 : ¬ p false 5 6 := fun t => c18978 h _x20 t h2 h1 _x14
  have h10 : ¬ p false 1 6 := fun t => c19019 h _x20 h1 t h5 _x14
  have h11 : p true 0 5 := Classical.byContradiction (fun t => c5 h h6 t)
  have h12 : p true 2 6 := Classical.byContradiction (fun t => c15 h h8 t)
  have h13 : p true 5 6 := Classical.byContradiction (fun t => c21 h h9 t)
  have h14 : p false 3 6 := Classical.byContradiction (fun t => c1125 h _x1 h7 h3 h6 h10 h8 t h9)
  have h15 : ¬ p true 1 4 := fun t => c397 h h11 h4 t _x34 h12 h13
  have h16 : ¬ p false 1 4 := fun t => c19020 h _x20 h14 t h5 _x14
  exact c9 h h16 h15
theorem c21046 (_x21 : ¬ p false 5 6) (_x18 : p false 3 6) (_x2 : ¬ p false 0 2) (_x15 : ¬ p false 2 6) (_x5 : ¬ p false 0 5) (_x1 : ¬ p false 0 1) (_x34 : p true 2 4) (_x14 : p false 2 5) (_x39 : p true 3 6) (_x6 : p false 0 6) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h2 : ¬ p false 4 6 := fun t => c21045 h t _x1 _x34 _x14 _x6
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c20924 h t _x6)
  have h4 : ¬ p false 0 4 := fun t => c17144 h t h3 _x1
  have h5 : p false 3 5 := Classical.byContradiction (fun t => c21032 h t _x6)
  have h6 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h7 : p false 1 6 := Classical.byContradiction (fun t => c1124 h _x1 _x2 h4 _x5 t _x15 h2 _x21)
  have h8 : ¬ p false 4 5 := fun t => c18957 h _x18 h0 h7 t _x14
  have h9 : ¬ p false 0 3 := fun t => c19017 h _x6 t h7 _x14 h5
  have h10 : p true 4 5 := Classical.byContradiction (fun t => c19 h h8 t)
  have h11 : p true 0 3 := Classical.byContradiction (fun t => c3 h h9 t)
  exact c641 h h11 h1 _x34 h10 h6 _x39
theorem c21047 (_x18 : p false 3 6) (_x2 : ¬ p false 0 2) (_x15 : ¬ p false 2 6) (_x5 : ¬ p false 0 5) (_x1 : ¬ p false 0 1) (_x34 : p true 2 4) (_x14 : p false 2 5) (_x39 : p true 3 6) (_x6 : p false 0 6) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c20924 h t _x6)
  have h4 : p false 5 6 := Classical.byContradiction (fun t => c21046 h t _x18 _x2 _x15 _x5 _x1 _x34 _x14 _x39 _x6)
  have h5 : ¬ p false 0 3 := fun t => c18974 h h4 _x6 _x14 h3 t
  have h6 : ¬ p false 1 4 := fun t => c18987 h _x18 h4 t h0 _x14
  have h7 : p true 0 3 := Classical.byContradiction (fun t => c3 h h5 t)
  have h8 : p true 1 4 := Classical.byContradiction (fun t => c9 h h6 t)
  exact c169 h h7 h2 h8 _x34 h1 _x39
theorem c21048 (_x2 : ¬ p false 0 2) (_x15 : ¬ p false 2 6) (_x5 : ¬ p false 0 5) (_x1 : ¬ p false 0 1) (_x35 : ¬ p true 2 5) (_x39 : p true 3 6) (_x41 : p true 4 6) (_x6 : p false 0 6) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h1 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h3 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h4 : ¬ p false 2 4 := fun t => c21044 h t h3 _x39 _x41 _x6
  have h5 : p true 2 4 := Classical.byContradiction (fun t => c13 h h4 t)
  have h6 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h7 : ¬ p true 3 5 := fun t => c713 h h1 h2 h5 h6 _x39 t
  have h8 : ¬ p false 4 6 := fun t => c21045 h t _x1 h5 h3 _x6
  have h9 : p false 1 3 := Classical.byContradiction (fun t => c20924 h t _x6)
  have h10 : ¬ p false 0 4 := fun t => c17144 h t h9 _x1
  have h11 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h12 : ¬ p true 1 3 := fun t => c20933 h t _x6
  have h13 : ¬ p false 3 6 := fun t => c21047 h t _x2 _x15 _x5 _x1 h5 h3 _x39 _x6
  have h14 : p false 5 6 := Classical.byContradiction (fun t => c1122 h _x1 _x2 h10 _x5 _x15 h13 h8 t)
  have h15 : p false 1 6 := Classical.byContradiction (fun t => c1126 h _x1 _x2 h10 _x5 t _x15 h13 h8)
  have h16 : ¬ p false 0 3 := fun t => c18974 h h14 _x6 h3 h9 t
  have h17 : p true 0 3 := Classical.byContradiction (fun t => c3 h h16 t)
  have h18 : ¬ p true 4 5 := fun t => c699 h h1 h17 _x39 h6 h5 t
  have h19 : ¬ p true 1 2 := fun t => c149 h h17 h11 t h5 _x41 _x39
  have h20 : ¬ p true 1 4 := fun t => c169 h h17 h11 t h5 h6 _x39
  have h21 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h18)
  have h22 : ¬ p false 2 3 := fun t => c18986 h t h14 h15 h0 h21
  have h23 : p true 2 3 := Classical.byContradiction (fun t => c12 h h22 t)
  have h24 : ¬ p true 5 6 := fun t => c673 h h1 h17 h23 h5 _x41 t
  have h25 : ¬ p true 1 6 := fun t => c187 h h17 h11 t _x41 h5 h23
  exact c1337 h h19 h12 h20 h25 _x35 h7 h18 h24
theorem c21049 (_x15 : ¬ p false 2 6) (_x5 : ¬ p false 0 5) (_x1 : ¬ p false 0 1) (_x35 : ¬ p true 2 5) (_x39 : p true 3 6) (_x41 : p true 4 6) (_x6 : p false 0 6) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h3 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h4 : ¬ p false 2 4 := fun t => c21044 h t h3 _x39 _x41 _x6
  have h5 : p true 2 4 := Classical.byContradiction (fun t => c13 h h4 t)
  have h6 : ¬ p false 4 6 := fun t => c21045 h t _x1 h5 h3 _x6
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c20924 h t _x6)
  have h8 : ¬ p false 0 4 := fun t => c17144 h t h7 _x1
  have h9 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h10 : p false 3 5 := Classical.byContradiction (fun t => c21032 h t _x6)
  have h11 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h12 : p false 0 2 := Classical.byContradiction (fun t => c21048 h t _x15 _x5 _x1 _x35 _x39 _x41 _x6)
  have h13 : ¬ p false 3 6 := fun t => c19013 h h1 _x6 t h10 h12
  have h14 : ¬ p false 5 6 := fun t => c18976 h t _x6 h10 h12 h7
  have h15 : ¬ p false 1 6 := fun t => c334 h _x6 h12 h3 h10 h7 t
  have h16 : p false 0 3 := Classical.byContradiction (fun t => c1118 h _x1 t h8 _x5 h15 h13 h6 h14)
  have h17 : p true 5 6 := Classical.byContradiction (fun t => c21 h h14 t)
  have h18 : ¬ p false 1 4 := fun t => c100 h h16 h12 h3 h1 t h0
  have h19 : ¬ p true 1 4 := fun t => c397 h h2 h9 t h5 h11 h17
  exact c9 h h18 h19
theorem c21050 (_x2 : p false 0 2) (_x3 : ¬ p false 0 3) (_x5 : ¬ p false 0 5) (_x20 : ¬ p false 4 6) (_x1 : ¬ p false 0 1) (_x14 : p false 2 5) (_x6 : p false 0 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c20924 h t _x6)
  have h2 : ¬ p false 0 4 := fun t => c17144 h t h1 _x1
  have h3 : p false 3 5 := Classical.byContradiction (fun t => c21032 h t _x6)
  have h4 : ¬ p false 3 6 := fun t => c19013 h h0 _x6 t h3 _x2
  have h5 : ¬ p false 5 6 := fun t => c18976 h t _x6 h3 _x2 h1
  have h6 : ¬ p false 1 6 := fun t => c334 h _x6 _x2 _x14 h3 h1 t
  exact c1118 h _x1 _x3 h2 _x5 h6 h4 _x20 h5
theorem c21051 (_x9 : ¬ p false 1 4) (_x2 : ¬ p false 0 2) (_x3 : ¬ p false 0 3) (_x15 : p false 2 6) (_x5 : ¬ p false 0 5) (_x20 : ¬ p false 4 6) (_x1 : ¬ p false 0 1) (_x13 : ¬ p false 2 4) (_x14 : p false 2 5) (_x39 : p true 3 6) (_x8 : p false 1 3) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h2 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h3 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h4 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c1034 h _x1 _x2 _x3 _x5 _x9 _x13 t _x20)
  have h6 : ¬ p true 1 6 := fun t => c213 h h2 h1 h3 h4 t _x39
  have h7 : ¬ p false 1 6 := fun t => c806 h t _x8 h0 h5 _x14 _x15
  exact c11 h h7 h6
theorem c21052 (_x5 : ¬ p false 0 5) (_x1 : ¬ p false 0 1) (_x35 : ¬ p true 2 5) (_x39 : p true 3 6) (_x41 : p true 4 6) (_x6 : p false 0 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h3 : ¬ p false 2 4 := fun t => c21044 h t h2 _x39 _x41 _x6
  have h4 : p true 2 4 := Classical.byContradiction (fun t => c13 h h3 t)
  have h5 : ¬ p false 4 6 := fun t => c21045 h t _x1 h4 h2 _x6
  have h6 : p false 3 5 := Classical.byContradiction (fun t => c21032 h t _x6)
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c20924 h t _x6)
  have h8 : p false 2 6 := Classical.byContradiction (fun t => c21049 h t _x5 _x1 _x35 _x39 _x41 _x6)
  have h9 : ¬ p false 0 3 := fun t => c19016 h h0 _x6 h6 t h8
  have h10 : ¬ p false 0 2 := fun t => c21050 h t h9 _x5 h5 _x1 h2 _x6
  have h11 : p false 1 4 := Classical.byContradiction (fun t => c21051 h t h10 h9 h8 _x5 h5 _x1 h3 h2 _x39 h7)
  have h12 : ¬ p false 3 6 := fun t => c840 h h0 h11 h1 t h8 h2
  exact c16744 h h1 h10 h9 h11 _x5 h8 h12 h5 h6 h2 _x1
theorem c21053 (_x3 : ¬ p false 0 3) (_x2 : ¬ p false 0 2) (_x18 : ¬ p false 3 6) (_x5 : p false 0 5) (_x20 : ¬ p false 4 6) (_x1 : ¬ p false 0 1) (_x34 : p true 2 4) (_x39 : p true 3 6) (_x6 : p false 0 6) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c20924 h t _x6)
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c21032 h t _x6)
  have h3 : ¬ p false 2 6 := fun t => c18911 h _x6 t h1 _x5 h2
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c15 h h3 t)
  have h5 : ¬ p false 0 4 := fun t => c17144 h t h1 _x1
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h7 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h8 : p false 1 6 := Classical.byContradiction (fun t => c1136 h _x1 _x2 _x3 h5 t h3 _x18 _x20)
  have h9 : ¬ p true 1 4 := fun t => c169 h h7 h6 t _x34 h4 _x39
  have h10 : ¬ p false 1 4 := fun t => c616 h _x6 _x5 h2 h0 t h8
  exact c9 h h10 h9
theorem c21054 (_x2 : ¬ p false 0 2) (_x1 : ¬ p false 0 1) (_x35 : ¬ p true 2 5) (_x39 : p true 3 6) (_x41 : p true 4 6) (_x6 : p false 0 6) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h1 : ¬ p true 1 5 := fun t => c19482 h t
  have h2 : ¬ p true 3 4 := fun t => c20878 h t
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c20924 h t _x6)
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c21032 h t _x6)
  have h5 : p false 0 5 := Classical.byContradiction (fun t => c21052 h t _x1 _x35 _x39 _x41 _x6)
  have h6 : ¬ p false 2 6 := fun t => c18911 h _x6 t h3 h5 h4
  have h7 : p true 2 6 := Classical.byContradiction (fun t => c15 h h6 t)
  have h8 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h9 : ¬ p false 3 6 := fun t => c18915 h t _x6 h8 h3 h5
  have h10 : ¬ p false 2 4 := fun t => c21044 h t h8 _x39 _x41 _x6
  have h11 : p true 2 4 := Classical.byContradiction (fun t => c13 h h10 t)
  have h12 : ¬ p false 4 6 := fun t => c21045 h t _x1 h11 h8 _x6
  have h13 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h14 : ¬ p true 1 3 := fun t => c20933 h t _x6
  have h15 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h16 : p false 0 3 := Classical.byContradiction (fun t => c21053 h t _x2 h9 h5 h12 _x1 h11 _x39 _x6)
  have h17 : ¬ p false 5 6 := fun t => c18974 h t _x6 h8 h3 h16
  have h18 : ¬ p false 1 4 := fun t => c19031 h h0 t h5 h16 h8
  have h19 : p true 5 6 := Classical.byContradiction (fun t => c21 h h17 t)
  have h20 : p true 1 4 := Classical.byContradiction (fun t => c9 h h18 t)
  have h21 : ¬ p true 4 5 := fun t => c401 h h15 h13 h20 t h19 h7
  have h22 : ¬ p true 0 3 := fun t => c169 h t h13 h20 h11 h7 _x39
  have h23 : ¬ p true 2 3 := fun t => c177 h h15 h13 h20 _x41 _x39 t
  have h24 : ¬ p true 0 5 := fun t => c397 h t h13 h20 h11 h7 h19
  exact c1711 h h22 h14 h23 h2 h24 h1 _x35 h21
theorem c21055 (_x1 : ¬ p false 0 1) (_x35 : ¬ p true 2 5) (_x39 : p true 3 6) (_x41 : p true 4 6) (_x6 : p false 0 6) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h2 : ¬ p false 2 4 := fun t => c21044 h t h1 _x39 _x41 _x6
  have h3 : p false 3 5 := Classical.byContradiction (fun t => c21032 h t _x6)
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c20924 h t _x6)
  have h5 : ¬ p false 0 4 := fun t => c17144 h t h4 _x1
  have h6 : p false 0 5 := Classical.byContradiction (fun t => c21052 h t _x1 _x35 _x39 _x41 _x6)
  have h7 : ¬ p false 3 6 := fun t => c18915 h t _x6 h1 h4 h6
  have h8 : ¬ p false 2 6 := fun t => c18911 h _x6 t h4 h6 h3
  have h9 : p false 0 2 := Classical.byContradiction (fun t => c21054 h t _x1 _x35 _x39 _x41 _x6)
  have h10 : ¬ p false 5 6 := fun t => c18976 h t _x6 h3 h9 h4
  have h11 : ¬ p false 4 5 := fun t => c18933 h h6 h0 h9 h4 t
  have h12 : ¬ p false 1 6 := fun t => c334 h _x6 h9 h1 h3 h4 t
  exact c20005 h h2 h7 h12 h10 h6 h8 h9 h3 h5 h11
theorem c21056 (_x2 : p false 0 2) (_x5 : p false 0 5) (_x4 : ¬ p false 0 4) (_x15 : ¬ p false 2 6) (_x18 : ¬ p false 3 6) (_x13 : ¬ p false 2 4) (_x14 : p false 2 5) (_x6 : p false 0 6) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c21032 h t _x6)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c20924 h t _x6)
  have h3 : ¬ p false 5 6 := fun t => c18976 h t _x6 h1 _x2 h2
  have h4 : ¬ p false 4 5 := fun t => c18933 h _x5 h0 _x2 h2 t
  have h5 : ¬ p false 1 6 := fun t => c334 h _x6 _x2 _x14 h1 h2 t
  exact c20005 h _x13 _x18 h5 h3 _x5 _x15 _x2 h1 _x4 h4
theorem c21057 (_x19 : ¬ p false 4 5) (_x42 : p true 5 6) (_x23 : p true 0 2) (_x5 : p false 0 5) (_x1 : p false 0 1) (_x34 : p true 2 4) (_x14 : p false 2 5) (_x39 : p true 3 6) (_x6 : p false 0 6) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c21032 h t _x6)
  have h2 : ¬ p false 0 4 := fun t => c18995 h t h0 h1 _x14 _x1
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c20924 h t _x6)
  have h4 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h5 : ¬ p false 0 3 := fun t => c20141 h h2 _x19 _x5 t h3 _x14 h1 _x23 _x1 _x6 _x39
  have h6 : ¬ p true 0 3 := fun t => c641 h t _x23 _x34 h4 _x42 _x39
  exact c3 h h5 h6
theorem c21058 (_x32 : p true 1 6) (_x40 : ¬ p true 4 5) (_x26 : ¬ p true 0 5) (_x38 : ¬ p true 3 5) (_x24 : p true 0 3) (_x33 : p true 2 3) (_x23 : p true 0 2) (_x25 : p true 0 4) (_x1 : p false 0 1) (_x34 : p true 2 4) (_x35 : ¬ p true 2 5) (_x41 : p true 4 6) : False := by
  have h0 : ¬ p true 1 2 := fun t => c237 h _x25 _x24 _x33 t _x32 _x41
  exact c18879 h _x40 _x25 _x26 h0 _x34 _x33 _x24 _x1 _x32 _x35 _x38 _x41 _x23
theorem c21059 (_x42 : p true 5 6) (_x5 : p false 0 5) (_x35 : ¬ p true 2 5) (_x39 : p true 3 6) (_x41 : p true 4 6) (_x6 : p false 0 6) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h2 : ¬ p false 2 4 := fun t => c21044 h t h1 _x39 _x41 _x6
  have h3 : p false 3 5 := Classical.byContradiction (fun t => c21032 h t _x6)
  have h4 : p false 0 1 := Classical.byContradiction (fun t => c21055 h t _x35 _x39 _x41 _x6)
  have h5 : ¬ p false 3 6 := fun t => c19015 h _x6 t h1 h3 h4
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c20924 h t _x6)
  have h7 : ¬ p false 2 6 := fun t => c278 h _x6 h4 h6 h3 h1 t
  have h8 : ¬ p false 0 4 := fun t => c18995 h t h0 h3 h1 h4
  have h9 : ¬ p false 0 2 := fun t => c21056 h t _x5 h8 h7 h5 h2 h1 _x6
  have h10 : p true 0 2 := Classical.byContradiction (fun t => c2 h h9 t)
  have h11 : p true 0 4 := Classical.byContradiction (fun t => c4 h h8 t)
  have h12 : p true 2 4 := Classical.byContradiction (fun t => c13 h h2 t)
  have h13 : p false 4 5 := Classical.byContradiction (fun t => c21057 h t _x42 h10 _x5 h4 h12 h1 _x39 _x6)
  have h14 : ¬ p false 2 3 := fun t => c18939 h t h0 _x5 h13 h4
  have h15 : ¬ p false 0 3 := fun t => c18898 h h4 h0 t h1 h13
  have h16 : p true 2 3 := Classical.byContradiction (fun t => c12 h h14 t)
  have h17 : p true 0 3 := Classical.byContradiction (fun t => c3 h h15 t)
  have h18 : ¬ p true 3 5 := fun t => c629 h h11 h10 h16 t _x42 _x41
  have h19 : ¬ p true 0 5 := fun t => c709 h t h11 h12 h16 _x39 _x42
  have h20 : ¬ p true 4 5 := fun t => c633 h h11 h10 h16 _x39 _x42 t
  have h21 : ¬ p true 1 6 := fun t => c21058 h t h20 h19 h18 h17 h16 h10 h11 h4 h12 _x35 _x41
  have h22 : ¬ p false 1 6 := fun t => c620 h _x6 _x5 h13 h0 h6 t
  exact c11 h h22 h21
theorem c21060 (_x5 : p false 0 5) (_x35 : ¬ p true 2 5) (_x39 : p true 3 6) (_x41 : p true 4 6) (_x6 : p false 0 6) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c21032 h t _x6)
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h3 : p false 0 1 := Classical.byContradiction (fun t => c21055 h t _x35 _x39 _x41 _x6)
  have h4 : ¬ p false 0 4 := fun t => c18995 h t h0 h1 h2 h3
  have h5 : p true 0 4 := Classical.byContradiction (fun t => c4 h h4 t)
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c20924 h t _x6)
  have h7 : ¬ p false 2 6 := fun t => c278 h _x6 h3 h6 h1 h2 t
  have h8 : p true 2 6 := Classical.byContradiction (fun t => c15 h h7 t)
  have h9 : ¬ p false 3 6 := fun t => c19015 h _x6 t h2 h1 h3
  have h10 : ¬ p false 2 4 := fun t => c21044 h t h2 _x39 _x41 _x6
  have h11 : p true 2 4 := Classical.byContradiction (fun t => c13 h h10 t)
  have h12 : ¬ p true 1 3 := fun t => c20933 h t _x6
  have h13 : ¬ p false 0 2 := fun t => c21056 h t _x5 h4 h7 h9 h10 h2 _x6
  have h14 : p true 0 2 := Classical.byContradiction (fun t => c2 h h13 t)
  have h15 : ¬ p true 5 6 := fun t => c21059 h t _x5 _x35 _x39 _x41 _x6
  have h16 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h15)
  have h17 : ¬ p false 1 4 := fun t => c514 h _x6 h3 t h0 h1 h16
  have h18 : ¬ p false 0 3 := fun t => c18974 h h16 _x6 h2 h6 t
  have h19 : ¬ p false 4 5 := fun t => c502 h _x6 h3 h6 h0 t h16
  have h20 : p true 1 4 := Classical.byContradiction (fun t => c9 h h17 t)
  have h21 : p true 0 3 := Classical.byContradiction (fun t => c3 h h18 t)
  have h22 : p true 4 5 := Classical.byContradiction (fun t => c19 h h19 t)
  have h23 : ¬ p true 0 1 := fun t => c169 h h21 t h20 h11 h8 _x39
  have h24 : ¬ p true 1 6 := fun t => c213 h h21 h14 h11 h20 t _x39
  exact c18256 h h21 h23 _x41 h12 _x39 h24 h14 h5 h11 h8 h22
theorem c21061 (_x3 : ¬ p false 0 3) (_x5 : ¬ p false 0 5) (_x1 : p false 0 1) (_x34 : p true 2 4) (_x14 : p false 2 5) (_x39 : p true 3 6) (_x6 : p false 0 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h2 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h3 : p false 3 5 := Classical.byContradiction (fun t => c21032 h t _x6)
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c20924 h t _x6)
  have h5 : ¬ p false 2 6 := fun t => c278 h _x6 _x1 h4 h3 _x14 t
  have h6 : p true 2 6 := Classical.byContradiction (fun t => c15 h h5 t)
  have h7 : ¬ p false 0 4 := fun t => c18995 h t h1 h3 _x14 _x1
  have h8 : ¬ p false 3 6 := fun t => c19015 h _x6 t _x14 h3 _x1
  have h9 : ¬ p false 4 6 := fun t => c526 h _x6 _x1 h0 h3 h1 t
  have h10 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h11 : ¬ p true 4 5 := fun t => c699 h h2 h10 _x39 h6 _x34 t
  have h12 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h11)
  have h13 : ¬ p false 5 6 := fun t => c502 h _x6 _x1 h4 h1 h12 t
  have h14 : ¬ p false 0 2 := fun t => c40 h t _x1 h4 h1 h12 _x14
  exact c1112 h h14 _x3 h7 _x5 h5 h8 h9 h13
theorem c21062 (_x35 : ¬ p true 2 5) (_x39 : p true 3 6) (_x41 : p true 4 6) (_x6 : p false 0 6) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h1 : ¬ p true 3 4 := fun t => c20878 h t
  have h2 : ¬ p true 1 5 := fun t => c19482 h t
  have h3 : p false 3 5 := Classical.byContradiction (fun t => c21032 h t _x6)
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c20924 h t _x6)
  have h5 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h6 : ¬ p false 2 4 := fun t => c21044 h t h5 _x39 _x41 _x6
  have h7 : p true 2 4 := Classical.byContradiction (fun t => c13 h h6 t)
  have h8 : p false 0 1 := Classical.byContradiction (fun t => c21055 h t _x35 _x39 _x41 _x6)
  have h9 : ¬ p false 2 6 := fun t => c278 h _x6 h8 h4 h3 h5 t
  have h10 : ¬ p false 0 4 := fun t => c18995 h t h0 h3 h5 h8
  have h11 : p true 2 6 := Classical.byContradiction (fun t => c15 h h9 t)
  have h12 : p true 0 4 := Classical.byContradiction (fun t => c4 h h10 t)
  have h13 : ¬ p false 0 5 := fun t => c21060 h t _x35 _x39 _x41 _x6
  have h14 : p true 0 5 := Classical.byContradiction (fun t => c5 h h13 t)
  have h15 : ¬ p true 3 5 := fun t => c713 h h14 h12 h7 h11 _x39 t
  have h16 : p false 0 3 := Classical.byContradiction (fun t => c21061 h t h13 h8 h7 h5 _x39 _x6)
  have h17 : ¬ p false 5 6 := fun t => c18974 h t _x6 h5 h4 h16
  have h18 : ¬ p false 4 5 := fun t => c18898 h h8 h0 h16 h5 t
  have h19 : ¬ p false 1 6 := fun t => c19017 h _x6 h16 t h5 h3
  have h20 : ¬ p false 0 2 := fun t => c20193 h h16 h5 h4 h3 h10 h9 t h8 _x6
  have h21 : p true 5 6 := Classical.byContradiction (fun t => c21 h h17 t)
  have h22 : p true 4 5 := Classical.byContradiction (fun t => c19 h h18 t)
  have h23 : p true 1 6 := Classical.byContradiction (fun t => c11 h h19 t)
  have h24 : p true 0 2 := Classical.byContradiction (fun t => c2 h h20 t)
  have h25 : ¬ p true 2 3 := fun t => c709 h h14 h12 h7 t _x39 h21
  have h26 : ¬ p true 0 3 := fun t => c641 h t h24 h7 h22 h21 _x39
  have h27 : ¬ p true 0 1 := fun t => c429 h h24 t h23 h21 h22 h7
  have h28 : ¬ p true 1 2 := fun t => c441 h h12 h24 t h23 h21 h22
  have h29 : ¬ p true 1 4 := fun t => c459 h h14 h24 h11 h23 t h22
  exact c1261 h h27 h28 h29 h2 h26 h25 h1 h15
theorem c21063 (_x14 : p false 2 5) (_x40 : p true 4 5) (_x24 : ¬ p true 0 3) (_x34 : p true 2 4) (_x3 : p false 0 3) (_x1 : p false 0 1) (_x39 : p true 3 6) (_x41 : p true 4 6) (_x6 : p false 0 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h2 : ¬ p true 3 4 := fun t => c20878 h t
  have h3 : ¬ p true 1 5 := fun t => c19482 h t
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c21032 h t _x6)
  have h5 : ¬ p false 2 6 := fun t => c19016 h h0 _x6 h4 _x3 t
  have h6 : p true 2 5 := Classical.byContradiction (fun t => c21062 h t _x39 _x41 _x6)
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c20924 h t _x6)
  have h8 : ¬ p false 0 4 := fun t => c18995 h t h1 h4 _x14 _x1
  have h9 : ¬ p false 5 6 := fun t => c18974 h t _x6 _x14 h7 _x3
  have h10 : ¬ p false 1 6 := fun t => c19017 h _x6 _x3 t _x14 h4
  have h11 : p true 0 4 := Classical.byContradiction (fun t => c4 h h8 t)
  have h12 : ¬ p false 0 2 := fun t => c20193 h _x3 _x14 h7 h4 h8 h5 t _x1 _x6
  have h13 : p true 5 6 := Classical.byContradiction (fun t => c21 h h9 t)
  have h14 : p true 1 6 := Classical.byContradiction (fun t => c11 h h10 t)
  have h15 : p true 0 2 := Classical.byContradiction (fun t => c2 h h12 t)
  have h16 : ¬ p true 2 3 := fun t => c633 h h11 h15 t _x39 h13 _x40
  have h17 : ¬ p true 0 1 := fun t => c427 h h11 t h14 h13 h6 _x34
  have h18 : ¬ p true 1 4 := fun t => c457 h h11 h15 h6 h13 h14 t
  have h19 : ¬ p true 3 5 := fun t => c649 h h11 h15 h6 t _x39 _x41
  have h20 : ¬ p true 1 2 := fun t => c441 h h11 h15 t h14 h13 _x40
  exact c1261 h h17 h20 h18 h3 _x24 h16 h2 h19
theorem c21064 (_x32 : p true 1 6) (_x38 : ¬ p true 3 5) (_x33 : ¬ p true 2 3) (_x25 : p true 0 4) (_x23 : p true 0 2) (_x42 : p true 5 6) (_x40 : p true 4 5) (_x24 : ¬ p true 0 3) (_x34 : p true 2 4) (_x35 : p true 2 5) : False := by
  have h0 : ¬ p true 3 4 := fun t => c20878 h t
  have h1 : ¬ p true 1 5 := fun t => c19482 h t
  have h2 : ¬ p true 0 1 := fun t => c427 h _x25 t _x32 _x42 _x35 _x34
  have h3 : ¬ p true 1 4 := fun t => c457 h _x25 _x23 _x35 _x42 _x32 t
  have h4 : ¬ p true 1 2 := fun t => c441 h _x25 _x23 t _x32 _x42 _x40
  exact c1261 h h2 h4 h3 h1 _x24 _x33 h0 _x38
theorem c21065 (_x25 : p true 0 4) (_x23 : p true 0 2) (_x42 : p true 5 6) (_x14 : ¬ p false 2 5) (_x40 : p true 4 5) (_x24 : ¬ p true 0 3) (_x34 : p true 2 4) (_x15 : ¬ p false 2 6) (_x20 : ¬ p false 4 6) (_x39 : p true 3 6) (_x41 : p true 4 6) (_x6 : p false 0 6) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : ¬ p true 3 4 := fun t => c20878 h t
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c21062 h t _x39 _x41 _x6)
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c21032 h t _x6)
  have h5 : ¬ p true 2 3 := fun t => c633 h _x25 _x23 t _x39 _x42 _x40
  have h6 : ¬ p true 3 5 := fun t => c649 h _x25 _x23 h3 t _x39 _x41
  have h7 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h5)
  have h8 : ¬ p true 1 6 := fun t => c21064 h t h6 h5 _x25 _x23 _x42 _x40 _x24 _x34 h3
  have h9 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h8)
  have h10 : ¬ p false 0 5 := fun t => c18887 h _x6 h7 h9 t h4
  have h11 : p true 0 5 := Classical.byContradiction (fun t => c5 h h10 t)
  have h12 : ¬ p true 1 2 := fun t => c14254 h _x14 _x24 _x20 h11 _x25 _x42 _x15 h1 t
  have h13 : p true 0 1 := Classical.byContradiction (fun t => c1251 h t h12 h0 h8 _x24 h5 h1 h6)
  have h14 : p true 1 4 := Classical.byContradiction (fun t => c1241 h h12 t h0 h8 _x24 h5 h1 h6)
  exact c401 h _x23 h13 h14 _x40 _x42 h2
theorem c21066 (_x30 : p true 1 4) (_x22 : ¬ p true 0 1) (_x32 : p true 1 6) (_x25 : ¬ p true 0 4) (_x23 : p true 0 2) (_x42 : p true 5 6) (_x40 : p true 4 5) (_x34 : p true 2 4) (_x35 : p true 2 5) (_x39 : p true 3 6) (_x29 : ¬ p true 1 3) : False := by
  have h0 : ¬ p true 3 4 := fun t => c20878 h t
  have h1 : ¬ p true 3 5 := fun t => c831 h _x32 _x30 _x34 _x35 t _x39
  have h2 : ¬ p true 2 3 := fun t => c843 h _x32 _x30 _x40 _x35 t _x39
  have h3 : ¬ p true 0 6 := fun t => c455 h t _x23 _x35 _x40 _x30 _x32
  have h4 : ¬ p true 0 5 := fun t => c445 h t _x23 _x34 _x30 _x32 _x42
  exact c996 h _x22 _x25 h4 h3 _x29 h2 h0 h1
theorem c21067 (_x2 : ¬ p false 0 2) (_x42 : p true 5 6) (_x14 : ¬ p false 2 5) (_x40 : p true 4 5) (_x24 : ¬ p true 0 3) (_x34 : p true 2 4) (_x3 : p false 0 3) (_x20 : ¬ p false 4 6) (_x39 : p true 3 6) (_x41 : p true 4 6) (_x6 : p false 0 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h2 : ¬ p true 3 4 := fun t => c20878 h t
  have h3 : ¬ p true 1 5 := fun t => c19482 h t
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c21032 h t _x6)
  have h5 : ¬ p false 2 6 := fun t => c19016 h h0 _x6 h4 _x3 t
  have h6 : p true 2 5 := Classical.byContradiction (fun t => c21062 h t _x39 _x41 _x6)
  have h7 : ¬ p true 1 3 := fun t => c20933 h t _x6
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c20924 h t _x6)
  have h9 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h10 : ¬ p true 0 4 := fun t => c21065 h t h9 _x42 _x14 _x40 _x24 _x34 h5 _x20 _x39 _x41 _x6
  have h11 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h10)
  have h12 : ¬ p false 1 6 := fun t => c598 h _x6 h11 h1 h4 h0 t
  have h13 : p true 1 6 := Classical.byContradiction (fun t => c11 h h12 t)
  have h14 : ¬ p true 0 1 := fun t => c425 h h9 t h13 _x41 _x40 h6
  have h15 : ¬ p true 1 4 := fun t => c21066 h t h14 h13 h10 h9 _x42 _x40 _x34 h6 _x39 h7
  have h16 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h15)
  have h17 : ¬ p false 0 5 := fun t => c19603 h h11 h12 h4 t _x2 _x6 h8 _x3 h16
  have h18 : p true 0 5 := Classical.byContradiction (fun t => c5 h h17 t)
  have h19 : ¬ p true 3 5 := fun t => c643 h h18 h9 _x34 _x41 _x39 t
  have h20 : ¬ p true 2 3 := fun t => c631 h h18 h9 t _x39 _x41 _x40
  have h21 : ¬ p true 1 2 := fun t => c439 h h18 h9 t h13 _x41 _x40
  exact c1261 h h14 h21 h15 h3 _x24 h20 h2 h19
theorem c21068 (_x2 : p false 0 2) (_x14 : ¬ p false 2 5) (_x3 : p false 0 3) (_x1 : p false 0 1) (_x6 : p false 0 6) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c21032 h t _x6)
  have h3 : ¬ p false 2 6 := fun t => c19016 h h1 _x6 h2 _x3 t
  have h4 : ¬ p false 4 6 := fun t => c526 h _x6 _x1 h1 h2 h0 t
  have h5 : ¬ p false 3 6 := fun t => c19013 h h1 _x6 t h2 _x2
  exact c5002 h h5 h4 _x14 h3 _x3 _x2 _x1
theorem c21069 (_x40 : p true 4 5) (_x24 : ¬ p true 0 3) (_x34 : p true 2 4) (_x3 : p false 0 3) (_x1 : p false 0 1) (_x39 : p true 3 6) (_x41 : p true 4 6) (_x6 : p false 0 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c21032 h t _x6)
  have h3 : ¬ p false 2 6 := fun t => c19016 h h0 _x6 h2 _x3 t
  have h4 : ¬ p false 4 6 := fun t => c526 h _x6 _x1 h0 h2 h1 t
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c20924 h t _x6)
  have h6 : ¬ p false 2 5 := fun t => c21063 h t _x40 _x24 _x34 _x3 _x1 _x39 _x41 _x6
  have h7 : ¬ p false 0 2 := fun t => c21068 h t h6 _x3 _x1 _x6
  have h8 : ¬ p true 5 6 := fun t => c21067 h h7 t h6 _x40 _x24 _x34 _x3 h4 _x39 _x41 _x6
  have h9 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h8)
  have h10 : ¬ p false 0 4 := fun t => c594 h _x6 t h1 h5 h0 h9
  have h11 : ¬ p false 1 4 := fun t => c514 h _x6 _x1 t h1 h2 h9
  have h12 : ¬ p false 2 3 := fun t => c18977 h h0 h9 _x6 _x3 t
  have h13 : ¬ p false 4 5 := fun t => c502 h _x6 _x1 h5 h1 t h9
  exact c1469 h h7 h12 h6 h3 h10 h11 h13 h4
theorem c21070 (_x24 : ¬ p true 0 3) (_x34 : p true 2 4) (_x3 : p false 0 3) (_x1 : p false 0 1) (_x39 : p true 3 6) (_x41 : p true 4 6) (_x6 : p false 0 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h2 : ¬ p true 3 4 := fun t => c20878 h t
  have h3 : ¬ p true 1 5 := fun t => c19482 h t
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c21032 h t _x6)
  have h5 : ¬ p false 2 6 := fun t => c19016 h h0 _x6 h4 _x3 t
  have h6 : ¬ p false 4 6 := fun t => c526 h _x6 _x1 h0 h4 h1 t
  have h7 : p true 2 5 := Classical.byContradiction (fun t => c21062 h t _x39 _x41 _x6)
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c20924 h t _x6)
  have h9 : ¬ p true 4 5 := fun t => c21069 h t _x24 _x34 _x3 _x1 _x39 _x41 _x6
  have h10 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h9)
  have h11 : ¬ p false 3 6 := fun t => c530 h _x6 _x1 h0 h10 h1 t
  have h12 : ¬ p false 5 6 := fun t => c502 h _x6 _x1 h8 h1 h10 t
  have h13 : ¬ p false 0 2 := fun t => c18952 h h0 h1 h10 t _x3
  have h14 : ¬ p false 2 4 := fun t => c19026 h _x1 _x3 h10 t h4
  have h15 : ¬ p false 1 6 := fun t => c566 h _x6 _x3 h1 h10 h0 t
  have h16 : ¬ p false 2 5 := fun t => c18898 h _x1 h1 _x3 t h10
  have h17 : p true 5 6 := Classical.byContradiction (fun t => c21 h h12 t)
  have h18 : p true 0 2 := Classical.byContradiction (fun t => c2 h h13 t)
  have h19 : p false 2 3 := Classical.byContradiction (fun t => c1567 h h13 t h14 h16 h15 h11 h6 h12)
  have h20 : p true 1 6 := Classical.byContradiction (fun t => c11 h h15 t)
  have h21 : ¬ p false 0 4 := fun t => c18899 h h19 t _x1 h4 h10
  have h22 : ¬ p false 0 5 := fun t => c18939 h h19 h1 t h10 _x1
  have h23 : p true 0 4 := Classical.byContradiction (fun t => c4 h h21 t)
  have h24 : p true 0 5 := Classical.byContradiction (fun t => c5 h h22 t)
  have h25 : ¬ p true 3 5 := fun t => c649 h h23 h18 h7 t _x39 _x41
  have h26 : ¬ p true 0 1 := fun t => c427 h h23 t h20 h17 h7 _x34
  have h27 : ¬ p true 1 4 := fun t => c457 h h23 h18 h7 h17 h20 t
  have h28 : ¬ p true 2 3 := fun t => c729 h h24 h23 _x41 _x39 t h7
  have h29 : ¬ p true 1 2 := fun t => c14254 h h16 _x24 h6 h24 h23 h17 h5 h2 t
  exact c1261 h h26 h29 h27 h3 _x24 h28 h2 h25
theorem c21071 (_x19 : p false 4 5) (_x5 : p false 0 5) (_x3 : p false 0 3) (_x1 : p false 0 1) (_x6 : p false 0 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h2 : ¬ p false 2 4 := fun t => c18922 h h0 h1 t _x3 _x5
  have h3 : p false 3 5 := Classical.byContradiction (fun t => c21032 h t _x6)
  have h4 : ¬ p false 4 6 := fun t => c526 h _x6 _x1 h0 h3 h1 t
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c20924 h t _x6)
  have h6 : ¬ p false 3 6 := fun t => c530 h _x6 _x1 h0 _x19 h1 t
  have h7 : ¬ p false 5 6 := fun t => c502 h _x6 _x1 h5 h1 _x19 t
  have h8 : ¬ p false 0 2 := fun t => c18952 h h0 h1 _x19 t _x3
  have h9 : ¬ p false 1 6 := fun t => c566 h _x6 _x3 h1 _x19 h0 t
  have h10 : ¬ p false 2 5 := fun t => c18898 h _x1 h1 _x3 t _x19
  have h11 : ¬ p false 2 3 := fun t => c18939 h t h1 _x5 _x19 _x1
  exact c1567 h h8 h11 h2 h10 h9 h6 h4 h7
theorem c21072 (_x34 : p true 2 4) (_x3 : p false 0 3) (_x1 : p false 0 1) (_x39 : p true 3 6) (_x41 : p true 4 6) (_x6 : p false 0 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c21032 h t _x6)
  have h2 : ¬ p false 2 6 := fun t => c19016 h h0 _x6 h1 _x3 t
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c15 h h2 t)
  have h4 : p true 2 5 := Classical.byContradiction (fun t => c21062 h t _x39 _x41 _x6)
  have h5 : p true 0 3 := Classical.byContradiction (fun t => c21070 h t _x34 _x3 _x1 _x39 _x41 _x6)
  have h6 : ¬ p true 0 5 := fun t => c703 h t h5 _x39 _x41 _x34 h4
  have h7 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h6)
  have h8 : ¬ p false 4 5 := fun t => c21071 h t h7 _x3 _x1 _x6
  have h9 : p true 4 5 := Classical.byContradiction (fun t => c19 h h8 t)
  have h10 : ¬ p true 0 4 := fun t => c701 h t h5 _x39 h3 h4 h9
  have h11 : ¬ p true 0 2 := fun t => c653 h h5 t h4 h9 _x41 _x39
  have h12 : ¬ p false 0 2 := fun t => c17407 h h10 _x3 t
  exact c2 h h12 h11
theorem c21073 (_x3 : p false 0 3) (_x1 : p false 0 1) (_x39 : p true 3 6) (_x41 : p true 4 6) (_x6 : p false 0 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h2 : ¬ p true 3 4 := fun t => c20878 h t
  have h3 : ¬ p true 1 5 := fun t => c19482 h t
  have h4 : p true 2 5 := Classical.byContradiction (fun t => c21062 h t _x39 _x41 _x6)
  have h5 : p false 3 5 := Classical.byContradiction (fun t => c21032 h t _x6)
  have h6 : ¬ p false 2 6 := fun t => c19016 h h0 _x6 h5 _x3 t
  have h7 : p true 2 6 := Classical.byContradiction (fun t => c15 h h6 t)
  have h8 : ¬ p true 2 4 := fun t => c21072 h t _x3 _x1 _x39 _x41 _x6
  have h9 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h8)
  have h10 : ¬ p false 0 2 := fun t => c64 h t _x1 h0 h5 h1 h9
  have h11 : ¬ p false 0 5 := fun t => c18931 h h1 _x1 h5 h9 t
  have h12 : ¬ p false 0 4 := fun t => c19003 h h0 _x3 t h5 h9
  have h13 : ¬ p false 1 6 := fun t => c18960 h h1 _x6 _x3 h9 t
  have h14 : ¬ p false 4 5 := fun t => c19026 h _x1 _x3 t h9 h5
  have h15 : p true 0 2 := Classical.byContradiction (fun t => c2 h h10 t)
  have h16 : p true 0 5 := Classical.byContradiction (fun t => c5 h h11 t)
  have h17 : p true 0 4 := Classical.byContradiction (fun t => c4 h h12 t)
  have h18 : p true 1 6 := Classical.byContradiction (fun t => c11 h h13 t)
  have h19 : p true 4 5 := Classical.byContradiction (fun t => c19 h h14 t)
  have h20 : ¬ p true 2 3 := fun t => c729 h h16 h17 _x41 _x39 t h4
  have h21 : ¬ p true 1 2 := fun t => c487 h h16 h17 _x41 h18 t h4
  have h22 : ¬ p true 1 4 := fun t => c473 h h16 h17 t h18 h7 h4
  have h23 : ¬ p true 3 5 := fun t => c649 h h17 h15 h4 t _x39 _x41
  have h24 : ¬ p true 0 1 := fun t => c425 h h15 t h18 _x41 h19 h4
  have h25 : ¬ p true 0 3 := fun t => c701 h h17 t _x39 h7 h4 h19
  exact c1261 h h24 h21 h22 h3 h25 h20 h2 h23
theorem c21074 (_x2 : p false 0 2) (_x24 : p true 0 3) (_x1 : p false 0 1) (_x35 : p true 2 5) (_x39 : p true 3 6) (_x6 : p false 0 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c21032 h t _x6)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c20924 h t _x6)
  have h4 : ¬ p false 5 6 := fun t => c18976 h t _x6 h2 _x2 h3
  have h5 : ¬ p false 0 4 := fun t => c18994 h h0 h1 _x2 h2 t
  have h6 : ¬ p false 2 4 := fun t => c64 h _x2 _x1 h0 h2 h1 t
  have h7 : p true 5 6 := Classical.byContradiction (fun t => c21 h h4 t)
  have h8 : p true 0 4 := Classical.byContradiction (fun t => c4 h h5 t)
  have h9 : p true 2 4 := Classical.byContradiction (fun t => c13 h h6 t)
  exact c705 h h8 _x24 _x39 h7 _x35 h9
theorem c21075 (_x34 : p true 2 4) (_x1 : p false 0 1) (_x39 : p true 3 6) (_x41 : p true 4 6) (_x6 : p false 0 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c20924 h t _x6)
  have h3 : ¬ p false 0 3 := fun t => c21073 h t _x1 _x39 _x41 _x6
  have h4 : p true 0 3 := Classical.byContradiction (fun t => c3 h h3 t)
  have h5 : p true 2 5 := Classical.byContradiction (fun t => c21062 h t _x39 _x41 _x6)
  have h6 : ¬ p false 0 2 := fun t => c21074 h t h4 _x1 h5 _x39 _x6
  have h7 : p true 0 2 := Classical.byContradiction (fun t => c2 h h6 t)
  have h8 : ¬ p true 4 5 := fun t => c653 h h4 h7 h5 t _x41 _x39
  have h9 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h8)
  have h10 : ¬ p false 5 6 := fun t => c502 h _x6 _x1 h2 h1 h9 t
  have h11 : p true 5 6 := Classical.byContradiction (fun t => c21 h h10 t)
  have h12 : ¬ p false 3 6 := fun t => c530 h _x6 _x1 h0 h9 h1 t
  have h13 : p false 3 5 := Classical.byContradiction (fun t => c21032 h t _x6)
  have h14 : ¬ p false 4 6 := fun t => c526 h _x6 _x1 h0 h13 h1 t
  have h15 : ¬ p true 0 5 := fun t => c703 h t h4 _x39 _x41 _x34 h5
  have h16 : ¬ p true 0 4 := fun t => c705 h t h4 _x39 h11 h5 _x34
  have h17 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h15)
  have h18 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h16)
  have h19 : ¬ p false 2 4 := fun t => c18931 h h1 _x1 h13 t h17
  have h20 : ¬ p false 2 3 := fun t => c18939 h t h1 h17 h9 _x1
  have h21 : ¬ p false 1 6 := fun t => c620 h _x6 h17 h9 h1 h2 t
  have h22 : ¬ p false 2 5 := fun t => c18995 h h18 h1 h13 t _x1
  exact c1567 h h6 h20 h19 h22 h21 h12 h14 h10
theorem c21076 (_x1 : p false 0 1) (_x39 : p true 3 6) (_x41 : p true 4 6) (_x6 : p false 0 6) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : ¬ p true 3 4 := fun t => c20878 h t
  have h3 : ¬ p true 1 5 := fun t => c19482 h t
  have h4 : p true 2 5 := Classical.byContradiction (fun t => c21062 h t _x39 _x41 _x6)
  have h5 : p false 3 5 := Classical.byContradiction (fun t => c21032 h t _x6)
  have h6 : ¬ p true 1 3 := fun t => c20933 h t _x6
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c20924 h t _x6)
  have h8 : ¬ p false 4 6 := fun t => c526 h _x6 _x1 h1 h5 h0 t
  have h9 : ¬ p false 0 3 := fun t => c21073 h t _x1 _x39 _x41 _x6
  have h10 : p true 0 3 := Classical.byContradiction (fun t => c3 h h9 t)
  have h11 : ¬ p false 0 2 := fun t => c21074 h t h10 _x1 h4 _x39 _x6
  have h12 : p true 0 2 := Classical.byContradiction (fun t => c2 h h11 t)
  have h13 : ¬ p true 4 5 := fun t => c653 h h10 h12 h4 t _x41 _x39
  have h14 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h13)
  have h15 : ¬ p false 3 6 := fun t => c530 h _x6 _x1 h1 h14 h0 t
  have h16 : ¬ p false 5 6 := fun t => c502 h _x6 _x1 h7 h0 h14 t
  have h17 : p true 5 6 := Classical.byContradiction (fun t => c21 h h16 t)
  have h18 : ¬ p true 2 4 := fun t => c21075 h t _x1 _x39 _x41 _x6
  have h19 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h18)
  have h20 : ¬ p false 0 5 := fun t => c18931 h h0 _x1 h5 h19 t
  have h21 : ¬ p false 2 6 := fun t => c158 h _x6 _x1 h7 h0 h19 t
  have h22 : p true 0 5 := Classical.byContradiction (fun t => c5 h h20 t)
  have h23 : p true 2 6 := Classical.byContradiction (fun t => c15 h h21 t)
  have h24 : p false 0 4 := Classical.byContradiction (fun t => c1112 h h11 h9 t h20 h21 h15 h8 h16)
  have h25 : ¬ p false 2 3 := fun t => c62 h h24 _x1 h1 h5 t h19
  have h26 : ¬ p false 1 6 := fun t => c598 h _x6 h24 h0 h5 h1 t
  have h27 : ¬ p true 0 4 := fun t => c14220 h h4 _x1 h10 _x41 h19 h24 t h17 h1 h23
  have h28 : p true 2 3 := Classical.byContradiction (fun t => c12 h h25 t)
  have h29 : p true 1 6 := Classical.byContradiction (fun t => c11 h h26 t)
  have h30 : ¬ p true 0 1 := fun t => c303 h h22 t h29 _x39 h28 h4
  have h31 : ¬ p true 1 2 := fun t => c357 h h22 h10 h28 t h29 h17
  exact c1311 h h30 h31 h6 h3 h27 h18 h2 h13
theorem c21077 (_x20 : ¬ p false 4 6) (_x11 : ¬ p false 1 6) (_x9 : p false 1 4) (_x21 : ¬ p false 5 6) (_x19 : p false 4 5) (_x13 : p false 2 4) (_x2 : ¬ p false 0 2) (_x1 : ¬ p false 0 1) (_x6 : p false 0 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c20924 h t _x6)
  have h2 : ¬ p false 0 4 := fun t => c17144 h t h1 _x1
  have h3 : p false 3 5 := Classical.byContradiction (fun t => c21032 h t _x6)
  have h4 : p false 0 3 := Classical.byContradiction (fun t => c19697 h _x21 _x20 _x2 h3 _x11 t h2 _x1 _x13 _x9)
  have h5 : p false 2 6 := Classical.byContradiction (fun t => c17266 h _x13 _x21 _x2 h3 _x19 _x20 t h1 _x1)
  exact c19016 h h0 _x6 h3 h4 h5
theorem c21078 (_x11 : ¬ p false 1 6) (_x5 : ¬ p false 0 5) (_x9 : p false 1 4) (_x21 : ¬ p false 5 6) (_x19 : p false 4 5) (_x13 : p false 2 4) (_x2 : ¬ p false 0 2) (_x1 : ¬ p false 0 1) (_x35 : p true 2 5) (_x6 : p false 0 6) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c20924 h t _x6)
  have h3 : ¬ p false 0 4 := fun t => c17144 h t h2 _x1
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c21032 h t _x6)
  have h5 : p false 4 6 := Classical.byContradiction (fun t => c21077 h t _x11 _x9 _x21 _x19 _x13 _x2 _x1 _x6)
  have h6 : ¬ p false 3 6 := fun t => c19014 h h1 h5 t _x13 h4
  have h7 : ¬ p false 2 6 := fun t => c19018 h h1 h5 t h4 h0
  have h8 : ¬ p false 0 3 := fun t => c18961 h h5 _x6 _x13 t h2
  exact c17156 h _x11 h6 _x5 h0 h8 h1 _x35 h5 h7 h3 _x1
theorem c21079 (_x5 : ¬ p false 0 5) (_x12 : p false 2 3) (_x9 : p false 1 4) (_x21 : ¬ p false 5 6) (_x40 : ¬ p true 4 5) (_x34 : ¬ p true 2 4) (_x2 : ¬ p false 0 2) (_x1 : ¬ p false 0 1) (_x35 : p true 2 5) (_x39 : p true 3 6) (_x6 : p false 0 6) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h1 : ¬ p true 3 4 := fun t => c20878 h t
  have h2 : ¬ p true 1 5 := fun t => c19482 h t
  have h3 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h4 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h6 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h7 : p false 3 5 := Classical.byContradiction (fun t => c21032 h t _x6)
  have h8 : ¬ p true 1 3 := fun t => c20933 h t _x6
  have h9 : p false 1 3 := Classical.byContradiction (fun t => c20924 h t _x6)
  have h10 : p false 1 6 := Classical.byContradiction (fun t => c21078 h t _x5 _x9 _x21 h5 h6 _x2 _x1 _x35 _x6)
  have h11 : ¬ p false 2 6 := fun t => c856 h h10 h3 h7 h0 h6 t
  have h12 : ¬ p false 0 3 := fun t => c566 h _x6 t h0 h5 h3 h10
  have h13 : ¬ p false 4 6 := fun t => c17218 h _x34 h10 h2 _x40 h1 h8 _x39 h6 h4 h7 _x35 h5 t h9 _x1
  have h14 : ¬ p false 3 6 := fun t => c858 h h10 h3 h5 h6 _x12 t
  exact c1127 h _x1 _x2 h12 _x5 h11 h14 h13 _x21
theorem c21080 (_x21 : ¬ p false 5 6) (_x24 : p true 0 3) (_x34 : ¬ p true 2 4) (_x2 : ¬ p false 0 2) (_x39 : p true 3 6) (_x41 : p true 4 6) (_x6 : p false 0 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c21062 h t _x39 _x41 _x6)
  have h4 : ¬ p true 4 5 := fun t => c653 h _x24 h2 h3 t _x41 _x39
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h4)
  have h6 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c20924 h t _x6)
  have h8 : ¬ p false 0 1 := fun t => c21076 h t _x39 _x41 _x6
  have h9 : ¬ p false 0 4 := fun t => c17144 h t h7 h8
  have h10 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t h8)
  have h11 : p true 0 1 := Classical.byContradiction (fun t => c1 h h8 t)
  have h12 : p false 3 5 := Classical.byContradiction (fun t => c21032 h t _x6)
  have h13 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h14 : ¬ p true 1 4 := fun t => c405 h h2 h11 t _x41 h13 h3
  have h15 : ¬ p true 2 3 := fun t => c677 h h10 _x24 t h3 h13 _x41
  have h16 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h14)
  have h17 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h15)
  have h18 : p false 0 5 := Classical.byContradiction (fun t => c21079 h t h17 h16 _x21 h4 _x34 _x2 h8 h3 _x39 _x6)
  have h19 : ¬ p false 4 6 := fun t => c610 h _x6 h18 h0 h7 h1 t
  have h20 : ¬ p false 0 3 := fun t => c18922 h h0 h1 h6 t h18
  have h21 : ¬ p false 1 6 := fun t => c620 h _x6 h18 h5 h1 h7 t
  exact c19697 h _x21 h19 _x2 h12 h21 h20 h9 h8 h6 h16
theorem c21081 (_x24 : p true 0 3) (_x34 : ¬ p true 2 4) (_x2 : ¬ p false 0 2) (_x39 : p true 3 6) (_x41 : p true 4 6) (_x6 : p false 0 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h2 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h3 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c20924 h t _x6)
  have h5 : ¬ p false 0 1 := fun t => c21076 h t _x39 _x41 _x6
  have h6 : ¬ p false 0 4 := fun t => c17144 h t h4 h5
  have h7 : p true 2 5 := Classical.byContradiction (fun t => c21062 h t _x39 _x41 _x6)
  have h8 : p false 3 5 := Classical.byContradiction (fun t => c21032 h t _x6)
  have h9 : ¬ p true 4 5 := fun t => c653 h _x24 h3 h7 t _x41 _x39
  have h10 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h9)
  have h11 : p false 5 6 := Classical.byContradiction (fun t => c21080 h t _x24 _x34 _x2 _x39 _x41 _x6)
  have h12 : ¬ p false 2 6 := fun t => c804 h h0 h4 h1 h2 t h11
  have h13 : ¬ p false 4 6 := fun t => c18980 h t h11 h4 h2 h8
  have h14 : ¬ p false 3 6 := fun t => c18891 h h0 t h11 h2 h1
  have h15 : ¬ p false 1 6 := fun t => c18979 h h11 h1 t h2 h8
  have h16 : ¬ p false 0 3 := fun t => c17272 h h2 t h11 _x2 h8 h10 h7 h13 h12 h4 h5
  exact c1136 h h5 _x2 h16 h6 h15 h12 h14 h13
theorem c21082 (_x34 : ¬ p true 2 4) (_x2 : ¬ p false 0 2) (_x39 : p true 3 6) (_x41 : p true 4 6) (_x6 : p false 0 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c20924 h t _x6)
  have h3 : ¬ p false 0 1 := fun t => c21076 h t _x39 _x41 _x6
  have h4 : ¬ p false 0 4 := fun t => c17144 h t h2 h3
  have h5 : p false 3 5 := Classical.byContradiction (fun t => c21032 h t _x6)
  have h6 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h7 : ¬ p true 0 3 := fun t => c21081 h t _x34 _x2 _x39 _x41 _x6
  have h8 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h7)
  have h9 : ¬ p false 2 6 := fun t => c19016 h h0 _x6 h5 h8 t
  have h10 : ¬ p false 4 6 := fun t => c18670 h t h3 h2 h9 h8 h6
  have h11 : ¬ p false 0 5 := fun t => c18922 h h0 h1 h6 h8 t
  have h12 : ¬ p false 1 6 := fun t => c18960 h h1 _x6 h8 h6 t
  have h13 : p false 5 6 := Classical.byContradiction (fun t => c1124 h h3 _x2 h4 h11 h12 h9 h10 t)
  have h14 : p false 3 6 := Classical.byContradiction (fun t => c1126 h h3 _x2 h4 h11 h12 h9 t h10)
  exact c18891 h h0 h14 h13 h6 h1
theorem c21083 (_x21 : p false 5 6) (_x13 : p false 2 4) (_x2 : ¬ p false 0 2) (_x1 : ¬ p false 0 1) (_x6 : p false 0 6) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c20924 h t _x6)
  have h3 : ¬ p false 0 4 := fun t => c17144 h t h2 _x1
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c21032 h t _x6)
  have h5 : ¬ p false 2 6 := fun t => c804 h h1 h2 h0 _x13 t _x21
  have h6 : ¬ p false 4 6 := fun t => c18980 h t _x21 h2 _x13 h4
  have h7 : ¬ p false 3 6 := fun t => c18891 h h1 t _x21 _x13 h0
  have h8 : ¬ p false 1 6 := fun t => c18979 h _x21 h0 t _x13 h4
  have h9 : p false 0 3 := Classical.byContradiction (fun t => c1136 h _x1 _x2 t h3 h8 h5 h7 h6)
  have h10 : p false 0 5 := Classical.byContradiction (fun t => c1126 h _x1 _x2 h3 t h8 h5 h7 h6)
  exact c18922 h h1 h0 _x13 h9 h10
theorem c21085 (_x42 : p true 5 6) (_x2 : ¬ p false 0 2) (_x39 : p true 3 6) (_x41 : p true 4 6) (_x6 : p false 0 6) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : ¬ p true 3 4 := fun t => c20878 h t
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h3 : p true 2 4 := Classical.byContradiction (fun t => c21082 h t _x2 _x39 _x41 _x6)
  have h4 : p true 2 5 := Classical.byContradiction (fun t => c21062 h t _x39 _x41 _x6)
  have h5 : ¬ p false 0 1 := fun t => c21076 h t _x39 _x41 _x6
  have h6 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t h5)
  have h7 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h8 : ¬ p true 3 5 := fun t => c649 h h6 h7 h4 t _x39 _x41
  have h9 : p true 0 1 := Classical.byContradiction (fun t => c1 h h5 t)
  have h10 : p false 3 5 := Classical.byContradiction (fun t => c21032 h t _x6)
  have h11 : ¬ p true 1 4 := fun t => c405 h h7 h9 t _x41 _x42 h4
  have h12 : ¬ p true 1 2 := fun t => c389 h h6 h9 t h4 _x42 _x41
  have h13 : ¬ p true 1 6 := fun t => c427 h h6 h9 t _x42 h4 h3
  have h14 : ¬ p true 0 3 := fun t => c705 h h6 t _x39 _x42 h4 h3
  have h15 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h11)
  have h16 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h13)
  have h17 : p true 2 3 := Classical.byContradiction (fun t => c1241 h h12 h11 h0 h13 h14 t h1 h8)
  have h18 : ¬ p false 0 5 := fun t => c616 h _x6 t h10 h2 h15 h16
  have h19 : ¬ p true 0 5 := fun t => c729 h t h6 _x41 _x39 h17 h4
  exact c5 h h18 h19
theorem c21086 (_x3 : p false 0 3) (_x2 : ¬ p false 0 2) (_x39 : p true 3 6) (_x41 : p true 4 6) (_x6 : p false 0 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h2 : ¬ p true 5 6 := fun t => c21085 h t _x2 _x39 _x41 _x6
  have h3 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h2)
  have h4 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h5 : ¬ p false 0 1 := fun t => c21076 h t _x39 _x41 _x6
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c1 h h5 t)
  have h7 : ¬ p false 2 3 := fun t => c18977 h h0 h3 _x6 _x3 t
  have h8 : ¬ p false 1 4 := fun t => c562 h _x6 _x3 h1 t h0 h3
  have h9 : p true 2 3 := Classical.byContradiction (fun t => c12 h h7 t)
  have h10 : p true 1 4 := Classical.byContradiction (fun t => c9 h h8 t)
  exact c177 h h4 h6 h10 _x41 _x39 h9
theorem c21087 (_x2 : ¬ p false 0 2) (_x39 : p true 3 6) (_x41 : p true 4 6) (_x6 : p false 0 6) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : ¬ p false 0 1 := fun t => c21076 h t _x39 _x41 _x6
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c21062 h t _x39 _x41 _x6)
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c20924 h t _x6)
  have h5 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h6 : p true 2 4 := Classical.byContradiction (fun t => c21082 h t _x2 _x39 _x41 _x6)
  have h7 : ¬ p false 0 3 := fun t => c21086 h t _x2 _x39 _x41 _x6
  have h8 : p true 0 3 := Classical.byContradiction (fun t => c3 h h7 t)
  have h9 : ¬ p true 4 5 := fun t => c653 h h8 h5 h3 t _x41 _x39
  have h10 : ¬ p true 0 5 := fun t => c703 h t h8 _x39 _x41 h6 h3
  have h11 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h9)
  have h12 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h10)
  have h13 : ¬ p false 1 6 := fun t => c620 h _x6 h12 h11 h0 h4 t
  have h14 : ¬ p false 4 6 := fun t => c610 h _x6 h12 h1 h4 h0 t
  have h15 : p false 3 6 := Classical.byContradiction (fun t => c21053 h h7 _x2 t h12 h14 h2 h6 _x39 _x6)
  have h16 : p true 1 6 := Classical.byContradiction (fun t => c11 h h13 t)
  have h17 : ¬ p false 1 4 := fun t => c612 h _x6 h12 h1 t h0 h15
  have h18 : ¬ p true 1 4 := fun t => c213 h h8 h5 h6 t h16 _x39
  exact c9 h h17 h18
theorem c21088 (_x24 : p true 0 3) (_x2 : p false 0 2) (_x1 : ¬ p false 0 1) (_x35 : p true 2 5) (_x39 : p true 3 6) (_x6 : p false 0 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c20924 h t _x6)
  have h3 : p false 3 5 := Classical.byContradiction (fun t => c21032 h t _x6)
  have h4 : ¬ p false 5 6 := fun t => c18976 h t _x6 h3 _x2 h2
  have h5 : p true 5 6 := Classical.byContradiction (fun t => c21 h h4 t)
  have h6 : ¬ p false 3 6 := fun t => c19013 h h0 _x6 t h3 _x2
  have h7 : ¬ p false 4 6 := fun t => c18962 h t _x6 h2 h1 _x2
  have h8 : ¬ p false 0 4 := fun t => c17144 h t h2 _x1
  have h9 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h10 : ¬ p true 2 4 := fun t => c705 h h9 _x24 _x39 h5 _x35 t
  have h11 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h10)
  have h12 : ¬ p false 1 6 := fun t => c214 h _x6 _x2 h11 h1 h2 t
  have h13 : ¬ p false 0 5 := fun t => c94 h t _x2 h11 h1 h2 h0
  have h14 : p true 1 6 := Classical.byContradiction (fun t => c11 h h12 t)
  have h15 : p false 0 3 := Classical.byContradiction (fun t => c1118 h _x1 t h8 h13 h12 h6 h7 h4)
  have h16 : ¬ p false 4 5 := fun t => c18952 h h0 h1 t _x2 h15
  have h17 : ¬ p true 4 5 := fun t => c17288 h _x39 _x24 h11 h15 h14 h5 h3 _x2 t _x1
  exact c19 h h16 h17
theorem c21089 (_x39 : p true 3 6) (_x41 : p true 4 6) (_x6 : p false 0 6) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : ¬ p true 1 5 := fun t => c19482 h t
  have h3 : p false 3 5 := Classical.byContradiction (fun t => c21032 h t _x6)
  have h4 : ¬ p true 1 3 := fun t => c20933 h t _x6
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c20924 h t _x6)
  have h6 : p true 2 5 := Classical.byContradiction (fun t => c21062 h t _x39 _x41 _x6)
  have h7 : ¬ p false 0 1 := fun t => c21076 h t _x39 _x41 _x6
  have h8 : p true 0 1 := Classical.byContradiction (fun t => c1 h h7 t)
  have h9 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t h7)
  have h10 : p false 0 2 := Classical.byContradiction (fun t => c21087 h t _x39 _x41 _x6)
  have h11 : ¬ p false 5 6 := fun t => c18976 h t _x6 h3 h10 h5
  have h12 : p true 5 6 := Classical.byContradiction (fun t => c21 h h11 t)
  have h13 : ¬ p true 1 2 := fun t => c389 h h9 h8 t h6 h12 _x41
  have h14 : ¬ p true 0 3 := fun t => c21088 h t h10 h7 h6 _x39 _x6
  have h15 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h14)
  have h16 : ¬ p false 2 6 := fun t => c19016 h h1 _x6 h3 h15 t
  have h17 : ¬ p false 4 5 := fun t => c18952 h h1 h0 t h10 h15
  have h18 : p true 2 6 := Classical.byContradiction (fun t => c15 h h16 t)
  have h19 : p true 4 5 := Classical.byContradiction (fun t => c19 h h17 t)
  have h20 : ¬ p true 1 6 := fun t => c421 h h9 h8 t h18 h6 h19
  have h21 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h20)
  have h22 : ¬ p false 2 3 := fun t => c326 h _x6 h10 t h3 h1 h21
  have h23 : p true 2 3 := Classical.byContradiction (fun t => c12 h h22 t)
  have h24 : ¬ p true 0 5 := fun t => c729 h t h9 _x41 _x39 h23 h6
  have h25 : ¬ p true 0 2 := fun t => c633 h h9 t h23 _x39 h12 h19
  have h26 : ¬ p true 0 6 := fun t => c723 h t h9 h19 h6 h23 _x39
  exact c899 h h25 h14 h24 h26 h13 h4 h2 h20
theorem c21090 (_x42 : p true 5 6) (_x22 : p true 0 1) (_x32 : ¬ p true 1 6) (_x35 : p true 2 5) (_x25 : p true 0 4) (_x24 : ¬ p true 0 3) (_x23 : p true 0 2) (_x39 : ¬ p true 3 6) (_x41 : p true 4 6) : False := by
  have h0 : ¬ p true 3 4 := fun t => c20878 h t
  have h1 : ¬ p true 1 5 := fun t => c19482 h t
  have h2 : ¬ p true 1 2 := fun t => c389 h _x25 _x22 t _x35 _x42 _x41
  have h3 : ¬ p true 1 4 := fun t => c405 h _x23 _x22 t _x41 _x42 _x35
  have h4 : p true 2 3 := Classical.byContradiction (fun t => c1240 h h2 h3 h1 _x32 _x24 t h0 _x39)
  have h5 : p true 3 5 := Classical.byContradiction (fun t => c1238 h h2 h3 h1 _x32 _x24 h0 t _x39)
  exact c629 h _x25 _x23 h4 h5 _x42 _x41
theorem c21091 (_x22 : p true 0 1) (_x32 : ¬ p true 1 6) (_x11 : p false 1 6) (_x24 : ¬ p true 0 3) (_x41 : p true 4 6) (_x6 : p false 0 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c21032 h t _x6)
  have h3 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h4 : ¬ p false 2 5 := fun t => c19017 h _x6 h3 _x11 t h2
  have h5 : p true 2 5 := Classical.byContradiction (fun t => c14 h h4 t)
  have h6 : ¬ p false 0 4 := fun t => c598 h _x6 t h1 h2 h0 _x11
  have h7 : p true 0 4 := Classical.byContradiction (fun t => c4 h h6 t)
  have h8 : ¬ p false 4 5 := fun t => c566 h _x6 h3 h1 t h0 _x11
  have h9 : ¬ p false 2 6 := fun t => c19016 h h0 _x6 h2 h3 t
  have h10 : p true 2 6 := Classical.byContradiction (fun t => c15 h h9 t)
  have h11 : ¬ p true 3 6 := fun t => c21089 h t _x41 _x6
  have h12 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h11)
  have h13 : ¬ p false 0 2 := fun t => c19013 h h0 _x6 h12 h2 t
  have h14 : p true 0 2 := Classical.byContradiction (fun t => c2 h h13 t)
  have h15 : p false 1 3 := Classical.byContradiction (fun t => c20924 h t _x6)
  have h16 : ¬ p true 5 6 := fun t => c21090 h t _x22 _x32 h5 h7 _x24 h14 h11 _x41
  have h17 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h16)
  have h18 : ¬ p false 2 3 := fun t => c18977 h h0 h17 _x6 h3 t
  have h19 : ¬ p false 1 4 := fun t => c562 h _x6 h3 h1 t h0 h17
  have h20 : ¬ p false 0 5 := fun t => c20716 h h8 h2 t h17 _x11 h18 h3 h9 _x6 h6 h15 h12
  have h21 : p true 1 4 := Classical.byContradiction (fun t => c9 h h19 t)
  have h22 : p true 0 5 := Classical.byContradiction (fun t => c5 h h20 t)
  exact c403 h h22 _x22 h21 _x41 h10 h5
theorem c21092 (_x21 : p false 5 6) (_x1 : p false 0 1) (_x14 : ¬ p false 2 5) (_x19 : ¬ p false 4 5) (_x4 : ¬ p false 0 4) (_x15 : ¬ p false 2 6) (_x2 : ¬ p false 0 2) (_x6 : p false 0 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c21032 h t _x6)
  have h3 : ¬ p false 4 6 := fun t => c526 h _x6 _x1 h0 h2 h1 t
  have h4 : ¬ p false 1 4 := fun t => c514 h _x6 _x1 t h1 h2 _x21
  have h5 : ¬ p false 2 3 := fun t => c18975 h _x6 _x21 t h2 _x1
  exact c1469 h _x2 h5 _x14 _x15 _x4 h4 _x19 h3
theorem c21093 (_x12 : ¬ p false 2 3) (_x32 : ¬ p true 1 6) (_x11 : p false 1 6) (_x24 : ¬ p true 0 3) (_x41 : p true 4 6) (_x6 : p false 0 6) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : ¬ p true 3 4 := fun t => c20878 h t
  have h3 : ¬ p true 1 5 := fun t => c19482 h t
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c21032 h t _x6)
  have h5 : ¬ p true 3 6 := fun t => c21089 h t _x41 _x6
  have h6 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h5)
  have h7 : ¬ p false 0 2 := fun t => c19013 h h1 _x6 h6 h4 t
  have h8 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h9 : ¬ p false 2 6 := fun t => c19016 h h1 _x6 h4 h8 t
  have h10 : ¬ p false 0 4 := fun t => c598 h _x6 t h0 h4 h1 _x11
  have h11 : ¬ p false 4 5 := fun t => c566 h _x6 h8 h0 t h1 _x11
  have h12 : ¬ p false 2 5 := fun t => c19017 h _x6 h8 _x11 t h4
  have h13 : ¬ p true 0 1 := fun t => c21091 h t _x32 _x11 _x24 _x41 _x6
  have h14 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h13)
  have h15 : ¬ p false 5 6 := fun t => c21092 h t h14 h12 h11 h10 h9 h7 _x6
  have h16 : p true 5 6 := Classical.byContradiction (fun t => c21 h h15 t)
  have h17 : ¬ p false 2 4 := fun t => c18960 h h0 _x6 h8 t _x11
  have h18 : p true 2 4 := Classical.byContradiction (fun t => c13 h h17 t)
  have h19 : p true 0 4 := Classical.byContradiction (fun t => c4 h h10 t)
  have h20 : p true 0 2 := Classical.byContradiction (fun t => c2 h h7 t)
  have h21 : p false 1 3 := Classical.byContradiction (fun t => c20924 h t _x6)
  have h22 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h23 : p false 1 4 := Classical.byContradiction (fun t => c20459 h h10 _x12 _x6 h8 h9 h4 t h14 h21 h6)
  have h24 : ¬ p true 3 5 := fun t => c629 h h19 h20 h22 t h16 _x41
  have h25 : ¬ p true 1 2 := fun t => c13287 h h23 _x41 _x6 h5 h20 h18 h1 h0 h22 _x24 h24 t h14
  exact c1248 h h13 h25 h3 _x32 _x24 h2 h24 h5
theorem c21094 (_x32 : ¬ p true 1 6) (_x11 : p false 1 6) (_x24 : ¬ p true 0 3) (_x41 : p true 4 6) (_x6 : p false 0 6) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : ¬ p true 3 4 := fun t => c20878 h t
  have h3 : ¬ p true 1 5 := fun t => c19482 h t
  have h4 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h5 : ¬ p false 4 5 := fun t => c566 h _x6 h4 h0 t h1 _x11
  have h6 : p true 4 5 := Classical.byContradiction (fun t => c19 h h5 t)
  have h7 : ¬ p false 2 4 := fun t => c18960 h h0 _x6 h4 t _x11
  have h8 : p true 2 4 := Classical.byContradiction (fun t => c13 h h7 t)
  have h9 : p false 3 5 := Classical.byContradiction (fun t => c21032 h t _x6)
  have h10 : ¬ p false 0 4 := fun t => c598 h _x6 t h0 h9 h1 _x11
  have h11 : p true 0 4 := Classical.byContradiction (fun t => c4 h h10 t)
  have h12 : ¬ p false 2 5 := fun t => c19017 h _x6 h4 _x11 t h9
  have h13 : ¬ p false 2 6 := fun t => c19016 h h1 _x6 h9 h4 t
  have h14 : p true 2 6 := Classical.byContradiction (fun t => c15 h h13 t)
  have h15 : ¬ p true 3 6 := fun t => c21089 h t _x41 _x6
  have h16 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h15)
  have h17 : ¬ p false 0 2 := fun t => c19013 h h1 _x6 h16 h9 t
  have h18 : p true 0 2 := Classical.byContradiction (fun t => c2 h h17 t)
  have h19 : ¬ p true 0 1 := fun t => c21091 h t _x32 _x11 _x24 _x41 _x6
  have h20 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h19)
  have h21 : ¬ p false 4 6 := fun t => c526 h _x6 h20 h1 h9 h0 t
  have h22 : ¬ p false 5 6 := fun t => c21092 h t h20 h12 h5 h10 h13 h17 _x6
  have h23 : p true 5 6 := Classical.byContradiction (fun t => c21 h h22 t)
  have h24 : p false 2 3 := Classical.byContradiction (fun t => c21093 h t _x32 _x11 _x24 _x41 _x6)
  have h25 : ¬ p false 0 5 := fun t => c18887 h _x6 h24 _x11 t h9
  have h26 : p true 0 5 := Classical.byContradiction (fun t => c5 h h25 t)
  have h27 : ¬ p true 1 2 := fun t => c14254 h h12 _x24 h21 h26 h11 h23 h13 h2 t
  have h28 : p true 2 3 := Classical.byContradiction (fun t => c20966 h h27 h26 h18 t h23 h15 h6 h8 _x24 h14)
  have h29 : ¬ p true 3 5 := fun t => c727 h h26 h11 _x41 h14 h28 t
  exact c1248 h h19 h27 h3 _x32 _x24 h2 h29 h15
theorem c21095 (_x11 : p false 1 6) (_x24 : ¬ p true 0 3) (_x41 : p true 4 6) (_x6 : p false 0 6) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : ¬ p true 3 4 := fun t => c20878 h t
  have h3 : ¬ p true 1 5 := fun t => c19482 h t
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c21032 h t _x6)
  have h5 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h6 : ¬ p false 2 6 := fun t => c19016 h h1 _x6 h4 h5 t
  have h7 : p true 2 6 := Classical.byContradiction (fun t => c15 h h6 t)
  have h8 : ¬ p true 3 6 := fun t => c21089 h t _x41 _x6
  have h9 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h8)
  have h10 : ¬ p false 0 2 := fun t => c19013 h h1 _x6 h9 h4 t
  have h11 : p true 0 2 := Classical.byContradiction (fun t => c2 h h10 t)
  have h12 : ¬ p false 0 4 := fun t => c598 h _x6 t h0 h4 h1 _x11
  have h13 : ¬ p false 4 5 := fun t => c566 h _x6 h5 h0 t h1 _x11
  have h14 : ¬ p false 2 5 := fun t => c19017 h _x6 h5 _x11 t h4
  have h15 : p true 0 4 := Classical.byContradiction (fun t => c4 h h12 t)
  have h16 : p true 4 5 := Classical.byContradiction (fun t => c19 h h13 t)
  have h17 : p true 2 5 := Classical.byContradiction (fun t => c14 h h14 t)
  have h18 : p true 1 6 := Classical.byContradiction (fun t => c21094 h t _x11 _x24 _x41 _x6)
  have h19 : ¬ p true 0 1 := fun t => c421 h h15 t h18 h7 h17 h16
  have h20 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h19)
  have h21 : ¬ p false 5 6 := fun t => c21092 h t h20 h14 h13 h12 h6 h10 _x6
  have h22 : p true 5 6 := Classical.byContradiction (fun t => c21 h h21 t)
  have h23 : ¬ p true 1 2 := fun t => c441 h h15 h11 t h18 h22 h16
  have h24 : ¬ p true 1 4 := fun t => c457 h h15 h11 h17 h22 h18 t
  have h25 : p true 2 3 := Classical.byContradiction (fun t => c1260 h h19 h23 h24 h3 _x24 t h2 h8)
  have h26 : p true 3 5 := Classical.byContradiction (fun t => c1258 h h19 h23 h24 h3 _x24 h2 t h8)
  exact c629 h h15 h11 h25 h26 h22 _x41
theorem c21096 (_x4 : ¬ p false 0 4) (_x1 : p false 0 1) (_x24 : ¬ p true 0 3) (_x41 : p true 4 6) (_x6 : p false 0 6) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : ¬ p true 3 4 := fun t => c20878 h t
  have h3 : ¬ p true 1 5 := fun t => c19482 h t
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c21032 h t _x6)
  have h5 : ¬ p true 3 6 := fun t => c21089 h t _x41 _x6
  have h6 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h5)
  have h7 : ¬ p false 0 2 := fun t => c19013 h h1 _x6 h6 h4 t
  have h8 : p true 0 2 := Classical.byContradiction (fun t => c2 h h7 t)
  have h9 : ¬ p false 1 6 := fun t => c21095 h t _x24 _x41 _x6
  have h10 : p true 1 6 := Classical.byContradiction (fun t => c11 h h9 t)
  have h11 : ¬ p false 2 5 := fun t => c19015 h _x6 h6 t h4 _x1
  have h12 : p true 2 5 := Classical.byContradiction (fun t => c14 h h11 t)
  have h13 : ¬ p false 4 5 := fun t => c530 h _x6 _x1 h1 t h0 h6
  have h14 : p true 4 5 := Classical.byContradiction (fun t => c19 h h13 t)
  have h15 : ¬ p true 0 1 := fun t => c425 h h8 t h10 _x41 h14 h12
  have h16 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h17 : ¬ p false 2 6 := fun t => c19016 h h1 _x6 h4 h16 t
  have h18 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h19 : ¬ p false 5 6 := fun t => c21092 h t _x1 h11 h13 _x4 h17 h7 _x6
  have h20 : p true 5 6 := Classical.byContradiction (fun t => c21 h h19 t)
  have h21 : ¬ p true 1 2 := fun t => c441 h h18 h8 t h10 h20 h14
  have h22 : ¬ p true 1 4 := fun t => c457 h h18 h8 h12 h20 h10 t
  have h23 : p true 2 3 := Classical.byContradiction (fun t => c1260 h h15 h21 h22 h3 _x24 t h2 h5)
  have h24 : p true 3 5 := Classical.byContradiction (fun t => c1258 h h15 h21 h22 h3 _x24 h2 t h5)
  exact c629 h h18 h8 h23 h24 h20 _x41
theorem c21097 (_x1 : p false 0 1) (_x24 : ¬ p true 0 3) (_x41 : p true 4 6) (_x6 : p false 0 6) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : ¬ p true 3 4 := fun t => c20878 h t
  have h3 : ¬ p false 1 6 := fun t => c21095 h t _x24 _x41 _x6
  have h4 : p true 1 6 := Classical.byContradiction (fun t => c11 h h3 t)
  have h5 : p false 3 5 := Classical.byContradiction (fun t => c21032 h t _x6)
  have h6 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h7 : ¬ p false 2 6 := fun t => c19016 h h1 _x6 h5 h6 t
  have h8 : p true 2 6 := Classical.byContradiction (fun t => c15 h h7 t)
  have h9 : ¬ p true 3 6 := fun t => c21089 h t _x41 _x6
  have h10 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h9)
  have h11 : ¬ p false 0 2 := fun t => c19013 h h1 _x6 h10 h5 t
  have h12 : p true 0 2 := Classical.byContradiction (fun t => c2 h h11 t)
  have h13 : ¬ p true 1 3 := fun t => c20933 h t _x6
  have h14 : p false 1 3 := Classical.byContradiction (fun t => c20924 h t _x6)
  have h15 : ¬ p false 2 5 := fun t => c19015 h _x6 h10 t h5 _x1
  have h16 : ¬ p false 2 4 := fun t => c18958 h h0 _x6 _x1 t h10
  have h17 : ¬ p false 4 5 := fun t => c530 h _x6 _x1 h1 t h0 h10
  have h18 : p true 2 5 := Classical.byContradiction (fun t => c14 h h15 t)
  have h19 : p true 2 4 := Classical.byContradiction (fun t => c13 h h16 t)
  have h20 : p true 4 5 := Classical.byContradiction (fun t => c19 h h17 t)
  have h21 : ¬ p true 0 1 := fun t => c425 h h12 t h4 _x41 h20 h18
  have h22 : p false 0 4 := Classical.byContradiction (fun t => c21096 h t _x1 _x24 _x41 _x6)
  have h23 : ¬ p false 5 6 := fun t => c594 h _x6 h22 h0 h14 h1 t
  have h24 : ¬ p false 1 4 := fun t => c590 h _x6 h22 t h1 h5 h10
  have h25 : ¬ p false 2 3 := fun t => c20977 h t h22 h10 h12 _x6
  have h26 : p true 5 6 := Classical.byContradiction (fun t => c21 h h23 t)
  have h27 : p true 1 4 := Classical.byContradiction (fun t => c9 h h24 t)
  have h28 : p true 2 3 := Classical.byContradiction (fun t => c12 h h25 t)
  have h29 : ¬ p true 0 6 := fun t => c455 h t h12 h18 h20 h27 h4
  have h30 : ¬ p true 0 5 := fun t => c445 h t h12 h19 h27 h4 h26
  have h31 : ¬ p true 0 4 := fun t => c457 h t h12 h18 h26 h4 h27
  exact c12769 h h27 h30 h21 h31 h4 h8 h20 h28 h18 h2 h13 h29
theorem c21098 (_x40 : p true 4 5) (_x21 : ¬ p false 5 6) (_x42 : p true 5 6) (_x24 : ¬ p true 0 3) (_x41 : p true 4 6) (_x6 : p false 0 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 0 1 := fun t => c21097 h t _x24 _x41 _x6
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h h1 t)
  have h3 : ¬ p false 1 6 := fun t => c21095 h t _x24 _x41 _x6
  have h4 : p true 1 6 := Classical.byContradiction (fun t => c11 h h3 t)
  have h5 : p false 3 5 := Classical.byContradiction (fun t => c21032 h t _x6)
  have h6 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h7 : ¬ p false 2 6 := fun t => c19016 h h0 _x6 h5 h6 t
  have h8 : p true 2 6 := Classical.byContradiction (fun t => c15 h h7 t)
  have h9 : ¬ p true 3 6 := fun t => c21089 h t _x41 _x6
  have h10 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h9)
  have h11 : ¬ p false 0 2 := fun t => c19013 h h0 _x6 h10 h5 t
  have h12 : p true 0 2 := Classical.byContradiction (fun t => c2 h h11 t)
  have h13 : p false 1 3 := Classical.byContradiction (fun t => c20924 h t _x6)
  have h14 : ¬ p true 2 5 := fun t => c425 h h12 h2 h4 _x41 _x40 t
  have h15 : ¬ p true 2 4 := fun t => c429 h h12 h2 h4 _x42 _x40 t
  have h16 : ¬ p true 1 4 := fun t => c401 h h12 h2 t _x40 _x42 h8
  have h17 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h14)
  have h18 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h15)
  have h19 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h16)
  have h20 : p false 4 6 := Classical.byContradiction (fun t => c17342 h h18 _x21 h11 _x40 h17 t h7 h13 h1)
  exact c17207 h h18 _x21 h19 h5 h17 h11 h20 h7 h13 h1
theorem c21099 (_x21 : ¬ p false 5 6) (_x42 : p true 5 6) (_x24 : ¬ p true 0 3) (_x41 : p true 4 6) (_x6 : p false 0 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c20924 h t _x6)
  have h2 : ¬ p false 0 1 := fun t => c21097 h t _x24 _x41 _x6
  have h3 : ¬ p false 0 4 := fun t => c17144 h t h1 h2
  have h4 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t h2)
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c1 h h2 t)
  have h6 : ¬ p false 1 6 := fun t => c21095 h t _x24 _x41 _x6
  have h7 : p true 1 6 := Classical.byContradiction (fun t => c11 h h6 t)
  have h8 : p false 3 5 := Classical.byContradiction (fun t => c21032 h t _x6)
  have h9 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h10 : ¬ p false 2 6 := fun t => c19016 h h0 _x6 h8 h9 t
  have h11 : ¬ p true 3 6 := fun t => c21089 h t _x41 _x6
  have h12 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h11)
  have h13 : ¬ p false 0 2 := fun t => c19013 h h0 _x6 h12 h8 t
  have h14 : ¬ p true 4 5 := fun t => c21098 h t _x21 _x42 _x24 _x41 _x6
  have h15 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h14)
  have h16 : ¬ p false 4 6 := fun t => c554 h _x6 h9 h1 h0 h15 t
  have h17 : ¬ p false 2 4 := fun t => c17266 h t _x21 h13 h8 h15 h16 h10 h1 h2
  have h18 : p false 0 5 := Classical.byContradiction (fun t => c1124 h h2 h13 h3 t h6 h10 h16 _x21)
  have h19 : p true 2 4 := Classical.byContradiction (fun t => c13 h h17 t)
  have h20 : ¬ p false 2 5 := fun t => c18915 h h12 _x6 t h1 h18
  have h21 : ¬ p true 2 5 := fun t => c427 h h4 h5 h7 _x42 t h19
  exact c14 h h20 h21
theorem c21100 (_x42 : p true 5 6) (_x24 : ¬ p true 0 3) (_x41 : p true 4 6) (_x6 : p false 0 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h2 : ¬ p false 0 1 := fun t => c21097 h t _x24 _x41 _x6
  have h3 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t h2)
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1 h h2 t)
  have h5 : ¬ p false 1 6 := fun t => c21095 h t _x24 _x41 _x6
  have h6 : p true 1 6 := Classical.byContradiction (fun t => c11 h h5 t)
  have h7 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h8 : ¬ p true 3 6 := fun t => c21089 h t _x41 _x6
  have h9 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h8)
  have h10 : p false 1 3 := Classical.byContradiction (fun t => c20924 h t _x6)
  have h11 : p false 5 6 := Classical.byContradiction (fun t => c21099 h t _x42 _x24 _x41 _x6)
  have h12 : ¬ p false 2 4 := fun t => c18891 h h0 h9 h11 t h1
  have h13 : ¬ p false 2 5 := fun t => c18974 h h11 _x6 t h10 h7
  have h14 : p true 2 4 := Classical.byContradiction (fun t => c13 h h12 t)
  have h15 : p true 2 5 := Classical.byContradiction (fun t => c14 h h13 t)
  exact c427 h h3 h4 h6 _x42 h15 h14
theorem c21101 (_x24 : ¬ p true 0 3) (_x41 : p true 4 6) (_x6 : p false 0 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h2 : ¬ p true 3 4 := fun t => c20878 h t
  have h3 : ¬ p true 1 5 := fun t => c19482 h t
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c21032 h t _x6)
  have h5 : ¬ p true 3 6 := fun t => c21089 h t _x41 _x6
  have h6 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h5)
  have h7 : ¬ p false 0 2 := fun t => c19013 h h0 _x6 h6 h4 t
  have h8 : p true 0 2 := Classical.byContradiction (fun t => c2 h h7 t)
  have h9 : ¬ p true 1 3 := fun t => c20933 h t _x6
  have h10 : p false 1 3 := Classical.byContradiction (fun t => c20924 h t _x6)
  have h11 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h12 : ¬ p false 1 6 := fun t => c21095 h t _x24 _x41 _x6
  have h13 : p true 1 6 := Classical.byContradiction (fun t => c11 h h12 t)
  have h14 : ¬ p false 0 1 := fun t => c21097 h t _x24 _x41 _x6
  have h15 : p true 0 1 := Classical.byContradiction (fun t => c1 h h14 t)
  have h16 : ¬ p true 5 6 := fun t => c21100 h t _x24 _x41 _x6
  have h17 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h16)
  have h18 : ¬ p false 2 4 := fun t => c18891 h h0 h6 h17 t h1
  have h19 : ¬ p false 2 5 := fun t => c18974 h h17 _x6 t h10 h11
  have h20 : p true 2 4 := Classical.byContradiction (fun t => c13 h h18 t)
  have h21 : p true 2 5 := Classical.byContradiction (fun t => c14 h h19 t)
  have h22 : p true 4 5 := Classical.byContradiction (fun t => c17285 h h13 h20 t h5 h2 _x24 h9 h3 h21 _x41 h14)
  exact c425 h h8 h15 h13 _x41 h22 h21
theorem c21102 (_x42 : ¬ p true 5 6) (_x32 : p true 1 6) (_x22 : p true 0 1) (_x41 : p true 4 6) (_x6 : p false 0 6) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : ¬ p true 3 4 := fun t => c20878 h t
  have h3 : ¬ p true 1 5 := fun t => c19482 h t
  have h4 : p true 0 3 := Classical.byContradiction (fun t => c21101 h t _x41 _x6)
  have h5 : ¬ p true 3 6 := fun t => c21089 h t _x41 _x6
  have h6 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h5)
  have h7 : p false 3 5 := Classical.byContradiction (fun t => c21032 h t _x6)
  have h8 : ¬ p true 1 3 := fun t => c20933 h t _x6
  have h9 : p false 1 3 := Classical.byContradiction (fun t => c20924 h t _x6)
  have h10 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h11 : ¬ p false 2 4 := fun t => c18891 h h1 h6 h10 t h0
  have h12 : p true 2 4 := Classical.byContradiction (fun t => c13 h h11 t)
  have h13 : ¬ p true 2 3 := fun t => c187 h h4 _x22 _x32 _x41 h12 t
  have h14 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h13)
  have h15 : ¬ p false 0 1 := fun t => c18975 h _x6 h10 h14 h7 t
  have h16 : ¬ p false 4 6 := fun t => c18890 h h1 t h14 h10 h0
  have h17 : ¬ p false 0 5 := fun t => c18918 h h1 _x6 t h6 h14
  have h18 : p true 0 5 := Classical.byContradiction (fun t => c5 h h17 t)
  have h19 : ¬ p true 2 5 := fun t => c423 h h18 _x22 _x32 _x41 h12 t
  have h20 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h19)
  have h21 : p true 4 5 := Classical.byContradiction (fun t => c1687 h h8 h13 h2 h5 h3 h19 t _x42)
  have h22 : ¬ p false 2 6 := fun t => c20625 h h10 h7 h14 _x32 h16 t h20 h15 h9 h6
  have h23 : ¬ p true 2 6 := fun t => c419 h h18 _x22 _x32 t h12 h21
  exact c15 h h22 h23
theorem c21103 (_x21 : p false 5 6) (_x32 : p true 1 6) (_x22 : p true 0 1) (_x41 : p true 4 6) (_x6 : p false 0 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 3 4 := fun t => c20878 h t
  have h2 : ¬ p true 1 5 := fun t => c19482 h t
  have h3 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h4 : p true 5 6 := Classical.byContradiction (fun t => c21102 h t _x32 _x22 _x41 _x6)
  have h5 : p true 0 3 := Classical.byContradiction (fun t => c21101 h t _x41 _x6)
  have h6 : p false 3 5 := Classical.byContradiction (fun t => c21032 h t _x6)
  have h7 : ¬ p true 3 6 := fun t => c21089 h t _x41 _x6
  have h8 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h7)
  have h9 : ¬ p false 0 2 := fun t => c19013 h h0 _x6 h8 h6 t
  have h10 : p true 0 2 := Classical.byContradiction (fun t => c2 h h9 t)
  have h11 : ¬ p true 1 3 := fun t => c20933 h t _x6
  have h12 : p false 1 3 := Classical.byContradiction (fun t => c20924 h t _x6)
  have h13 : ¬ p false 0 4 := fun t => c594 h _x6 t h3 h12 h0 _x21
  have h14 : ¬ p false 2 4 := fun t => c18891 h h0 h8 _x21 t h3
  have h15 : p true 0 4 := Classical.byContradiction (fun t => c4 h h13 t)
  have h16 : p true 2 4 := Classical.byContradiction (fun t => c13 h h14 t)
  have h17 : ¬ p true 2 5 := fun t => c427 h h15 _x22 _x32 h4 t h16
  have h18 : ¬ p true 4 5 := fun t => c429 h h10 _x22 _x32 h4 t h16
  have h19 : ¬ p true 2 3 := fun t => c187 h h5 _x22 _x32 _x41 h16 t
  have h20 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h17)
  have h21 : p true 0 5 := Classical.byContradiction (fun t => c1691 h h11 h19 h1 h7 t h2 h17 h18)
  have h22 : ¬ p false 1 4 := fun t => c18987 h h8 _x21 t h3 h20
  have h23 : ¬ p true 1 4 := fun t => c445 h h21 h10 h16 t _x32 h4
  exact c9 h h22 h23
theorem c21104 (_x34 : p true 2 4) (_x14 : p false 2 5) (_x32 : p true 1 6) (_x22 : p true 0 1) (_x41 : p true 4 6) (_x6 : p false 0 6) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : ¬ p true 3 6 := fun t => c21089 h t _x41 _x6
  have h3 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h2)
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c20924 h t _x6)
  have h5 : ¬ p false 0 5 := fun t => c18915 h h3 _x6 _x14 h4 t
  have h6 : p true 0 5 := Classical.byContradiction (fun t => c5 h h5 t)
  have h7 : p false 3 5 := Classical.byContradiction (fun t => c21032 h t _x6)
  have h8 : ¬ p false 0 1 := fun t => c19015 h _x6 h3 _x14 h7 t
  have h9 : ¬ p false 0 4 := fun t => c17144 h t h4 h8
  have h10 : ¬ p false 5 6 := fun t => c21103 h t _x32 _x22 _x41 _x6
  have h11 : p true 5 6 := Classical.byContradiction (fun t => c21102 h t _x32 _x22 _x41 _x6)
  have h12 : p true 0 3 := Classical.byContradiction (fun t => c21101 h t _x41 _x6)
  have h13 : ¬ p false 0 2 := fun t => c19013 h h1 _x6 h3 h7 t
  have h14 : p true 0 2 := Classical.byContradiction (fun t => c2 h h13 t)
  have h15 : ¬ p true 4 5 := fun t => c429 h h14 _x22 _x32 h11 t _x34
  have h16 : ¬ p true 2 3 := fun t => c187 h h12 _x22 _x32 _x41 _x34 t
  have h17 : ¬ p true 1 4 := fun t => c445 h h6 h14 _x34 t _x32 h11
  have h18 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h15)
  have h19 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h16)
  have h20 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h17)
  have h21 : ¬ p false 1 6 := fun t => c18957 h h3 h0 t h18 _x14
  have h22 : ¬ p false 2 6 := fun t => c20675 h _x14 h18 t _x6 h8 h4 h3
  have h23 : ¬ p false 0 3 := fun t => c20642 h h20 h22 _x14 h21 h19 t h18 h8 h4 h3
  exact c8639 h h10 h21 _x14 h22 h23 h9 h8 h5 h20 h19 h1
theorem c21105 (_x14 : p false 2 5) (_x32 : p true 1 6) (_x22 : p true 0 1) (_x41 : p true 4 6) (_x6 : p false 0 6) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : ¬ p true 3 4 := fun t => c20878 h t
  have h3 : ¬ p false 5 6 := fun t => c21103 h t _x32 _x22 _x41 _x6
  have h4 : p true 5 6 := Classical.byContradiction (fun t => c21102 h t _x32 _x22 _x41 _x6)
  have h5 : p true 0 3 := Classical.byContradiction (fun t => c21101 h t _x41 _x6)
  have h6 : p false 3 5 := Classical.byContradiction (fun t => c21032 h t _x6)
  have h7 : ¬ p true 3 6 := fun t => c21089 h t _x41 _x6
  have h8 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h7)
  have h9 : ¬ p false 0 2 := fun t => c19013 h h1 _x6 h8 h6 t
  have h10 : p true 0 2 := Classical.byContradiction (fun t => c2 h h9 t)
  have h11 : ¬ p true 1 3 := fun t => c20933 h t _x6
  have h12 : p false 1 3 := Classical.byContradiction (fun t => c20924 h t _x6)
  have h13 : ¬ p false 0 1 := fun t => c19015 h _x6 h8 _x14 h6 t
  have h14 : ¬ p false 0 5 := fun t => c18915 h h8 _x6 _x14 h12 t
  have h15 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t h13)
  have h16 : ¬ p false 0 4 := fun t => c17144 h t h12 h13
  have h17 : ¬ p true 2 4 := fun t => c21104 h t _x14 _x32 _x22 _x41 _x6
  have h18 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h17)
  have h19 : ¬ p false 4 6 := fun t => c822 h h1 h12 h8 t h18 _x14
  have h20 : ¬ p false 1 6 := fun t => c852 h t h1 _x14 h18 h0 h8
  have h21 : p false 2 6 := Classical.byContradiction (fun t => c1124 h h13 h9 h16 h14 h20 t h19 h3)
  have h22 : ¬ p false 4 5 := fun t => c18953 h h1 h8 h0 h21 t
  have h23 : ¬ p false 1 4 := fun t => c832 h h1 t h18 h21 h8 h6
  have h24 : p true 4 5 := Classical.byContradiction (fun t => c19 h h22 t)
  have h25 : p true 1 4 := Classical.byContradiction (fun t => c9 h h23 t)
  have h26 : ¬ p true 1 2 := fun t => c441 h h15 h10 t _x32 h4 h24
  have h27 : p true 2 6 := Classical.byContradiction (fun t => c17525 h _x32 h26 h25 h2 h7 h4 h5 h17 h15 h10 h11 t)
  exact c401 h h10 _x22 h25 h24 h4 h27
theorem c21106 (_x32 : p true 1 6) (_x22 : p true 0 1) (_x41 : p true 4 6) (_x6 : p false 0 6) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : p true 0 3 := Classical.byContradiction (fun t => c21101 h t _x41 _x6)
  have h3 : p false 3 5 := Classical.byContradiction (fun t => c21032 h t _x6)
  have h4 : ¬ p true 3 6 := fun t => c21089 h t _x41 _x6
  have h5 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h4)
  have h6 : ¬ p false 0 2 := fun t => c19013 h h1 _x6 h5 h3 t
  have h7 : p true 0 2 := Classical.byContradiction (fun t => c2 h h6 t)
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c20924 h t _x6)
  have h9 : p true 5 6 := Classical.byContradiction (fun t => c21102 h t _x32 _x22 _x41 _x6)
  have h10 : ¬ p false 5 6 := fun t => c21103 h t _x32 _x22 _x41 _x6
  have h11 : ¬ p false 2 5 := fun t => c21105 h t _x32 _x22 _x41 _x6
  have h12 : p true 2 5 := Classical.byContradiction (fun t => c14 h h11 t)
  have h13 : ¬ p true 4 5 := fun t => c425 h h7 _x22 _x32 _x41 t h12
  have h14 : ¬ p true 2 3 := fun t => c307 h h2 _x22 _x32 h9 h12 t
  have h15 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h13)
  have h16 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h14)
  have h17 : ¬ p false 0 1 := fun t => c530 h _x6 t h1 h15 h0 h5
  have h18 : ¬ p false 2 6 := fun t => c18953 h h1 h5 h0 t h15
  have h19 : ¬ p false 4 6 := fun t => c18954 h h1 t h15 h5 h16
  have h20 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t h17)
  have h21 : ¬ p false 2 4 := fun t => c17266 h t h10 h6 h3 h15 h19 h18 h8 h17
  have h22 : ¬ p true 2 4 := fun t => c427 h h20 _x22 _x32 h9 h12 t
  exact c13 h h21 h22
theorem c21107 (_x35 : p true 2 5) (_x42 : p true 5 6) (_x25 : p true 0 4) (_x32 : ¬ p true 1 6) (_x22 : p true 0 1) (_x24 : p true 0 3) (_x23 : p true 0 2) (_x39 : ¬ p true 3 6) (_x41 : p true 4 6) (_x17 : p false 3 5) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : ¬ p true 3 4 := fun t => c20878 h t
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h3 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h4 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h5 : ¬ p true 1 4 := fun t => c405 h _x23 _x22 t _x41 _x42 _x35
  have h6 : ¬ p true 2 3 := fun t => c677 h _x25 _x24 t _x35 _x42 _x41
  have h7 : ¬ p true 1 2 := fun t => c389 h _x25 _x22 t _x35 _x42 _x41
  have h8 : p true 3 5 := Classical.byContradiction (fun t => c1237 h h7 h5 h0 _x32 h6 h1 t _x39)
  have h9 : ¬ p true 2 4 := fun t => c645 h _x24 _x23 t _x41 _x42 h8
  have h10 : ¬ p true 2 6 := fun t => c693 h _x25 _x24 h8 _x35 t _x41
  have h11 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h9)
  have h12 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h10)
  exact c856 h h4 h2 _x17 h3 h11 h12
theorem c21108 (_x42 : p true 5 6) (_x22 : p true 0 1) (_x41 : p true 4 6) (_x6 : p false 0 6) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : ¬ p true 1 5 := fun t => c19482 h t
  have h3 : ¬ p true 3 4 := fun t => c20878 h t
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c21032 h t _x6)
  have h5 : ¬ p true 1 6 := fun t => c21106 h t _x22 _x41 _x6
  have h6 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h5)
  have h7 : ¬ p false 0 4 := fun t => c598 h _x6 t h0 h4 h1 h6
  have h8 : p true 0 4 := Classical.byContradiction (fun t => c4 h h7 t)
  have h9 : p true 0 3 := Classical.byContradiction (fun t => c21101 h t _x41 _x6)
  have h10 : ¬ p true 3 6 := fun t => c21089 h t _x41 _x6
  have h11 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h10)
  have h12 : ¬ p false 0 2 := fun t => c19013 h h1 _x6 h11 h4 t
  have h13 : p true 0 2 := Classical.byContradiction (fun t => c2 h h12 t)
  have h14 : p false 1 3 := Classical.byContradiction (fun t => c20924 h t _x6)
  have h15 : ¬ p true 2 5 := fun t => c21107 h t _x42 h8 h5 _x22 h9 h13 h10 _x41 h4
  have h16 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h15)
  have h17 : ¬ p false 0 1 := fun t => c19015 h _x6 h11 h16 h4 t
  have h18 : ¬ p false 0 5 := fun t => c18915 h h11 _x6 h16 h14 t
  have h19 : ¬ p false 2 4 := fun t => c852 h h6 h1 h16 t h0 h11
  have h20 : ¬ p false 0 3 := fun t => c19017 h _x6 t h6 h16 h4
  have h21 : ¬ p false 4 6 := fun t => c19019 h t h0 h6 h4 h16
  have h22 : p true 0 5 := Classical.byContradiction (fun t => c5 h h18 t)
  have h23 : p true 2 4 := Classical.byContradiction (fun t => c13 h h19 t)
  have h24 : ¬ p false 2 6 := fun t => c12241 h h0 h12 h6 h11 h18 h20 h16 t h1 h17 h21 h14
  have h25 : ¬ p true 3 5 := fun t => c645 h h9 h13 h23 _x41 _x42 t
  have h26 : ¬ p true 2 3 := fun t => c673 h h22 h9 t h23 _x41 _x42
  have h27 : ¬ p true 1 2 := fun t => c385 h h22 _x22 t h23 _x41 _x42
  have h28 : p true 2 6 := Classical.byContradiction (fun t => c15 h h24 t)
  have h29 : p true 1 4 := Classical.byContradiction (fun t => c1237 h h27 t h2 h5 h26 h3 h25 h10)
  exact c397 h h22 _x22 h29 h23 h28 _x42
theorem c21109 (_x14 : p false 2 5) (_x21 : p false 5 6) (_x11 : p false 1 6) (_x18 : p false 3 6) (_x6 : p false 0 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h2 : ¬ p false 2 4 := fun t => c18891 h h0 _x18 _x21 t h1
  have h3 : p false 3 5 := Classical.byContradiction (fun t => c21032 h t _x6)
  have h4 : ¬ p false 0 2 := fun t => c19013 h h0 _x6 _x18 h3 t
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c20924 h t _x6)
  have h6 : ¬ p false 0 1 := fun t => c19015 h _x6 _x18 _x14 h3 t
  have h7 : ¬ p false 0 3 := fun t => c18974 h _x21 _x6 _x14 h5 t
  have h8 : ¬ p false 0 5 := fun t => c18915 h _x18 _x6 _x14 h5 t
  have h9 : ¬ p false 4 6 := fun t => c18978 h t _x21 h5 h1 _x14
  have h10 : ¬ p false 1 4 := fun t => c18987 h _x18 _x21 t h1 _x14
  have h11 : ¬ p false 4 5 := fun t => c18957 h _x18 h1 _x11 t _x14
  exact c1034 h h6 h4 h7 h8 h10 h2 h11 h9
theorem c21110 (_x19 : ¬ p false 4 5) (_x3 : ¬ p false 0 3) (_x5 : ¬ p false 0 5) (_x20 : ¬ p false 4 6) (_x1 : ¬ p false 0 1) (_x35 : p true 2 5) (_x13 : ¬ p false 2 4) (_x21 : p false 5 6) (_x32 : ¬ p true 1 6) (_x22 : p true 0 1) (_x24 : p true 0 3) (_x2 : ¬ p false 0 2) (_x41 : p true 4 6) (_x17 : p false 3 5) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h1 : ¬ p true 3 4 := fun t => c20878 h t
  have h2 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h3 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h4 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h5 : p false 1 4 := Classical.byContradiction (fun t => c1034 h _x1 _x2 _x3 _x5 t _x13 _x19 _x20)
  have h6 : ¬ p false 2 6 := fun t => c18981 h _x21 h0 _x17 t h5
  have h7 : p true 2 6 := Classical.byContradiction (fun t => c15 h h6 t)
  have h8 : ¬ p true 1 2 := fun t => c391 h h2 _x22 t h7 _x41 h4
  have h9 : ¬ p true 1 4 := fun t => c403 h h2 _x22 t _x41 h7 _x35
  have h10 : ¬ p true 2 3 := fun t => c679 h h2 _x24 t h7 _x41 h4
  exact c16284 h h3 h1 h10 h9 h4 _x24 _x32 _x41 h8 h7 _x35 _x22
theorem c21111 (_x3 : ¬ p false 0 3) (_x5 : ¬ p false 0 5) (_x20 : ¬ p false 4 6) (_x1 : ¬ p false 0 1) (_x22 : p true 0 1) (_x41 : p true 4 6) (_x6 : p false 0 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h2 : ¬ p true 3 6 := fun t => c21089 h t _x41 _x6
  have h3 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h2)
  have h4 : ¬ p true 1 6 := fun t => c21106 h t _x22 _x41 _x6
  have h5 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h4)
  have h6 : ¬ p true 5 6 := fun t => c21108 h t _x22 _x41 _x6
  have h7 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h6)
  have h8 : ¬ p false 2 5 := fun t => c21109 h t h7 h5 h3 _x6
  have h9 : p true 2 5 := Classical.byContradiction (fun t => c14 h h8 t)
  have h10 : ¬ p false 2 4 := fun t => c18891 h h0 h3 h7 t h1
  have h11 : p false 3 5 := Classical.byContradiction (fun t => c21032 h t _x6)
  have h12 : ¬ p false 0 4 := fun t => c598 h _x6 t h1 h11 h0 h5
  have h13 : p true 0 3 := Classical.byContradiction (fun t => c21101 h t _x41 _x6)
  have h14 : ¬ p false 0 2 := fun t => c19013 h h0 _x6 h3 h11 t
  have h15 : p false 1 3 := Classical.byContradiction (fun t => c20924 h t _x6)
  have h16 : p false 4 5 := Classical.byContradiction (fun t => c21110 h t _x3 _x5 _x20 _x1 h9 h10 h7 h4 _x22 h13 h14 _x41 h11)
  have h17 : ¬ p false 2 6 := fun t => c18989 h h7 h1 h16 t h15
  have h18 : ¬ p false 2 3 := fun t => c18986 h t h7 h5 h1 h16
  exact c932 h _x1 _x3 h12 _x5 h18 h10 h8 h17
theorem c21112 (_x3 : p false 0 3) (_x20 : ¬ p false 4 6) (_x14 : ¬ p false 2 5) (_x21 : p false 5 6) (_x11 : p false 1 6) (_x2 : ¬ p false 0 2) (_x6 : p false 0 6) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c21032 h t _x6)
  have h3 : ¬ p false 0 4 := fun t => c598 h _x6 t h0 h2 h1 _x11
  have h4 : ¬ p false 2 6 := fun t => c19016 h h1 _x6 h2 _x3 t
  have h5 : ¬ p false 2 3 := fun t => c18977 h h1 _x21 _x6 _x3 t
  have h6 : ¬ p false 1 4 := fun t => c562 h _x6 _x3 h0 t h1 _x21
  have h7 : ¬ p false 4 5 := fun t => c566 h _x6 _x3 h0 t h1 _x11
  exact c1469 h _x2 h5 _x14 h4 h3 h6 h7 _x20
theorem c21113 (_x20 : ¬ p false 4 6) (_x1 : ¬ p false 0 1) (_x22 : p true 0 1) (_x41 : p true 4 6) (_x6 : p false 0 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h2 : ¬ p true 3 6 := fun t => c21089 h t _x41 _x6
  have h3 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h2)
  have h4 : ¬ p true 1 6 := fun t => c21106 h t _x22 _x41 _x6
  have h5 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h4)
  have h6 : ¬ p true 5 6 := fun t => c21108 h t _x22 _x41 _x6
  have h7 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h6)
  have h8 : ¬ p false 2 5 := fun t => c21109 h t h7 h5 h3 _x6
  have h9 : p false 3 5 := Classical.byContradiction (fun t => c21032 h t _x6)
  have h10 : ¬ p false 0 4 := fun t => c598 h _x6 t h1 h9 h0 h5
  have h11 : ¬ p false 0 2 := fun t => c19013 h h0 _x6 h3 h9 t
  have h12 : p false 1 3 := Classical.byContradiction (fun t => c20924 h t _x6)
  have h13 : ¬ p false 0 3 := fun t => c21112 h t _x20 h8 h7 h5 h11 _x6
  have h14 : p false 0 5 := Classical.byContradiction (fun t => c21111 h h13 t _x20 _x1 _x22 _x41 _x6)
  have h15 : ¬ p false 2 6 := fun t => c18911 h _x6 t h12 h14 h9
  have h16 : ¬ p false 1 4 := fun t => c616 h _x6 h14 h9 h1 t h5
  have h17 : ¬ p false 2 3 := fun t => c18887 h _x6 t h5 h14 h9
  have h18 : ¬ p false 4 5 := fun t => c620 h _x6 h14 t h1 h12 h5
  exact c1469 h h11 h17 h8 h15 h10 h16 h18 _x20
theorem c21114 (_x1 : ¬ p false 0 1) (_x22 : p true 0 1) (_x41 : p true 4 6) (_x6 : p false 0 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h2 : ¬ p true 3 6 := fun t => c21089 h t _x41 _x6
  have h3 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h2)
  have h4 : ¬ p true 1 6 := fun t => c21106 h t _x22 _x41 _x6
  have h5 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h4)
  have h6 : ¬ p true 5 6 := fun t => c21108 h t _x22 _x41 _x6
  have h7 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h6)
  have h8 : ¬ p false 2 5 := fun t => c21109 h t h7 h5 h3 _x6
  have h9 : p true 2 5 := Classical.byContradiction (fun t => c14 h h8 t)
  have h10 : ¬ p false 2 4 := fun t => c18891 h h0 h3 h7 t h1
  have h11 : p false 3 5 := Classical.byContradiction (fun t => c21032 h t _x6)
  have h12 : ¬ p false 0 4 := fun t => c598 h _x6 t h1 h11 h0 h5
  have h13 : p false 1 3 := Classical.byContradiction (fun t => c20924 h t _x6)
  have h14 : p false 4 6 := Classical.byContradiction (fun t => c21113 h t _x1 _x22 _x41 _x6)
  have h15 : ¬ p false 0 5 := fun t => c610 h _x6 t h0 h13 h1 h14
  have h16 : ¬ p false 2 6 := fun t => c19018 h h0 h14 t h11 h1
  have h17 : ¬ p false 2 3 := fun t => c18890 h h0 h14 t h7 h1
  have h18 : p true 0 5 := Classical.byContradiction (fun t => c5 h h15 t)
  have h19 : p true 2 6 := Classical.byContradiction (fun t => c15 h h16 t)
  have h20 : p false 0 3 := Classical.byContradiction (fun t => c932 h _x1 t h12 h15 h17 h10 h8 h16)
  have h21 : ¬ p true 1 4 := fun t => c403 h h18 _x22 t _x41 h19 h9
  have h22 : ¬ p false 1 4 := fun t => c562 h _x6 h20 h1 t h0 h7
  exact c9 h h22 h21
theorem c21115 (_x22 : p true 0 1) (_x41 : p true 4 6) (_x6 : p false 0 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h2 : p true 0 3 := Classical.byContradiction (fun t => c21101 h t _x41 _x6)
  have h3 : ¬ p true 3 6 := fun t => c21089 h t _x41 _x6
  have h4 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h3)
  have h5 : p false 3 5 := Classical.byContradiction (fun t => c21032 h t _x6)
  have h6 : ¬ p true 1 6 := fun t => c21106 h t _x22 _x41 _x6
  have h7 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h6)
  have h8 : ¬ p true 5 6 := fun t => c21108 h t _x22 _x41 _x6
  have h9 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h8)
  have h10 : ¬ p false 2 5 := fun t => c21109 h t h9 h7 h4 _x6
  have h11 : p true 2 5 := Classical.byContradiction (fun t => c14 h h10 t)
  have h12 : p false 0 1 := Classical.byContradiction (fun t => c21114 h t _x22 _x41 _x6)
  have h13 : ¬ p false 4 5 := fun t => c530 h _x6 h12 h0 t h1 h4
  have h14 : ¬ p false 1 4 := fun t => c514 h _x6 h12 t h1 h5 h9
  have h15 : ¬ p false 2 3 := fun t => c18975 h _x6 h9 t h5 h12
  have h16 : p true 4 5 := Classical.byContradiction (fun t => c19 h h13 t)
  have h17 : p true 1 4 := Classical.byContradiction (fun t => c9 h h14 t)
  have h18 : p true 2 3 := Classical.byContradiction (fun t => c12 h h15 t)
  exact c55 h h2 _x22 h17 h16 h11 h18
theorem c21116 (_x21 : p false 5 6) (_x41 : p true 4 6) (_x6 : p false 0 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h2 : ¬ p true 1 5 := fun t => c19482 h t
  have h3 : ¬ p true 3 6 := fun t => c21089 h t _x41 _x6
  have h4 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h3)
  have h5 : ¬ p true 0 1 := fun t => c21115 h t _x41 _x6
  have h6 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h5)
  have h7 : ¬ p false 4 5 := fun t => c530 h _x6 h6 h0 t h1 h4
  have h8 : p true 4 5 := Classical.byContradiction (fun t => c19 h h7 t)
  have h9 : p false 3 5 := Classical.byContradiction (fun t => c21032 h t _x6)
  have h10 : ¬ p false 2 5 := fun t => c19015 h _x6 h4 t h9 h6
  have h11 : p true 2 5 := Classical.byContradiction (fun t => c14 h h10 t)
  have h12 : p true 0 3 := Classical.byContradiction (fun t => c21101 h t _x41 _x6)
  have h13 : ¬ p false 0 2 := fun t => c19013 h h0 _x6 h4 h9 t
  have h14 : ¬ p true 1 3 := fun t => c20933 h t _x6
  have h15 : p false 1 3 := Classical.byContradiction (fun t => c20924 h t _x6)
  have h16 : ¬ p false 0 4 := fun t => c594 h _x6 t h1 h15 h0 _x21
  have h17 : ¬ p false 1 4 := fun t => c514 h _x6 h6 t h1 h9 _x21
  have h18 : ¬ p false 2 3 := fun t => c18975 h _x6 _x21 t h9 h6
  have h19 : p true 0 4 := Classical.byContradiction (fun t => c4 h h16 t)
  have h20 : p false 2 6 := Classical.byContradiction (fun t => c21092 h _x21 h6 h10 h7 h16 t h13 _x6)
  have h21 : p true 1 4 := Classical.byContradiction (fun t => c9 h h17 t)
  have h22 : p true 2 3 := Classical.byContradiction (fun t => c12 h h18 t)
  have h23 : ¬ p false 0 5 := fun t => c18911 h _x6 h20 h15 t h9
  have h24 : ¬ p true 5 6 := fun t => c677 h h19 h12 h22 h11 t _x41
  have h25 : ¬ p true 0 6 := fun t => c675 h t h12 h22 h11 h8 _x41
  have h26 : p true 0 5 := Classical.byContradiction (fun t => c5 h h23 t)
  have h27 : ¬ p true 1 2 := fun t => c115 h h26 h12 h22 t h21 h8
  have h28 : ¬ p true 2 6 := fun t => c679 h h26 h12 h22 t _x41 h8
  exact c1405 h h5 h27 h14 h2 h25 h28 h3 h24
theorem c21117 (_x33 : p true 2 3) (_x38 : ¬ p true 3 5) (_x42 : p true 5 6) (_x40 : p true 4 5) (_x34 : p true 2 4) (_x35 : p true 2 5) (_x22 : ¬ p true 0 1) (_x24 : p true 0 3) (_x39 : ¬ p true 3 6) (_x41 : p true 4 6) (_x29 : ¬ p true 1 3) : False := by
  have h0 : ¬ p true 3 4 := fun t => c20878 h t
  have h1 : ¬ p true 0 4 := fun t => c677 h t _x24 _x33 _x35 _x42 _x41
  have h2 : ¬ p true 0 5 := fun t => c673 h t _x24 _x33 _x34 _x41 _x42
  have h3 : ¬ p true 0 6 := fun t => c675 h t _x24 _x33 _x35 _x40 _x41
  exact c993 h _x22 h1 h2 h3 _x29 h0 _x38 _x39
theorem c21118 (_x30 : p true 1 4) (_x26 : p true 0 5) (_x25 : p true 0 4) (_x33 : ¬ p true 2 3) (_x38 : ¬ p true 3 5) (_x42 : p true 5 6) (_x35 : p true 2 5) (_x22 : ¬ p true 0 1) (_x23 : p true 0 2) (_x39 : ¬ p true 3 6) (_x41 : p true 4 6) : False := by
  have h0 : ¬ p true 3 4 := fun t => c20878 h t
  have h1 : ¬ p true 1 5 := fun t => c19482 h t
  have h2 : ¬ p true 1 6 := fun t => c457 h _x25 _x23 _x35 _x42 t _x30
  have h3 : ¬ p true 1 2 := fun t => c433 h _x26 _x23 t _x30 _x41 _x42
  exact c1247 h _x22 h3 h1 h2 _x33 h0 _x38 _x39
theorem c21119 (_x41 : p true 4 6) (_x6 : p false 0 6) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : ¬ p true 3 4 := fun t => c20878 h t
  have h3 : ¬ p true 1 5 := fun t => c19482 h t
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c21032 h t _x6)
  have h5 : ¬ p true 1 3 := fun t => c20933 h t _x6
  have h6 : ¬ p true 3 6 := fun t => c21089 h t _x41 _x6
  have h7 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h6)
  have h8 : ¬ p false 0 2 := fun t => c19013 h h1 _x6 h7 h4 t
  have h9 : p true 0 2 := Classical.byContradiction (fun t => c2 h h8 t)
  have h10 : p true 0 3 := Classical.byContradiction (fun t => c21101 h t _x41 _x6)
  have h11 : ¬ p true 0 1 := fun t => c21115 h t _x41 _x6
  have h12 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h11)
  have h13 : ¬ p false 2 5 := fun t => c19015 h _x6 h7 t h4 h12
  have h14 : ¬ p false 2 4 := fun t => c18958 h h0 _x6 h12 t h7
  have h15 : ¬ p false 4 5 := fun t => c530 h _x6 h12 h1 t h0 h7
  have h16 : p true 2 5 := Classical.byContradiction (fun t => c14 h h13 t)
  have h17 : p true 2 4 := Classical.byContradiction (fun t => c13 h h14 t)
  have h18 : p true 4 5 := Classical.byContradiction (fun t => c19 h h15 t)
  have h19 : ¬ p false 5 6 := fun t => c21116 h t _x41 _x6
  have h20 : p true 5 6 := Classical.byContradiction (fun t => c21 h h19 t)
  have h21 : ¬ p true 3 5 := fun t => c645 h h10 h9 h17 _x41 h20 t
  have h22 : ¬ p true 2 3 := fun t => c21117 h t h21 h20 h18 h17 h16 h11 h10 h6 _x41 h5
  have h23 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h22)
  have h24 : ¬ p false 0 4 := fun t => c20977 h h23 t h7 h9 _x6
  have h25 : ¬ p false 0 5 := fun t => c18918 h h1 _x6 t h7 h23
  have h26 : p true 0 4 := Classical.byContradiction (fun t => c4 h h24 t)
  have h27 : p true 0 5 := Classical.byContradiction (fun t => c5 h h25 t)
  have h28 : ¬ p true 1 4 := fun t => c21118 h t h27 h26 h22 h21 h20 h16 h11 h9 h6 _x41
  have h29 : p true 1 6 := Classical.byContradiction (fun t => c1242 h h11 h28 h3 t h22 h2 h21 h6)
  have h30 : p true 1 2 := Classical.byContradiction (fun t => c1257 h h11 t h28 h3 h22 h2 h21 h6)
  exact c477 h h27 h26 h17 h30 h29 h20
theorem c21120 (_x40 : p true 4 5) (_x33 : ¬ p true 2 3) (_x24 : p true 0 3) (_x42 : p true 5 6) (_x35 : p true 2 5) (_x6 : p false 0 6) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h1 : ¬ p true 1 5 := fun t => c19482 h t
  have h2 : ¬ p true 3 4 := fun t => c20878 h t
  have h3 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c21032 h t _x6)
  have h5 : ¬ p true 4 6 := fun t => c21119 h t _x6
  have h6 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h5)
  have h7 : ¬ p false 2 6 := fun t => c19018 h h3 h6 t h4 h0
  have h8 : p true 2 6 := Classical.byContradiction (fun t => c15 h h7 t)
  have h9 : ¬ p false 0 1 := fun t => c526 h _x6 t h3 h4 h0 h6
  have h10 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t h9)
  have h11 : p true 0 1 := Classical.byContradiction (fun t => c1 h h9 t)
  have h12 : p false 1 3 := Classical.byContradiction (fun t => c20924 h t _x6)
  have h13 : ¬ p false 0 2 := fun t => c18962 h h6 _x6 h12 h0 t
  have h14 : p true 0 2 := Classical.byContradiction (fun t => c2 h h13 t)
  have h15 : ¬ p true 3 6 := fun t => c701 h h10 _x24 t h8 _x35 _x40
  have h16 : ¬ p true 1 2 := fun t => c393 h h10 h11 t h8 _x42 _x40
  have h17 : ¬ p true 1 6 := fun t => c421 h h10 h11 t h8 _x35 _x40
  have h18 : ¬ p true 1 4 := fun t => c401 h h14 h11 t _x40 _x42 h8
  have h19 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h15)
  have h20 : p true 3 5 := Classical.byContradiction (fun t => c1237 h h16 h18 h1 h17 _x33 h2 t h15)
  have h21 : ¬ p false 2 4 := fun t => c19014 h h3 h6 h19 t h4
  have h22 : ¬ p true 2 4 := fun t => c697 h h10 _x24 h20 _x42 h8 t
  exact c13 h h21 h22
theorem c21121 (_x33 : ¬ p true 2 3) (_x24 : p true 0 3) (_x42 : p true 5 6) (_x35 : p true 2 5) (_x6 : p false 0 6) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c20924 h t _x6)
  have h3 : p false 3 5 := Classical.byContradiction (fun t => c21032 h t _x6)
  have h4 : ¬ p true 4 6 := fun t => c21119 h t _x6
  have h5 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h4)
  have h6 : ¬ p false 0 1 := fun t => c526 h _x6 t h1 h3 h0 h5
  have h7 : ¬ p false 0 4 := fun t => c17144 h t h2 h6
  have h8 : ¬ p false 2 6 := fun t => c19018 h h1 h5 t h3 h0
  have h9 : ¬ p false 0 5 := fun t => c610 h _x6 t h1 h2 h0 h5
  have h10 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h11 : ¬ p true 4 5 := fun t => c21120 h t _x33 _x24 _x42 _x35 _x6
  have h12 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h11)
  have h13 : ¬ p false 3 6 := fun t => c18954 h h1 h5 h12 t h10
  have h14 : ¬ p false 1 6 := fun t => c19023 h h5 h10 h12 h3 t
  have h15 : ¬ p false 0 3 := fun t => c554 h _x6 t h2 h1 h12 h5
  exact c17156 h h14 h13 h9 h0 h15 h1 _x35 h5 h8 h7 h6
theorem c21122 (_x24 : p true 0 3) (_x42 : p true 5 6) (_x14 : ¬ p false 2 5) (_x6 : p false 0 6) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : ¬ p true 3 4 := fun t => c20878 h t
  have h3 : ¬ p true 1 5 := fun t => c19482 h t
  have h4 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h5 : p false 3 5 := Classical.byContradiction (fun t => c21032 h t _x6)
  have h6 : ¬ p true 4 6 := fun t => c21119 h t _x6
  have h7 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h6)
  have h8 : ¬ p false 2 6 := fun t => c19018 h h1 h7 t h5 h0
  have h9 : p true 2 6 := Classical.byContradiction (fun t => c15 h h8 t)
  have h10 : p false 1 3 := Classical.byContradiction (fun t => c20924 h t _x6)
  have h11 : ¬ p false 0 1 := fun t => c526 h _x6 t h1 h5 h0 h7
  have h12 : ¬ p false 0 4 := fun t => c17144 h t h10 h11
  have h13 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t h11)
  have h14 : p true 0 1 := Classical.byContradiction (fun t => c1 h h11 t)
  have h15 : ¬ p false 0 5 := fun t => c610 h _x6 t h1 h10 h0 h7
  have h16 : p true 0 5 := Classical.byContradiction (fun t => c5 h h15 t)
  have h17 : ¬ p true 1 3 := fun t => c20933 h t _x6
  have h18 : p true 2 3 := Classical.byContradiction (fun t => c21121 h t _x24 _x42 h4 _x6)
  have h19 : ¬ p true 4 5 := fun t => c681 h h13 _x24 h18 h9 _x42 t
  have h20 : ¬ p true 1 6 := fun t => c307 h _x24 h14 t _x42 h4 h18
  have h21 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h19)
  have h22 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h20)
  have h23 : ¬ p false 0 3 := fun t => c554 h _x6 t h10 h1 h21 h7
  have h24 : ¬ p false 2 3 := fun t => c19023 h h7 t h21 h5 h22
  have h25 : p false 2 4 := Classical.byContradiction (fun t => c932 h h11 h23 h12 h15 h24 t _x14 h8)
  have h26 : ¬ p false 3 6 := fun t => c19014 h h1 h7 t h25 h5
  have h27 : ¬ p true 1 2 := fun t => c16151 h h25 h16 h22 h7 h5 h1 t h10 h14
  have h28 : p true 3 6 := Classical.byContradiction (fun t => c18 h h26 t)
  have h29 : p true 2 4 := Classical.byContradiction (fun t => c1287 h h27 h17 h3 h20 t h2 h19 h6)
  exact c709 h h16 h13 h29 h18 h28 _x42
theorem c21123 (_x21 : ¬ p false 5 6) (_x14 : ¬ p false 2 5) (_x6 : p false 0 6) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c20924 h t _x6)
  have h3 : ¬ p true 4 6 := fun t => c21119 h t _x6
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h3)
  have h5 : ¬ p false 0 2 := fun t => c18962 h h4 _x6 h2 h0 t
  have h6 : p true 0 2 := Classical.byContradiction (fun t => c2 h h5 t)
  have h7 : p false 3 5 := Classical.byContradiction (fun t => c21032 h t _x6)
  have h8 : ¬ p false 2 6 := fun t => c19018 h h1 h4 t h7 h0
  have h9 : ¬ p false 0 1 := fun t => c526 h _x6 t h1 h7 h0 h4
  have h10 : ¬ p false 0 5 := fun t => c610 h _x6 t h1 h2 h0 h4
  have h11 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h12 : ¬ p true 0 3 := fun t => c21122 h t h11 _x14 _x6
  have h13 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h12)
  have h14 : ¬ p false 1 4 := fun t => c570 h _x6 h13 h7 h1 t h4
  have h15 : ¬ p true 1 4 := fun t => c20711 h t h5 h7 _x21 h10 h13 h8 h9 h2 h6
  exact c9 h h14 h15
theorem c21124 (_x14 : ¬ p false 2 5) (_x6 : p false 0 6) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : ¬ p true 3 4 := fun t => c20878 h t
  have h3 : p false 3 5 := Classical.byContradiction (fun t => c21032 h t _x6)
  have h4 : ¬ p true 4 6 := fun t => c21119 h t _x6
  have h5 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h4)
  have h6 : ¬ p false 2 6 := fun t => c19018 h h1 h5 t h3 h0
  have h7 : p true 2 6 := Classical.byContradiction (fun t => c15 h h6 t)
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c20924 h t _x6)
  have h9 : ¬ p false 0 1 := fun t => c526 h _x6 t h1 h3 h0 h5
  have h10 : ¬ p false 0 4 := fun t => c17144 h t h8 h9
  have h11 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t h9)
  have h12 : p true 0 1 := Classical.byContradiction (fun t => c1 h h9 t)
  have h13 : ¬ p false 0 2 := fun t => c18962 h h5 _x6 h8 h0 t
  have h14 : p true 0 2 := Classical.byContradiction (fun t => c2 h h13 t)
  have h15 : ¬ p false 0 5 := fun t => c610 h _x6 t h1 h8 h0 h5
  have h16 : p true 0 5 := Classical.byContradiction (fun t => c5 h h15 t)
  have h17 : ¬ p true 1 3 := fun t => c20933 h t _x6
  have h18 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h19 : p false 5 6 := Classical.byContradiction (fun t => c21123 h t _x14 _x6)
  have h20 : ¬ p false 2 4 := fun t => c21083 h h19 t h13 h9 _x6
  have h21 : ¬ p false 2 3 := fun t => c18890 h h1 h5 t h19 h0
  have h22 : p true 2 4 := Classical.byContradiction (fun t => c13 h h20 t)
  have h23 : p true 2 3 := Classical.byContradiction (fun t => c12 h h21 t)
  have h24 : p false 0 3 := Classical.byContradiction (fun t => c932 h h9 t h10 h15 h21 h20 _x14 h6)
  have h25 : ¬ p false 1 4 := fun t => c562 h _x6 h24 h0 t h1 h19
  have h26 : ¬ p false 4 5 := fun t => c554 h _x6 h24 h8 h1 t h5
  have h27 : p true 1 4 := Classical.byContradiction (fun t => c9 h h25 t)
  have h28 : p true 4 5 := Classical.byContradiction (fun t => c19 h h26 t)
  have h29 : ¬ p true 5 6 := fun t => c397 h h16 h12 h27 h22 h7 t
  have h30 : ¬ p true 0 6 := fun t => c399 h t h12 h27 h28 h18 h7
  have h31 : ¬ p true 3 5 := fun t => c57 h h14 h12 h27 h28 t h23
  have h32 : ¬ p true 1 6 := fun t => c473 h h16 h11 h27 t h7 h18
  have h33 : ¬ p true 0 3 := fun t => c55 h t h12 h27 h28 h18 h23
  exact c1749 h h33 h17 h2 h31 h30 h32 h4 h29
theorem c21125 (_x6 : p false 0 6) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c20924 h t _x6)
  have h3 : p false 3 5 := Classical.byContradiction (fun t => c21032 h t _x6)
  have h4 : ¬ p true 4 6 := fun t => c21119 h t _x6
  have h5 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h4)
  have h6 : ¬ p false 0 5 := fun t => c610 h _x6 t h1 h2 h0 h5
  have h7 : ¬ p false 0 2 := fun t => c18962 h h5 _x6 h2 h0 t
  have h8 : ¬ p false 0 1 := fun t => c526 h _x6 t h1 h3 h0 h5
  have h9 : ¬ p false 2 6 := fun t => c19018 h h1 h5 t h3 h0
  have h10 : ¬ p false 0 4 := fun t => c17144 h t h2 h8
  have h11 : p false 2 5 := Classical.byContradiction (fun t => c21124 h t _x6)
  have h12 : ¬ p false 5 6 := fun t => c18978 h h5 t h2 h0 h11
  have h13 : ¬ p false 1 6 := fun t => c19019 h h5 h0 t h3 h11
  have h14 : ¬ p true 2 4 := fun t => c21045 h h5 h8 t h11 _x6
  have h15 : p false 3 6 := Classical.byContradiction (fun t => c1125 h h8 h7 h10 h6 h13 h9 t h12)
  have h16 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h14)
  exact c19014 h h1 h5 h15 h16 h3
theorem c21126 (_x27 : ¬ p true 0 6) : False := by
  have h0 : ¬ p false 0 6 := fun t => c21125 h t
  exact c6 h h0 _x27
theorem c21127 (_x11 : p false 1 6) (_x5 : ¬ p false 0 5) (_x20 : p false 4 6) (_x3 : p false 0 3) (_x21 : ¬ p false 5 6) (_x14 : p false 2 5) : False := by
  have h0 : ¬ p false 0 6 := fun t => c21125 h t
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h3 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h4 : ¬ p true 1 3 := fun t => c10284 h h3 t
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h4)
  have h6 : ¬ p false 2 6 := fun t => c808 h h1 h5 h2 _x20 t _x14
  have h7 : p false 0 1 := Classical.byContradiction (fun t => c17241 h _x20 h6 h0 h5 t)
  have h8 : ¬ p false 4 5 := fun t => c18898 h h7 h2 _x3 _x14 t
  have h9 : ¬ p false 2 4 := fun t => c60 h _x3 h7 h1 _x14 t h2
  have h10 : ¬ p false 3 5 := fun t => c19019 h _x20 h2 _x11 t _x14
  have h11 : ¬ p false 2 3 := fun t => c850 h _x11 h1 _x14 t h2 _x20
  have h12 : ¬ p false 0 2 := fun t => c19030 h _x20 _x3 _x11 t h2
  exact c1518 h h12 h11 h9 h6 _x5 h10 h8 _x21
end A5.SevenCert
