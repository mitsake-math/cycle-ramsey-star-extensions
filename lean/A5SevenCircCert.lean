import A5SevenCircS11
namespace A5.SevenCirc
variable {p:P} (h:Bad p)
include h
theorem c2750 (_x19 : p 4 5) (_x5 : ¬ p 0 5) : False := by
  have h0 : ¬ p 1 3 := fun t => c2740 h t
  have h1 : ¬ p 5 6 := fun t => c2462 h t
  have h2 : ¬ p 1 2 := fun t => c2648 h t
  have h3 : p 0 3 := Classical.byContradiction (fun t => c2742 h t _x19 _x5)
  have h4 : ¬ p 2 6 := fun t => c2748 h t _x19 _x5
  have h5 : p 0 1 := Classical.byContradiction (fun t => c124 h _x5 t h2 h4 h1)
  have h6 : p 3 5 := Classical.byContradiction (fun t => c420 h h0 h2 h4 h1 t)
  have h7 : ¬ p 1 4 := fun t => c151 h h3 h5 t _x19 h6
  have h8 : p 0 4 := Classical.byContradiction (fun t => c952 h _x5 t h7 h2 h4 h1)
  have h9 : p 0 2 := Classical.byContradiction (fun t => c2749 h t _x19 _x5)
  have h10 : ¬ p 2 4 := fun t => c247 h h3 h9 t _x19 h6
  have h11 : ¬ p 2 3 := fun t => c243 h h8 h9 t h6 _x19
  have h12 : p 3 6 := Classical.byContradiction (fun t => c404 h h7 h0 t h4 h10)
  have h13 : p 1 5 := Classical.byContradiction (fun t => c448 h t h7 h10 h4 h1)
  have h14 : p 4 6 := Classical.byContradiction (fun t => c400 h h7 h0 h11 h4 t)
  exact c1015 h h3 h5 h13 _x19 h14 h12
theorem c2751 (_x15 : ¬ p 2 6) (_x4 : p 0 4) (_x1 : p 0 1) (_x17 : p 3 5) (_x18 : p 3 6) (_x5 : ¬ p 0 5) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : ¬ p 1 3 := fun t => c2740 h t
  have h2 : ¬ p 1 2 := fun t => c2648 h t
  have h3 : ¬ p 4 5 := fun t => c2750 h t _x5
  have h4 : p 1 4 := Classical.byContradiction (fun t => c444 h t h2 _x15 h0 h3)
  have h5 : p 0 3 := Classical.byContradiction (fun t => c832 h _x5 t h1 h2 _x15 h0)
  have h6 : ¬ p 4 6 := fun t => c175 h h5 _x1 h4 t _x18
  have h7 : ¬ p 1 5 := fun t => c163 h _x4 h5 _x17 t h4
  exact c442 h h7 h2 _x15 h6 h3
theorem c2752 (_x4 : p 0 4) (_x1 : p 0 1) (_x17 : p 3 5) (_x18 : p 3 6) (_x2 : p 0 2) (_x5 : ¬ p 0 5) : False := by
  have h0 : ¬ p 1 2 := fun t => c2648 h t
  have h1 : ¬ p 5 6 := fun t => c2462 h t
  have h2 : ¬ p 1 3 := fun t => c2740 h t
  have h3 : ¬ p 4 5 := fun t => c2750 h t _x5
  have h4 : p 2 6 := Classical.byContradiction (fun t => c2751 h t _x4 _x1 _x17 _x18 _x5)
  have h5 : ¬ p 1 5 := fun t => c775 h _x2 _x1 t _x17 _x18 h4
  have h6 : ¬ p 3 4 := fun t => c273 h _x4 _x2 h4 _x18 t
  have h7 : p 2 3 := Classical.byContradiction (fun t => c362 h h5 h0 t h6 h3)
  have h8 : p 4 6 := Classical.byContradiction (fun t => c460 h h5 h2 h6 t h1)
  exact c267 h _x4 _x2 h7 _x18 h8
theorem c2753 (_x15 : p 2 6) (_x1 : p 0 1) (_x17 : p 3 5) (_x18 : p 3 6) (_x2 : p 0 2) (_x5 : ¬ p 0 5) : False := by
  have h0 : ¬ p 1 2 := fun t => c2648 h t
  have h1 : ¬ p 1 3 := fun t => c2740 h t
  have h2 : ¬ p 0 4 := fun t => c2752 h t _x1 _x17 _x18 _x2 _x5
  have h3 : ¬ p 4 5 := fun t => c2750 h t _x5
  have h4 : ¬ p 1 5 := fun t => c775 h _x2 _x1 t _x17 _x18 _x15
  have h5 : p 2 4 := Classical.byContradiction (fun t => c96 h _x5 h2 t h0 h4)
  have h6 : p 0 3 := Classical.byContradiction (fun t => c160 h h2 t h1 h4 h3)
  have h7 : p 3 4 := Classical.byContradiction (fun t => c168 h _x5 h2 t h1 h4)
  have h8 : ¬ p 4 6 := fun t => c271 h h6 _x2 h5 t _x18
  have h9 : ¬ p 1 4 := fun t => c651 h h6 _x1 t h5 _x15 _x18
  exact c2674 h h9 h4 h5 h7 _x5 _x18 h8
theorem c2754 (_x1 : p 0 1) (_x17 : p 3 5) (_x18 : p 3 6) (_x2 : p 0 2) (_x5 : ¬ p 0 5) : False := by
  have h0 : ¬ p 1 2 := fun t => c2648 h t
  have h1 : ¬ p 5 6 := fun t => c2462 h t
  have h2 : ¬ p 1 3 := fun t => c2740 h t
  have h3 : ¬ p 4 5 := fun t => c2750 h t _x5
  have h4 : ¬ p 0 4 := fun t => c2752 h t _x1 _x17 _x18 _x2 _x5
  have h5 : ¬ p 2 6 := fun t => c2753 h t _x1 _x17 _x18 _x2 _x5
  have h6 : p 1 4 := Classical.byContradiction (fun t => c444 h t h0 h5 h1 h3)
  have h7 : p 0 3 := Classical.byContradiction (fun t => c832 h _x5 t h2 h0 h5 h1)
  have h8 : p 3 4 := Classical.byContradiction (fun t => c1272 h h2 h0 h5 h1 h3 t)
  have h9 : p 2 4 := Classical.byContradiction (fun t => c328 h _x5 h4 t h5 h1)
  have h10 : ¬ p 4 6 := fun t => c175 h h7 _x1 h6 t _x18
  have h11 : ¬ p 1 5 := fun t => c575 h h7 _x2 h9 h6 t _x17
  have h12 : ¬ p 2 3 := fun t => c11 h _x2 _x1 h6 h8 t
  exact c2012 h _x5 h4 h10 h5 h12 h2 h11
theorem c2755 (_x17 : p 3 5) (_x18 : p 3 6) (_x2 : p 0 2) (_x5 : ¬ p 0 5) : False := by
  have h0 : ¬ p 1 3 := fun t => c2740 h t
  have h1 : ¬ p 1 2 := fun t => c2648 h t
  have h2 : ¬ p 5 6 := fun t => c2462 h t
  have h3 : ¬ p 4 5 := fun t => c2750 h t _x5
  have h4 : ¬ p 0 1 := fun t => c2754 h t _x17 _x18 _x2 _x5
  have h5 : p 2 6 := Classical.byContradiction (fun t => c124 h _x5 h4 h1 t h2)
  have h6 : p 2 4 := Classical.byContradiction (fun t => c74 h _x5 h4 h1 t h3)
  have h7 : p 3 4 := Classical.byContradiction (fun t => c146 h _x5 h4 h0 t h3)
  have h8 : ¬ p 0 6 := fun t => c269 h t _x2 h6 h7 _x18
  have h9 : ¬ p 0 4 := fun t => c273 h t _x2 h5 _x18 h7
  have h10 : p 2 5 := Classical.byContradiction (fun t => c122 h h8 h4 h1 t h2)
  have h11 : p 1 4 := Classical.byContradiction (fun t => c218 h h8 h4 t h3 h2)
  have h12 : p 1 6 := Classical.byContradiction (fun t => c228 h h9 h4 t h2 h3)
  exact c1313 h h12 h11 h6 h10 _x17 _x18
theorem c2756 (_x1 : ¬ p 0 1) (_x17 : ¬ p 3 5) (_x5 : ¬ p 0 5) : False := by
  have h0 : ¬ p 1 2 := fun t => c2648 h t
  have h1 : ¬ p 5 6 := fun t => c2462 h t
  have h2 : ¬ p 1 3 := fun t => c2740 h t
  have h3 : p 2 6 := Classical.byContradiction (fun t => c420 h h2 h0 t h1 _x17)
  have h4 : ¬ p 4 5 := fun t => c2750 h t _x5
  have h5 : p 2 3 := Classical.byContradiction (fun t => c26 h _x5 _x1 h0 t _x17)
  have h6 : p 0 6 := Classical.byContradiction (fun t => c194 h t _x1 h2 _x17 h1)
  have h7 : p 3 4 := Classical.byContradiction (fun t => c146 h _x5 _x1 h2 t h4)
  have h8 : p 0 4 := Classical.byContradiction (fun t => c148 h t _x1 h2 _x17 h4)
  exact c287 h h6 h8 h7 h5 h3
theorem c2757 (_x4 : p 0 4) (_x1 : p 0 1) (_x13 : p 2 4) (_x15 : p 2 6) (_x18 : p 3 6) (_x2 : p 0 2) (_x19 : ¬ p 4 5) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : ¬ p 1 3 := fun t => c2740 h t
  have h2 : ¬ p 3 4 := fun t => c273 h _x4 _x2 _x15 _x18 t
  have h3 : ¬ p 1 6 := fun t => c105 h _x4 _x1 t _x15 _x13
  exact c458 h h3 h1 h2 _x19 h0
theorem c2758 (_x18 : p 3 6) (_x2 : p 0 2) (_x5 : ¬ p 0 5) : False := by
  have h0 : ¬ p 1 2 := fun t => c2648 h t
  have h1 : ¬ p 1 3 := fun t => c2740 h t
  have h2 : ¬ p 5 6 := fun t => c2462 h t
  have h3 : ¬ p 4 5 := fun t => c2750 h t _x5
  have h4 : ¬ p 3 5 := fun t => c2755 h t _x18 _x2 _x5
  have h5 : p 2 6 := Classical.byContradiction (fun t => c420 h h1 h0 t h2 h4)
  have h6 : p 2 4 := Classical.byContradiction (fun t => c368 h h1 h0 t h3 h4)
  have h7 : p 0 1 := Classical.byContradiction (fun t => c2756 h t h4 _x5)
  have h8 : ¬ p 0 4 := fun t => c2757 h t h7 h6 h5 _x18 _x2 h3
  have h9 : p 1 4 := Classical.byContradiction (fun t => c166 h _x5 h8 t h1 h4)
  have h10 : ¬ p 4 6 := fun t => c103 h _x2 h7 h9 t h5
  have h11 : ¬ p 0 3 := fun t => c651 h t h7 h9 h6 h5 _x18
  have h12 : ¬ p 3 4 := fun t => c655 h _x2 h7 h9 t _x18 h5
  exact c340 h _x5 h11 h12 h10 h2
theorem c2759 (_x15 : p 2 6) (_x2 : p 0 2) (_x5 : ¬ p 0 5) : False := by
  have h0 : ¬ p 1 2 := fun t => c2648 h t
  have h1 : ¬ p 5 6 := fun t => c2462 h t
  have h2 : ¬ p 1 3 := fun t => c2740 h t
  have h3 : ¬ p 4 5 := fun t => c2750 h t _x5
  have h4 : ¬ p 3 6 := fun t => c2758 h t _x2 _x5
  have h5 : p 2 4 := Classical.byContradiction (fun t => c1244 h h2 h0 t h3 h1 h4)
  have h6 : p 0 1 := Classical.byContradiction (fun t => c196 h _x5 t h2 h4 h1)
  have h7 : p 1 4 := Classical.byContradiction (fun t => c468 h t h2 h4 h1 h3)
  have h8 : p 2 5 := Classical.byContradiction (fun t => c416 h h2 h0 t h1 h4)
  have h9 : ¬ p 4 6 := fun t => c103 h _x2 h6 h7 t _x15
  have h10 : ¬ p 0 6 := fun t => c101 h t h6 h7 h5 _x15
  have h11 : p 0 3 := Classical.byContradiction (fun t => c346 h _x5 t h4 h9 h3)
  have h12 : p 1 5 := Classical.byContradiction (fun t => c466 h t h2 h4 h9 h3)
  have h13 : p 3 4 := Classical.byContradiction (fun t => c360 h h10 _x5 h3 t h4)
  exact c543 h h11 h6 h12 h8 h5 h13
theorem c2760 (_x2 : p 0 2) (_x5 : ¬ p 0 5) : False := by
  have h0 : ¬ p 1 3 := fun t => c2740 h t
  have h1 : ¬ p 1 2 := fun t => c2648 h t
  have h2 : ¬ p 5 6 := fun t => c2462 h t
  have h3 : ¬ p 4 5 := fun t => c2750 h t _x5
  have h4 : ¬ p 3 6 := fun t => c2758 h t _x2 _x5
  have h5 : p 2 5 := Classical.byContradiction (fun t => c416 h h0 h1 t h2 h4)
  have h6 : p 1 4 := Classical.byContradiction (fun t => c468 h t h0 h4 h2 h3)
  have h7 : p 0 1 := Classical.byContradiction (fun t => c196 h _x5 t h0 h4 h2)
  have h8 : ¬ p 2 6 := fun t => c2759 h t _x2 _x5
  have h9 : p 3 5 := Classical.byContradiction (fun t => c420 h h0 h1 h8 h2 t)
  have h10 : p 3 4 := Classical.byContradiction (fun t => c1272 h h0 h1 h8 h2 h3 t)
  exact c535 h _x2 h7 h6 h10 h9 h5
theorem c2761 (_x1 : p 0 1) (_x5 : ¬ p 0 5) : False := by
  have h0 : ¬ p 1 3 := fun t => c2740 h t
  have h1 : ¬ p 1 2 := fun t => c2648 h t
  have h2 : ¬ p 5 6 := fun t => c2462 h t
  have h3 : ¬ p 4 5 := fun t => c2750 h t _x5
  have h4 : ¬ p 0 2 := fun t => c2760 h t _x5
  have h5 : p 1 4 := Classical.byContradiction (fun t => c86 h _x5 h4 h1 t h3)
  have h6 : p 3 4 := Classical.byContradiction (fun t => c554 h _x5 h4 h1 h0 t h3)
  have h7 : p 1 6 := Classical.byContradiction (fun t => c136 h _x5 h4 h1 t h2)
  have h8 : p 3 6 := Classical.byContradiction (fun t => c796 h _x5 h4 h1 h0 t h2)
  have h9 : p 3 5 := Classical.byContradiction (fun t => c38 h _x5 h4 h1 h0 t)
  have h10 : ¬ p 0 4 := fun t => c177 h t _x1 h7 h8 h6
  have h11 : ¬ p 0 6 := fun t => c173 h t _x1 h5 h6 h8
  have h12 : p 2 6 := Classical.byContradiction (fun t => c324 h h10 h4 t h2 h3)
  have h13 : p 1 5 := Classical.byContradiction (fun t => c88 h h10 h4 h1 t h3)
  have h14 : p 2 4 := Classical.byContradiction (fun t => c314 h h11 h4 t h3 h2)
  exact c1339 h h7 h13 h9 h6 h14 h12
theorem c2762 (_x5 : ¬ p 0 5) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : ¬ p 1 2 := fun t => c2648 h t
  have h2 : ¬ p 1 3 := fun t => c2740 h t
  have h3 : ¬ p 4 5 := fun t => c2750 h t _x5
  have h4 : ¬ p 0 2 := fun t => c2760 h t _x5
  have h5 : p 3 5 := Classical.byContradiction (fun t => c38 h _x5 h4 h1 h2 t)
  have h6 : p 1 6 := Classical.byContradiction (fun t => c136 h _x5 h4 h1 t h0)
  have h7 : p 3 4 := Classical.byContradiction (fun t => c554 h _x5 h4 h1 h2 t h3)
  have h8 : p 1 4 := Classical.byContradiction (fun t => c86 h _x5 h4 h1 t h3)
  have h9 : ¬ p 0 1 := fun t => c2761 h t _x5
  have h10 : p 2 6 := Classical.byContradiction (fun t => c124 h _x5 h9 h1 t h0)
  have h11 : p 2 4 := Classical.byContradiction (fun t => c74 h _x5 h9 h1 t h3)
  have h12 : ¬ p 2 3 := fun t => c407 h h6 h8 h7 t h10
  have h13 : ¬ p 1 5 := fun t => c1339 h h6 t h5 h7 h11 h10
  exact c42 h _x5 h4 h12 h2 h13
theorem c2763 (_x13 : p 2 4) (_x9 : p 1 4) (_x15 : p 2 6) (_x17 : p 3 5) (_x18 : p 3 6) (_x19 : ¬ p 4 5) : False := by
  have h0 : p 0 5 := Classical.byContradiction (fun t => c2762 h t)
  have h1 : ¬ p 1 2 := fun t => c2648 h t
  have h2 : ¬ p 0 2 := fun t => c297 h h0 t _x15 _x18 _x17
  have h3 : ¬ p 0 4 := fun t => c1195 h h0 t _x13 _x15 _x18 _x17
  have h4 : ¬ p 1 5 := fun t => c1315 h t _x9 _x13 _x15 _x18 _x17
  exact c88 h h3 h2 h1 h4 _x19
theorem c2764 (_x9 : p 1 4) (_x16 : p 3 4) (_x15 : p 2 6) (_x1 : ¬ p 0 1) (_x17 : p 3 5) (_x18 : p 3 6) (_x19 : ¬ p 4 5) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : p 0 5 := Classical.byContradiction (fun t => c2762 h t)
  have h2 : ¬ p 0 2 := fun t => c297 h h1 t _x15 _x18 _x17
  have h3 : ¬ p 2 4 := fun t => c2763 h t _x9 _x15 _x17 _x18 _x19
  have h4 : p 0 6 := Classical.byContradiction (fun t => c314 h t h2 h3 _x19 h0)
  have h5 : p 1 5 := Classical.byContradiction (fun t => c84 h h2 _x1 t _x19 h3)
  exact c1095 h h4 h1 h5 _x9 _x16 _x18
theorem c2765 (_x16 : p 3 4) (_x15 : p 2 6) (_x1 : ¬ p 0 1) (_x17 : p 3 5) (_x18 : p 3 6) (_x19 : ¬ p 4 5) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : ¬ p 1 2 := fun t => c2648 h t
  have h2 : p 0 5 := Classical.byContradiction (fun t => c2762 h t)
  have h3 : ¬ p 1 3 := fun t => c2740 h t
  have h4 : ¬ p 0 2 := fun t => c297 h h2 t _x15 _x18 _x17
  have h5 : ¬ p 1 4 := fun t => c2764 h t _x16 _x15 _x1 _x17 _x18 _x19
  have h6 : p 0 6 := Classical.byContradiction (fun t => c914 h t h4 h1 h5 _x19 h0)
  have h7 : p 2 5 := Classical.byContradiction (fun t => c80 h h4 _x1 h5 _x19 t)
  have h8 : ¬ p 0 4 := fun t => c1201 h h6 t _x16 _x17 h7 _x15
  have h9 : ¬ p 2 3 := fun t => c311 h h6 h2 _x17 t _x15
  exact c18 h h8 h4 h9 h3 h5
theorem c2766 (_x15 : p 2 6) (_x1 : ¬ p 0 1) (_x17 : p 3 5) (_x18 : p 3 6) (_x19 : ¬ p 4 5) : False := by
  have h0 : ¬ p 1 2 := fun t => c2648 h t
  have h1 : ¬ p 1 3 := fun t => c2740 h t
  have h2 : p 0 5 := Classical.byContradiction (fun t => c2762 h t)
  have h3 : ¬ p 0 2 := fun t => c297 h h2 t _x15 _x18 _x17
  have h4 : ¬ p 3 4 := fun t => c2765 h t _x15 _x1 _x17 _x18 _x19
  have h5 : p 0 4 := Classical.byContradiction (fun t => c14 h t h3 h0 h1 h4)
  have h6 : p 2 4 := Classical.byContradiction (fun t => c8 h h3 _x1 h1 h4 t)
  exact c1195 h h2 h5 h6 _x15 _x18 _x17
theorem c2767 (_x1 : ¬ p 0 1) (_x17 : p 3 5) (_x19 : ¬ p 4 5) (_x18 : p 3 6) : False := by
  have h0 : ¬ p 1 3 := fun t => c2740 h t
  have h1 : ¬ p 1 2 := fun t => c2648 h t
  have h2 : p 0 5 := Classical.byContradiction (fun t => c2762 h t)
  have h3 : ¬ p 5 6 := fun t => c2462 h t
  have h4 : ¬ p 2 6 := fun t => c2766 h t _x1 _x17 _x18 _x19
  have h5 : p 1 4 := Classical.byContradiction (fun t => c444 h t h1 h4 h3 _x19)
  have h6 : p 0 4 := Classical.byContradiction (fun t => c876 h t _x1 h1 h4 h3 _x19)
  have h7 : p 3 4 := Classical.byContradiction (fun t => c1272 h h0 h1 h4 h3 _x19 t)
  have h8 : ¬ p 4 6 := fun t => c355 h h2 h6 t _x18 _x17
  have h9 : p 1 5 := Classical.byContradiction (fun t => c442 h t h1 h4 h8 _x19)
  have h10 : ¬ p 0 3 := fun t => c161 h h2 t h7 h5 h9
  have h11 : ¬ p 0 6 := fun t => c1073 h t h6 h5 h9 _x17 _x18
  exact c70 h h11 h10 h0 h1 h4
theorem c2768 (_x17 : p 3 5) (_x18 : p 3 6) (_x19 : ¬ p 4 5) : False := by
  have h0 : p 0 5 := Classical.byContradiction (fun t => c2762 h t)
  have h1 : ¬ p 5 6 := fun t => c2462 h t
  have h2 : ¬ p 1 2 := fun t => c2648 h t
  have h3 : ¬ p 1 3 := fun t => c2740 h t
  have h4 : p 0 1 := Classical.byContradiction (fun t => c2767 h t _x17 _x19 _x18)
  have h5 : ¬ p 1 6 := fun t => c201 h h0 h4 t _x18 _x17
  have h6 : p 2 4 := Classical.byContradiction (fun t => c434 h h5 h2 t _x19 h1)
  have h7 : p 3 4 := Classical.byContradiction (fun t => c458 h h5 h3 t _x19 h1)
  have h8 : ¬ p 0 2 := fun t => c245 h h0 t h6 h7 _x17
  have h9 : ¬ p 1 4 := fun t => c149 h h0 h4 t h7 _x17
  have h10 : p 0 4 := Classical.byContradiction (fun t => c924 h t h8 h2 h5 h1 _x19)
  have h11 : p 2 6 := Classical.byContradiction (fun t => c444 h h9 h2 t h1 _x19)
  exact c1195 h h0 h10 h6 h11 _x18 _x17
theorem c2769 (_x4 : p 0 4) (_x16 : p 3 4) (_x1 : p 0 1) (_x13 : p 2 4) (_x15 : p 2 6) (_x18 : p 3 6) : False := by
  have h0 : p 0 5 := Classical.byContradiction (fun t => c2762 h t)
  have h1 : ¬ p 1 3 := fun t => c2740 h t
  have h2 : ¬ p 5 6 := fun t => c2462 h t
  have h3 : ¬ p 2 5 := fun t => c1203 h h0 _x4 _x16 _x18 _x15 t
  have h4 : ¬ p 0 2 := fun t => c273 h _x4 t _x15 _x18 _x16
  have h5 : ¬ p 0 3 := fun t => c283 h _x4 t _x18 _x15 _x13
  have h6 : ¬ p 1 6 := fun t => c105 h _x4 _x1 t _x15 _x13
  exact c820 h h5 h4 h3 h2 h6 h1
theorem c2770 (_x16 : p 3 4) (_x1 : p 0 1) (_x18 : p 3 6) (_x19 : ¬ p 4 5) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : ¬ p 1 2 := fun t => c2648 h t
  have h2 : ¬ p 1 3 := fun t => c2740 h t
  have h3 : ¬ p 3 5 := fun t => c2768 h t _x18 _x19
  have h4 : p 2 4 := Classical.byContradiction (fun t => c368 h h2 h1 t _x19 h3)
  have h5 : p 2 6 := Classical.byContradiction (fun t => c420 h h2 h1 t h0 h3)
  have h6 : ¬ p 0 4 := fun t => c2769 h t _x16 _x1 h4 h5 _x18
  have h7 : p 0 2 := Classical.byContradiction (fun t => c556 h h6 t h1 h2 h3 _x19)
  have h8 : ¬ p 1 6 := fun t => c667 h h7 _x1 t _x18 _x16 h4
  have h9 : ¬ p 0 6 := fun t => c269 h t h7 h4 _x16 _x18
  exact c1088 h h9 h6 _x19 h3 h2 h8
theorem c2771 (_x1 : p 0 1) (_x18 : p 3 6) (_x19 : ¬ p 4 5) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : ¬ p 1 3 := fun t => c2740 h t
  have h2 : ¬ p 1 2 := fun t => c2648 h t
  have h3 : p 0 5 := Classical.byContradiction (fun t => c2762 h t)
  have h4 : ¬ p 3 5 := fun t => c2768 h t _x18 _x19
  have h5 : p 2 6 := Classical.byContradiction (fun t => c420 h h1 h2 t h0 h4)
  have h6 : ¬ p 3 4 := fun t => c2770 h t _x1 _x18 _x19
  have h7 : p 1 6 := Classical.byContradiction (fun t => c458 h t h1 h6 _x19 h0)
  have h8 : p 2 5 := Classical.byContradiction (fun t => c372 h h1 h2 t _x19 h6)
  exact c129 h h3 _x1 h7 h5 h8
theorem c2772 (_x18 : p 3 6) (_x19 : ¬ p 4 5) : False := by
  have h0 : p 0 5 := Classical.byContradiction (fun t => c2762 h t)
  have h1 : ¬ p 1 2 := fun t => c2648 h t
  have h2 : ¬ p 5 6 := fun t => c2462 h t
  have h3 : ¬ p 1 3 := fun t => c2740 h t
  have h4 : ¬ p 3 5 := fun t => c2768 h t _x18 _x19
  have h5 : p 2 6 := Classical.byContradiction (fun t => c420 h h3 h1 t h2 h4)
  have h6 : p 2 4 := Classical.byContradiction (fun t => c368 h h3 h1 t _x19 h4)
  have h7 : ¬ p 0 1 := fun t => c2771 h t _x18 _x19
  have h8 : p 0 6 := Classical.byContradiction (fun t => c194 h t h7 h3 h4 h2)
  have h9 : p 0 4 := Classical.byContradiction (fun t => c148 h t h7 h3 h4 _x19)
  have h10 : ¬ p 2 3 := fun t => c285 h h8 h9 h6 t _x18
  have h11 : ¬ p 0 3 := fun t => c283 h h9 t _x18 h5 h6
  have h12 : p 1 4 := Classical.byContradiction (fun t => c364 h t h1 h10 h4 _x19)
  have h13 : p 1 6 := Classical.byContradiction (fun t => c410 h t h1 h10 h4 h2)
  have h14 : p 2 5 := Classical.byContradiction (fun t => c28 h h11 h7 h1 t h4)
  exact c979 h h8 h0 h14 h6 h12 h13
theorem c2773 (_x15 : p 2 6) (_x19 : ¬ p 4 5) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : p 0 5 := Classical.byContradiction (fun t => c2762 h t)
  have h2 : ¬ p 1 3 := fun t => c2740 h t
  have h3 : ¬ p 1 2 := fun t => c2648 h t
  have h4 : ¬ p 3 6 := fun t => c2772 h t _x19
  have h5 : p 2 5 := Classical.byContradiction (fun t => c416 h h2 h3 t h0 h4)
  have h6 : p 2 4 := Classical.byContradiction (fun t => c1244 h h2 h3 t _x19 h0 h4)
  have h7 : p 1 4 := Classical.byContradiction (fun t => c468 h t h2 h4 h0 _x19)
  have h8 : ¬ p 0 1 := fun t => c77 h h1 t h7 h6 h5
  have h9 : p 0 4 := Classical.byContradiction (fun t => c996 h t h8 h2 h4 h0 _x19)
  have h10 : ¬ p 1 6 := fun t => c955 h h1 h9 h7 t _x15 h5
  have h11 : ¬ p 4 6 := fun t => c331 h h1 h9 t _x15 h5
  have h12 : p 3 4 := Classical.byContradiction (fun t => c458 h h10 h2 t _x19 h0)
  have h13 : p 3 5 := Classical.byContradiction (fun t => c462 h h10 h2 t _x19 h11)
  have h14 : ¬ p 0 2 := fun t => c245 h h1 t h6 h12 h13
  have h15 : ¬ p 0 6 := fun t => c1201 h t h9 h12 h13 h5 _x15
  exact c62 h h15 h14 h3 h2 h4
theorem c2774 (_x19 : ¬ p 4 5) : False := by
  have h0 : ¬ p 1 3 := fun t => c2740 h t
  have h1 : ¬ p 1 2 := fun t => c2648 h t
  have h2 : ¬ p 5 6 := fun t => c2462 h t
  have h3 : p 0 5 := Classical.byContradiction (fun t => c2762 h t)
  have h4 : ¬ p 3 6 := fun t => c2772 h t _x19
  have h5 : p 2 5 := Classical.byContradiction (fun t => c416 h h0 h1 t h2 h4)
  have h6 : p 1 4 := Classical.byContradiction (fun t => c468 h t h0 h4 h2 _x19)
  have h7 : p 2 4 := Classical.byContradiction (fun t => c1244 h h0 h1 t _x19 h2 h4)
  have h8 : ¬ p 0 1 := fun t => c77 h h3 t h6 h7 h5
  have h9 : ¬ p 2 6 := fun t => c2773 h t _x19
  have h10 : p 0 3 := Classical.byContradiction (fun t => c52 h t h8 h1 h9 h4)
  have h11 : p 3 4 := Classical.byContradiction (fun t => c1272 h h0 h1 h9 h2 _x19 t)
  exact c257 h h3 h10 h11 h7 h5
theorem c2775 (_x13 : p 2 4) (_x4 : p 0 4) (_x11 : ¬ p 1 6) (_x15 : ¬ p 2 6) (_x14 : p 2 5) : False := by
  have h0 : ¬ p 1 2 := fun t => c2648 h t
  have h1 : p 0 5 := Classical.byContradiction (fun t => c2762 h t)
  have h2 : ¬ p 5 6 := fun t => c2462 h t
  have h3 : ¬ p 1 3 := fun t => c2740 h t
  have h4 : p 4 5 := Classical.byContradiction (fun t => c2774 h t)
  have h5 : p 3 5 := Classical.byContradiction (fun t => c420 h h3 h0 _x15 h2 t)
  have h6 : ¬ p 2 3 := fun t => c261 h h1 _x4 _x13 t h5
  have h7 : ¬ p 0 3 := fun t => c259 h _x4 t h5 _x14 _x13
  have h8 : p 1 5 := Classical.byContradiction (fun t => c424 h t h3 h6 _x15 h2)
  have h9 : p 0 2 := Classical.byContradiction (fun t => c68 h h7 t _x15 _x11 h3)
  have h10 : p 0 1 := Classical.byContradiction (fun t => c58 h h7 t _x11 _x15 h6)
  exact c83 h h9 h10 h8 h4 _x13
theorem c2776 (_x4 : p 0 4) (_x11 : ¬ p 1 6) (_x15 : ¬ p 2 6) (_x18 : ¬ p 3 6) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : ¬ p 1 2 := fun t => c2648 h t
  have h2 : p 0 5 := Classical.byContradiction (fun t => c2762 h t)
  have h3 : ¬ p 1 3 := fun t => c2740 h t
  have h4 : p 3 5 := Classical.byContradiction (fun t => c420 h h3 h1 _x15 h0 t)
  have h5 : p 2 5 := Classical.byContradiction (fun t => c416 h h3 h1 t h0 _x18)
  have h6 : ¬ p 2 4 := fun t => c2775 h t _x4 _x11 _x15 h5
  have h7 : p 1 4 := Classical.byContradiction (fun t => c404 h t h3 _x18 _x15 h6)
  have h8 : p 3 4 := Classical.byContradiction (fun t => c390 h _x11 h1 h6 t _x18)
  have h9 : ¬ p 0 1 := fun t => c149 h h2 t h7 h8 h4
  have h10 : ¬ p 0 2 := fun t => c249 h _x4 t h5 h4 h8
  exact c56 h h10 h9 h3 _x18 _x15
theorem c2777 (_x13 : ¬ p 2 4) (_x11 : ¬ p 1 6) (_x15 : ¬ p 2 6) (_x18 : ¬ p 3 6) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : ¬ p 1 3 := fun t => c2740 h t
  have h2 : ¬ p 1 2 := fun t => c2648 h t
  have h3 : p 0 5 := Classical.byContradiction (fun t => c2762 h t)
  have h4 : ¬ p 0 4 := fun t => c2776 h t _x11 _x15 _x18
  have h5 : p 3 5 := Classical.byContradiction (fun t => c420 h h1 h2 _x15 h0 t)
  have h6 : p 1 4 := Classical.byContradiction (fun t => c404 h t h1 _x18 _x15 _x13)
  have h7 : p 0 1 := Classical.byContradiction (fun t => c646 h h4 t h1 _x18 _x15 _x13)
  have h8 : p 3 4 := Classical.byContradiction (fun t => c390 h _x11 h2 _x13 t _x18)
  exact c149 h h3 h7 h6 h8 h5
theorem c2778 (_x9 : ¬ p 1 4) (_x11 : ¬ p 1 6) (_x15 : ¬ p 2 6) (_x18 : ¬ p 3 6) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : ¬ p 1 3 := fun t => c2740 h t
  have h2 : ¬ p 1 2 := fun t => c2648 h t
  have h3 : p 0 5 := Classical.byContradiction (fun t => c2762 h t)
  have h4 : p 2 4 := Classical.byContradiction (fun t => c2777 h t _x11 _x15 _x18)
  have h5 : ¬ p 0 4 := fun t => c2776 h t _x11 _x15 _x18
  have h6 : p 2 5 := Classical.byContradiction (fun t => c416 h h1 h2 t h0 _x18)
  have h7 : p 0 3 := Classical.byContradiction (fun t => c732 h h5 t _x18 _x15 h2 _x9)
  have h8 : p 3 4 := Classical.byContradiction (fun t => c394 h _x9 h2 _x15 _x18 t)
  exact c257 h h3 h7 h8 h4 h6
theorem c2779 (_x11 : ¬ p 1 6) (_x15 : ¬ p 2 6) (_x18 : ¬ p 3 6) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : ¬ p 1 2 := fun t => c2648 h t
  have h2 : ¬ p 1 3 := fun t => c2740 h t
  have h3 : p 0 5 := Classical.byContradiction (fun t => c2762 h t)
  have h4 : p 3 5 := Classical.byContradiction (fun t => c420 h h2 h1 _x15 h0 t)
  have h5 : p 2 5 := Classical.byContradiction (fun t => c416 h h2 h1 t h0 _x18)
  have h6 : ¬ p 0 4 := fun t => c2776 h t _x11 _x15 _x18
  have h7 : p 2 4 := Classical.byContradiction (fun t => c2777 h t _x11 _x15 _x18)
  have h8 : p 1 4 := Classical.byContradiction (fun t => c2778 h t _x11 _x15 _x18)
  have h9 : ¬ p 0 1 := fun t => c77 h h3 t h8 h7 h5
  have h10 : p 3 4 := Classical.byContradiction (fun t => c178 h h6 h9 _x11 _x18 t)
  have h11 : p 0 2 := Classical.byContradiction (fun t => c56 h t h9 h2 _x18 _x15)
  exact c245 h h3 h11 h7 h10 h4
theorem c2780 (_x1 : ¬ p 0 1) (_x13 : p 2 4) (_x4 : ¬ p 0 4) (_x15 : ¬ p 2 6) (_x18 : ¬ p 3 6) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : ¬ p 1 3 := fun t => c2740 h t
  have h2 : ¬ p 1 2 := fun t => c2648 h t
  have h3 : p 0 5 := Classical.byContradiction (fun t => c2762 h t)
  have h4 : p 2 5 := Classical.byContradiction (fun t => c416 h h1 h2 t h0 _x18)
  have h5 : p 0 3 := Classical.byContradiction (fun t => c52 h t _x1 h2 _x15 _x18)
  have h6 : p 3 4 := Classical.byContradiction (fun t => c634 h _x4 _x1 h2 _x15 _x18 t)
  exact c257 h h3 h5 h6 _x13 h4
theorem c2781 (_x13 : p 2 4) (_x4 : ¬ p 0 4) (_x15 : ¬ p 2 6) (_x18 : ¬ p 3 6) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : p 4 5 := Classical.byContradiction (fun t => c2774 h t)
  have h2 : ¬ p 1 2 := fun t => c2648 h t
  have h3 : ¬ p 1 3 := fun t => c2740 h t
  have h4 : p 0 5 := Classical.byContradiction (fun t => c2762 h t)
  have h5 : p 1 6 := Classical.byContradiction (fun t => c2779 h t _x15 _x18)
  have h6 : p 2 5 := Classical.byContradiction (fun t => c416 h h3 h2 t h0 _x18)
  have h7 : p 0 1 := Classical.byContradiction (fun t => c2780 h t _x13 _x4 _x15 _x18)
  have h8 : ¬ p 4 6 := fun t => c225 h h4 h7 h5 t h1
  have h9 : p 0 3 := Classical.byContradiction (fun t => c712 h _x4 t h3 h2 _x15 h8)
  have h10 : p 3 4 := Classical.byContradiction (fun t => c396 h h3 h2 _x15 h8 t)
  exact c257 h h4 h9 h10 _x13 h6
theorem c2782 (_x4 : ¬ p 0 4) (_x15 : ¬ p 2 6) (_x18 : ¬ p 3 6) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : ¬ p 1 3 := fun t => c2740 h t
  have h2 : ¬ p 1 2 := fun t => c2648 h t
  have h3 : p 4 5 := Classical.byContradiction (fun t => c2774 h t)
  have h4 : p 1 6 := Classical.byContradiction (fun t => c2779 h t _x15 _x18)
  have h5 : p 3 5 := Classical.byContradiction (fun t => c420 h h1 h2 _x15 h0 t)
  have h6 : ¬ p 2 4 := fun t => c2781 h t _x4 _x15 _x18
  have h7 : p 1 4 := Classical.byContradiction (fun t => c404 h t h1 _x18 _x15 h6)
  have h8 : p 0 6 := Classical.byContradiction (fun t => c738 h t _x4 h6 h2 h1 _x18)
  have h9 : p 0 3 := Classical.byContradiction (fun t => c284 h _x4 t _x18 _x15 h6)
  exact c1057 h h8 h9 h5 h3 h7 h4
theorem c2783 (_x13 : ¬ p 2 4) (_x15 : ¬ p 2 6) (_x18 : ¬ p 3 6) : False := by
  have h0 : p 0 5 := Classical.byContradiction (fun t => c2762 h t)
  have h1 : ¬ p 1 2 := fun t => c2648 h t
  have h2 : ¬ p 1 3 := fun t => c2740 h t
  have h3 : p 4 5 := Classical.byContradiction (fun t => c2774 h t)
  have h4 : p 0 4 := Classical.byContradiction (fun t => c2782 h t _x15 _x18)
  have h5 : p 1 6 := Classical.byContradiction (fun t => c2779 h t _x15 _x18)
  have h6 : p 1 4 := Classical.byContradiction (fun t => c404 h t h2 _x18 _x15 _x13)
  have h7 : p 4 6 := Classical.byContradiction (fun t => c392 h h2 h1 _x13 t _x18)
  have h8 : ¬ p 0 6 := fun t => c239 h t h0 h3 h6 h5
  have h9 : ¬ p 1 5 := fun t => c235 h h0 h4 h7 h5 t
  have h10 : p 0 2 := Classical.byContradiction (fun t => c62 h h8 t h1 h2 _x18)
  have h11 : p 0 3 := Classical.byContradiction (fun t => c70 h h8 t h2 h1 _x15)
  exact c2718 h h9 h4 h7 h3 h10 h11 _x18
theorem c2784 (_x15 : ¬ p 2 6) (_x18 : ¬ p 3 6) : False := by
  have h0 : p 0 5 := Classical.byContradiction (fun t => c2762 h t)
  have h1 : ¬ p 5 6 := fun t => c2462 h t
  have h2 : ¬ p 1 2 := fun t => c2648 h t
  have h3 : ¬ p 1 3 := fun t => c2740 h t
  have h4 : p 2 5 := Classical.byContradiction (fun t => c416 h h3 h2 t h1 _x18)
  have h5 : p 3 5 := Classical.byContradiction (fun t => c420 h h3 h2 _x15 h1 t)
  have h6 : p 1 6 := Classical.byContradiction (fun t => c2779 h t _x15 _x18)
  have h7 : p 0 4 := Classical.byContradiction (fun t => c2782 h t _x15 _x18)
  have h8 : p 2 4 := Classical.byContradiction (fun t => c2783 h t _x15 _x18)
  have h9 : ¬ p 2 3 := fun t => c261 h h0 h7 h8 t h5
  have h10 : ¬ p 0 3 := fun t => c259 h h7 t h5 h4 h8
  have h11 : p 1 5 := Classical.byContradiction (fun t => c424 h t h3 h9 _x15 h1)
  have h12 : p 0 6 := Classical.byContradiction (fun t => c70 h t h10 h3 h2 _x15)
  exact c961 h h12 h7 h8 h4 h11 h6
theorem c2785 (_x3 : ¬ p 0 3) (_x2 : p 0 2) (_x13 : p 2 4) (_x6 : ¬ p 0 6) (_x20 : ¬ p 4 6) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : ¬ p 1 3 := fun t => c2740 h t
  have h2 : p 0 5 := Classical.byContradiction (fun t => c2762 h t)
  have h3 : p 1 5 := Classical.byContradiction (fun t => c206 h _x6 _x3 h1 t h0)
  have h4 : p 1 4 := Classical.byContradiction (fun t => c182 h _x6 _x3 h1 t _x20)
  exact c89 h h2 _x2 _x13 h4 h3
theorem c2786 (_x4 : p 0 4) (_x18 : ¬ p 3 6) : False := by
  have h0 : p 4 5 := Classical.byContradiction (fun t => c2774 h t)
  have h1 : ¬ p 1 3 := fun t => c2740 h t
  have h2 : ¬ p 5 6 := fun t => c2462 h t
  have h3 : ¬ p 1 2 := fun t => c2648 h t
  have h4 : p 0 5 := Classical.byContradiction (fun t => c2762 h t)
  have h5 : p 2 6 := Classical.byContradiction (fun t => c2784 h t _x18)
  have h6 : p 2 5 := Classical.byContradiction (fun t => c416 h h1 h3 t h2 _x18)
  have h7 : ¬ p 4 6 := fun t => c331 h h4 _x4 t h5 h6
  have h8 : ¬ p 0 6 := fun t => c329 h t _x4 h0 h6 h5
  have h9 : p 2 4 := Classical.byContradiction (fun t => c392 h h1 h3 t h7 _x18)
  have h10 : p 0 2 := Classical.byContradiction (fun t => c62 h h8 t h3 h1 _x18)
  have h11 : p 0 3 := Classical.byContradiction (fun t => c2785 h t h10 h9 h8 h7)
  have h12 : ¬ p 3 4 := fun t => c257 h h4 h11 t h9 h6
  have h13 : ¬ p 3 5 := fun t => c259 h _x4 h11 t h6 h9
  have h14 : ¬ p 2 3 := fun t => c253 h h4 h11 t h9 h0
  have h15 : p 0 1 := Classical.byContradiction (fun t => c170 h h8 t h1 h12 h7)
  have h16 : p 1 6 := Classical.byContradiction (fun t => c410 h t h3 h14 h13 h2)
  exact c129 h h4 h15 h16 h5 h6
theorem c2787 (_x13 : p 2 4) (_x18 : ¬ p 3 6) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : ¬ p 1 2 := fun t => c2648 h t
  have h2 : p 4 5 := Classical.byContradiction (fun t => c2774 h t)
  have h3 : p 0 5 := Classical.byContradiction (fun t => c2762 h t)
  have h4 : ¬ p 1 3 := fun t => c2740 h t
  have h5 : ¬ p 0 4 := fun t => c2786 h t _x18
  have h6 : p 2 6 := Classical.byContradiction (fun t => c2784 h t _x18)
  have h7 : p 2 5 := Classical.byContradiction (fun t => c416 h h4 h1 t h0 _x18)
  have h8 : ¬ p 0 6 := fun t => c335 h t h3 h2 _x13 h6
  have h9 : p 0 2 := Classical.byContradiction (fun t => c62 h h8 t h1 h4 _x18)
  have h10 : p 1 4 := Classical.byContradiction (fun t => c190 h h8 h5 t h4 _x18)
  have h11 : ¬ p 4 6 := fun t => c321 h h3 h9 h6 t h2
  have h12 : ¬ p 0 1 := fun t => c77 h h3 t h10 _x13 h7
  exact c172 h h5 h12 h4 _x18 h11
theorem c2788 (_x18 : ¬ p 3 6) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : p 0 5 := Classical.byContradiction (fun t => c2762 h t)
  have h2 : p 4 5 := Classical.byContradiction (fun t => c2774 h t)
  have h3 : ¬ p 1 3 := fun t => c2740 h t
  have h4 : ¬ p 1 2 := fun t => c2648 h t
  have h5 : p 2 5 := Classical.byContradiction (fun t => c416 h h3 h4 t h0 _x18)
  have h6 : p 2 6 := Classical.byContradiction (fun t => c2784 h t _x18)
  have h7 : ¬ p 0 4 := fun t => c2786 h t _x18
  have h8 : ¬ p 2 4 := fun t => c2787 h t _x18
  have h9 : p 0 6 := Classical.byContradiction (fun t => c738 h t h7 h8 h4 h3 _x18)
  have h10 : p 4 6 := Classical.byContradiction (fun t => c392 h h3 h4 h8 t _x18)
  have h11 : p 0 3 := Classical.byContradiction (fun t => c22 h h7 t h3 h4 h8)
  have h12 : ¬ p 0 2 := fun t => c321 h h1 t h6 h10 h2
  have h13 : ¬ p 3 4 := fun t => c1169 h h9 h11 t h2 h5 h6
  exact c14 h h7 h12 h4 h3 h13
theorem c2789 (_x13 : ¬ p 2 4) (_x4 : ¬ p 0 4) (_x15 : p 2 6) : False := by
  have h0 : p 4 5 := Classical.byContradiction (fun t => c2774 h t)
  have h1 : p 3 6 := Classical.byContradiction (fun t => c2788 h t)
  have h2 : ¬ p 1 3 := fun t => c2740 h t
  have h3 : ¬ p 1 2 := fun t => c2648 h t
  have h4 : ¬ p 5 6 := fun t => c2462 h t
  have h5 : p 0 5 := Classical.byContradiction (fun t => c2762 h t)
  have h6 : p 0 3 := Classical.byContradiction (fun t => c22 h _x4 t h2 h3 _x13)
  have h7 : ¬ p 4 6 := fun t => c345 h h5 h6 h1 t h0
  have h8 : ¬ p 2 5 := fun t => c307 h h5 h6 h1 _x15 t
  have h9 : p 1 5 := Classical.byContradiction (fun t => c436 h t h3 _x13 h7 h4)
  have h10 : p 3 4 := Classical.byContradiction (fun t => c1260 h h2 h3 h8 h4 h7 t)
  have h11 : p 1 4 := Classical.byContradiction (fun t => c440 h t h3 h8 h4 h7)
  exact c161 h h5 h6 h10 h11 h9
theorem c2790 (_x4 : ¬ p 0 4) (_x15 : p 2 6) : False := by
  have h0 : p 3 6 := Classical.byContradiction (fun t => c2788 h t)
  have h1 : p 0 5 := Classical.byContradiction (fun t => c2762 h t)
  have h2 : p 4 5 := Classical.byContradiction (fun t => c2774 h t)
  have h3 : ¬ p 5 6 := fun t => c2462 h t
  have h4 : ¬ p 1 2 := fun t => c2648 h t
  have h5 : ¬ p 1 3 := fun t => c2740 h t
  have h6 : p 2 4 := Classical.byContradiction (fun t => c2789 h t _x4 _x15)
  have h7 : ¬ p 0 6 := fun t => c335 h t h1 h2 h6 _x15
  have h8 : ¬ p 3 5 := fun t => c497 h _x15 h6 h2 t h0
  have h9 : p 0 2 := Classical.byContradiction (fun t => c794 h h7 t h4 h5 h8 h3)
  have h10 : p 3 4 := Classical.byContradiction (fun t => c350 h h7 _x4 t h8 h3)
  exact c1141 h h1 h9 _x15 h0 h10 h2
theorem c2791 (_x13 : p 2 4) (_x15 : p 2 6) : False := by
  have h0 : p 4 5 := Classical.byContradiction (fun t => c2774 h t)
  have h1 : p 0 5 := Classical.byContradiction (fun t => c2762 h t)
  have h2 : ¬ p 1 2 := fun t => c2648 h t
  have h3 : ¬ p 1 3 := fun t => c2740 h t
  have h4 : ¬ p 5 6 := fun t => c2462 h t
  have h5 : p 3 6 := Classical.byContradiction (fun t => c2788 h t)
  have h6 : ¬ p 0 6 := fun t => c335 h t h1 h0 _x13 _x15
  have h7 : ¬ p 0 3 := fun t => c1181 h h1 t h5 _x15 _x13 h0
  have h8 : ¬ p 3 5 := fun t => c497 h _x15 _x13 h0 t h5
  have h9 : p 0 2 := Classical.byContradiction (fun t => c794 h h6 t h2 h3 h8 h4)
  have h10 : ¬ p 4 6 := fun t => c321 h h1 h9 _x15 t h0
  exact c2785 h h7 h9 _x13 h6 h10
theorem c2792 (_x2 : p 0 2) (_x15 : p 2 6) : False := by
  have h0 : p 3 6 := Classical.byContradiction (fun t => c2788 h t)
  have h1 : p 0 5 := Classical.byContradiction (fun t => c2762 h t)
  have h2 : p 4 5 := Classical.byContradiction (fun t => c2774 h t)
  have h3 : ¬ p 5 6 := fun t => c2462 h t
  have h4 : ¬ p 1 3 := fun t => c2740 h t
  have h5 : ¬ p 1 2 := fun t => c2648 h t
  have h6 : ¬ p 2 4 := fun t => c2791 h t _x15
  have h7 : ¬ p 3 5 := fun t => c297 h h1 _x2 _x15 h0 t
  have h8 : ¬ p 4 6 := fun t => c321 h h1 _x2 _x15 t h2
  exact c1248 h h4 h5 h6 h8 h3 h7
theorem c2793 (_x6 : ¬ p 0 6) (_x15 : p 2 6) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : p 3 6 := Classical.byContradiction (fun t => c2788 h t)
  have h2 : ¬ p 1 3 := fun t => c2740 h t
  have h3 : ¬ p 1 2 := fun t => c2648 h t
  have h4 : p 0 5 := Classical.byContradiction (fun t => c2762 h t)
  have h5 : ¬ p 0 2 := fun t => c2792 h t _x15
  have h6 : ¬ p 2 4 := fun t => c2791 h t _x15
  have h7 : p 0 4 := Classical.byContradiction (fun t => c2790 h t _x15)
  have h8 : p 3 5 := Classical.byContradiction (fun t => c794 h _x6 h5 h3 h2 t h0)
  have h9 : ¬ p 4 6 := fun t => c355 h h4 h7 t h1 h8
  have h10 : p 0 1 := Classical.byContradiction (fun t => c98 h _x6 t h3 h6 h9)
  have h11 : p 3 4 := Classical.byContradiction (fun t => c674 h _x6 h5 h3 h2 t h9)
  have h12 : p 1 4 := Classical.byContradiction (fun t => c110 h _x6 h5 h3 t h9)
  exact c149 h h4 h10 h12 h11 h8
theorem c2794 (_x15 : p 2 6) : False := by
  have h0 : p 3 6 := Classical.byContradiction (fun t => c2788 h t)
  have h1 : ¬ p 5 6 := fun t => c2462 h t
  have h2 : ¬ p 1 3 := fun t => c2740 h t
  have h3 : ¬ p 1 2 := fun t => c2648 h t
  have h4 : p 4 5 := Classical.byContradiction (fun t => c2774 h t)
  have h5 : p 0 5 := Classical.byContradiction (fun t => c2762 h t)
  have h6 : p 0 4 := Classical.byContradiction (fun t => c2790 h t _x15)
  have h7 : ¬ p 2 4 := fun t => c2791 h t _x15
  have h8 : ¬ p 0 2 := fun t => c2792 h t _x15
  have h9 : p 0 6 := Classical.byContradiction (fun t => c2793 h t _x15)
  have h10 : ¬ p 3 4 := fun t => c359 h h9 h5 h4 t h0
  have h11 : ¬ p 3 5 := fun t => c353 h h9 h6 h4 t h0
  have h12 : p 0 1 := Classical.byContradiction (fun t => c8 h h8 t h2 h10 h7)
  have h13 : p 1 6 := Classical.byContradiction (fun t => c1238 h t h3 h7 h10 h11 h1)
  have h14 : p 4 6 := Classical.byContradiction (fun t => c1248 h h2 h3 h7 t h1 h11)
  exact c225 h h5 h12 h13 h14 h4
theorem c2795 (_x17 : ¬ p 3 5) : False := by
  have h0 : ¬ p 2 6 := fun t => c2794 h t
  have h1 : ¬ p 1 3 := fun t => c2740 h t
  have h2 : ¬ p 5 6 := fun t => c2462 h t
  have h3 : ¬ p 1 2 := fun t => c2648 h t
  exact c420 h h1 h3 h0 h2 _x17
theorem c2796 (_x20 : p 4 6) (_x13 : ¬ p 2 4) : False := by
  have h0 : p 3 5 := Classical.byContradiction (fun t => c2795 h t)
  have h1 : p 0 5 := Classical.byContradiction (fun t => c2762 h t)
  have h2 : p 3 6 := Classical.byContradiction (fun t => c2788 h t)
  have h3 : p 4 5 := Classical.byContradiction (fun t => c2774 h t)
  have h4 : ¬ p 1 2 := fun t => c2648 h t
  have h5 : ¬ p 1 3 := fun t => c2740 h t
  have h6 : ¬ p 0 4 := fun t => c355 h h1 t _x20 h2 h0
  have h7 : ¬ p 0 3 := fun t => c345 h h1 t h2 _x20 h3
  exact c22 h h6 h7 h5 h4 _x13
theorem c2797 (_x13 : ¬ p 2 4) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : p 0 5 := Classical.byContradiction (fun t => c2762 h t)
  have h2 : p 3 6 := Classical.byContradiction (fun t => c2788 h t)
  have h3 : ¬ p 2 6 := fun t => c2794 h t
  have h4 : ¬ p 1 3 := fun t => c2740 h t
  have h5 : ¬ p 1 2 := fun t => c2648 h t
  have h6 : p 4 5 := Classical.byContradiction (fun t => c2774 h t)
  have h7 : ¬ p 4 6 := fun t => c2796 h t _x13
  have h8 : p 3 4 := Classical.byContradiction (fun t => c396 h h4 h5 h3 h7 t)
  have h9 : p 1 5 := Classical.byContradiction (fun t => c436 h t h5 _x13 h7 h0)
  have h10 : ¬ p 0 6 := fun t => c359 h t h1 h6 h8 h2
  have h11 : p 0 3 := Classical.byContradiction (fun t => c70 h h10 t h4 h5 h3)
  have h12 : p 0 1 := Classical.byContradiction (fun t => c98 h h10 t h5 _x13 h7)
  exact c155 h h11 h12 h9 h6 h8
theorem c2798 (_x20 : ¬ p 4 6) : False := by
  have h0 : p 3 6 := Classical.byContradiction (fun t => c2788 h t)
  have h1 : p 4 5 := Classical.byContradiction (fun t => c2774 h t)
  have h2 : p 2 4 := Classical.byContradiction (fun t => c2797 h t)
  have h3 : p 3 5 := Classical.byContradiction (fun t => c2795 h t)
  have h4 : ¬ p 2 6 := fun t => c2794 h t
  have h5 : ¬ p 1 3 := fun t => c2740 h t
  have h6 : ¬ p 5 6 := fun t => c2462 h t
  have h7 : ¬ p 1 2 := fun t => c2648 h t
  have h8 : p 0 5 := Classical.byContradiction (fun t => c2762 h t)
  have h9 : p 3 4 := Classical.byContradiction (fun t => c396 h h5 h7 h4 _x20 t)
  have h10 : ¬ p 0 6 := fun t => c359 h t h8 h1 h9 h0
  have h11 : ¬ p 0 2 := fun t => c245 h h8 t h2 h9 h3
  have h12 : p 0 3 := Classical.byContradiction (fun t => c70 h h10 t h5 h7 h4)
  have h13 : p 1 5 := Classical.byContradiction (fun t => c134 h h10 h11 h7 t h6)
  have h14 : p 1 4 := Classical.byContradiction (fun t => c110 h h10 h11 h7 t _x20)
  exact c161 h h8 h12 h9 h14 h13
theorem c2799 (_x14 : p 2 5) : False := by
  have h0 : p 4 6 := Classical.byContradiction (fun t => c2798 h t)
  have h1 : p 3 6 := Classical.byContradiction (fun t => c2788 h t)
  have h2 : p 3 5 := Classical.byContradiction (fun t => c2795 h t)
  have h3 : p 2 4 := Classical.byContradiction (fun t => c2797 h t)
  exact c499 h _x14 h3 h0 h1 h2
theorem c2800 (_x2 : p 0 2) : False := by
  have h0 : p 4 6 := Classical.byContradiction (fun t => c2798 h t)
  have h1 : p 2 4 := Classical.byContradiction (fun t => c2797 h t)
  have h2 : p 0 5 := Classical.byContradiction (fun t => c2762 h t)
  have h3 : p 3 6 := Classical.byContradiction (fun t => c2788 h t)
  have h4 : p 3 5 := Classical.byContradiction (fun t => c2795 h t)
  exact c1125 h h2 _x2 h1 h0 h3 h4
theorem c2801 (_x4 : p 0 4) : False := by
  have h0 : p 4 6 := Classical.byContradiction (fun t => c2798 h t)
  have h1 : p 3 6 := Classical.byContradiction (fun t => c2788 h t)
  have h2 : p 0 5 := Classical.byContradiction (fun t => c2762 h t)
  have h3 : p 3 5 := Classical.byContradiction (fun t => c2795 h t)
  exact c355 h h2 _x4 h0 h1 h3
theorem c2802 (_x3 : p 0 3) : False := by
  have h0 : p 4 6 := Classical.byContradiction (fun t => c2798 h t)
  have h1 : p 4 5 := Classical.byContradiction (fun t => c2774 h t)
  have h2 : p 3 6 := Classical.byContradiction (fun t => c2788 h t)
  have h3 : p 0 5 := Classical.byContradiction (fun t => c2762 h t)
  exact c345 h h3 _x3 h2 h0 h1
theorem c2803 (_x10 : ¬ p 1 5) : False := by
  have h0 : ¬ p 2 5 := fun t => c2799 h t
  have h1 : ¬ p 0 3 := fun t => c2802 h t
  have h2 : ¬ p 0 2 := fun t => c2800 h t
  have h3 : ¬ p 1 3 := fun t => c2740 h t
  exact c44 h h1 h2 h0 _x10 h3
theorem c2804 (_x16 : ¬ p 3 4) : False := by
  have h0 : ¬ p 0 4 := fun t => c2801 h t
  have h1 : ¬ p 1 2 := fun t => c2648 h t
  have h2 : ¬ p 1 3 := fun t => c2740 h t
  have h3 : ¬ p 0 2 := fun t => c2800 h t
  exact c14 h h0 h3 h1 h2 _x16
theorem c2806 (_x11 : ¬ p 1 6) : False := by
  have h0 : ¬ p 0 3 := fun t => c2802 h t
  have h1 : ¬ p 1 3 := fun t => c2740 h t
  have h2 : ¬ p 0 2 := fun t => c2800 h t
  have h3 : ¬ p 2 6 := fun t => c2794 h t
  exact c68 h h0 h2 h3 _x11 h1
theorem impossible  : False := by
  have h0 : p 1 5 := Classical.byContradiction (fun t => c2803 h t)
  have h1 : p 3 4 := Classical.byContradiction (fun t => c2804 h t)
  have h2 : p 4 6 := Classical.byContradiction (fun t => c2798 h t)
  have h3 : p 1 6 := Classical.byContradiction (fun t => c2806 h t)
  have h4 : p 3 5 := Classical.byContradiction (fun t => c2795 h t)
  exact c477 h h3 h0 h4 h1 h2
#print axioms impossible
end A5.SevenCirc
