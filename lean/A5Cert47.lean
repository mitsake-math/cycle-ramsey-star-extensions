import A5Cert46
namespace A5.SixCert
variable {p : I → I → Prop} (h : NoHex p)
include h
theorem c9757 (_x3 : p 0 3) (_x2 : ¬ p 0 2) (_x9 : p 1 3) (_x11 : p 1 5) (_x6 : p 0 6) (_x26 : p 5 6) (_x13 : ¬ p 1 7) (_x17 : p 2 6) (_x19 : p 3 4) : False := by
  have h0 : ¬ p 0 4 := fun t => c1150 h _x6 t _x19 _x9 _x11 _x26
  have h1 : ¬ p 1 4 := fun t => c1118 h _x6 _x3 _x19 t _x11 _x26
  have h2 : ¬ p 2 5 := fun t => c450 h _x6 _x3 _x9 _x11 t _x17
  exact c9127 h h0 h2 _x13 h1 _x2
theorem c9758 (_x10 : ¬ p 1 4) (_x3 : ¬ p 0 3) (_x2 : ¬ p 0 2) (_x9 : p 1 3) (_x11 : p 1 5) (_x7 : ¬ p 0 7) (_x6 : p 0 6) (_x13 : ¬ p 1 7) (_x17 : p 2 6) : False := by
  have h0 : p 0 5 := Classical.byContradiction (fun t => c9044 h _x13 _x2 t _x10)
  have h1 : p 2 3 := Classical.byContradiction (fun t => c9109 h _x13 t _x3 _x10 _x7)
  exact c472 h _x6 h0 _x11 _x9 h1 _x17
theorem c9759 (_x2 : ¬ p 0 2) (_x6 : p 0 6) (_x26 : p 5 6) (_x13 : ¬ p 1 7) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : p 2 6 := Classical.byContradiction (fun t => c9736 h t _x19 _x22)
  have h1 : p 1 5 := Classical.byContradiction (fun t => c9752 h t _x6 _x26 _x13 _x19 _x22)
  have h2 : p 1 3 := Classical.byContradiction (fun t => c9756 h t _x6 _x26 _x13 _x19 _x22)
  have h3 : ¬ p 2 7 := fun t => c2394 h h1 h2 _x22 t h0 _x26
  have h4 : ¬ p 0 4 := fun t => c1150 h _x6 t _x19 h2 h1 _x26
  have h5 : ¬ p 0 7 := fun t => c9742 h t _x6 _x26 _x13 _x19 _x22
  have h6 : ¬ p 0 3 := fun t => c9757 h t _x2 h2 h1 _x6 _x26 _x13 h0 _x19
  have h7 : p 3 5 := Classical.byContradiction (fun t => c9132 h h4 h3 t h6)
  have h8 : p 1 4 := Classical.byContradiction (fun t => c9758 h t h6 _x2 h2 h1 h5 _x6 _x13 h0)
  have h9 : ¬ p 2 3 := fun t => c2136 h h1 h8 _x19 t h0 _x26
  have h10 : ¬ p 1 2 := fun t => c2086 h h8 t h0 _x26 h7 _x19
  have h11 : p 4 5 := Classical.byContradiction (fun t => c9073 h h9 h5 h6 t)
  have h12 : p 4 7 := Classical.byContradiction (fun t => c335 h h4 h6 h9 h10 _x13 t)
  have h13 : p 0 5 := Classical.byContradiction (fun t => c9377 h h9 h10 t _x13 h6)
  have h14 : ¬ p 3 6 := fun t => c2020 h _x6 h13 h11 h12 _x22 t
  have h15 : ¬ p 1 6 := fun t => c1176 h _x6 h13 h11 _x19 h2 t
  exact c641 h h6 _x2 h3 _x13 h15 h14
theorem c9760 (_x6 : p 0 6) (_x26 : p 5 6) (_x13 : ¬ p 1 7) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : p 2 6 := Classical.byContradiction (fun t => c9736 h t _x19 _x22)
  have h1 : ¬ p 0 7 := fun t => c9742 h t _x6 _x26 _x13 _x19 _x22
  have h2 : p 1 5 := Classical.byContradiction (fun t => c9752 h t _x6 _x26 _x13 _x19 _x22)
  have h3 : p 1 3 := Classical.byContradiction (fun t => c9756 h t _x6 _x26 _x13 _x19 _x22)
  have h4 : ¬ p 0 4 := fun t => c1150 h _x6 t _x19 h3 h2 _x26
  have h5 : ¬ p 2 7 := fun t => c2394 h h2 h3 _x22 t h0 _x26
  have h6 : p 0 2 := Classical.byContradiction (fun t => c9759 h t _x6 _x26 _x13 _x19 _x22)
  have h7 : ¬ p 0 3 := fun t => c5541 h t h6
  have h8 : ¬ p 2 3 := fun t => c422 h _x6 h6 t h3 h2 _x26
  have h9 : p 3 5 := Classical.byContradiction (fun t => c9132 h h4 h5 t h7)
  have h10 : p 1 4 := Classical.byContradiction (fun t => c9109 h _x13 h8 h7 t h1)
  have h11 : ¬ p 0 1 := fun t => c380 h h6 t h3 h9 _x26 h0
  have h12 : p 2 5 := Classical.byContradiction (fun t => c9179 h _x13 h11 h7 t h8)
  have h13 : ¬ p 3 6 := fun t => c2140 h h2 h10 _x19 t h0 h12
  have h14 : ¬ p 4 6 := fun t => c742 h _x6 h6 h12 h2 h10 t
  exact c9120 h h13 h14 h5 h7 h1
theorem c9761 (_x10 : p 1 4) (_x2 : p 0 2) (_x18 : ¬ p 2 7) (_x9 : p 1 3) (_x11 : p 1 5) (_x6 : ¬ p 0 6) (_x26 : p 5 6) (_x13 : ¬ p 1 7) (_x17 : p 2 6) (_x19 : p 3 4) : False := by
  have h0 : ¬ p 0 3 := fun t => c5541 h t _x2
  have h1 : ¬ p 2 3 := fun t => c2136 h _x11 _x10 _x19 t _x17 _x26
  have h2 : ¬ p 0 4 := fun t => c756 h t _x2 _x17 _x26 _x11 _x10
  have h3 : p 4 5 := Classical.byContradiction (fun t => c9150 h h2 h1 t _x18 h0)
  have h4 : p 1 6 := Classical.byContradiction (fun t => c651 h _x6 h0 h1 _x18 _x13 t)
  have h5 : p 3 5 := Classical.byContradiction (fun t => c9132 h h2 _x18 t h0)
  have h6 : ¬ p 1 2 := fun t => c2088 h _x9 t _x17 _x26 h3 _x19
  have h7 : ¬ p 0 5 := fun t => c438 h t _x2 _x17 h4 _x9 h5
  exact c9377 h h1 h6 h7 _x13 h0
theorem c9762 (_x14 : ¬ p 2 3) (_x10 : ¬ p 1 4) (_x2 : p 0 2) (_x9 : p 1 3) (_x6 : ¬ p 0 6) (_x13 : ¬ p 1 7) (_x17 : p 2 6) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 0 3 := fun t => c5541 h t _x2
  have h1 : p 1 6 := Classical.byContradiction (fun t => c9114 h _x14 h0 _x6 _x10 t)
  have h2 : p 0 7 := Classical.byContradiction (fun t => c9109 h _x13 _x14 h0 _x10 t)
  exact c634 h h2 _x2 _x17 h1 _x9 _x22
theorem c9763 (_x12 : p 1 6) (_x14 : p 2 3) (_x2 : p 0 2) (_x18 : ¬ p 2 7) (_x9 : p 1 3) (_x11 : p 1 5) (_x26 : p 5 6) (_x13 : ¬ p 1 7) (_x17 : p 2 6) (_x19 : p 3 4) : False := by
  have h0 : ¬ p 0 3 := fun t => c5541 h t _x2
  have h1 : ¬ p 0 4 := fun t => c198 h t _x2 _x17 _x12 _x9 _x19
  have h2 : ¬ p 0 5 := fun t => c424 h t _x2 _x14 _x9 _x12 _x26
  have h3 : ¬ p 4 5 := fun t => c2160 h _x12 _x11 t _x19 _x14 _x17
  have h4 : p 3 5 := Classical.byContradiction (fun t => c9132 h h1 _x18 t h0)
  have h5 : p 0 1 := Classical.byContradiction (fun t => c9244 h _x13 _x18 h3 t h2)
  exact c380 h _x2 h5 _x9 h4 _x26 _x17
theorem c9764 (_x2 : p 0 2) (_x9 : p 1 3) (_x11 : p 1 5) (_x26 : p 5 6) (_x13 : ¬ p 1 7) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : p 2 6 := Classical.byContradiction (fun t => c9736 h t _x19 _x22)
  have h1 : ¬ p 2 7 := fun t => c2394 h _x11 _x9 _x22 t h0 _x26
  have h2 : ¬ p 0 6 := fun t => c9760 h t _x26 _x13 _x19 _x22
  have h3 : ¬ p 0 3 := fun t => c5541 h t _x2
  have h4 : ¬ p 1 4 := fun t => c9761 h t _x2 h1 _x9 _x11 h2 _x26 _x13 h0 _x19
  have h5 : p 2 3 := Classical.byContradiction (fun t => c9762 h t h4 _x2 _x9 h2 _x13 h0 _x22)
  have h6 : ¬ p 1 6 := fun t => c9763 h t h5 _x2 h1 _x9 _x11 _x26 _x13 h0 _x19
  have h7 : p 3 5 := Classical.byContradiction (fun t => c9261 h _x13 h6 h3 t h2)
  have h8 : p 0 7 := Classical.byContradiction (fun t => c9286 h h1 t h4 h6 h2)
  exact c1838 h h8 _x2 h0 _x26 h7 _x22
theorem c9765 (_x10 : ¬ p 1 4) (_x9 : p 1 3) (_x11 : p 1 5) (_x26 : p 5 6) (_x13 : ¬ p 1 7) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 0 2 := fun t => c9764 h t _x9 _x11 _x26 _x13 _x19 _x22
  have h1 : p 2 6 := Classical.byContradiction (fun t => c9736 h t _x19 _x22)
  have h2 : ¬ p 2 7 := fun t => c2394 h _x11 _x9 _x22 t h1 _x26
  have h3 : ¬ p 0 6 := fun t => c9760 h t _x26 _x13 _x19 _x22
  have h4 : p 0 5 := Classical.byContradiction (fun t => c9044 h _x13 h0 t _x10)
  have h5 : p 4 6 := Classical.byContradiction (fun t => c951 h h3 h0 h2 _x13 _x10 t)
  have h6 : ¬ p 2 5 := fun t => c2108 h _x11 _x9 _x19 h5 h1 t
  have h7 : ¬ p 0 7 := fun t => c2024 h t h4 _x26 h5 _x19 _x22
  have h8 : ¬ p 0 1 := fun t => c1060 h h4 t _x9 _x19 h5 _x26
  exact c9176 h h6 h8 h7 _x10
theorem c9766 (_x7 : ¬ p 0 7) (_x12 : p 1 6) (_x3 : ¬ p 0 3) (_x14 : ¬ p 2 3) (_x10 : p 1 4) (_x9 : p 1 3) (_x6 : ¬ p 0 6) (_x26 : p 5 6) (_x13 : ¬ p 1 7) (_x17 : p 2 6) (_x19 : p 3 4) : False := by
  have h0 : p 4 5 := Classical.byContradiction (fun t => c9073 h _x14 _x7 _x3 t)
  have h1 : ¬ p 1 2 := fun t => c2088 h _x9 t _x17 _x26 h0 _x19
  have h2 : ¬ p 2 5 := fun t => c2106 h _x12 _x9 _x19 h0 t _x17
  have h3 : p 4 6 := Classical.byContradiction (fun t => c9296 h h1 _x13 _x7 _x6 t)
  have h4 : p 3 6 := Classical.byContradiction (fun t => c671 h _x7 _x6 t _x14 h1 _x13)
  have h5 : p 3 5 := Classical.byContradiction (fun t => c583 h _x7 _x3 t h2 h1 _x13)
  have h6 : p 0 5 := Classical.byContradiction (fun t => c9377 h _x14 h1 t _x13 _x3)
  have h7 : p 0 1 := Classical.byContradiction (fun t => c9179 h _x13 t _x3 h2 _x14)
  exact c1078 h h6 h7 _x10 h3 h4 h5
theorem c9767 (_x3 : ¬ p 0 3) (_x9 : p 1 3) (_x11 : p 1 5) (_x26 : p 5 6) (_x13 : ¬ p 1 7) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : p 2 6 := Classical.byContradiction (fun t => c9736 h t _x19 _x22)
  have h1 : p 1 4 := Classical.byContradiction (fun t => c9765 h t _x9 _x11 _x26 _x13 _x19 _x22)
  have h2 : ¬ p 2 3 := fun t => c2136 h _x11 h1 _x19 t h0 _x26
  have h3 : ¬ p 2 7 := fun t => c2394 h _x11 _x9 _x22 t h0 _x26
  have h4 : ¬ p 0 6 := fun t => c9760 h t _x26 _x13 _x19 _x22
  have h5 : p 1 6 := Classical.byContradiction (fun t => c651 h h4 _x3 h2 h3 _x13 t)
  have h6 : p 0 7 := Classical.byContradiction (fun t => c9766 h t h5 _x3 h2 h1 _x9 h4 _x26 _x13 h0 _x19)
  have h7 : ¬ p 0 5 := fun t => c1288 h h6 t _x11 h1 _x19 _x22
  have h8 : p 1 2 := Classical.byContradiction (fun t => c9377 h h2 t h7 _x13 _x3)
  have h9 : p 4 7 := Classical.byContradiction (fun t => c9069 h h7 h2 _x3 t)
  have h10 : p 4 6 := Classical.byContradiction (fun t => c9096 h t h3 h4 h7)
  exact c2296 h _x9 h8 h0 h10 h9 _x22
theorem c9768 (_x5 : ¬ p 0 5) (_x9 : p 1 3) (_x11 : p 1 5) (_x26 : p 5 6) (_x13 : ¬ p 1 7) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : p 0 3 := Classical.byContradiction (fun t => c9767 h t _x9 _x11 _x26 _x13 _x19 _x22)
  have h1 : p 2 6 := Classical.byContradiction (fun t => c9736 h t _x19 _x22)
  have h2 : ¬ p 2 7 := fun t => c2394 h _x11 _x9 _x22 t h1 _x26
  have h3 : ¬ p 0 6 := fun t => c9760 h t _x26 _x13 _x19 _x22
  have h4 : p 4 6 := Classical.byContradiction (fun t => c9096 h t h2 h3 _x5)
  have h5 : ¬ p 2 5 := fun t => c2108 h _x11 _x9 _x19 h4 h1 t
  have h6 : ¬ p 4 7 := fun t => c2516 h _x11 _x9 _x22 t h4 _x26
  have h7 : ¬ p 0 1 := fun t => c1092 h h0 t _x11 _x26 h4 _x19
  exact c9201 h _x5 h7 _x13 h5 h6
theorem c9769 (_x9 : p 1 3) (_x11 : p 1 5) (_x26 : p 5 6) (_x13 : ¬ p 1 7) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 0 6 := fun t => c9760 h t _x26 _x13 _x19 _x22
  have h1 : p 2 6 := Classical.byContradiction (fun t => c9736 h t _x19 _x22)
  have h2 : p 1 4 := Classical.byContradiction (fun t => c9765 h t _x9 _x11 _x26 _x13 _x19 _x22)
  have h3 : p 0 3 := Classical.byContradiction (fun t => c9767 h t _x9 _x11 _x26 _x13 _x19 _x22)
  have h4 : p 0 5 := Classical.byContradiction (fun t => c9768 h t _x9 _x11 _x26 _x13 _x19 _x22)
  have h5 : ¬ p 1 2 := fun t => c448 h h4 h3 _x9 t h1 _x26
  have h6 : ¬ p 0 7 := fun t => c1288 h t h4 _x11 h2 _x19 _x22
  have h7 : ¬ p 4 7 := fun t => c1258 h h4 h3 _x22 t h2 _x11
  have h8 : ¬ p 1 6 := fun t => c1120 h h4 h3 _x19 h2 t _x26
  exact c9293 h h5 h6 h7 h8 h0
theorem c9770 (_x7 : ¬ p 0 7) (_x18 : ¬ p 2 7) (_x10 : p 1 4) (_x9 : ¬ p 1 3) (_x11 : p 1 5) (_x6 : ¬ p 0 6) (_x26 : p 5 6) (_x13 : ¬ p 1 7) (_x17 : p 2 6) (_x19 : p 3 4) : False := by
  have h0 : ¬ p 2 3 := fun t => c2136 h _x11 _x10 _x19 t _x17 _x26
  have h1 : p 1 6 := Classical.byContradiction (fun t => c663 h _x7 _x6 t _x9 h0 _x18)
  have h2 : p 0 4 := Classical.byContradiction (fun t => c9155 h h0 t _x7 _x13 _x9)
  have h3 : ¬ p 0 2 := fun t => c756 h h2 t _x17 _x26 _x11 _x10
  have h4 : p 3 6 := Classical.byContradiction (fun t => c639 h _x6 h3 _x18 _x13 _x9 t)
  have h5 : p 0 5 := Classical.byContradiction (fun t => c9373 h _x9 h0 _x13 t h3)
  exact c1156 h h5 h2 _x19 h4 h1 _x11
theorem c9771 (_x10 : p 1 4) (_x11 : p 1 5) (_x26 : p 5 6) (_x13 : ¬ p 1 7) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 1 3 := fun t => c9769 h t _x11 _x26 _x13 _x19 _x22
  have h1 : ¬ p 0 6 := fun t => c9760 h t _x26 _x13 _x19 _x22
  have h2 : p 2 6 := Classical.byContradiction (fun t => c9736 h t _x19 _x22)
  have h3 : ¬ p 2 3 := fun t => c2136 h _x11 _x10 _x19 t h2 _x26
  have h4 : p 4 5 := Classical.byContradiction (fun t => c9091 h h3 _x13 t h0)
  have h5 : ¬ p 2 7 := fun t => c2640 h t h2 _x26 h4 _x19 _x22
  have h6 : p 0 7 := Classical.byContradiction (fun t => c9770 h t h5 _x10 h0 _x11 h1 _x26 _x13 h2 _x19)
  have h7 : ¬ p 0 5 := fun t => c1288 h h6 t _x11 _x10 _x19 _x22
  have h8 : ¬ p 0 1 := fun t => c1206 h h6 t _x11 h4 _x19 _x22
  exact c8923 h h0 h8 h7 h3 h5
theorem c9772 (_x5 : ¬ p 0 5) (_x7 : p 0 7) (_x10 : ¬ p 1 4) (_x6 : ¬ p 0 6) (_x13 : ¬ p 1 7) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : p 2 6 := Classical.byContradiction (fun t => c9736 h t _x19 _x22)
  have h1 : p 0 2 := Classical.byContradiction (fun t => c9044 h _x13 t _x5 _x10)
  have h2 : p 4 6 := Classical.byContradiction (fun t => c9275 h _x13 t _x6 _x5 _x10)
  exact c1766 h _x7 h1 h0 h2 _x19 _x22
theorem c9773 (_x7 : p 0 7) (_x11 : p 1 5) (_x26 : p 5 6) (_x13 : ¬ p 1 7) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 1 4 := fun t => c9771 h t _x11 _x26 _x13 _x19 _x22
  have h1 : ¬ p 1 3 := fun t => c9769 h t _x11 _x26 _x13 _x19 _x22
  have h2 : ¬ p 0 6 := fun t => c9760 h t _x26 _x13 _x19 _x22
  have h3 : p 2 6 := Classical.byContradiction (fun t => c9736 h t _x19 _x22)
  have h4 : p 0 5 := Classical.byContradiction (fun t => c9772 h t _x7 h0 h2 _x13 _x19 _x22)
  have h5 : ¬ p 2 3 := fun t => c1878 h _x7 h4 _x26 h3 t _x22
  have h6 : ¬ p 4 6 := fun t => c2024 h _x7 h4 _x26 t _x19 _x22
  have h7 : p 4 5 := Classical.byContradiction (fun t => c9091 h h5 _x13 t h1)
  have h8 : p 0 1 := Classical.byContradiction (fun t => c9285 h h5 h6 h2 h1 t)
  exact c1206 h _x7 h8 _x11 h7 _x19 _x22
theorem c9774 (_x14 : ¬ p 2 3) (_x24 : ¬ p 4 6) (_x7 : ¬ p 0 7) (_x10 : ¬ p 1 4) (_x9 : ¬ p 1 3) (_x6 : ¬ p 0 6) (_x13 : ¬ p 1 7) : False := by
  have h0 : p 0 3 := Classical.byContradiction (fun t => c9109 h _x13 _x14 t _x10 _x7)
  have h1 : p 0 2 := Classical.byContradiction (fun t => c181 h _x6 t _x14 _x9 _x10 _x24)
  exact c9541 h h0 h1
theorem c9775 (_x24 : ¬ p 4 6) (_x5 : p 0 5) (_x7 : ¬ p 0 7) (_x10 : ¬ p 1 4) (_x9 : ¬ p 1 3) (_x11 : p 1 5) (_x6 : ¬ p 0 6) (_x26 : p 5 6) (_x13 : ¬ p 1 7) (_x17 : p 2 6) (_x19 : p 3 4) : False := by
  have h0 : p 1 2 := Classical.byContradiction (fun t => c9296 h t _x13 _x7 _x6 _x24)
  have h1 : p 2 3 := Classical.byContradiction (fun t => c9774 h t _x24 _x7 _x10 _x9 _x6 _x13)
  have h2 : ¬ p 0 4 := fun t => c1608 h _x5 t _x19 h1 _x17 _x26
  have h3 : p 3 6 := Classical.byContradiction (fun t => c1351 h _x7 h2 _x24 t _x9 _x13)
  have h4 : ¬ p 0 1 := fun t => c364 h _x5 t h0 h1 h3 _x26
  have h5 : ¬ p 4 5 := fun t => c2078 h _x11 h0 _x17 h3 _x19 t
  exact c9277 h _x24 _x13 h4 _x6 h5
theorem c9776 (_x14 : p 2 3) (_x5 : p 0 5) (_x11 : p 1 5) (_x26 : p 5 6) (_x13 : ¬ p 1 7) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : p 2 6 := Classical.byContradiction (fun t => c9736 h t _x19 _x22)
  have h1 : ¬ p 0 6 := fun t => c9760 h t _x26 _x13 _x19 _x22
  have h2 : ¬ p 1 3 := fun t => c9769 h t _x11 _x26 _x13 _x19 _x22
  have h3 : ¬ p 1 4 := fun t => c9771 h t _x11 _x26 _x13 _x19 _x22
  have h4 : ¬ p 0 7 := fun t => c9773 h t _x11 _x26 _x13 _x19 _x22
  have h5 : p 4 6 := Classical.byContradiction (fun t => c9775 h t _x5 h4 h3 h2 _x11 h1 _x26 _x13 h0 _x19)
  have h6 : ¬ p 0 4 := fun t => c1608 h _x5 t _x19 _x14 h0 _x26
  have h7 : ¬ p 0 2 := fun t => c1516 h _x5 t _x14 _x19 h5 _x26
  have h8 : p 2 5 := Classical.byContradiction (fun t => c9127 h h6 t _x13 h3 h7)
  have h9 : ¬ p 0 3 := fun t => c1580 h _x5 t _x19 h5 h0 h8
  have h10 : ¬ p 4 7 := fun t => c2588 h h8 _x14 _x22 t h5 _x26
  exact c9105 h h2 _x13 h9 h10 h7
theorem c9777 (_x5 : p 0 5) (_x11 : p 1 5) (_x26 : p 5 6) (_x13 : ¬ p 1 7) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 0 7 := fun t => c9773 h t _x11 _x26 _x13 _x19 _x22
  have h1 : ¬ p 1 4 := fun t => c9771 h t _x11 _x26 _x13 _x19 _x22
  have h2 : ¬ p 1 3 := fun t => c9769 h t _x11 _x26 _x13 _x19 _x22
  have h3 : ¬ p 0 6 := fun t => c9760 h t _x26 _x13 _x19 _x22
  have h4 : p 2 6 := Classical.byContradiction (fun t => c9736 h t _x19 _x22)
  have h5 : p 4 6 := Classical.byContradiction (fun t => c9775 h t _x5 h0 h1 h2 _x11 h3 _x26 _x13 h4 _x19)
  have h6 : ¬ p 2 3 := fun t => c9776 h t _x5 _x11 _x26 _x13 _x19 _x22
  have h7 : p 0 3 := Classical.byContradiction (fun t => c9109 h _x13 h6 t h1 h0)
  have h8 : ¬ p 0 2 := fun t => c5541 h h7 t
  have h9 : ¬ p 4 7 := fun t => c1988 h _x5 h7 _x22 t h5 _x26
  exact c301 h h0 h8 h6 h2 h1 h9
theorem c9778 (_x11 : p 1 5) (_x26 : p 5 6) (_x13 : ¬ p 1 7) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 0 6 := fun t => c9760 h t _x26 _x13 _x19 _x22
  have h1 : ¬ p 1 3 := fun t => c9769 h t _x11 _x26 _x13 _x19 _x22
  have h2 : ¬ p 1 4 := fun t => c9771 h t _x11 _x26 _x13 _x19 _x22
  have h3 : ¬ p 0 7 := fun t => c9773 h t _x11 _x26 _x13 _x19 _x22
  have h4 : ¬ p 0 5 := fun t => c9777 h t _x11 _x26 _x13 _x19 _x22
  have h5 : p 0 2 := Classical.byContradiction (fun t => c9044 h _x13 t h4 h2)
  have h6 : p 2 5 := Classical.byContradiction (fun t => c9429 h _x13 t h2 h4 h3)
  have h7 : p 4 6 := Classical.byContradiction (fun t => c9275 h _x13 t h0 h4 h2)
  have h8 : p 3 6 := Classical.byContradiction (fun t => c9274 h _x13 h1 t h0 h4)
  have h9 : ¬ p 0 3 := fun t => c5541 h t h5
  have h10 : ¬ p 2 7 := fun t => c2624 h t h6 _x26 h7 _x19 _x22
  have h11 : ¬ p 0 4 := fun t => c1546 h t h5 h6 _x26 h8 _x19
  exact c9101 h h1 _x13 h11 h10 h9
theorem c9779 (_x5 : ¬ p 0 5) (_x9 : ¬ p 1 3) (_x24 : p 4 6) (_x10 : ¬ p 1 4) (_x26 : p 5 6) (_x13 : ¬ p 1 7) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 1 5 := fun t => c9778 h t _x26 _x13 _x19 _x22
  have h1 : ¬ p 0 6 := fun t => c9760 h t _x26 _x13 _x19 _x22
  have h2 : p 0 2 := Classical.byContradiction (fun t => c9044 h _x13 t _x5 _x10)
  have h3 : p 3 6 := Classical.byContradiction (fun t => c9274 h _x13 _x9 t h1 _x5)
  have h4 : ¬ p 0 7 := fun t => c9772 h _x5 t _x10 h1 _x13 _x19 _x22
  have h5 : ¬ p 0 3 := fun t => c5541 h t h2
  have h6 : p 2 7 := Classical.byContradiction (fun t => c9427 h _x5 t h0 _x10 h4)
  have h7 : p 2 5 := Classical.byContradiction (fun t => c9429 h _x13 t _x10 _x5 h4)
  have h8 : p 4 5 := Classical.byContradiction (fun t => c9404 h _x9 h5 h4 _x10 t)
  exact c2618 h h6 h7 h8 _x24 h3 _x22
theorem c9780 (_x9 : ¬ p 1 3) (_x24 : p 4 6) (_x10 : ¬ p 1 4) (_x26 : p 5 6) (_x13 : ¬ p 1 7) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 1 5 := fun t => c9778 h t _x26 _x13 _x19 _x22
  have h1 : ¬ p 0 6 := fun t => c9760 h t _x26 _x13 _x19 _x22
  have h2 : p 2 6 := Classical.byContradiction (fun t => c9736 h t _x19 _x22)
  have h3 : p 0 5 := Classical.byContradiction (fun t => c9779 h t _x9 _x24 _x10 _x26 _x13 _x19 _x22)
  have h4 : ¬ p 0 7 := fun t => c2024 h t h3 _x26 _x24 _x19 _x22
  have h5 : p 3 6 := Classical.byContradiction (fun t => c8928 h t _x9 h0 h4 h1)
  have h6 : p 0 2 := Classical.byContradiction (fun t => c9043 h t h4 h0 _x10)
  have h7 : ¬ p 2 7 := fun t => c1844 h h3 h6 t _x22 h5 _x26
  have h8 : ¬ p 3 5 := fun t => c1554 h h3 h6 h2 _x24 _x19 t
  exact c8924 h h8 _x9 h7 _x10
theorem c9781 (_x5 : p 0 5) (_x24 : p 4 6) (_x10 : ¬ p 1 4) (_x26 : p 5 6) (_x13 : ¬ p 1 7) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : p 1 3 := Classical.byContradiction (fun t => c9780 h t _x24 _x10 _x26 _x13 _x19 _x22)
  have h1 : ¬ p 1 5 := fun t => c9778 h t _x26 _x13 _x19 _x22
  have h2 : ¬ p 0 6 := fun t => c9760 h t _x26 _x13 _x19 _x22
  have h3 : p 2 6 := Classical.byContradiction (fun t => c9736 h t _x19 _x22)
  have h4 : ¬ p 0 7 := fun t => c2024 h t _x5 _x26 _x24 _x19 _x22
  have h5 : p 0 2 := Classical.byContradiction (fun t => c9043 h t h4 h1 _x10)
  have h6 : p 2 3 := Classical.byContradiction (fun t => c9762 h t _x10 h5 h0 h2 _x13 h3 _x22)
  exact c1516 h _x5 h5 h6 _x19 _x24 _x26
theorem c9782 (_x24 : p 4 6) (_x10 : ¬ p 1 4) (_x26 : p 5 6) (_x13 : ¬ p 1 7) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 1 5 := fun t => c9778 h t _x26 _x13 _x19 _x22
  have h1 : ¬ p 0 6 := fun t => c9760 h t _x26 _x13 _x19 _x22
  have h2 : ¬ p 0 5 := fun t => c9781 h t _x24 _x10 _x26 _x13 _x19 _x22
  have h3 : ¬ p 0 7 := fun t => c9772 h h2 t _x10 h1 _x13 _x19 _x22
  have h4 : p 2 7 := Classical.byContradiction (fun t => c9427 h h2 t h0 _x10 h3)
  have h5 : p 2 5 := Classical.byContradiction (fun t => c9429 h _x13 t _x10 h2 h3)
  exact c2624 h h4 h5 _x26 _x24 _x19 _x22
theorem c9783 (_x10 : ¬ p 1 4) (_x26 : p 5 6) (_x13 : ¬ p 1 7) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 1 5 := fun t => c9778 h t _x26 _x13 _x19 _x22
  have h1 : ¬ p 0 6 := fun t => c9760 h t _x26 _x13 _x19 _x22
  have h2 : p 2 6 := Classical.byContradiction (fun t => c9736 h t _x19 _x22)
  have h3 : ¬ p 4 6 := fun t => c9782 h t _x10 _x26 _x13 _x19 _x22
  have h4 : p 0 7 := Classical.byContradiction (fun t => c9311 h h3 t _x10 h0 h1)
  have h5 : p 0 5 := Classical.byContradiction (fun t => c9275 h _x13 h3 h1 t _x10)
  have h6 : ¬ p 2 3 := fun t => c1878 h h4 h5 _x26 h2 t _x22
  have h7 : p 3 5 := Classical.byContradiction (fun t => c9084 h _x13 h6 t _x10)
  have h8 : ¬ p 0 2 := fun t => c1838 h h4 t h2 _x26 h7 _x22
  have h9 : p 2 7 := Classical.byContradiction (fun t => c951 h h1 h8 t _x13 _x10 h3)
  have h10 : p 2 5 := Classical.byContradiction (fun t => c741 h h1 h8 t h0 _x10 h3)
  have h11 : p 1 3 := Classical.byContradiction (fun t => c181 h h1 h8 h6 t _x10 h3)
  have h12 : ¬ p 0 4 := fun t => c1732 h h5 t _x19 _x22 h9 h10
  have h13 : ¬ p 1 2 := fun t => c598 h h4 h5 h7 h11 t h9
  have h14 : ¬ p 4 7 := fun t => c2638 h h9 h2 _x26 h7 _x19 t
  exact c9003 h h13 h8 h12 h0 h14
theorem c9784 (_x18 : p 2 7) (_x7 : p 0 7) (_x5 : p 0 5) (_x26 : p 5 6) (_x13 : ¬ p 1 7) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : p 1 4 := Classical.byContradiction (fun t => c9783 h t _x26 _x13 _x19 _x22)
  have h1 : ¬ p 1 5 := fun t => c9778 h t _x26 _x13 _x19 _x22
  have h2 : ¬ p 0 6 := fun t => c9760 h t _x26 _x13 _x19 _x22
  have h3 : p 2 6 := Classical.byContradiction (fun t => c9736 h t _x19 _x22)
  have h4 : ¬ p 1 6 := fun t => c2332 h t h0 _x19 _x22 _x18 h3
  have h5 : ¬ p 0 3 := fun t => c1866 h _x5 t _x22 _x18 h3 _x26
  have h6 : ¬ p 4 5 := fun t => c2640 h _x18 h3 _x26 t _x19 _x22
  have h7 : p 3 5 := Classical.byContradiction (fun t => c9261 h _x13 h4 h5 t h2)
  have h8 : p 0 2 := Classical.byContradiction (fun t => c9018 h h6 t h1 h2 h4)
  exact c1838 h _x7 h8 h3 _x26 h7 _x22
theorem c9785 (_x7 : p 0 7) (_x5 : p 0 5) (_x24 : ¬ p 4 6) (_x26 : p 5 6) (_x13 : ¬ p 1 7) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : p 1 4 := Classical.byContradiction (fun t => c9783 h t _x26 _x13 _x19 _x22)
  have h1 : ¬ p 1 5 := fun t => c9778 h t _x26 _x13 _x19 _x22
  have h2 : ¬ p 0 6 := fun t => c9760 h t _x26 _x13 _x19 _x22
  have h3 : ¬ p 2 7 := fun t => c9784 h t _x7 _x5 _x26 _x13 _x19 _x22
  have h4 : p 0 1 := Classical.byContradiction (fun t => c9021 h _x24 h3 h2 _x13 t)
  have h5 : p 1 6 := Classical.byContradiction (fun t => c9099 h _x24 h3 t h1)
  have h6 : ¬ p 3 6 := fun t => c1072 h _x5 h4 h0 _x19 t _x26
  have h7 : ¬ p 1 3 := fun t => c1422 h _x7 _x5 _x26 h5 t _x22
  exact c9226 h _x24 h7 _x13 h3 h6
theorem c9786 (_x5 : p 0 5) (_x24 : ¬ p 4 6) (_x26 : p 5 6) (_x13 : ¬ p 1 7) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : p 1 4 := Classical.byContradiction (fun t => c9783 h t _x26 _x13 _x19 _x22)
  have h1 : ¬ p 1 5 := fun t => c9778 h t _x26 _x13 _x19 _x22
  have h2 : ¬ p 0 6 := fun t => c9760 h t _x26 _x13 _x19 _x22
  have h3 : p 2 6 := Classical.byContradiction (fun t => c9736 h t _x19 _x22)
  have h4 : ¬ p 0 7 := fun t => c9785 h t _x5 _x24 _x26 _x13 _x19 _x22
  have h5 : p 2 5 := Classical.byContradiction (fun t => c9192 h t _x24 h2 h4)
  have h6 : p 4 5 := Classical.byContradiction (fun t => c1507 h h4 h2 _x24 t h1 _x13)
  have h7 : p 1 2 := Classical.byContradiction (fun t => c9296 h t _x13 h4 h2 _x24)
  have h8 : ¬ p 2 7 := fun t => c2640 h t h3 _x26 h6 _x19 _x22
  have h9 : ¬ p 0 3 := fun t => c102 h _x5 t _x19 h0 h7 h5
  have h10 : ¬ p 3 6 := fun t => c2074 h h0 h7 h5 _x26 t _x19
  exact c9120 h h10 _x24 h8 h9 h4
theorem c9787 (_x24 : ¬ p 4 6) (_x26 : p 5 6) (_x13 : ¬ p 1 7) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : p 1 4 := Classical.byContradiction (fun t => c9783 h t _x26 _x13 _x19 _x22)
  have h1 : ¬ p 1 5 := fun t => c9778 h t _x26 _x13 _x19 _x22
  have h2 : ¬ p 0 6 := fun t => c9760 h t _x26 _x13 _x19 _x22
  have h3 : p 2 6 := Classical.byContradiction (fun t => c9736 h t _x19 _x22)
  have h4 : ¬ p 0 5 := fun t => c9786 h t _x24 _x26 _x13 _x19 _x22
  have h5 : p 1 2 := Classical.byContradiction (fun t => c9323 h t _x24 h2 h1 h4)
  have h6 : p 2 7 := Classical.byContradiction (fun t => c9096 h _x24 t h2 h4)
  have h7 : p 4 7 := Classical.byContradiction (fun t => c1487 h h2 h4 h1 _x13 t _x24)
  have h8 : ¬ p 3 5 := fun t => c2086 h h0 h5 h3 _x26 t _x19
  have h9 : ¬ p 1 6 := fun t => c2332 h t h0 _x19 _x22 h6 h3
  have h10 : ¬ p 4 5 := fun t => c2640 h h6 h3 _x26 t _x19 _x22
  have h11 : ¬ p 3 6 := fun t => c2292 h h0 h5 h3 t _x22 h7
  have h12 : p 2 3 := Classical.byContradiction (fun t => c9290 h t h8 h2 h4 _x24)
  have h13 : p 0 2 := Classical.byContradiction (fun t => c9320 h _x24 t h4 h9 h1)
  have h14 : p 0 7 := Classical.byContradiction (fun t => c1507 h t h2 _x24 h10 h1 _x13)
  have h15 : p 1 3 := Classical.byContradiction (fun t => c9274 h _x13 t h11 h2 h4)
  exact c302 h h14 h13 h12 h15 h0 h7
theorem c9788 (_x18 : p 2 7) (_x25 : p 4 7) (_x7 : p 0 7) (_x26 : p 5 6) (_x13 : ¬ p 1 7) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : p 4 6 := Classical.byContradiction (fun t => c9787 h t _x26 _x13 _x19 _x22)
  have h1 : p 1 4 := Classical.byContradiction (fun t => c9783 h t _x26 _x13 _x19 _x22)
  have h2 : ¬ p 0 6 := fun t => c9760 h t _x26 _x13 _x19 _x22
  have h3 : p 2 6 := Classical.byContradiction (fun t => c9736 h t _x19 _x22)
  have h4 : ¬ p 1 6 := fun t => c2332 h t h1 _x19 _x22 _x18 h3
  have h5 : ¬ p 0 3 := fun t => c1782 h _x7 t _x19 h0 h3 _x18
  have h6 : ¬ p 3 5 := fun t => c2638 h _x18 h3 _x26 t _x19 _x25
  exact c9261 h _x13 h4 h5 h6 h2
theorem c9789 (_x7 : p 0 7) (_x5 : ¬ p 0 5) (_x26 : p 5 6) (_x13 : ¬ p 1 7) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : p 4 6 := Classical.byContradiction (fun t => c9787 h t _x26 _x13 _x19 _x22)
  have h1 : p 1 4 := Classical.byContradiction (fun t => c9783 h t _x26 _x13 _x19 _x22)
  have h2 : ¬ p 1 5 := fun t => c9778 h t _x26 _x13 _x19 _x22
  have h3 : ¬ p 0 6 := fun t => c9760 h t _x26 _x13 _x19 _x22
  have h4 : p 2 6 := Classical.byContradiction (fun t => c9736 h t _x19 _x22)
  have h5 : ¬ p 0 2 := fun t => c1766 h _x7 t h4 h0 _x19 _x22
  have h6 : p 4 7 := Classical.byContradiction (fun t => c9417 h _x5 _x13 h2 h5 t)
  have h7 : ¬ p 2 7 := fun t => c9788 h t h6 _x7 _x26 _x13 _x19 _x22
  have h8 : p 0 4 := Classical.byContradiction (fun t => c8999 h _x13 t h2 h7 _x5)
  have h9 : p 1 6 := Classical.byContradiction (fun t => c9013 h h7 h5 h2 h3 t)
  have h10 : ¬ p 3 6 := fun t => c1342 h _x7 h8 h1 h9 t _x22
  have h11 : ¬ p 1 3 := fun t => c1350 h _x7 h8 h0 h9 t _x22
  exact c9274 h _x13 h11 h10 h3 _x5
theorem c9790 (_x2 : ¬ p 0 2) (_x12 : p 1 6) (_x7 : ¬ p 0 7) (_x5 : ¬ p 0 5) (_x11 : ¬ p 1 5) (_x26 : p 5 6) (_x13 : ¬ p 1 7) (_x17 : p 2 6) (_x22 : p 3 7) : False := by
  have h0 : p 4 5 := Classical.byContradiction (fun t => c9238 h _x13 t _x2 _x7 _x11)
  have h1 : p 4 7 := Classical.byContradiction (fun t => c9417 h _x5 _x13 _x11 _x2 t)
  have h2 : ¬ p 2 3 := fun t => c2586 h _x17 t _x22 h1 h0 _x26
  have h3 : ¬ p 1 3 := fun t => c2514 h _x12 t _x22 h1 h0 _x26
  exact c9309 h h3 h2 _x11 _x7 _x2
theorem c9791 (_x12 : p 1 6) (_x18 : ¬ p 2 7) (_x5 : ¬ p 0 5) (_x26 : p 5 6) (_x13 : ¬ p 1 7) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 1 5 := fun t => c9778 h t _x26 _x13 _x19 _x22
  have h1 : p 0 4 := Classical.byContradiction (fun t => c8999 h _x13 t h0 _x18 _x5)
  have h2 : ¬ p 0 7 := fun t => c9789 h t _x5 _x26 _x13 _x19 _x22
  have h3 : p 1 4 := Classical.byContradiction (fun t => c9783 h t _x26 _x13 _x19 _x22)
  have h4 : p 2 6 := Classical.byContradiction (fun t => c9736 h t _x19 _x22)
  have h5 : p 0 2 := Classical.byContradiction (fun t => c9790 h t _x12 h2 _x5 h0 _x26 _x13 h4 _x22)
  have h6 : ¬ p 0 3 := fun t => c5541 h t h5
  have h7 : ¬ p 2 5 := fun t => c748 h h1 h5 t _x26 _x12 h3
  have h8 : ¬ p 1 3 := fun t => c198 h h1 h5 h4 _x12 t _x19
  exact c571 h _x5 h6 h8 _x13 _x18 h7
theorem c9792 (_x18 : ¬ p 2 7) (_x5 : ¬ p 0 5) (_x26 : p 5 6) (_x13 : ¬ p 1 7) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 1 5 := fun t => c9778 h t _x26 _x13 _x19 _x22
  have h1 : ¬ p 0 6 := fun t => c9760 h t _x26 _x13 _x19 _x22
  have h2 : p 2 6 := Classical.byContradiction (fun t => c9736 h t _x19 _x22)
  have h3 : p 0 4 := Classical.byContradiction (fun t => c8999 h _x13 t h0 _x18 _x5)
  have h4 : ¬ p 1 6 := fun t => c9791 h t _x18 _x5 _x26 _x13 _x19 _x22
  have h5 : p 0 2 := Classical.byContradiction (fun t => c9013 h _x18 t h0 h1 h4)
  have h6 : ¬ p 0 3 := fun t => c5541 h t h5
  have h7 : ¬ p 3 5 := fun t => c1558 h h3 h5 h2 _x26 t _x19
  exact c9261 h _x13 h4 h6 h7 h1
theorem c9793 (_x5 : ¬ p 0 5) (_x26 : p 5 6) (_x13 : ¬ p 1 7) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : p 4 6 := Classical.byContradiction (fun t => c9787 h t _x26 _x13 _x19 _x22)
  have h1 : p 1 4 := Classical.byContradiction (fun t => c9783 h t _x26 _x13 _x19 _x22)
  have h2 : ¬ p 1 5 := fun t => c9778 h t _x26 _x13 _x19 _x22
  have h3 : ¬ p 0 6 := fun t => c9760 h t _x26 _x13 _x19 _x22
  have h4 : p 2 6 := Classical.byContradiction (fun t => c9736 h t _x19 _x22)
  have h5 : ¬ p 0 7 := fun t => c9789 h t _x5 _x26 _x13 _x19 _x22
  have h6 : p 2 7 := Classical.byContradiction (fun t => c9792 h t _x5 _x26 _x13 _x19 _x22)
  have h7 : ¬ p 1 6 := fun t => c2332 h t h1 _x19 _x22 h6 h4
  have h8 : ¬ p 2 5 := fun t => c2624 h h6 t _x26 h0 _x19 _x22
  have h9 : ¬ p 4 5 := fun t => c2640 h h6 h4 _x26 t _x19 _x22
  have h10 : ¬ p 1 3 := fun t => c2322 h h1 t _x22 h6 h4 h0
  have h11 : p 2 3 := Classical.byContradiction (fun t => c475 h h3 _x5 h8 t h10 h7)
  have h12 : p 4 7 := Classical.byContradiction (fun t => c1503 h h5 h3 h7 h2 h9 t)
  have h13 : p 3 5 := Classical.byContradiction (fun t => c9271 h h10 h7 t h3 h5)
  exact c2574 h h6 h11 h13 _x26 h0 h12
theorem c9794 (_x18 : p 2 7) (_x12 : ¬ p 1 6) (_x26 : p 5 6) (_x13 : ¬ p 1 7) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : p 4 6 := Classical.byContradiction (fun t => c9787 h t _x26 _x13 _x19 _x22)
  have h1 : p 0 5 := Classical.byContradiction (fun t => c9793 h t _x26 _x13 _x19 _x22)
  have h2 : ¬ p 0 7 := fun t => c2024 h t h1 _x26 h0 _x19 _x22
  have h3 : ¬ p 1 5 := fun t => c9778 h t _x26 _x13 _x19 _x22
  have h4 : ¬ p 0 6 := fun t => c9760 h t _x26 _x13 _x19 _x22
  have h5 : p 2 6 := Classical.byContradiction (fun t => c9736 h t _x19 _x22)
  have h6 : ¬ p 2 5 := fun t => c2624 h _x18 t _x26 h0 _x19 _x22
  have h7 : ¬ p 4 5 := fun t => c2640 h _x18 h5 _x26 t _x19 _x22
  have h8 : p 0 4 := Classical.byContradiction (fun t => c9198 h t h6 h3 _x13 h2)
  have h9 : p 4 7 := Classical.byContradiction (fun t => c1503 h h2 h4 _x12 h3 h7 t)
  exact c1938 h h1 h8 h9 _x18 h5 _x26
theorem c9795 (_x12 : ¬ p 1 6) (_x26 : p 5 6) (_x13 : ¬ p 1 7) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : p 4 6 := Classical.byContradiction (fun t => c9787 h t _x26 _x13 _x19 _x22)
  have h1 : p 0 5 := Classical.byContradiction (fun t => c9793 h t _x26 _x13 _x19 _x22)
  have h2 : ¬ p 0 7 := fun t => c2024 h t h1 _x26 h0 _x19 _x22
  have h3 : p 1 4 := Classical.byContradiction (fun t => c9783 h t _x26 _x13 _x19 _x22)
  have h4 : ¬ p 1 5 := fun t => c9778 h t _x26 _x13 _x19 _x22
  have h5 : ¬ p 0 6 := fun t => c9760 h t _x26 _x13 _x19 _x22
  have h6 : p 2 6 := Classical.byContradiction (fun t => c9736 h t _x19 _x22)
  have h7 : ¬ p 2 7 := fun t => c9794 h t _x12 _x26 _x13 _x19 _x22
  have h8 : p 0 4 := Classical.byContradiction (fun t => c9287 h h7 t h5 _x12 _x13)
  have h9 : p 0 2 := Classical.byContradiction (fun t => c9013 h h7 t h4 h5 _x12)
  have h10 : p 2 5 := Classical.byContradiction (fun t => c1047 h h2 h5 _x12 h4 t h7)
  have h11 : ¬ p 2 3 := fun t => c1608 h h1 h8 _x19 t h6 _x26
  have h12 : ¬ p 0 3 := fun t => c5541 h t h9
  have h13 : ¬ p 0 1 := fun t => c696 h h9 t h3 h0 _x26 h10
  exact c9302 h h11 h7 h13 h4 h12
theorem c9796 (_x16 : p 2 5) (_x18 : ¬ p 2 7) (_x12 : p 1 6) (_x5 : p 0 5) (_x24 : p 4 6) (_x10 : p 1 4) (_x11 : ¬ p 1 5) (_x26 : p 5 6) (_x17 : p 2 6) (_x19 : p 3 4) : False := by
  have h0 : ¬ p 0 3 := fun t => c1120 h _x5 t _x19 _x10 _x12 _x26
  have h1 : ¬ p 0 1 := fun t => c694 h _x5 t _x10 _x24 _x17 _x16
  have h2 : ¬ p 2 3 := fun t => c2134 h _x12 _x10 _x19 t _x16 _x26
  exact c9302 h h2 _x18 h1 _x11 h0
theorem c9797 (_x26 : p 5 6) (_x13 : ¬ p 1 7) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : p 2 6 := Classical.byContradiction (fun t => c9736 h t _x19 _x22)
  have h1 : ¬ p 1 5 := fun t => c9778 h t _x26 _x13 _x19 _x22
  have h2 : p 1 4 := Classical.byContradiction (fun t => c9783 h t _x26 _x13 _x19 _x22)
  have h3 : p 4 6 := Classical.byContradiction (fun t => c9787 h t _x26 _x13 _x19 _x22)
  have h4 : p 0 5 := Classical.byContradiction (fun t => c9793 h t _x26 _x13 _x19 _x22)
  have h5 : ¬ p 0 7 := fun t => c2024 h t h4 _x26 h3 _x19 _x22
  have h6 : p 1 6 := Classical.byContradiction (fun t => c9795 h t _x26 _x13 _x19 _x22)
  have h7 : ¬ p 2 7 := fun t => c2332 h h6 h2 _x19 _x22 t h0
  have h8 : ¬ p 0 3 := fun t => c1120 h h4 t _x19 h2 h6 _x26
  have h9 : ¬ p 2 5 := fun t => c9796 h t h7 h6 h4 h3 h2 h1 _x26 h0 _x19
  have h10 : p 0 4 := Classical.byContradiction (fun t => c9198 h t h9 h1 _x13 h5)
  have h11 : p 2 3 := Classical.byContradiction (fun t => c577 h h5 h8 t h9 h1 _x13)
  exact c1608 h h4 h10 _x19 h11 h0 _x26
theorem c9799 (_x7 : p 0 7) (_x10 : p 1 4) (_x16 : ¬ p 2 5) (_x24 : p 4 6) (_x18 : ¬ p 2 7) (_x12 : p 1 6) (_x13 : ¬ p 1 7) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 5 6 := fun t => c9797 h t _x13 _x19 _x22
  have h1 : ¬ p 0 6 := fun t => c1360 h _x7 t _x12 _x10 _x19 _x22
  have h2 : ¬ p 0 1 := fun t => c1310 h _x7 t _x12 _x24 _x19 _x22
  exact c1001 h h1 h2 _x13 _x18 _x16 h0
theorem c9800 (_x14 : p 2 3) (_x4 : p 0 4) (_x7 : ¬ p 0 7) (_x10 : p 1 4) (_x16 : ¬ p 2 5) (_x12 : p 1 6) (_x11 : ¬ p 1 5) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : p 2 6 := Classical.byContradiction (fun t => c9736 h t _x19 _x22)
  have h1 : ¬ p 4 7 := fun t => c2340 h _x12 _x10 t _x22 _x14 h0
  have h2 : p 0 1 := Classical.byContradiction (fun t => c9167 h t _x16 _x11 _x7 h1)
  exact c158 h _x4 h2 _x12 h0 _x14 _x19
theorem c9801 (_x10 : p 1 4) (_x16 : ¬ p 2 5) (_x18 : ¬ p 2 7) (_x12 : p 1 6) (_x5 : p 0 5) (_x11 : ¬ p 1 5) (_x13 : ¬ p 1 7) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 5 6 := fun t => c9797 h t _x13 _x19 _x22
  have h1 : p 4 6 := Classical.byContradiction (fun t => c8996 h t h0 _x18 _x13 _x11)
  have h2 : ¬ p 0 7 := fun t => c9799 h t _x10 _x16 h1 _x18 _x12 _x13 _x19 _x22
  have h3 : p 0 4 := Classical.byContradiction (fun t => c9198 h t _x16 _x11 _x13 h2)
  have h4 : ¬ p 2 3 := fun t => c9800 h t h3 h2 _x10 _x16 _x12 _x11 _x19 _x22
  have h5 : p 0 3 := Classical.byContradiction (fun t => c577 h h2 t h4 _x16 _x11 _x13)
  have h6 : p 3 6 := Classical.byContradiction (fun t => c2407 h _x13 _x11 h0 t h4 _x18)
  have h7 : ¬ p 0 2 := fun t => c5541 h h5 t
  have h8 : ¬ p 4 5 := fun t => c1134 h _x5 h5 h6 _x12 _x10 t
  exact c9238 h _x13 h8 h7 h2 _x11
theorem c9802 (_x7 : ¬ p 0 7) (_x10 : ¬ p 1 4) (_x16 : ¬ p 2 5) (_x18 : ¬ p 2 7) (_x12 : p 1 6) (_x11 : ¬ p 1 5) (_x13 : ¬ p 1 7) (_x17 : p 2 6) (_x19 : p 3 4) : False := by
  have h0 : p 0 2 := Classical.byContradiction (fun t => c9043 h t _x7 _x11 _x10)
  have h1 : p 0 4 := Classical.byContradiction (fun t => c9198 h t _x16 _x11 _x13 _x7)
  have h2 : ¬ p 0 3 := fun t => c5541 h t h0
  have h3 : ¬ p 1 3 := fun t => c198 h h1 h0 _x17 _x12 t _x19
  exact c9112 h h3 _x18 _x7 h2 _x10
theorem c9803 (_x16 : ¬ p 2 5) (_x18 : ¬ p 2 7) (_x12 : p 1 6) (_x5 : p 0 5) (_x11 : ¬ p 1 5) (_x13 : ¬ p 1 7) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 5 6 := fun t => c9797 h t _x13 _x19 _x22
  have h1 : p 4 6 := Classical.byContradiction (fun t => c8996 h t h0 _x18 _x13 _x11)
  have h2 : p 2 6 := Classical.byContradiction (fun t => c9736 h t _x19 _x22)
  have h3 : ¬ p 1 4 := fun t => c9801 h t _x16 _x18 _x12 _x5 _x11 _x13 _x19 _x22
  have h4 : p 0 7 := Classical.byContradiction (fun t => c9802 h t h3 _x16 _x18 _x12 _x11 _x13 h2 _x19)
  have h5 : ¬ p 0 2 := fun t => c1766 h h4 t h2 h1 _x19 _x22
  have h6 : ¬ p 0 1 := fun t => c1310 h h4 t _x12 h1 _x19 _x22
  have h7 : p 0 6 := Classical.byContradiction (fun t => c9041 h h0 h5 _x11 t h3)
  have h8 : p 4 7 := Classical.byContradiction (fun t => c9182 h _x16 h5 h6 t h3)
  have h9 : p 4 5 := Classical.byContradiction (fun t => c9097 h h6 _x13 h5 t)
  have h10 : ¬ p 2 3 := fun t => c1814 h h4 h7 h2 t _x19 h8
  have h11 : ¬ p 3 6 := fun t => c2018 h h4 _x5 h9 h1 t _x22
  exact c9083 h h10 h0 h11 _x11 h3
theorem c9804 (_x7 : p 0 7) (_x16 : p 2 5) (_x24 : p 4 6) (_x18 : ¬ p 2 7) (_x5 : p 0 5) (_x26 : ¬ p 5 6) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : p 2 6 := Classical.byContradiction (fun t => c9736 h t _x19 _x22)
  have h1 : ¬ p 0 3 := fun t => c1580 h _x5 t _x19 _x24 h0 _x16
  have h2 : ¬ p 0 2 := fun t => c1766 h _x7 t h0 _x24 _x19 _x22
  have h3 : ¬ p 3 6 := fun t => c1870 h _x7 _x5 _x16 h0 t _x22
  exact c9010 h _x26 _x18 h2 h3 h1
theorem c9805 (_x10 : ¬ p 1 4) (_x7 : ¬ p 0 7) (_x3 : ¬ p 0 3) (_x24 : p 4 6) (_x18 : ¬ p 2 7) (_x5 : p 0 5) (_x11 : ¬ p 1 5) (_x26 : ¬ p 5 6) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : p 2 6 := Classical.byContradiction (fun t => c9736 h t _x19 _x22)
  have h1 : p 0 2 := Classical.byContradiction (fun t => c9043 h t _x7 _x11 _x10)
  have h2 : p 1 3 := Classical.byContradiction (fun t => c9112 h t _x18 _x7 _x3 _x10)
  have h3 : ¬ p 3 5 := fun t => c1554 h _x5 h1 h0 _x24 _x19 t
  have h4 : ¬ p 4 7 := fun t => c5571 h _x5 t _x22 h2 _x26 h1
  exact c1245 h _x7 _x3 h3 _x11 _x10 h4
theorem c9806 (_x18 : ¬ p 2 7) (_x12 : p 1 6) (_x5 : p 0 5) (_x11 : ¬ p 1 5) (_x13 : ¬ p 1 7) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 5 6 := fun t => c9797 h t _x13 _x19 _x22
  have h1 : p 2 6 := Classical.byContradiction (fun t => c9736 h t _x19 _x22)
  have h2 : p 4 6 := Classical.byContradiction (fun t => c8996 h t h0 _x18 _x13 _x11)
  have h3 : p 2 5 := Classical.byContradiction (fun t => c9803 h t _x18 _x12 _x5 _x11 _x13 _x19 _x22)
  have h4 : ¬ p 0 3 := fun t => c1580 h _x5 t _x19 h2 h1 h3
  have h5 : ¬ p 0 7 := fun t => c9804 h t h3 h2 _x18 _x5 h0 _x19 _x22
  have h6 : p 3 6 := Classical.byContradiction (fun t => c1405 h h5 h4 t h0 _x11 _x13)
  have h7 : ¬ p 0 4 := fun t => c1612 h _x5 t _x19 h6 h1 h3
  have h8 : p 1 4 := Classical.byContradiction (fun t => c9805 h t h5 h4 h2 _x18 _x5 _x11 h0 _x19 _x22)
  have h9 : p 0 1 := Classical.byContradiction (fun t => c9304 h h7 _x18 _x11 t)
  exact c694 h _x5 h9 h8 h2 h1 h3
theorem c9807 (_x16 : p 2 5) (_x10 : ¬ p 1 4) (_x18 : p 2 7) (_x5 : p 0 5) (_x13 : ¬ p 1 7) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 5 6 := fun t => c9797 h t _x13 _x19 _x22
  have h1 : p 2 6 := Classical.byContradiction (fun t => c9736 h t _x19 _x22)
  have h2 : ¬ p 0 4 := fun t => c1732 h _x5 t _x19 _x22 _x18 _x16
  have h3 : p 0 6 := Classical.byContradiction (fun t => c9139 h _x13 h2 t _x10 h0)
  have h4 : ¬ p 3 5 := fun t => c1876 h h3 _x5 t _x22 _x18 h1
  have h5 : ¬ p 3 6 := fun t => c1872 h h3 _x5 _x16 _x18 _x22 t
  have h6 : p 2 3 := Classical.byContradiction (fun t => c9084 h _x13 t h4 _x10)
  have h7 : p 4 6 := Classical.byContradiction (fun t => c9214 h _x13 h4 h5 _x10 t)
  exact c1622 h h3 _x5 _x16 h6 _x19 h7
theorem c9808 (_x4 : ¬ p 0 4) (_x24 : p 4 6) (_x16 : ¬ p 2 5) (_x10 : ¬ p 1 4) (_x18 : p 2 7) (_x13 : ¬ p 1 7) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 5 6 := fun t => c9797 h t _x13 _x19 _x22
  have h1 : p 0 6 := Classical.byContradiction (fun t => c9139 h _x13 _x4 t _x10 h0)
  have h2 : p 0 2 := Classical.byContradiction (fun t => c9127 h _x4 _x16 _x13 _x10 t)
  exact c1770 h h1 h2 _x18 _x22 _x19 _x24
theorem c9809 (_x24 : p 4 6) (_x16 : ¬ p 2 5) (_x18 : p 2 7) (_x12 : p 1 6) (_x13 : ¬ p 1 7) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : p 2 6 := Classical.byContradiction (fun t => c9736 h t _x19 _x22)
  have h1 : ¬ p 1 4 := fun t => c2332 h _x12 t _x19 _x22 _x18 h0
  have h2 : ¬ p 5 6 := fun t => c9797 h t _x13 _x19 _x22
  have h3 : ¬ p 1 2 := fun t => c2298 h _x12 t _x18 _x22 _x19 _x24
  have h4 : p 0 4 := Classical.byContradiction (fun t => c9808 h t _x24 _x16 h1 _x18 _x13 _x19 _x22)
  have h5 : ¬ p 0 6 := fun t => c1804 h t h4 _x19 _x22 _x18 h0
  have h6 : p 0 7 := Classical.byContradiction (fun t => c1055 h t h5 h2 _x16 h3 _x13)
  have h7 : p 0 2 := Classical.byContradiction (fun t => c9002 h h2 h3 h5 t _x13)
  exact c1766 h h6 h7 h0 _x24 _x19 _x22
theorem c9810 (_x4 : p 0 4) (_x8 : p 1 2) (_x16 : ¬ p 2 5) (_x10 : ¬ p 1 4) (_x18 : p 2 7) (_x26 : ¬ p 5 6) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : p 2 6 := Classical.byContradiction (fun t => c9736 h t _x19 _x22)
  have h1 : ¬ p 0 6 := fun t => c1804 h t _x4 _x19 _x22 _x18 h0
  have h2 : ¬ p 0 1 := fun t => c250 h _x4 t _x8 _x18 _x22 _x19
  exact c9175 h _x16 _x26 h1 _x10 h2
theorem c9811 (_x12 : p 1 6) (_x5 : p 0 5) (_x11 : ¬ p 1 5) (_x13 : ¬ p 1 7) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 5 6 := fun t => c9797 h t _x13 _x19 _x22
  have h1 : p 2 6 := Classical.byContradiction (fun t => c9736 h t _x19 _x22)
  have h2 : p 2 7 := Classical.byContradiction (fun t => c9806 h t _x12 _x5 _x11 _x13 _x19 _x22)
  have h3 : ¬ p 1 4 := fun t => c2332 h _x12 t _x19 _x22 h2 h1
  have h4 : ¬ p 2 5 := fun t => c9807 h t h3 h2 _x5 _x13 _x19 _x22
  have h5 : ¬ p 4 6 := fun t => c9809 h t h4 h2 _x12 _x13 _x19 _x22
  have h6 : p 1 2 := Classical.byContradiction (fun t => c9079 h _x13 h5 t h0)
  have h7 : ¬ p 0 4 := fun t => c9810 h t h6 h4 h3 h2 h0 _x19 _x22
  have h8 : p 0 6 := Classical.byContradiction (fun t => c9139 h _x13 h7 t h3 h0)
  have h9 : p 0 7 := Classical.byContradiction (fun t => c9198 h h7 h4 _x11 _x13 t)
  have h10 : ¬ p 3 5 := fun t => c1876 h h8 _x5 t _x22 h2 h1
  have h11 : ¬ p 2 3 := fun t => c662 h h9 h8 _x12 h6 t _x22
  exact c9084 h _x13 h11 h10 h3
theorem c9812 (_x10 : ¬ p 1 4) (_x24 : p 4 6) (_x16 : ¬ p 2 5) (_x18 : p 2 7) (_x13 : ¬ p 1 7) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 5 6 := fun t => c9797 h t _x13 _x19 _x22
  have h1 : p 2 6 := Classical.byContradiction (fun t => c9736 h t _x19 _x22)
  have h2 : p 0 4 := Classical.byContradiction (fun t => c9808 h t _x24 _x16 _x10 _x18 _x13 _x19 _x22)
  have h3 : ¬ p 0 6 := fun t => c1804 h t h2 _x19 _x22 _x18 h1
  have h4 : ¬ p 1 2 := fun t => c9810 h h2 t _x16 _x10 _x18 h0 _x19 _x22
  have h5 : p 0 7 := Classical.byContradiction (fun t => c1055 h t h3 h0 _x16 h4 _x13)
  have h6 : p 0 2 := Classical.byContradiction (fun t => c9002 h h0 h4 h3 t _x13)
  exact c1766 h h5 h6 h1 _x24 _x19 _x22
theorem c9813 (_x4 : p 0 4) (_x9 : ¬ p 1 3) (_x24 : p 4 6) (_x18 : p 2 7) (_x13 : ¬ p 1 7) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 5 6 := fun t => c9797 h t _x13 _x19 _x22
  have h1 : p 2 6 := Classical.byContradiction (fun t => c9736 h t _x19 _x22)
  have h2 : ¬ p 0 6 := fun t => c1804 h t _x4 _x19 _x22 _x18 h1
  have h3 : ¬ p 0 3 := fun t => c1794 h _x4 t _x22 _x18 h1 _x24
  exact c8926 h h0 _x9 h3 _x13 h2
theorem c9814 (_x16 : ¬ p 2 5) (_x18 : p 2 7) (_x12 : ¬ p 1 6) (_x11 : ¬ p 1 5) (_x13 : ¬ p 1 7) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : p 2 6 := Classical.byContradiction (fun t => c9736 h t _x19 _x22)
  have h1 : p 4 6 := Classical.byContradiction (fun t => c9092 h t _x16 _x13 _x12)
  have h2 : p 1 4 := Classical.byContradiction (fun t => c9812 h t h1 _x16 _x18 _x13 _x19 _x22)
  have h3 : ¬ p 1 3 := fun t => c2322 h h2 t _x22 _x18 h0 h1
  have h4 : ¬ p 0 4 := fun t => c9813 h t h3 h1 _x18 _x13 _x19 _x22
  have h5 : p 0 7 := Classical.byContradiction (fun t => c9198 h h4 _x16 _x11 _x13 t)
  have h6 : p 0 1 := Classical.byContradiction (fun t => c9180 h h4 _x16 t _x13)
  exact c918 h h5 h6 h2 h1 h0 _x18
theorem c9815 (_x24 : p 4 6) (_x16 : p 2 5) (_x18 : p 2 7) (_x12 : ¬ p 1 6) (_x5 : p 0 5) (_x13 : ¬ p 1 7) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : p 1 4 := Classical.byContradiction (fun t => c9807 h _x16 t _x18 _x5 _x13 _x19 _x22)
  have h1 : ¬ p 5 6 := fun t => c9797 h t _x13 _x19 _x22
  have h2 : p 2 6 := Classical.byContradiction (fun t => c9736 h t _x19 _x22)
  have h3 : ¬ p 0 3 := fun t => c1580 h _x5 t _x19 _x24 h2 _x16
  have h4 : ¬ p 0 1 := fun t => c694 h _x5 t h0 _x24 h2 _x16
  have h5 : ¬ p 1 3 := fun t => c2322 h h0 t _x22 _x18 h2 _x24
  have h6 : p 0 7 := Classical.byContradiction (fun t => c9351 h h1 h5 h3 _x12 t)
  have h7 : p 3 6 := Classical.byContradiction (fun t => c9331 h _x13 h4 t h1 h3)
  exact c1870 h h6 _x5 _x16 h2 h7 _x22
theorem c9816 (_x18 : p 2 7) (_x5 : p 0 5) (_x11 : ¬ p 1 5) (_x13 : ¬ p 1 7) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 1 6 := fun t => c9811 h t _x5 _x11 _x13 _x19 _x22
  have h1 : ¬ p 5 6 := fun t => c9797 h t _x13 _x19 _x22
  have h2 : p 2 5 := Classical.byContradiction (fun t => c9814 h t _x18 h0 _x11 _x13 _x19 _x22)
  have h3 : ¬ p 0 4 := fun t => c1732 h _x5 t _x19 _x22 _x18 h2
  have h4 : p 1 4 := Classical.byContradiction (fun t => c9807 h h2 t _x18 _x5 _x13 _x19 _x22)
  have h5 : ¬ p 4 6 := fun t => c9815 h t h2 _x18 h0 _x5 _x13 _x19 _x22
  have h6 : p 1 2 := Classical.byContradiction (fun t => c9079 h _x13 h5 t h1)
  have h7 : p 0 7 := Classical.byContradiction (fun t => c9319 h h3 h5 h0 _x11 t)
  have h8 : ¬ p 1 3 := fun t => c594 h h7 _x5 h2 h6 t _x22
  have h9 : ¬ p 0 3 := fun t => c102 h _x5 t _x19 h4 h6 h2
  exact c1111 h h3 h9 h8 _x11 h1 h5
theorem c9817 (_x16 : p 2 5) (_x24 : p 4 6) (_x18 : ¬ p 2 7) (_x12 : ¬ p 1 6) (_x5 : p 0 5) (_x11 : ¬ p 1 5) (_x26 : ¬ p 5 6) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : p 1 4 := Classical.byContradiction (fun t => c9086 h _x26 _x18 _x12 t)
  have h1 : p 2 6 := Classical.byContradiction (fun t => c9736 h t _x19 _x22)
  have h2 : ¬ p 0 3 := fun t => c1580 h _x5 t _x19 _x24 h1 _x16
  have h3 : ¬ p 0 7 := fun t => c9804 h t _x16 _x24 _x18 _x5 _x26 _x19 _x22
  have h4 : ¬ p 0 1 := fun t => c694 h _x5 t h0 _x24 h1 _x16
  have h5 : p 3 6 := Classical.byContradiction (fun t => c9316 h t h2 h3 _x12 _x11)
  have h6 : p 0 4 := Classical.byContradiction (fun t => c9304 h t _x18 _x11 h4)
  exact c1612 h _x5 h6 _x19 h5 h1 _x16
theorem c9818 (_x7 : ¬ p 0 7) (_x16 : ¬ p 2 5) (_x18 : ¬ p 2 7) (_x12 : ¬ p 1 6) (_x11 : ¬ p 1 5) (_x26 : ¬ p 5 6) (_x13 : ¬ p 1 7) (_x22 : p 3 7) : False := by
  have h0 : p 4 7 := Classical.byContradiction (fun t => c9178 h _x13 _x26 _x16 _x12 t)
  have h1 : p 4 6 := Classical.byContradiction (fun t => c8996 h t _x26 _x18 _x13 _x11)
  have h2 : p 0 1 := Classical.byContradiction (fun t => c997 h _x7 t _x12 _x26 _x16 _x18)
  have h3 : p 0 2 := Classical.byContradiction (fun t => c1013 h _x7 t _x16 _x26 _x12 _x13)
  have h4 : p 0 6 := Classical.byContradiction (fun t => c1047 h _x7 t _x12 _x11 _x16 _x18)
  have h5 : ¬ p 1 3 := fun t => c1300 h h4 h2 t _x22 h0 h1
  have h6 : ¬ p 0 3 := fun t => c5541 h t h3
  exact c569 h _x7 h6 h5 _x11 _x16 _x18
theorem c9819 (_x5 : p 0 5) (_x11 : ¬ p 1 5) (_x13 : ¬ p 1 7) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 5 6 := fun t => c9797 h t _x13 _x19 _x22
  have h1 : ¬ p 1 6 := fun t => c9811 h t _x5 _x11 _x13 _x19 _x22
  have h2 : ¬ p 2 7 := fun t => c9816 h t _x5 _x11 _x13 _x19 _x22
  have h3 : p 4 5 := Classical.byContradiction (fun t => c9095 h h2 _x13 h0 h1 t)
  have h4 : p 4 6 := Classical.byContradiction (fun t => c8996 h t h0 h2 _x13 _x11)
  have h5 : p 1 4 := Classical.byContradiction (fun t => c9086 h h0 h2 h1 t)
  have h6 : ¬ p 2 5 := fun t => c9817 h t h4 h2 h1 _x5 _x11 h0 _x19 _x22
  have h7 : p 0 7 := Classical.byContradiction (fun t => c9818 h t h6 h2 h1 _x11 h0 _x13 _x22)
  have h8 : ¬ p 1 3 := fun t => c1294 h h7 _x5 h3 h5 t _x22
  have h9 : ¬ p 3 6 := fun t => c2018 h h7 _x5 h3 h4 t _x22
  exact c2389 h _x13 h8 h9 h0 h6 h2
theorem c9820 (_x12 : ¬ p 1 6) (_x16 : ¬ p 2 5) (_x18 : ¬ p 2 7) (_x11 : ¬ p 1 5) (_x13 : ¬ p 1 7) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 5 6 := fun t => c9797 h t _x13 _x19 _x22
  have h1 : p 4 6 := Classical.byContradiction (fun t => c8996 h t h0 _x18 _x13 _x11)
  have h2 : ¬ p 0 5 := fun t => c9819 h t _x11 _x13 _x19 _x22
  have h3 : p 2 6 := Classical.byContradiction (fun t => c9736 h t _x19 _x22)
  have h4 : p 0 2 := Classical.byContradiction (fun t => c1025 h h2 t _x18 _x13 _x12 h0)
  have h5 : p 0 7 := Classical.byContradiction (fun t => c9818 h t _x16 _x18 _x12 _x11 h0 _x13 _x22)
  exact c1766 h h5 h4 h3 h1 _x19 _x22
theorem c9821 (_x7 : p 0 7) (_x12 : p 1 6) (_x16 : ¬ p 2 5) (_x24 : p 4 6) (_x18 : ¬ p 2 7) (_x5 : ¬ p 0 5) (_x13 : ¬ p 1 7) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : p 2 6 := Classical.byContradiction (fun t => c9736 h t _x19 _x22)
  have h1 : ¬ p 0 2 := fun t => c1766 h _x7 t h0 _x24 _x19 _x22
  have h2 : ¬ p 1 4 := fun t => c9799 h _x7 t _x16 _x24 _x18 _x12 _x13 _x19 _x22
  exact c9044 h _x13 h1 _x5 h2
theorem c9822 (_x16 : ¬ p 2 5) (_x18 : ¬ p 2 7) (_x11 : ¬ p 1 5) (_x13 : ¬ p 1 7) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 0 5 := fun t => c9819 h t _x11 _x13 _x19 _x22
  have h1 : p 0 4 := Classical.byContradiction (fun t => c8999 h _x13 t _x11 _x18 h0)
  have h2 : ¬ p 5 6 := fun t => c9797 h t _x13 _x19 _x22
  have h3 : p 4 6 := Classical.byContradiction (fun t => c8996 h t h2 _x18 _x13 _x11)
  have h4 : p 2 6 := Classical.byContradiction (fun t => c9736 h t _x19 _x22)
  have h5 : p 1 6 := Classical.byContradiction (fun t => c9820 h t _x16 _x18 _x11 _x13 _x19 _x22)
  have h6 : ¬ p 0 7 := fun t => c9821 h t h5 _x16 h3 _x18 h0 _x13 _x19 _x22
  have h7 : p 1 4 := Classical.byContradiction (fun t => c9427 h h0 _x18 _x11 t h6)
  have h8 : ¬ p 2 3 := fun t => c9800 h t h1 h6 h7 _x16 h5 _x11 _x19 _x22
  have h9 : p 1 3 := Classical.byContradiction (fun t => c591 h h6 h0 _x11 t h8 _x18)
  have h10 : p 3 6 := Classical.byContradiction (fun t => c1879 h h6 h0 h2 t h8 _x18)
  have h11 : ¬ p 0 2 := fun t => c202 h h1 t h4 h10 h9 h7
  have h12 : p 4 5 := Classical.byContradiction (fun t => c9238 h _x13 t h11 h6 _x11)
  have h13 : p 0 6 := Classical.byContradiction (fun t => c1023 h t h11 _x18 _x13 _x11 h2)
  have h14 : p 3 5 := Classical.byContradiction (fun t => c545 h h6 h11 h8 t _x11 _x13)
  exact c1160 h h13 h1 h12 h14 h9 h5
theorem c9823 (_x2 : ¬ p 0 2) (_x20 : ¬ p 3 5) (_x7 : ¬ p 0 7) (_x16 : p 2 5) (_x18 : ¬ p 2 7) (_x11 : ¬ p 1 5) (_x26 : ¬ p 5 6) (_x13 : ¬ p 1 7) : False := by
  have h0 : p 4 6 := Classical.byContradiction (fun t => c8996 h t _x26 _x18 _x13 _x11)
  have h1 : p 4 5 := Classical.byContradiction (fun t => c9238 h _x13 t _x2 _x7 _x11)
  have h2 : p 0 6 := Classical.byContradiction (fun t => c1023 h t _x2 _x18 _x13 _x11 _x26)
  have h3 : p 0 3 := Classical.byContradiction (fun t => c559 h t _x2 _x18 _x13 _x11 _x20)
  have h4 : p 2 3 := Classical.byContradiction (fun t => c545 h _x7 _x2 t _x20 _x11 _x13)
  exact c1566 h h2 h3 h4 _x16 h1 h0
theorem c9824 (_x7 : ¬ p 0 7) (_x12 : p 1 6) (_x16 : p 2 5) (_x18 : ¬ p 2 7) (_x5 : ¬ p 0 5) (_x11 : ¬ p 1 5) (_x26 : ¬ p 5 6) (_x13 : ¬ p 1 7) (_x17 : p 2 6) (_x19 : p 3 4) : False := by
  have h0 : p 0 4 := Classical.byContradiction (fun t => c8999 h _x13 t _x11 _x18 _x5)
  have h1 : p 1 4 := Classical.byContradiction (fun t => c9427 h _x5 _x18 _x11 t _x7)
  have h2 : ¬ p 3 5 := fun t => c2138 h _x12 h1 _x19 t _x16 _x17
  have h3 : p 0 2 := Classical.byContradiction (fun t => c9823 h t h2 _x7 _x16 _x18 _x11 _x26 _x13)
  have h4 : ¬ p 0 3 := fun t => c5541 h t h3
  have h5 : ¬ p 1 3 := fun t => c198 h h0 h3 _x17 _x12 t _x19
  have h6 : p 1 2 := Classical.byContradiction (fun t => c8903 h h5 _x18 _x5 h4 t)
  have h7 : p 3 6 := Classical.byContradiction (fun t => c1405 h _x7 h4 t _x26 _x11 _x13)
  have h8 : p 4 5 := Classical.byContradiction (fun t => c9249 h t h2 h4 _x18 _x7)
  exact c2070 h _x12 h6 _x16 h8 _x19 h7
theorem c9825 (_x12 : p 1 6) (_x18 : ¬ p 2 7) (_x11 : ¬ p 1 5) (_x13 : ¬ p 1 7) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : p 2 5 := Classical.byContradiction (fun t => c9822 h t _x18 _x11 _x13 _x19 _x22)
  have h1 : ¬ p 0 5 := fun t => c9819 h t _x11 _x13 _x19 _x22
  have h2 : p 0 4 := Classical.byContradiction (fun t => c8999 h _x13 t _x11 _x18 h1)
  have h3 : ¬ p 5 6 := fun t => c9797 h t _x13 _x19 _x22
  have h4 : p 4 6 := Classical.byContradiction (fun t => c8996 h t h3 _x18 _x13 _x11)
  have h5 : p 2 6 := Classical.byContradiction (fun t => c9736 h t _x19 _x22)
  have h6 : p 0 7 := Classical.byContradiction (fun t => c9824 h t _x12 h0 _x18 h1 _x11 h3 _x13 h5 _x19)
  have h7 : ¬ p 0 2 := fun t => c1766 h h6 t h5 h4 _x19 _x22
  have h8 : ¬ p 1 3 := fun t => c1350 h h6 h2 h4 _x12 t _x22
  have h9 : ¬ p 2 3 := fun t => c1806 h h6 h2 h4 h5 t _x22
  exact c9373 h h8 h9 _x13 h1 h7
theorem c9826 (_x18 : ¬ p 2 7) (_x11 : ¬ p 1 5) (_x13 : ¬ p 1 7) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 0 5 := fun t => c9819 h t _x11 _x13 _x19 _x22
  have h1 : ¬ p 5 6 := fun t => c9797 h t _x13 _x19 _x22
  have h2 : p 2 6 := Classical.byContradiction (fun t => c9736 h t _x19 _x22)
  have h3 : p 4 6 := Classical.byContradiction (fun t => c8996 h t h1 _x18 _x13 _x11)
  have h4 : p 0 4 := Classical.byContradiction (fun t => c8999 h _x13 t _x11 _x18 h0)
  have h5 : ¬ p 1 6 := fun t => c9825 h t _x18 _x11 _x13 _x19 _x22
  have h6 : p 0 2 := Classical.byContradiction (fun t => c1025 h h0 t _x18 _x13 h5 h1)
  have h7 : ¬ p 0 3 := fun t => c5541 h t h6
  have h8 : ¬ p 0 7 := fun t => c1766 h t h6 h2 h3 _x19 _x22
  have h9 : p 3 6 := Classical.byContradiction (fun t => c9362 h _x13 t h5 h0 h7)
  have h10 : p 1 3 := Classical.byContradiction (fun t => c9351 h h1 t h7 h5 h8)
  have h11 : p 1 2 := Classical.byContradiction (fun t => c1037 h h8 h0 h1 h5 t _x18)
  exact c172 h h4 h6 h11 h10 h9 h3
theorem c9827 (_x2 : p 0 2) (_x7 : ¬ p 0 7) (_x16 : p 2 5) (_x12 : ¬ p 1 6) (_x5 : ¬ p 0 5) (_x11 : ¬ p 1 5) (_x26 : ¬ p 5 6) (_x13 : ¬ p 1 7) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 0 3 := fun t => c5541 h t _x2
  have h1 : p 3 6 := Classical.byContradiction (fun t => c9362 h _x13 t _x12 _x5 h0)
  have h2 : p 3 5 := Classical.byContradiction (fun t => c1397 h _x7 h0 t _x26 _x12 _x13)
  have h3 : p 1 3 := Classical.byContradiction (fun t => c9351 h _x26 t h0 _x12 _x7)
  have h4 : ¬ p 4 7 := fun t => c5619 h t _x22 h3 _x26 _x2
  have h5 : p 1 2 := Classical.byContradiction (fun t => c9080 h t _x26 _x12 h4)
  have h6 : p 4 6 := Classical.byContradiction (fun t => c1485 h _x7 _x5 _x11 _x12 t h4)
  have h7 : p 1 4 := Classical.byContradiction (fun t => c1493 h _x7 _x5 _x26 _x12 t h4)
  exact c2068 h h7 h5 _x16 h2 h1 h6
theorem c9828 (_x7 : ¬ p 0 7) (_x16 : p 2 5) (_x12 : ¬ p 1 6) (_x18 : p 2 7) (_x5 : ¬ p 0 5) (_x11 : ¬ p 1 5) (_x26 : ¬ p 5 6) (_x13 : ¬ p 1 7) (_x17 : p 2 6) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 0 2 := fun t => c9827 h t _x7 _x16 _x12 _x5 _x11 _x26 _x13 _x22
  have h1 : p 1 4 := Classical.byContradiction (fun t => c9043 h h0 _x7 _x11 t)
  have h2 : p 4 6 := Classical.byContradiction (fun t => c9053 h _x26 t h0 _x7)
  have h3 : p 4 5 := Classical.byContradiction (fun t => c9238 h _x13 t h0 _x7 _x11)
  have h4 : ¬ p 1 3 := fun t => c2322 h h1 t _x22 _x18 _x17 h2
  have h5 : ¬ p 3 6 := fun t => c2618 h _x18 _x16 h3 h2 t _x22
  exact c1423 h _x7 _x5 _x26 h5 h4 _x13
theorem c9829 (_x2 : ¬ p 0 2) (_x12 : ¬ p 1 6) (_x11 : ¬ p 1 5) (_x13 : ¬ p 1 7) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : p 2 6 := Classical.byContradiction (fun t => c9736 h t _x19 _x22)
  have h1 : ¬ p 5 6 := fun t => c9797 h t _x13 _x19 _x22
  have h2 : ¬ p 0 5 := fun t => c9819 h t _x11 _x13 _x19 _x22
  have h3 : p 2 7 := Classical.byContradiction (fun t => c9826 h t _x11 _x13 _x19 _x22)
  have h4 : p 2 5 := Classical.byContradiction (fun t => c9814 h t h3 _x12 _x11 _x13 _x19 _x22)
  have h5 : p 0 7 := Classical.byContradiction (fun t => c9828 h t h4 _x12 h3 h2 _x11 h1 _x13 h0 _x22)
  have h6 : p 1 4 := Classical.byContradiction (fun t => c9044 h _x13 _x2 h2 t)
  have h7 : p 4 7 := Classical.byContradiction (fun t => c9417 h h2 _x13 _x11 _x2 t)
  have h8 : p 4 6 := Classical.byContradiction (fun t => c9320 h t _x2 h2 _x12 _x11)
  have h9 : ¬ p 3 5 := fun t => c2616 h h0 h4 t _x22 h7 h8
  have h10 : ¬ p 1 3 := fun t => c2322 h h6 t _x22 h3 h0 h8
  have h11 : ¬ p 0 3 := fun t => c1782 h h5 t _x19 h8 h0 h3
  have h12 : p 0 6 := Classical.byContradiction (fun t => c9261 h _x13 _x12 h11 h9 t)
  have h13 : ¬ p 0 4 := fun t => c9813 h t h10 h8 h3 _x13 _x19 _x22
  have h14 : p 1 2 := Classical.byContradiction (fun t => c9401 h h13 h10 h9 t h2)
  exact c982 h h5 h12 h8 h6 h14 h3
theorem c9830 (_x12 : ¬ p 1 6) (_x11 : ¬ p 1 5) (_x13 : ¬ p 1 7) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : p 2 7 := Classical.byContradiction (fun t => c9826 h t _x11 _x13 _x19 _x22)
  have h1 : ¬ p 0 5 := fun t => c9819 h t _x11 _x13 _x19 _x22
  have h2 : ¬ p 5 6 := fun t => c9797 h t _x13 _x19 _x22
  have h3 : p 2 6 := Classical.byContradiction (fun t => c9736 h t _x19 _x22)
  have h4 : p 2 5 := Classical.byContradiction (fun t => c9814 h t h0 _x12 _x11 _x13 _x19 _x22)
  have h5 : p 0 7 := Classical.byContradiction (fun t => c9828 h t h4 _x12 h0 h1 _x11 h2 _x13 h3 _x22)
  have h6 : p 0 2 := Classical.byContradiction (fun t => c9829 h t _x12 _x11 _x13 _x19 _x22)
  have h7 : ¬ p 0 3 := fun t => c5541 h t h6
  have h8 : ¬ p 4 6 := fun t => c1766 h h5 h6 h3 t _x19 _x22
  have h9 : p 3 6 := Classical.byContradiction (fun t => c9362 h _x13 t _x12 h1 h7)
  have h10 : p 0 4 := Classical.byContradiction (fun t => c9140 h _x13 t _x12 h1 h8)
  exact c1802 h h5 h10 _x19 h9 h3 h0
theorem c9831 (_x7 : p 0 7) (_x11 : ¬ p 1 5) (_x13 : ¬ p 1 7) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 0 5 := fun t => c9819 h t _x11 _x13 _x19 _x22
  have h1 : p 2 7 := Classical.byContradiction (fun t => c9826 h t _x11 _x13 _x19 _x22)
  have h2 : p 2 6 := Classical.byContradiction (fun t => c9736 h t _x19 _x22)
  have h3 : p 1 6 := Classical.byContradiction (fun t => c9830 h t _x11 _x13 _x19 _x22)
  have h4 : ¬ p 1 4 := fun t => c2332 h h3 t _x19 _x22 h1 h2
  have h5 : p 0 2 := Classical.byContradiction (fun t => c9044 h _x13 t h0 h4)
  have h6 : ¬ p 0 3 := fun t => c5541 h t h5
  have h7 : p 2 3 := Classical.byContradiction (fun t => c9426 h h0 t _x11 h4 h6)
  have h8 : ¬ p 5 6 := fun t => c9797 h t _x13 _x19 _x22
  have h9 : p 0 6 := Classical.byContradiction (fun t => c9772 h h0 _x7 h4 t _x13 _x19 _x22)
  have h10 : ¬ p 4 6 := fun t => c1766 h _x7 h5 h2 t _x19 _x22
  have h11 : ¬ p 1 2 := fun t => c662 h _x7 h9 h3 t h7 _x22
  exact c9079 h _x13 h10 h11 h8
theorem c9832 (_x11 : ¬ p 1 5) (_x13 : ¬ p 1 7) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 5 6 := fun t => c9797 h t _x13 _x19 _x22
  have h1 : p 2 6 := Classical.byContradiction (fun t => c9736 h t _x19 _x22)
  have h2 : ¬ p 0 5 := fun t => c9819 h t _x11 _x13 _x19 _x22
  have h3 : p 2 7 := Classical.byContradiction (fun t => c9826 h t _x11 _x13 _x19 _x22)
  have h4 : p 1 6 := Classical.byContradiction (fun t => c9830 h t _x11 _x13 _x19 _x22)
  have h5 : ¬ p 1 4 := fun t => c2332 h h4 t _x19 _x22 h3 h1
  have h6 : p 0 2 := Classical.byContradiction (fun t => c9044 h _x13 t h2 h5)
  have h7 : ¬ p 0 3 := fun t => c5541 h t h6
  have h8 : ¬ p 0 7 := fun t => c9831 h t _x11 _x13 _x19 _x22
  have h9 : p 4 6 := Classical.byContradiction (fun t => c1495 h h8 h2 h0 t h5 _x13)
  have h10 : p 3 6 := Classical.byContradiction (fun t => c1405 h h8 h7 t h0 _x11 _x13)
  have h11 : ¬ p 0 6 := fun t => c1770 h t h6 h3 _x22 _x19 h9
  have h12 : ¬ p 0 4 := fun t => c1772 h t h6 h3 _x22 h10 h9
  exact c9139 h _x13 h12 h11 h5 h0
theorem c9833 (_x10 : ¬ p 1 4) (_x24 : p 4 6) (_x5 : ¬ p 0 5) (_x3 : ¬ p 0 3) (_x7 : ¬ p 0 7) (_x12 : p 1 6) (_x11 : p 1 5) (_x13 : ¬ p 1 7) (_x19 : p 3 4) : False := by
  have h0 : p 2 5 := Classical.byContradiction (fun t => c9429 h _x13 t _x10 _x5 _x7)
  have h1 : p 2 3 := Classical.byContradiction (fun t => c9109 h _x13 t _x3 _x10 _x7)
  exact c2150 h _x12 _x11 h0 h1 _x19 _x24
theorem c9834 (_x14 : p 2 3) (_x10 : p 1 4) (_x24 : p 4 6) (_x3 : ¬ p 0 3) (_x7 : ¬ p 0 7) (_x12 : p 1 6) (_x11 : p 1 5) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : p 2 6 := Classical.byContradiction (fun t => c9736 h t _x19 _x22)
  have h1 : ¬ p 2 5 := fun t => c2150 h _x12 _x11 t _x14 _x19 _x24
  have h2 : ¬ p 3 5 := fun t => c2146 h _x11 _x10 _x24 h0 _x14 t
  have h3 : ¬ p 4 7 := fun t => c2340 h _x12 _x10 t _x22 _x14 h0
  exact c9209 h h1 _x3 h2 h3 _x7
theorem c9835 (_x24 : p 4 6) (_x5 : ¬ p 0 5) (_x2 : p 0 2) (_x7 : ¬ p 0 7) (_x12 : p 1 6) (_x13 : ¬ p 1 7) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 0 3 := fun t => c5541 h t _x2
  have h1 : p 1 5 := Classical.byContradiction (fun t => c9832 h t _x13 _x19 _x22)
  have h2 : ¬ p 5 6 := fun t => c9797 h t _x13 _x19 _x22
  have h3 : p 2 6 := Classical.byContradiction (fun t => c9736 h t _x19 _x22)
  have h4 : p 1 4 := Classical.byContradiction (fun t => c9833 h t _x24 _x5 h0 _x7 _x12 h1 _x13 _x19)
  have h5 : ¬ p 2 7 := fun t => c2332 h _x12 h4 _x19 _x22 t h3
  have h6 : ¬ p 2 3 := fun t => c9834 h t h4 _x24 h0 _x7 _x12 h1 _x19 _x22
  have h7 : p 0 6 := Classical.byContradiction (fun t => c9279 h h6 h2 t h0 h5)
  have h8 : p 4 5 := Classical.byContradiction (fun t => c9073 h h6 _x7 h0 t)
  have h9 : p 1 2 := Classical.byContradiction (fun t => c9377 h h6 t _x5 _x13 h0)
  exact c726 h h7 _x2 h9 h1 h8 _x24
theorem c9836 (_x5 : ¬ p 0 5) (_x2 : p 0 2) (_x7 : ¬ p 0 7) (_x12 : p 1 6) (_x13 : ¬ p 1 7) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 5 6 := fun t => c9797 h t _x13 _x19 _x22
  have h1 : p 2 6 := Classical.byContradiction (fun t => c9736 h t _x19 _x22)
  have h2 : ¬ p 4 6 := fun t => c9835 h t _x5 _x2 _x7 _x12 _x13 _x19 _x22
  have h3 : p 2 7 := Classical.byContradiction (fun t => c8993 h h2 h0 t _x7 _x5)
  have h4 : p 1 4 := Classical.byContradiction (fun t => c1495 h _x7 _x5 h0 h2 t _x13)
  exact c2332 h _x12 h4 _x19 _x22 h3 h1
theorem c9837 (_x10 : p 1 4) (_x5 : p 0 5) (_x2 : p 0 2) (_x7 : ¬ p 0 7) (_x12 : p 1 6) (_x11 : p 1 5) (_x17 : p 2 6) (_x19 : p 3 4) : False := by
  have h0 : ¬ p 0 3 := fun t => c5541 h t _x2
  have h1 : ¬ p 2 3 := fun t => c66 h _x5 _x2 t _x19 _x10 _x11
  have h2 : ¬ p 4 5 := fun t => c750 h _x5 _x2 _x17 _x12 _x10 t
  exact c9073 h h1 _x7 h0 h2
theorem c9838 (_x2 : p 0 2) (_x7 : ¬ p 0 7) (_x12 : p 1 6) (_x13 : ¬ p 1 7) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : p 1 5 := Classical.byContradiction (fun t => c9832 h t _x13 _x19 _x22)
  have h1 : p 2 6 := Classical.byContradiction (fun t => c9736 h t _x19 _x22)
  have h2 : ¬ p 0 3 := fun t => c5541 h t _x2
  have h3 : p 0 5 := Classical.byContradiction (fun t => c9836 h t _x2 _x7 _x12 _x13 _x19 _x22)
  have h4 : ¬ p 1 4 := fun t => c9837 h t h3 _x2 _x7 _x12 h0 h1 _x19
  have h5 : p 2 3 := Classical.byContradiction (fun t => c9109 h _x13 t h2 h4 _x7)
  have h6 : ¬ p 3 6 := fun t => c428 h h3 _x2 h5 t _x12 h0
  have h7 : ¬ p 4 5 := fun t => c2160 h _x12 h0 t _x19 h5 h1
  have h8 : p 4 6 := Classical.byContradiction (fun t => c1333 h _x7 h2 h6 t h4 _x13)
  have h9 : p 3 5 := Classical.byContradiction (fun t => c1249 h _x7 h2 t h7 h4 _x13)
  exact c1554 h h3 _x2 h1 h8 _x19 h9
theorem c9839 (_x10 : ¬ p 1 4) (_x3 : ¬ p 0 3) (_x24 : p 4 6) (_x2 : ¬ p 0 2) (_x7 : ¬ p 0 7) (_x12 : p 1 6) (_x11 : p 1 5) (_x13 : ¬ p 1 7) (_x17 : p 2 6) (_x19 : p 3 4) : False := by
  have h0 : p 2 3 := Classical.byContradiction (fun t => c9109 h _x13 t _x3 _x10 _x7)
  have h1 : ¬ p 4 5 := fun t => c2160 h _x12 _x11 t _x19 h0 _x17
  have h2 : ¬ p 2 5 := fun t => c2150 h _x12 _x11 t h0 _x19 _x24
  exact c865 h _x7 _x2 h2 h1 _x10 _x13
theorem c9840 (_x5 : p 0 5) (_x7 : ¬ p 0 7) (_x12 : p 1 6) (_x13 : ¬ p 1 7) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 5 6 := fun t => c9797 h t _x13 _x19 _x22
  have h1 : ¬ p 0 2 := fun t => c9838 h t _x7 _x12 _x13 _x19 _x22
  have h2 : p 4 6 := Classical.byContradiction (fun t => c9053 h h0 t h1 _x7)
  have h3 : p 1 5 := Classical.byContradiction (fun t => c9832 h t _x13 _x19 _x22)
  have h4 : p 2 6 := Classical.byContradiction (fun t => c9736 h t _x19 _x22)
  have h5 : ¬ p 0 3 := fun t => c1124 h _x5 t _x19 h2 _x12 h3
  have h6 : p 1 4 := Classical.byContradiction (fun t => c9839 h t h5 h2 h1 _x7 _x12 h3 _x13 h4 _x19)
  have h7 : ¬ p 2 7 := fun t => c2332 h _x12 h6 _x19 _x22 t h4
  have h8 : ¬ p 2 3 := fun t => c9834 h t h6 h2 h5 _x7 _x12 h3 _x19 _x22
  have h9 : p 3 6 := Classical.byContradiction (fun t => c9010 h h0 h7 h1 t h5)
  have h10 : p 0 6 := Classical.byContradiction (fun t => c9279 h h8 h0 t h5 h7)
  exact c1168 h h10 _x5 h3 h6 _x19 h9
theorem c9841 (_x3 : ¬ p 0 3) (_x7 : ¬ p 0 7) (_x12 : p 1 6) (_x13 : ¬ p 1 7) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : p 2 6 := Classical.byContradiction (fun t => c9736 h t _x19 _x22)
  have h1 : ¬ p 0 2 := fun t => c9838 h t _x7 _x12 _x13 _x19 _x22
  have h2 : ¬ p 0 5 := fun t => c9840 h t _x7 _x12 _x13 _x19 _x22
  have h3 : p 1 4 := Classical.byContradiction (fun t => c9044 h _x13 h1 h2 t)
  have h4 : ¬ p 2 7 := fun t => c2332 h _x12 h3 _x19 _x22 t h0
  have h5 : ¬ p 5 6 := fun t => c9797 h t _x13 _x19 _x22
  have h6 : p 4 6 := Classical.byContradiction (fun t => c9053 h h5 t h1 _x7)
  have h7 : p 1 5 := Classical.byContradiction (fun t => c9832 h t _x13 _x19 _x22)
  have h8 : ¬ p 2 3 := fun t => c9834 h t h3 h6 _x3 _x7 _x12 h7 _x19 _x22
  have h9 : p 3 6 := Classical.byContradiction (fun t => c9010 h h5 h4 h1 t _x3)
  have h10 : p 4 5 := Classical.byContradiction (fun t => c9073 h h8 _x7 _x3 t)
  have h11 : p 4 7 := Classical.byContradiction (fun t => c9069 h h2 h8 _x3 t)
  exact c2548 h _x12 h7 h10 h11 _x22 h9
theorem c9843 (_x23 : ¬ p 4 5) (_x3 : p 0 3) (_x24 : p 4 6) (_x2 : ¬ p 0 2) (_x7 : ¬ p 0 7) (_x12 : p 1 6) (_x13 : ¬ p 1 7) (_x17 : p 2 6) (_x19 : p 3 4) : False := by
  have h0 : p 0 1 := Classical.byContradiction (fun t => c9097 h t _x13 _x2 _x23)
  have h1 : p 1 2 := Classical.byContradiction (fun t => c9624 h t _x3 _x13 _x19 _x24 _x12 _x7 _x23)
  exact c132 h _x3 h0 h1 _x17 _x24 _x19
theorem c9844 (_x7 : ¬ p 0 7) (_x12 : p 1 6) (_x13 : ¬ p 1 7) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : p 1 5 := Classical.byContradiction (fun t => c9832 h t _x13 _x19 _x22)
  have h1 : ¬ p 5 6 := fun t => c9797 h t _x13 _x19 _x22
  have h2 : p 2 6 := Classical.byContradiction (fun t => c9736 h t _x19 _x22)
  have h3 : ¬ p 0 2 := fun t => c9838 h t _x7 _x12 _x13 _x19 _x22
  have h4 : p 4 6 := Classical.byContradiction (fun t => c9053 h h1 t h3 _x7)
  have h5 : ¬ p 0 5 := fun t => c9840 h t _x7 _x12 _x13 _x19 _x22
  have h6 : p 1 4 := Classical.byContradiction (fun t => c9044 h _x13 h3 h5 t)
  have h7 : ¬ p 2 7 := fun t => c2332 h _x12 h6 _x19 _x22 t h2
  have h8 : p 0 3 := Classical.byContradiction (fun t => c9841 h t _x7 _x12 _x13 _x19 _x22)
  have h9 : p 4 5 := Classical.byContradiction (fun t => c9843 h t h8 h4 h3 _x7 _x12 _x13 h2 _x19)
  have h10 : ¬ p 2 3 := fun t => c2160 h _x12 h0 h9 _x19 t h2
  have h11 : ¬ p 0 6 := fun t => c1122 h t h8 _x19 h9 h0 _x12
  have h12 : p 3 6 := Classical.byContradiction (fun t => c1879 h _x7 h5 h1 t h10 h7)
  have h13 : p 0 4 := Classical.byContradiction (fun t => c9063 h h1 h7 t h11)
  exact c1136 h h13 h8 h12 _x12 h0 h9
theorem c9845 (_x24 : p 4 6) (_x3 : p 0 3) (_x2 : ¬ p 0 2) (_x12 : p 1 6) (_x13 : ¬ p 1 7) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : p 0 7 := Classical.byContradiction (fun t => c9844 h t _x12 _x13 _x19 _x22)
  have h1 : p 1 5 := Classical.byContradiction (fun t => c9832 h t _x13 _x19 _x22)
  have h2 : p 2 6 := Classical.byContradiction (fun t => c9736 h t _x19 _x22)
  have h3 : ¬ p 2 7 := fun t => c1782 h h0 _x3 _x19 _x24 h2 t
  have h4 : ¬ p 0 1 := fun t => c1310 h h0 t _x12 _x24 _x19 _x22
  have h5 : ¬ p 0 5 := fun t => c1124 h t _x3 _x19 _x24 _x12 h1
  have h6 : p 4 5 := Classical.byContradiction (fun t => c9244 h _x13 h3 t h4 h5)
  have h7 : p 2 5 := Classical.byContradiction (fun t => c9821 h h0 _x12 t _x24 h3 h5 _x13 _x19 _x22)
  have h8 : ¬ p 2 3 := fun t => c2160 h _x12 h1 h6 _x19 t h2
  have h9 : ¬ p 1 3 := fun t => c2108 h h1 t _x19 _x24 h2 h7
  exact c9373 h h9 h8 _x13 h5 _x2
theorem c9846 (_x23 : p 4 5) (_x4 : p 0 4) (_x24 : ¬ p 4 6) (_x3 : p 0 3) (_x7 : p 0 7) (_x12 : p 1 6) (_x11 : p 1 5) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : p 2 6 := Classical.byContradiction (fun t => c9736 h t _x19 _x22)
  have h1 : ¬ p 0 1 := fun t => c1206 h _x7 t _x11 _x23 _x19 _x22
  have h2 : ¬ p 2 3 := fun t => c2160 h _x12 _x11 _x23 _x19 t h0
  have h3 : ¬ p 0 6 := fun t => c1122 h t _x3 _x19 _x23 _x11 _x12
  have h4 : ¬ p 1 3 := fun t => c1278 h _x7 _x4 _x23 _x11 t _x22
  exact c9285 h h2 _x24 h3 h4 h1
theorem c9847 (_x18 : ¬ p 2 7) (_x3 : p 0 3) (_x2 : ¬ p 0 2) (_x12 : p 1 6) (_x13 : ¬ p 1 7) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 5 6 := fun t => c9797 h t _x13 _x19 _x22
  have h1 : ¬ p 4 6 := fun t => c9845 h t _x3 _x2 _x12 _x13 _x19 _x22
  have h2 : p 1 2 := Classical.byContradiction (fun t => c9079 h _x13 h1 t h0)
  have h3 : p 0 7 := Classical.byContradiction (fun t => c9844 h t _x12 _x13 _x19 _x22)
  have h4 : p 1 5 := Classical.byContradiction (fun t => c9832 h t _x13 _x19 _x22)
  have h5 : p 0 4 := Classical.byContradiction (fun t => c9012 h h1 h0 t _x2 _x18)
  have h6 : ¬ p 4 5 := fun t => c9846 h t h5 h1 _x3 h3 _x12 h4 _x19 _x22
  have h7 : p 0 6 := Classical.byContradiction (fun t => c9011 h h1 _x18 h6 t _x2)
  have h8 : ¬ p 1 4 := fun t => c1360 h h3 h7 _x12 t _x19 _x22
  have h9 : ¬ p 3 5 := fun t => c1432 h h3 h7 _x12 h4 t _x22
  have h10 : ¬ p 2 3 := fun t => c240 h h7 h5 _x19 t h2 _x12
  exact c2263 h _x13 h8 h6 h9 h10 _x18
theorem c9848 (_x3 : p 0 3) (_x2 : ¬ p 0 2) (_x12 : p 1 6) (_x13 : ¬ p 1 7) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : p 0 7 := Classical.byContradiction (fun t => c9844 h t _x12 _x13 _x19 _x22)
  have h1 : p 1 5 := Classical.byContradiction (fun t => c9832 h t _x13 _x19 _x22)
  have h2 : ¬ p 5 6 := fun t => c9797 h t _x13 _x19 _x22
  have h3 : p 2 6 := Classical.byContradiction (fun t => c9736 h t _x19 _x22)
  have h4 : ¬ p 4 6 := fun t => c9845 h t _x3 _x2 _x12 _x13 _x19 _x22
  have h5 : p 1 2 := Classical.byContradiction (fun t => c9079 h _x13 h4 t h2)
  have h6 : p 2 7 := Classical.byContradiction (fun t => c9847 h t _x3 _x2 _x12 _x13 _x19 _x22)
  have h7 : ¬ p 3 5 := fun t => c582 h h0 _x3 t h1 h5 h6
  have h8 : ¬ p 1 4 := fun t => c2332 h _x12 t _x19 _x22 h6 h3
  have h9 : ¬ p 3 6 := fun t => c654 h h0 _x3 t _x12 h5 h6
  exact c9214 h _x13 h7 h9 h8 h4
theorem c9849 (_x24 : ¬ p 4 6) (_x3 : ¬ p 0 3) (_x2 : ¬ p 0 2) (_x7 : p 0 7) (_x12 : p 1 6) (_x11 : p 1 5) (_x26 : ¬ p 5 6) (_x13 : ¬ p 1 7) (_x17 : p 2 6) (_x22 : p 3 7) : False := by
  have h0 : p 3 5 := Classical.byContradiction (fun t => c9048 h _x24 _x26 _x2 t _x3)
  have h1 : ¬ p 0 6 := fun t => c1432 h _x7 t _x12 _x11 h0 _x22
  have h2 : ¬ p 2 7 := fun t => c2404 h _x12 _x11 h0 _x22 t _x17
  have h3 : p 0 4 := Classical.byContradiction (fun t => c9063 h _x26 h2 t h1)
  have h4 : p 1 4 := Classical.byContradiction (fun t => c951 h h1 _x2 h2 _x13 t _x24)
  exact c1266 h _x7 h3 h4 _x11 h0 _x22
theorem c9850 (_x2 : ¬ p 0 2) (_x12 : p 1 6) (_x13 : ¬ p 1 7) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : p 0 7 := Classical.byContradiction (fun t => c9844 h t _x12 _x13 _x19 _x22)
  have h1 : p 1 5 := Classical.byContradiction (fun t => c9832 h t _x13 _x19 _x22)
  have h2 : ¬ p 5 6 := fun t => c9797 h t _x13 _x19 _x22
  have h3 : p 2 6 := Classical.byContradiction (fun t => c9736 h t _x19 _x22)
  have h4 : ¬ p 0 3 := fun t => c9848 h t _x2 _x12 _x13 _x19 _x22
  have h5 : p 4 6 := Classical.byContradiction (fun t => c9849 h t h4 _x2 h0 _x12 h1 h2 _x13 h3 _x22)
  have h6 : ¬ p 0 1 := fun t => c1310 h h0 t _x12 h5 _x19 _x22
  have h7 : p 3 6 := Classical.byContradiction (fun t => c9331 h _x13 h6 t h2 h4)
  have h8 : p 4 5 := Classical.byContradiction (fun t => c9097 h h6 _x13 _x2 t)
  have h9 : ¬ p 0 5 := fun t => c1414 h h0 t h1 _x12 h7 _x22
  have h10 : ¬ p 4 7 := fun t => c2548 h _x12 h1 h8 t _x22 h7
  have h11 : ¬ p 2 3 := fun t => c2160 h _x12 h1 h8 _x19 t h3
  exact c9069 h h9 h11 h4 h10
theorem c9851 (_x12 : p 1 6) (_x13 : ¬ p 1 7) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : p 1 5 := Classical.byContradiction (fun t => c9832 h t _x13 _x19 _x22)
  have h1 : ¬ p 5 6 := fun t => c9797 h t _x13 _x19 _x22
  have h2 : p 2 6 := Classical.byContradiction (fun t => c9736 h t _x19 _x22)
  have h3 : p 0 7 := Classical.byContradiction (fun t => c9844 h t _x12 _x13 _x19 _x22)
  have h4 : p 0 2 := Classical.byContradiction (fun t => c9850 h t _x12 _x13 _x19 _x22)
  have h5 : ¬ p 4 6 := fun t => c1766 h h3 h4 h2 t _x19 _x22
  have h6 : p 1 2 := Classical.byContradiction (fun t => c9079 h _x13 h5 t h1)
  have h7 : ¬ p 3 6 := fun t => c626 h h3 h4 h6 _x12 t _x22
  have h8 : ¬ p 1 4 := fun t => c294 h h3 h4 h6 t _x19 _x22
  have h9 : ¬ p 3 5 := fun t => c534 h h3 h4 h6 h0 t _x22
  exact c9214 h _x13 h9 h7 h8 h5
theorem c9852 (_x2 : p 0 2) (_x7 : p 0 7) (_x13 : ¬ p 1 7) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 1 6 := fun t => c9851 h t _x13 _x19 _x22
  have h1 : p 1 5 := Classical.byContradiction (fun t => c9832 h t _x13 _x19 _x22)
  have h2 : ¬ p 5 6 := fun t => c9797 h t _x13 _x19 _x22
  have h3 : p 2 6 := Classical.byContradiction (fun t => c9736 h t _x19 _x22)
  have h4 : ¬ p 0 3 := fun t => c5541 h t _x2
  have h5 : ¬ p 4 6 := fun t => c1766 h _x7 _x2 h3 t _x19 _x22
  have h6 : p 1 2 := Classical.byContradiction (fun t => c9079 h _x13 h5 t h2)
  have h7 : p 2 5 := Classical.byContradiction (fun t => c9092 h h5 t _x13 h0)
  have h8 : ¬ p 1 4 := fun t => c294 h _x7 _x2 h6 t _x19 _x22
  have h9 : ¬ p 1 3 := fun t => c550 h _x7 _x2 h7 h1 t _x22
  have h10 : p 2 7 := Classical.byContradiction (fun t => c9086 h h2 t h0 h8)
  have h11 : p 0 5 := Classical.byContradiction (fun t => c1107 h t h4 h9 h8 h5 h2)
  exact c9807 h h7 h8 h10 h11 _x13 _x19 _x22
theorem c9853 (_x10 : ¬ p 1 4) (_x16 : p 2 5) (_x2 : ¬ p 0 2) (_x13 : ¬ p 1 7) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 1 6 := fun t => c9851 h t _x13 _x19 _x22
  have h1 : ¬ p 5 6 := fun t => c9797 h t _x13 _x19 _x22
  have h2 : p 2 7 := Classical.byContradiction (fun t => c9086 h h1 t h0 _x10)
  have h3 : p 0 5 := Classical.byContradiction (fun t => c9042 h h1 _x2 _x10 h0 t)
  exact c9807 h _x16 _x10 h2 h3 _x13 _x19 _x22
theorem c9854 (_x16 : p 2 5) (_x7 : p 0 7) (_x13 : ¬ p 1 7) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 0 2 := fun t => c9852 h t _x7 _x13 _x19 _x22
  have h1 : ¬ p 1 6 := fun t => c9851 h t _x13 _x19 _x22
  have h2 : p 1 5 := Classical.byContradiction (fun t => c9832 h t _x13 _x19 _x22)
  have h3 : ¬ p 5 6 := fun t => c9797 h t _x13 _x19 _x22
  have h4 : p 1 4 := Classical.byContradiction (fun t => c9853 h t _x16 h0 _x13 _x19 _x22)
  have h5 : ¬ p 0 5 := fun t => c1288 h _x7 t h2 h4 _x19 _x22
  have h6 : ¬ p 2 7 := fun t => c2260 h h2 h4 _x19 _x22 t _x16
  exact c1025 h h5 h0 h6 _x13 h1 h3
theorem c9855 (_x10 : p 1 4) (_x7 : p 0 7) (_x13 : ¬ p 1 7) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 5 6 := fun t => c9797 h t _x13 _x19 _x22
  have h1 : ¬ p 1 6 := fun t => c9851 h t _x13 _x19 _x22
  have h2 : ¬ p 2 5 := fun t => c9854 h t _x7 _x13 _x19 _x22
  have h3 : p 4 7 := Classical.byContradiction (fun t => c9178 h _x13 h0 h2 h1 t)
  have h4 : p 2 6 := Classical.byContradiction (fun t => c9736 h t _x19 _x22)
  have h5 : ¬ p 0 2 := fun t => c9852 h t _x7 _x13 _x19 _x22
  have h6 : p 0 6 := Classical.byContradiction (fun t => c9161 h _x13 h2 h5 t h1)
  have h7 : ¬ p 2 3 := fun t => c1814 h _x7 h6 h4 t _x19 h3
  have h8 : p 4 6 := Classical.byContradiction (fun t => c9092 h t h2 _x13 h1)
  have h9 : p 1 5 := Classical.byContradiction (fun t => c9832 h t _x13 _x19 _x22)
  have h10 : ¬ p 0 5 := fun t => c1288 h _x7 t h9 _x10 _x19 _x22
  have h11 : ¬ p 1 3 := fun t => c1366 h _x7 h6 h8 _x10 t _x22
  exact c9373 h h11 h7 _x13 h10 h5
theorem c9856 (_x7 : p 0 7) (_x13 : ¬ p 1 7) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 1 6 := fun t => c9851 h t _x13 _x19 _x22
  have h1 : ¬ p 5 6 := fun t => c9797 h t _x13 _x19 _x22
  have h2 : ¬ p 2 5 := fun t => c9854 h t _x7 _x13 _x19 _x22
  have h3 : p 4 6 := Classical.byContradiction (fun t => c9092 h t h2 _x13 h0)
  have h4 : ¬ p 1 4 := fun t => c9855 h t _x7 _x13 _x19 _x22
  have h5 : p 2 7 := Classical.byContradiction (fun t => c9086 h h1 t h0 h4)
  exact c9812 h h4 h3 h2 h5 _x13 _x19 _x22
theorem c9857 (_x10 : ¬ p 1 4) (_x24 : p 4 6) (_x13 : ¬ p 1 7) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 0 7 := fun t => c9856 h t _x13 _x19 _x22
  have h1 : ¬ p 1 6 := fun t => c9851 h t _x13 _x19 _x22
  have h2 : p 1 5 := Classical.byContradiction (fun t => c9832 h t _x13 _x19 _x22)
  have h3 : ¬ p 5 6 := fun t => c9797 h t _x13 _x19 _x22
  have h4 : p 2 6 := Classical.byContradiction (fun t => c9736 h t _x19 _x22)
  have h5 : p 2 7 := Classical.byContradiction (fun t => c9086 h h3 t h1 _x10)
  have h6 : p 0 4 := Classical.byContradiction (fun t => c9138 h t h3 _x10 h0 h1)
  have h7 : p 2 5 := Classical.byContradiction (fun t => c9812 h _x10 _x24 t h5 _x13 _x19 _x22)
  have h8 : p 1 3 := Classical.byContradiction (fun t => c9813 h h6 t _x24 h5 _x13 _x19 _x22)
  exact c2108 h h2 h8 _x19 _x24 h4 h7
theorem c9858 (_x18 : p 2 7) (_x24 : p 4 6) (_x13 : ¬ p 1 7) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : p 1 4 := Classical.byContradiction (fun t => c9857 h t _x24 _x13 _x19 _x22)
  have h1 : ¬ p 0 7 := fun t => c9856 h t _x13 _x19 _x22
  have h2 : ¬ p 1 6 := fun t => c9851 h t _x13 _x19 _x22
  have h3 : p 1 5 := Classical.byContradiction (fun t => c9832 h t _x13 _x19 _x22)
  have h4 : ¬ p 5 6 := fun t => c9797 h t _x13 _x19 _x22
  have h5 : p 2 6 := Classical.byContradiction (fun t => c9736 h t _x19 _x22)
  have h6 : ¬ p 2 5 := fun t => c2260 h h3 h0 _x19 _x22 _x18 t
  have h7 : ¬ p 1 3 := fun t => c2322 h h0 t _x22 _x18 h5 _x24
  have h8 : p 0 2 := Classical.byContradiction (fun t => c1013 h h1 t h6 h4 h2 _x13)
  have h9 : p 0 3 := Classical.byContradiction (fun t => c9351 h h4 h7 t h2 h1)
  exact c9541 h h9 h8
theorem c9859 (_x16 : ¬ p 2 5) (_x18 : ¬ p 2 7) (_x24 : p 4 6) (_x7 : ¬ p 0 7) (_x12 : ¬ p 1 6) (_x11 : p 1 5) (_x26 : ¬ p 5 6) (_x13 : ¬ p 1 7) (_x17 : p 2 6) : False := by
  have h0 : p 4 5 := Classical.byContradiction (fun t => c9095 h _x18 _x13 _x26 _x12 t)
  have h1 : p 0 1 := Classical.byContradiction (fun t => c997 h _x7 t _x12 _x26 _x16 _x18)
  have h2 : p 0 2 := Classical.byContradiction (fun t => c1013 h _x7 t _x16 _x26 _x12 _x13)
  exact c704 h h2 h1 _x11 h0 _x24 _x17
theorem c9860 (_x24 : p 4 6) (_x13 : ¬ p 1 7) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 0 7 := fun t => c9856 h t _x13 _x19 _x22
  have h1 : ¬ p 1 6 := fun t => c9851 h t _x13 _x19 _x22
  have h2 : p 1 5 := Classical.byContradiction (fun t => c9832 h t _x13 _x19 _x22)
  have h3 : ¬ p 5 6 := fun t => c9797 h t _x13 _x19 _x22
  have h4 : p 2 6 := Classical.byContradiction (fun t => c9736 h t _x19 _x22)
  have h5 : p 1 4 := Classical.byContradiction (fun t => c9857 h t _x24 _x13 _x19 _x22)
  have h6 : ¬ p 2 7 := fun t => c9858 h t _x24 _x13 _x19 _x22
  have h7 : p 2 5 := Classical.byContradiction (fun t => c9859 h t h6 _x24 h0 h1 h2 h3 _x13 h4)
  have h8 : ¬ p 1 3 := fun t => c2108 h h2 t _x19 _x24 h4 h7
  have h9 : ¬ p 3 6 := fun t => c2140 h h2 h5 _x19 t h4 h7
  have h10 : p 0 3 := Classical.byContradiction (fun t => c9351 h h3 h8 t h1 h0)
  have h11 : p 0 5 := Classical.byContradiction (fun t => c1423 h h0 t h3 h9 h8 _x13)
  exact c1580 h h11 h10 _x19 _x24 h4 h7
theorem c9861 (_x13 : ¬ p 1 7) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : p 2 6 := Classical.byContradiction (fun t => c9736 h t _x19 _x22)
  have h1 : ¬ p 5 6 := fun t => c9797 h t _x13 _x19 _x22
  have h2 : p 1 5 := Classical.byContradiction (fun t => c9832 h t _x13 _x19 _x22)
  have h3 : ¬ p 1 6 := fun t => c9851 h t _x13 _x19 _x22
  have h4 : ¬ p 0 7 := fun t => c9856 h t _x13 _x19 _x22
  have h5 : ¬ p 4 6 := fun t => c9860 h t _x13 _x19 _x22
  have h6 : p 1 2 := Classical.byContradiction (fun t => c9079 h _x13 h5 t h1)
  have h7 : p 2 5 := Classical.byContradiction (fun t => c9092 h h5 t _x13 h3)
  have h8 : p 0 2 := Classical.byContradiction (fun t => c9414 h _x13 h5 t h4 h3)
  have h9 : ¬ p 0 3 := fun t => c5541 h t h8
  have h10 : p 3 5 := Classical.byContradiction (fun t => c1397 h h4 h9 t h1 h3 _x13)
  have h11 : p 1 3 := Classical.byContradiction (fun t => c9351 h h1 t h9 h3 h4)
  have h12 : ¬ p 0 4 := fun t => c58 h t h8 h6 h2 h10 _x19
  have h13 : ¬ p 4 7 := fun t => c5619 h t _x22 h11 h1 h8
  have h14 : p 1 4 := Classical.byContradiction (fun t => c9138 h h12 h1 t h4 h3)
  have h15 : p 3 6 := Classical.byContradiction (fun t => c9137 h h1 h9 h12 t h13)
  exact c2140 h h2 h14 _x19 h15 h0 h7
theorem c9862 (_x26 : ¬ p 5 6) (_x12 : ¬ p 1 6) (_x24 : ¬ p 4 6) (_x7 : ¬ p 0 7) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : p 1 7 := Classical.byContradiction (fun t => c9861 h t _x19 _x22)
  have h1 : p 2 6 := Classical.byContradiction (fun t => c9736 h t _x19 _x22)
  have h2 : p 0 2 := Classical.byContradiction (fun t => c9053 h _x26 _x24 t _x7)
  have h3 : ¬ p 0 3 := fun t => c5541 h t h2
  have h4 : p 1 3 := Classical.byContradiction (fun t => c9351 h _x26 t h3 _x12 _x7)
  have h5 : ¬ p 4 7 := fun t => c5619 h t _x22 h4 _x26 h2
  have h6 : p 3 5 := Classical.byContradiction (fun t => c6809 h h2 _x22 _x24 h4 _x7 t _x26)
  have h7 : p 1 2 := Classical.byContradiction (fun t => c9080 h t _x26 _x12 h5)
  have h8 : ¬ p 0 4 := fun t => c298 h t h2 h7 h0 _x22 _x19
  have h9 : ¬ p 0 5 := fun t => c538 h t h2 h7 h0 _x22 h6
  have h10 : p 1 4 := Classical.byContradiction (fun t => c9138 h h8 _x26 t _x7 _x12)
  have h11 : p 3 6 := Classical.byContradiction (fun t => c9137 h _x26 h3 h8 t h5)
  have h12 : p 2 7 := Classical.byContradiction (fun t => c8993 h _x24 _x26 t _x7 h9)
  exact c2330 h h0 h10 _x19 h11 h1 h12
theorem c9863 (_x21 : p 3 6) (_x3 : ¬ p 0 3) (_x10 : p 1 4) (_x12 : ¬ p 1 6) (_x24 : ¬ p 4 6) (_x7 : ¬ p 0 7) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : p 5 6 := Classical.byContradiction (fun t => c9862 h t _x12 _x24 _x7 _x19 _x22)
  have h1 : p 1 7 := Classical.byContradiction (fun t => c9861 h t _x19 _x22)
  have h2 : p 2 6 := Classical.byContradiction (fun t => c9736 h t _x19 _x22)
  have h3 : ¬ p 4 5 := fun t => c2526 h h1 _x10 t h0 _x21 _x22
  have h4 : ¬ p 2 7 := fun t => c2330 h h1 _x10 _x19 _x21 h2 t
  have h5 : p 2 3 := Classical.byContradiction (fun t => c9073 h t _x7 _x3 h3)
  have h6 : p 1 5 := Classical.byContradiction (fun t => c9099 h _x24 h4 _x12 t)
  exact c2136 h h6 _x10 _x19 h5 h2 h0
theorem c9864 (_x3 : ¬ p 0 3) (_x9 : p 1 3) (_x10 : p 1 4) (_x12 : ¬ p 1 6) (_x24 : ¬ p 4 6) (_x7 : ¬ p 0 7) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : p 5 6 := Classical.byContradiction (fun t => c9862 h t _x12 _x24 _x7 _x19 _x22)
  have h1 : p 2 6 := Classical.byContradiction (fun t => c9736 h t _x19 _x22)
  have h2 : ¬ p 3 6 := fun t => c9863 h t _x3 _x10 _x12 _x24 _x7 _x19 _x22
  have h3 : p 1 5 := Classical.byContradiction (fun t => c9316 h h2 _x3 _x7 _x12 t)
  have h4 : p 2 7 := Classical.byContradiction (fun t => c9120 h h2 _x24 t _x3 _x7)
  exact c2394 h h3 _x9 _x22 h4 h1 h0
theorem c9865 (_x18 : p 2 7) (_x3 : p 0 3) (_x9 : p 1 3) (_x26 : p 5 6) (_x12 : ¬ p 1 6) (_x24 : ¬ p 4 6) (_x17 : p 2 6) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h1 : ¬ p 1 5 := fun t => c2394 h t _x9 _x22 _x18 _x17 _x26
  have h2 : ¬ p 0 5 := fun t => c1866 h t _x3 _x22 _x18 _x17 _x26
  exact c9320 h _x24 h0 h2 _x12 h1
theorem c9866 (_x21 : ¬ p 3 6) (_x5 : p 0 5) (_x14 : ¬ p 2 3) (_x18 : ¬ p 2 7) (_x2 : ¬ p 0 2) (_x9 : p 1 3) (_x24 : ¬ p 4 6) (_x7 : ¬ p 0 7) (_x13 : p 1 7) : False := by
  have h0 : p 3 5 := Classical.byContradiction (fun t => c8984 h t _x18 _x21 _x24)
  have h1 : p 0 4 := Classical.byContradiction (fun t => c1807 h _x7 t _x24 _x21 _x14 _x18)
  have h2 : p 4 7 := Classical.byContradiction (fun t => c1753 h _x7 _x2 _x14 _x21 _x24 t)
  exact c1282 h _x5 h1 h2 _x13 _x9 h0
theorem c9867 (_x9 : p 1 3) (_x10 : p 1 4) (_x12 : ¬ p 1 6) (_x24 : ¬ p 4 6) (_x7 : ¬ p 0 7) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : p 5 6 := Classical.byContradiction (fun t => c9862 h t _x12 _x24 _x7 _x19 _x22)
  have h1 : p 1 7 := Classical.byContradiction (fun t => c9861 h t _x19 _x22)
  have h2 : p 2 6 := Classical.byContradiction (fun t => c9736 h t _x19 _x22)
  have h3 : p 0 3 := Classical.byContradiction (fun t => c9864 h t _x9 _x10 _x12 _x24 _x7 _x19 _x22)
  have h4 : ¬ p 0 2 := fun t => c5541 h h3 t
  have h5 : ¬ p 2 7 := fun t => c9865 h t h3 _x9 h0 _x12 _x24 h2 _x22
  have h6 : p 1 5 := Classical.byContradiction (fun t => c9099 h _x24 h5 _x12 t)
  have h7 : ¬ p 2 3 := fun t => c2406 h h1 h6 h0 h2 t _x22
  have h8 : ¬ p 0 6 := fun t => c1118 h t h3 _x19 _x10 h6 h0
  have h9 : p 2 5 := Classical.byContradiction (fun t => c9192 h t _x24 h8 _x7)
  have h10 : p 0 5 := Classical.byContradiction (fun t => c9096 h _x24 h5 h8 t)
  have h11 : p 3 6 := Classical.byContradiction (fun t => c9866 h t h10 h7 h5 h4 _x9 _x24 _x7 h1)
  exact c2398 h h1 h6 h9 h2 h11 _x22
theorem c9868 (_x18 : ¬ p 2 7) (_x3 : p 0 3) (_x10 : p 1 4) (_x12 : ¬ p 1 6) (_x24 : ¬ p 4 6) (_x7 : ¬ p 0 7) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 1 3 := fun t => c9867 h t _x10 _x12 _x24 _x7 _x19 _x22
  have h1 : p 5 6 := Classical.byContradiction (fun t => c9862 h t _x12 _x24 _x7 _x19 _x22)
  have h2 : p 1 7 := Classical.byContradiction (fun t => c9861 h t _x19 _x22)
  have h3 : p 2 6 := Classical.byContradiction (fun t => c9736 h t _x19 _x22)
  have h4 : p 1 5 := Classical.byContradiction (fun t => c9099 h _x24 _x18 _x12 t)
  have h5 : ¬ p 2 3 := fun t => c2406 h h2 h4 h1 h3 t _x22
  have h6 : ¬ p 0 6 := fun t => c1118 h t _x3 _x19 _x10 h4 h1
  exact c663 h _x7 h6 _x12 h0 h5 _x18
theorem c9869 (_x3 : p 0 3) (_x10 : p 1 4) (_x12 : ¬ p 1 6) (_x24 : ¬ p 4 6) (_x7 : ¬ p 0 7) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : p 5 6 := Classical.byContradiction (fun t => c9862 h t _x12 _x24 _x7 _x19 _x22)
  have h1 : p 1 7 := Classical.byContradiction (fun t => c9861 h t _x19 _x22)
  have h2 : p 2 6 := Classical.byContradiction (fun t => c9736 h t _x19 _x22)
  have h3 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h4 : p 2 7 := Classical.byContradiction (fun t => c9868 h t _x3 _x10 _x12 _x24 _x7 _x19 _x22)
  have h5 : ¬ p 0 5 := fun t => c1866 h t _x3 _x22 h4 h2 h0
  have h6 : ¬ p 4 5 := fun t => c2640 h h4 h2 h0 t _x19 _x22
  have h7 : ¬ p 3 6 := fun t => c2330 h h1 _x10 _x19 t h2 h4
  have h8 : p 1 5 := Classical.byContradiction (fun t => c9320 h _x24 h3 h5 _x12 t)
  have h9 : p 2 3 := Classical.byContradiction (fun t => c1521 h h5 h3 t h7 _x24 h6)
  exact c2406 h h1 h8 h0 h2 h9 _x22
theorem c9870 (_x10 : p 1 4) (_x12 : ¬ p 1 6) (_x24 : ¬ p 4 6) (_x7 : ¬ p 0 7) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : p 5 6 := Classical.byContradiction (fun t => c9862 h t _x12 _x24 _x7 _x19 _x22)
  have h1 : p 2 6 := Classical.byContradiction (fun t => c9736 h t _x19 _x22)
  have h2 : ¬ p 1 3 := fun t => c9867 h t _x10 _x12 _x24 _x7 _x19 _x22
  have h3 : ¬ p 0 3 := fun t => c9869 h t _x10 _x12 _x24 _x7 _x19 _x22
  have h4 : ¬ p 3 6 := fun t => c9863 h t h3 _x10 _x12 _x24 _x7 _x19 _x22
  have h5 : p 4 7 := Classical.byContradiction (fun t => c1321 h _x7 h3 h2 _x12 _x24 t)
  have h6 : p 1 5 := Classical.byContradiction (fun t => c9316 h h4 h3 _x7 _x12 t)
  have h7 : p 2 7 := Classical.byContradiction (fun t => c9120 h h4 _x24 t h3 _x7)
  exact c2466 h h6 _x10 h5 h7 h1 h0
theorem c9871 (_x18 : p 2 7) (_x3 : ¬ p 0 3) (_x12 : ¬ p 1 6) (_x24 : ¬ p 4 6) (_x7 : ¬ p 0 7) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 1 4 := fun t => c9870 h t _x12 _x24 _x7 _x19 _x22
  have h1 : p 5 6 := Classical.byContradiction (fun t => c9862 h t _x12 _x24 _x7 _x19 _x22)
  have h2 : p 2 6 := Classical.byContradiction (fun t => c9736 h t _x19 _x22)
  have h3 : ¬ p 4 5 := fun t => c2640 h _x18 h2 h1 t _x19 _x22
  have h4 : p 0 6 := Classical.byContradiction (fun t => c9350 h h3 _x7 t h0 _x12)
  have h5 : p 0 1 := Classical.byContradiction (fun t => c9352 h t h3 _x12 _x7 _x24)
  have h6 : p 1 3 := Classical.byContradiction (fun t => c9404 h t _x3 _x7 h0 h3)
  exact c608 h h4 h5 h6 _x22 _x18 h2
theorem c9872 (_x3 : ¬ p 0 3) (_x12 : ¬ p 1 6) (_x24 : ¬ p 4 6) (_x7 : ¬ p 0 7) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 1 4 := fun t => c9870 h t _x12 _x24 _x7 _x19 _x22
  have h1 : p 5 6 := Classical.byContradiction (fun t => c9862 h t _x12 _x24 _x7 _x19 _x22)
  have h2 : p 1 7 := Classical.byContradiction (fun t => c9861 h t _x19 _x22)
  have h3 : p 2 6 := Classical.byContradiction (fun t => c9736 h t _x19 _x22)
  have h4 : ¬ p 2 7 := fun t => c9871 h t _x3 _x12 _x24 _x7 _x19 _x22
  have h5 : p 1 5 := Classical.byContradiction (fun t => c9099 h _x24 h4 _x12 t)
  have h6 : p 0 1 := Classical.byContradiction (fun t => c9024 h t h4 _x7 _x24 _x12)
  have h7 : p 0 6 := Classical.byContradiction (fun t => c9286 h h4 _x7 h0 _x12 t)
  have h8 : p 1 3 := Classical.byContradiction (fun t => c9112 h t h4 _x7 _x3 h0)
  have h9 : ¬ p 2 3 := fun t => c2406 h h2 h5 h1 h3 t _x22
  have h10 : ¬ p 4 5 := fun t => c1058 h h7 h6 h8 _x19 t h1
  exact c9073 h h9 _x7 _x3 h10
theorem c9873 (_x12 : ¬ p 1 6) (_x24 : ¬ p 4 6) (_x7 : ¬ p 0 7) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : p 1 7 := Classical.byContradiction (fun t => c9861 h t _x19 _x22)
  have h1 : p 2 6 := Classical.byContradiction (fun t => c9736 h t _x19 _x22)
  have h2 : p 5 6 := Classical.byContradiction (fun t => c9862 h t _x12 _x24 _x7 _x19 _x22)
  have h3 : ¬ p 1 4 := fun t => c9870 h t _x12 _x24 _x7 _x19 _x22
  have h4 : p 0 3 := Classical.byContradiction (fun t => c9872 h t _x12 _x24 _x7 _x19 _x22)
  have h5 : ¬ p 0 2 := fun t => c5541 h h4 t
  have h6 : p 1 5 := Classical.byContradiction (fun t => c9043 h h5 _x7 t h3)
  have h7 : ¬ p 2 3 := fun t => c2406 h h0 h6 h2 h1 t _x22
  have h8 : ¬ p 0 6 := fun t => c1408 h t h4 _x22 h0 h6 h2
  have h9 : p 2 5 := Classical.byContradiction (fun t => c9192 h t _x24 h8 _x7)
  have h10 : p 4 5 := Classical.byContradiction (fun t => c9350 h t _x7 h8 h3 _x12)
  have h11 : p 1 3 := Classical.byContradiction (fun t => c181 h h8 h5 h7 t h3 _x24)
  have h12 : p 2 7 := Classical.byContradiction (fun t => c9286 h t _x7 h3 _x12 h8)
  exact c2226 h h0 h11 _x19 h10 h9 h12
theorem c9874 (_x18 : p 2 7) (_x3 : p 0 3) (_x26 : p 5 6) (_x12 : p 1 6) (_x7 : ¬ p 0 7) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : p 1 7 := Classical.byContradiction (fun t => c9861 h t _x19 _x22)
  have h1 : ¬ p 0 5 := fun t => c1410 h t _x3 _x22 h0 _x12 _x26
  have h2 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h3 : ¬ p 4 5 := fun t => c2568 h h0 _x12 _x26 t _x19 _x22
  have h4 : p 2 6 := Classical.byContradiction (fun t => c9736 h t _x19 _x22)
  have h5 : ¬ p 1 4 := fun t => c2332 h _x12 t _x19 _x22 _x18 h4
  have h6 : p 1 5 := Classical.byContradiction (fun t => c9043 h h2 _x7 t h5)
  have h7 : ¬ p 2 3 := fun t => c2406 h h0 h6 _x26 h4 t _x22
  have h8 : ¬ p 1 3 := fun t => c2394 h h6 t _x22 _x18 h4 _x26
  exact c61 h h1 h2 h7 h8 h5 h3
theorem c9875 (_x3 : p 0 3) (_x26 : p 5 6) (_x24 : ¬ p 4 6) (_x7 : ¬ p 0 7) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : p 1 6 := Classical.byContradiction (fun t => c9873 h t _x24 _x7 _x19 _x22)
  have h1 : p 1 7 := Classical.byContradiction (fun t => c9861 h t _x19 _x22)
  have h2 : ¬ p 4 5 := fun t => c2568 h h1 h0 _x26 t _x19 _x22
  have h3 : p 2 6 := Classical.byContradiction (fun t => c9736 h t _x19 _x22)
  have h4 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h5 : ¬ p 0 5 := fun t => c1410 h t _x3 _x22 h1 h0 _x26
  have h6 : ¬ p 2 7 := fun t => c9874 h t _x3 _x26 h0 _x7 _x19 _x22
  have h7 : p 0 6 := Classical.byContradiction (fun t => c9096 h _x24 h6 t h5)
  have h8 : ¬ p 1 5 := fun t => c1408 h h7 _x3 _x22 h1 t _x26
  have h9 : ¬ p 1 2 := fun t => c658 h h7 _x3 _x22 h1 t h3
  have h10 : ¬ p 4 7 := fun t => c1328 h h7 _x3 _x19 t h1 h0
  exact c845 h _x7 h4 h9 h8 h2 h10
theorem c9876 (_x26 : p 5 6) (_x24 : ¬ p 4 6) (_x7 : ¬ p 0 7) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : p 1 6 := Classical.byContradiction (fun t => c9873 h t _x24 _x7 _x19 _x22)
  have h1 : p 1 7 := Classical.byContradiction (fun t => c9861 h t _x19 _x22)
  have h2 : p 2 6 := Classical.byContradiction (fun t => c9736 h t _x19 _x22)
  have h3 : ¬ p 4 5 := fun t => c2568 h h1 h0 _x26 t _x19 _x22
  have h4 : ¬ p 0 3 := fun t => c9875 h t _x26 _x24 _x7 _x19 _x22
  have h5 : p 2 3 := Classical.byContradiction (fun t => c9073 h t _x7 h4 h3)
  have h6 : ¬ p 2 5 := fun t => c2422 h h1 h0 _x26 t h5 _x22
  have h7 : ¬ p 1 5 := fun t => c2406 h h1 t _x26 h2 h5 _x22
  have h8 : ¬ p 4 7 := fun t => c2342 h h1 h0 h2 h5 _x19 t
  have h9 : p 0 6 := Classical.byContradiction (fun t => c9192 h h6 _x24 t _x7)
  have h10 : p 0 1 := Classical.byContradiction (fun t => c9167 h t h6 h7 _x7 h8)
  exact c622 h h9 h10 h1 _x22 h5 h2
theorem c9877 (_x14 : p 2 3) (_x24 : ¬ p 4 6) (_x7 : ¬ p 0 7) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 5 6 := fun t => c9876 h t _x24 _x7 _x19 _x22
  have h1 : p 0 2 := Classical.byContradiction (fun t => c9053 h h0 _x24 t _x7)
  have h2 : ¬ p 0 3 := fun t => c5541 h t h1
  have h3 : p 1 6 := Classical.byContradiction (fun t => c9873 h t _x24 _x7 _x19 _x22)
  have h4 : p 1 7 := Classical.byContradiction (fun t => c9861 h t _x19 _x22)
  have h5 : p 2 6 := Classical.byContradiction (fun t => c9736 h t _x19 _x22)
  have h6 : ¬ p 4 7 := fun t => c2342 h h4 h3 h5 _x14 _x19 t
  have h7 : ¬ p 0 6 := fun t => c632 h t h1 _x14 _x22 h4 h3
  have h8 : p 3 5 := Classical.byContradiction (fun t => c1973 h _x7 h2 t h0 _x24 h6)
  have h9 : p 2 5 := Classical.byContradiction (fun t => c9192 h t _x24 h7 _x7)
  exact c2416 h h4 h3 h5 h9 h8 _x22
theorem c9878 (_x24 : ¬ p 4 6) (_x7 : ¬ p 0 7) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : p 1 7 := Classical.byContradiction (fun t => c9861 h t _x19 _x22)
  have h1 : p 2 6 := Classical.byContradiction (fun t => c9736 h t _x19 _x22)
  have h2 : p 1 6 := Classical.byContradiction (fun t => c9873 h t _x24 _x7 _x19 _x22)
  have h3 : ¬ p 5 6 := fun t => c9876 h t _x24 _x7 _x19 _x22
  have h4 : p 0 2 := Classical.byContradiction (fun t => c9053 h h3 _x24 t _x7)
  have h5 : ¬ p 0 3 := fun t => c5541 h t h4
  have h6 : ¬ p 2 3 := fun t => c9877 h t _x24 _x7 _x19 _x22
  have h7 : p 0 5 := Classical.byContradiction (fun t => c9067 h _x24 h3 h5 t h6)
  have h8 : p 4 5 := Classical.byContradiction (fun t => c9073 h h6 _x7 h5 t)
  have h9 : ¬ p 0 1 := fun t => c1214 h h7 t h0 _x22 _x19 h8
  have h10 : ¬ p 1 4 := fun t => c750 h h7 h4 h1 h2 t h8
  exact c9406 h h9 h3 _x7 _x24 h10
theorem c9879 (_x14 : ¬ p 2 3) (_x23 : p 4 5) (_x3 : ¬ p 0 3) (_x26 : ¬ p 5 6) (_x12 : p 1 6) (_x7 : ¬ p 0 7) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : p 4 6 := Classical.byContradiction (fun t => c9878 h t _x7 _x19 _x22)
  have h1 : p 1 7 := Classical.byContradiction (fun t => c9861 h t _x19 _x22)
  have h2 : ¬ p 3 5 := fun t => c2564 h h1 _x12 h0 _x23 t _x22
  have h3 : p 2 6 := Classical.byContradiction (fun t => c9736 h t _x19 _x22)
  have h4 : ¬ p 1 2 := fun t => c2294 h h1 t h3 h0 _x19 _x22
  have h5 : p 1 5 := Classical.byContradiction (fun t => c9308 h _x14 h4 _x7 _x3 t)
  have h6 : p 0 4 := Classical.byContradiction (fun t => c9061 h t _x14 h2 _x7)
  have h7 : ¬ p 3 6 := fun t => c2546 h h1 h5 _x23 h0 t _x22
  have h8 : ¬ p 2 7 := fun t => c2474 h h1 h5 _x23 h0 h3 t
  have h9 : ¬ p 0 2 := fun t => c752 h h6 t h3 _x12 h5 _x23
  exact c9010 h _x26 h8 h9 h7 _x3
theorem c9880 (_x23 : p 4 5) (_x3 : ¬ p 0 3) (_x26 : ¬ p 5 6) (_x12 : p 1 6) (_x7 : ¬ p 0 7) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : p 4 6 := Classical.byContradiction (fun t => c9878 h t _x7 _x19 _x22)
  have h1 : p 1 7 := Classical.byContradiction (fun t => c9861 h t _x19 _x22)
  have h2 : p 2 6 := Classical.byContradiction (fun t => c9736 h t _x19 _x22)
  have h3 : ¬ p 3 5 := fun t => c2564 h h1 _x12 h0 _x23 t _x22
  have h4 : p 2 3 := Classical.byContradiction (fun t => c9879 h t _x23 _x3 _x26 _x12 _x7 _x19 _x22)
  have h5 : ¬ p 1 4 := fun t => c2334 h h1 t h0 h2 h4 _x22
  have h6 : ¬ p 1 5 := fun t => c2160 h _x12 t _x23 _x19 h4 h2
  have h7 : ¬ p 4 7 := fun t => c2342 h h1 _x12 h2 h4 _x19 t
  exact c1245 h _x7 _x3 h3 h6 h5 h7
theorem c9881 (_x3 : ¬ p 0 3) (_x26 : ¬ p 5 6) (_x12 : p 1 6) (_x7 : ¬ p 0 7) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : p 2 6 := Classical.byContradiction (fun t => c9736 h t _x19 _x22)
  have h1 : p 1 7 := Classical.byContradiction (fun t => c9861 h t _x19 _x22)
  have h2 : p 4 6 := Classical.byContradiction (fun t => c9878 h t _x7 _x19 _x22)
  have h3 : ¬ p 1 2 := fun t => c2294 h h1 t h0 h2 _x19 _x22
  have h4 : ¬ p 4 5 := fun t => c9880 h t _x3 _x26 _x12 _x7 _x19 _x22
  have h5 : p 2 3 := Classical.byContradiction (fun t => c9073 h t _x7 _x3 h4)
  have h6 : p 0 1 := Classical.byContradiction (fun t => c9072 h t h3 _x7 h4)
  have h7 : ¬ p 1 4 := fun t => c2334 h h1 t h2 h0 h5 _x22
  have h8 : ¬ p 0 2 := fun t => c168 h t h6 _x12 h2 _x19 h5
  exact c9405 h h3 h4 h8 _x7 h7
theorem c9882 (_x23 : ¬ p 4 5) (_x26 : ¬ p 5 6) (_x12 : p 1 6) (_x7 : ¬ p 0 7) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : p 0 3 := Classical.byContradiction (fun t => c9881 h t _x26 _x12 _x7 _x19 _x22)
  have h1 : p 2 6 := Classical.byContradiction (fun t => c9736 h t _x19 _x22)
  have h2 : p 1 7 := Classical.byContradiction (fun t => c9861 h t _x19 _x22)
  have h3 : p 4 6 := Classical.byContradiction (fun t => c9878 h t _x7 _x19 _x22)
  have h4 : ¬ p 1 2 := fun t => c2294 h h2 t h1 h3 _x19 _x22
  have h5 : p 0 1 := Classical.byContradiction (fun t => c9072 h t h4 _x7 _x23)
  have h6 : ¬ p 0 6 := fun t => c1314 h t h5 h2 _x22 _x19 h3
  have h7 : ¬ p 2 7 := fun t => c612 h h0 h5 _x12 h1 t _x22
  exact c9094 h _x23 _x26 h6 _x7 h7
theorem c9883 (_x26 : ¬ p 5 6) (_x12 : p 1 6) (_x7 : ¬ p 0 7) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : p 2 6 := Classical.byContradiction (fun t => c9736 h t _x19 _x22)
  have h1 : p 1 7 := Classical.byContradiction (fun t => c9861 h t _x19 _x22)
  have h2 : p 4 6 := Classical.byContradiction (fun t => c9878 h t _x7 _x19 _x22)
  have h3 : ¬ p 1 2 := fun t => c2294 h h1 t h0 h2 _x19 _x22
  have h4 : p 0 3 := Classical.byContradiction (fun t => c9881 h t _x26 _x12 _x7 _x19 _x22)
  have h5 : ¬ p 0 4 := fun t => c1338 h t h4 _x22 h1 _x12 h2
  have h6 : p 1 5 := Classical.byContradiction (fun t => c9057 h h3 h5 t _x7)
  have h7 : p 4 5 := Classical.byContradiction (fun t => c9882 h t _x26 _x12 _x7 _x19 _x22)
  have h8 : ¬ p 3 5 := fun t => c2564 h h1 _x12 h2 h7 t _x22
  have h9 : ¬ p 0 6 := fun t => c1122 h t h4 _x19 h7 h6 _x12
  have h10 : ¬ p 2 3 := fun t => c2160 h _x12 h6 h7 _x19 t h0
  exact c9059 h h10 h5 h9 h8 _x26
theorem c9884 (_x12 : p 1 6) (_x7 : ¬ p 0 7) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : p 2 6 := Classical.byContradiction (fun t => c9736 h t _x19 _x22)
  have h1 : p 1 7 := Classical.byContradiction (fun t => c9861 h t _x19 _x22)
  have h2 : p 4 6 := Classical.byContradiction (fun t => c9878 h t _x7 _x19 _x22)
  have h3 : ¬ p 1 2 := fun t => c2294 h h1 t h0 h2 _x19 _x22
  have h4 : p 5 6 := Classical.byContradiction (fun t => c9883 h t _x12 _x7 _x19 _x22)
  have h5 : ¬ p 1 5 := fun t => c2552 h h1 t h4 h2 _x19 _x22
  have h6 : ¬ p 4 5 := fun t => c2568 h h1 _x12 h4 t _x19 _x22
  have h7 : p 0 4 := Classical.byContradiction (fun t => c9057 h h3 t h5 _x7)
  have h8 : p 0 1 := Classical.byContradiction (fun t => c9072 h t h3 _x7 h6)
  have h9 : ¬ p 0 3 := fun t => c1338 h h7 t _x22 h1 _x12 h2
  have h10 : ¬ p 2 3 := fun t => c158 h h7 h8 _x12 h0 t _x19
  exact c9308 h h10 h3 _x7 h9 h5
theorem c9885 (_x3 : ¬ p 0 3) (_x26 : p 5 6) (_x7 : ¬ p 0 7) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : p 2 6 := Classical.byContradiction (fun t => c9736 h t _x19 _x22)
  have h1 : p 1 7 := Classical.byContradiction (fun t => c9861 h t _x19 _x22)
  have h2 : p 4 6 := Classical.byContradiction (fun t => c9878 h t _x7 _x19 _x22)
  have h3 : ¬ p 1 2 := fun t => c2294 h h1 t h0 h2 _x19 _x22
  have h4 : ¬ p 1 5 := fun t => c2552 h h1 t _x26 h2 _x19 _x22
  have h5 : p 0 4 := Classical.byContradiction (fun t => c9057 h h3 t h4 _x7)
  have h6 : ¬ p 1 6 := fun t => c9884 h t _x7 _x19 _x22
  have h7 : p 3 6 := Classical.byContradiction (fun t => c9316 h t _x3 _x7 h6 h4)
  have h8 : p 2 3 := Classical.byContradiction (fun t => c9308 h t h3 _x7 _x3 h4)
  have h9 : ¬ p 0 1 := fun t => c1316 h h5 t h1 _x22 h7 h2
  have h10 : ¬ p 1 4 := fun t => c2334 h h1 t h2 h0 h8 _x22
  have h11 : ¬ p 0 5 := fun t => c1608 h t h5 _x19 h8 h0 _x26
  have h12 : p 2 5 := Classical.byContradiction (fun t => c9176 h t h9 _x7 h10)
  have h13 : p 2 7 := Classical.byContradiction (fun t => c9427 h h11 t h4 h10 _x7)
  exact c2624 h h13 h12 _x26 h2 _x19 _x22
theorem c9886 (_x26 : p 5 6) (_x7 : ¬ p 0 7) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 1 6 := fun t => c9884 h t _x7 _x19 _x22
  have h1 : p 2 6 := Classical.byContradiction (fun t => c9736 h t _x19 _x22)
  have h2 : p 1 7 := Classical.byContradiction (fun t => c9861 h t _x19 _x22)
  have h3 : p 4 6 := Classical.byContradiction (fun t => c9878 h t _x7 _x19 _x22)
  have h4 : ¬ p 1 2 := fun t => c2294 h h2 t h1 h3 _x19 _x22
  have h5 : ¬ p 1 5 := fun t => c2552 h h2 t _x26 h3 _x19 _x22
  have h6 : p 0 4 := Classical.byContradiction (fun t => c9057 h h4 t h5 _x7)
  have h7 : p 0 3 := Classical.byContradiction (fun t => c9885 h t _x26 _x7 _x19 _x22)
  have h8 : ¬ p 0 2 := fun t => c5541 h h7 t
  have h9 : ¬ p 2 7 := fun t => c1794 h h6 h7 _x22 t h1 h3
  have h10 : p 1 4 := Classical.byContradiction (fun t => c9043 h h8 _x7 h5 t)
  have h11 : p 0 6 := Classical.byContradiction (fun t => c9013 h h9 h8 h5 t h0)
  exact c1336 h h11 h7 _x22 h2 h10 h3
theorem c9887 (_x7 : ¬ p 0 7) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : p 1 7 := Classical.byContradiction (fun t => c9861 h t _x19 _x22)
  have h1 : p 2 6 := Classical.byContradiction (fun t => c9736 h t _x19 _x22)
  have h2 : p 4 6 := Classical.byContradiction (fun t => c9878 h t _x7 _x19 _x22)
  have h3 : ¬ p 1 2 := fun t => c2294 h h0 t h1 h2 _x19 _x22
  have h4 : ¬ p 1 6 := fun t => c9884 h t _x7 _x19 _x22
  have h5 : ¬ p 5 6 := fun t => c9886 h t _x7 _x19 _x22
  have h6 : p 0 2 := Classical.byContradiction (fun t => c9001 h h5 _x7 h4 t h3)
  have h7 : p 4 7 := Classical.byContradiction (fun t => c9080 h h3 h5 h4 t)
  have h8 : ¬ p 0 3 := fun t => c5541 h t h6
  have h9 : ¬ p 1 3 := fun t => c5619 h h7 _x22 t h5 h6
  exact c9351 h h5 h9 h8 h4 _x7
theorem c9888 (_x3 : ¬ p 0 3) (_x26 : ¬ p 5 6) (_x12 : ¬ p 1 6) (_x24 : p 4 6) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : p 2 6 := Classical.byContradiction (fun t => c9736 h t _x19 _x22)
  have h1 : p 1 7 := Classical.byContradiction (fun t => c9861 h t _x19 _x22)
  have h2 : ¬ p 1 2 := fun t => c2294 h h1 t h0 _x24 _x19 _x22
  have h3 : p 4 7 := Classical.byContradiction (fun t => c9080 h h2 _x26 _x12 t)
  have h4 : p 0 7 := Classical.byContradiction (fun t => c9887 h t _x19 _x22)
  have h5 : ¬ p 0 2 := fun t => c1766 h h4 t h0 _x24 _x19 _x22
  have h6 : p 3 5 := Classical.byContradiction (fun t => c419 h _x3 h5 h2 _x12 _x26 t)
  have h7 : ¬ p 2 5 := fun t => c2616 h h0 t h6 _x22 h3 _x24
  have h8 : p 1 3 := Classical.byContradiction (fun t => c435 h _x3 h5 h7 _x26 _x12 t)
  have h9 : ¬ p 2 7 := fun t => c2310 h h1 h8 _x19 _x24 h0 t
  have h10 : ¬ p 0 6 := fun t => c1368 h h4 t _x24 _x19 h8 h1
  have h11 : ¬ p 2 3 := fun t => c2306 h h1 h8 t h0 _x24 h3
  exact c9279 h h11 _x26 h10 _x3 h9
theorem c9889 (_x26 : ¬ p 5 6) (_x12 : ¬ p 1 6) (_x24 : p 4 6) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : p 2 6 := Classical.byContradiction (fun t => c9736 h t _x19 _x22)
  have h1 : p 0 7 := Classical.byContradiction (fun t => c9887 h t _x19 _x22)
  have h2 : ¬ p 0 2 := fun t => c1766 h h1 t h0 _x24 _x19 _x22
  have h3 : p 1 7 := Classical.byContradiction (fun t => c9861 h t _x19 _x22)
  have h4 : ¬ p 1 2 := fun t => c2294 h h3 t h0 _x24 _x19 _x22
  have h5 : p 4 7 := Classical.byContradiction (fun t => c9080 h h4 _x26 _x12 t)
  have h6 : p 0 3 := Classical.byContradiction (fun t => c9888 h t _x26 _x12 _x24 _x19 _x22)
  have h7 : ¬ p 2 7 := fun t => c1782 h h1 h6 _x19 _x24 h0 t
  have h8 : ¬ p 2 3 := fun t => c1778 h h1 h6 t h0 _x24 h5
  have h9 : p 1 4 := Classical.byContradiction (fun t => c9086 h _x26 h7 _x12 t)
  have h10 : p 0 1 := Classical.byContradiction (fun t => c9016 h t h7 _x26 h2 _x12)
  have h11 : ¬ p 3 6 := fun t => c1334 h h1 h6 t _x24 h9 h3
  have h12 : ¬ p 0 6 := fun t => c1336 h t h6 _x22 h3 h9 _x24
  have h13 : p 1 5 := Classical.byContradiction (fun t => c9344 h h8 h11 t h7 _x12)
  exact c9671 h h10 h2 h11 h1 h5 h12 h13 _x19 _x22
theorem c9890 (_x3 : p 0 3) (_x12 : ¬ p 1 6) (_x24 : p 4 6) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : p 1 7 := Classical.byContradiction (fun t => c9861 h t _x19 _x22)
  have h1 : p 5 6 := Classical.byContradiction (fun t => c9889 h t _x12 _x24 _x19 _x22)
  have h2 : ¬ p 1 5 := fun t => c2552 h h0 t h1 _x24 _x19 _x22
  have h3 : p 2 6 := Classical.byContradiction (fun t => c9736 h t _x19 _x22)
  have h4 : p 0 7 := Classical.byContradiction (fun t => c9887 h t _x19 _x22)
  have h5 : ¬ p 0 2 := fun t => c1766 h h4 t h3 _x24 _x19 _x22
  have h6 : ¬ p 2 7 := fun t => c1782 h h4 _x3 _x19 _x24 h3 t
  have h7 : p 0 6 := Classical.byContradiction (fun t => c9013 h h6 h5 h2 t _x12)
  have h8 : ¬ p 4 5 := fun t => c2040 h h4 h7 h1 t _x19 _x22
  have h9 : ¬ p 0 1 := fun t => c1314 h h7 t h0 _x22 _x19 _x24
  have h10 : ¬ p 1 4 := fun t => c1336 h h7 _x3 _x22 h0 t _x24
  exact c9017 h h9 h6 h5 h8 h10
theorem c9891 (_x18 : ¬ p 2 7) (_x3 : ¬ p 0 3) (_x11 : ¬ p 1 5) (_x12 : ¬ p 1 6) (_x2 : ¬ p 0 2) (_x24 : p 4 6) (_x7 : p 0 7) (_x13 : p 1 7) (_x19 : p 3 4) : False := by
  have h0 : p 1 3 := Classical.byContradiction (fun t => c9014 h t _x18 _x11 _x2 _x3)
  have h1 : p 0 6 := Classical.byContradiction (fun t => c9013 h _x18 _x2 _x11 t _x12)
  exact c1368 h _x7 h1 _x24 _x19 h0 _x13
theorem c9892 (_x12 : ¬ p 1 6) (_x24 : p 4 6) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : p 2 6 := Classical.byContradiction (fun t => c9736 h t _x19 _x22)
  have h1 : p 0 7 := Classical.byContradiction (fun t => c9887 h t _x19 _x22)
  have h2 : ¬ p 0 2 := fun t => c1766 h h1 t h0 _x24 _x19 _x22
  have h3 : p 1 7 := Classical.byContradiction (fun t => c9861 h t _x19 _x22)
  have h4 : p 5 6 := Classical.byContradiction (fun t => c9889 h t _x12 _x24 _x19 _x22)
  have h5 : ¬ p 1 5 := fun t => c2552 h h3 t h4 _x24 _x19 _x22
  have h6 : ¬ p 0 3 := fun t => c9890 h t _x12 _x24 _x19 _x22
  have h7 : p 2 7 := Classical.byContradiction (fun t => c9891 h t h6 h5 _x12 h2 _x24 h1 h3 _x19)
  have h8 : ¬ p 4 5 := fun t => c2640 h h7 h0 h4 t _x19 _x22
  have h9 : ¬ p 1 3 := fun t => c2310 h h3 t _x19 _x24 h0 h7
  exact c9019 h h9 h6 h5 h2 h8
theorem c9893 (_x26 : p 5 6) (_x24 : p 4 6) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : p 0 7 := Classical.byContradiction (fun t => c9887 h t _x19 _x22)
  have h1 : p 1 6 := Classical.byContradiction (fun t => c9892 h t _x24 _x19 _x22)
  have h2 : ¬ p 0 1 := fun t => c1310 h h0 t h1 _x24 _x19 _x22
  have h3 : p 1 7 := Classical.byContradiction (fun t => c9861 h t _x19 _x22)
  have h4 : ¬ p 0 3 := fun t => c1326 h h0 t _x19 _x24 h1 h3
  have h5 : p 2 6 := Classical.byContradiction (fun t => c9736 h t _x19 _x22)
  have h6 : ¬ p 0 2 := fun t => c1766 h h0 t h5 _x24 _x19 _x22
  have h7 : ¬ p 1 5 := fun t => c2552 h h3 t _x26 _x24 _x19 _x22
  have h8 : ¬ p 4 5 := fun t => c2568 h h3 h1 _x26 t _x19 _x22
  have h9 : p 2 3 := Classical.byContradiction (fun t => c9318 h h2 t h4 h8 h7)
  have h10 : p 4 7 := Classical.byContradiction (fun t => c9093 h h2 h6 h7 t)
  exact c2342 h h3 h1 h5 h9 _x19 h10
theorem c9894 (_x11 : ¬ p 1 5) (_x24 : p 4 6) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 5 6 := fun t => c9893 h t _x24 _x19 _x22
  have h1 : p 0 7 := Classical.byContradiction (fun t => c9887 h t _x19 _x22)
  have h2 : p 1 6 := Classical.byContradiction (fun t => c9892 h t _x24 _x19 _x22)
  have h3 : ¬ p 0 1 := fun t => c1310 h h1 t h2 _x24 _x19 _x22
  have h4 : p 1 7 := Classical.byContradiction (fun t => c9861 h t _x19 _x22)
  have h5 : ¬ p 0 3 := fun t => c1326 h h1 t _x19 _x24 h2 h4
  have h6 : p 2 6 := Classical.byContradiction (fun t => c9736 h t _x19 _x22)
  have h7 : ¬ p 0 2 := fun t => c1766 h h1 t h6 _x24 _x19 _x22
  have h8 : ¬ p 1 2 := fun t => c2294 h h4 t h6 _x24 _x19 _x22
  have h9 : p 4 7 := Classical.byContradiction (fun t => c9093 h h3 h7 _x11 t)
  have h10 : p 3 6 := Classical.byContradiction (fun t => c415 h h5 h7 h8 _x11 h0 t)
  have h11 : ¬ p 2 3 := fun t => c2342 h h4 h2 h6 t _x19 h9
  have h12 : ¬ p 0 4 := fun t => c1346 h h1 t _x19 h10 h2 h4
  have h13 : p 4 5 := Classical.byContradiction (fun t => c9318 h h3 h11 h5 t _x11)
  have h14 : p 3 5 := Classical.byContradiction (fun t => c9390 h h12 h11 h3 t _x11)
  exact c2564 h h4 h2 _x24 h13 h14 _x22
theorem c9895 (_x23 : p 4 5) (_x11 : p 1 5) (_x26 : ¬ p 5 6) (_x12 : p 1 6) (_x24 : p 4 6) (_x7 : p 0 7) (_x13 : p 1 7) (_x17 : p 2 6) (_x19 : p 3 4) : False := by
  have h0 : ¬ p 0 3 := fun t => c1326 h _x7 t _x19 _x24 _x12 _x13
  have h1 : ¬ p 0 6 := fun t => c1508 h _x7 t _x24 _x23 _x11 _x13
  have h2 : ¬ p 2 7 := fun t => c2474 h _x13 _x11 _x23 _x24 _x17 t
  have h3 : ¬ p 2 3 := fun t => c2160 h _x12 _x11 _x23 _x19 t _x17
  exact c9279 h h3 _x26 h1 h0 h2
theorem c9896 (_x24 : p 4 6) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : p 0 7 := Classical.byContradiction (fun t => c9887 h t _x19 _x22)
  have h1 : p 1 7 := Classical.byContradiction (fun t => c9861 h t _x19 _x22)
  have h2 : p 2 6 := Classical.byContradiction (fun t => c9736 h t _x19 _x22)
  have h3 : ¬ p 1 2 := fun t => c2294 h h1 t h2 _x24 _x19 _x22
  have h4 : ¬ p 0 2 := fun t => c1766 h h0 t h2 _x24 _x19 _x22
  have h5 : p 1 6 := Classical.byContradiction (fun t => c9892 h t _x24 _x19 _x22)
  have h6 : ¬ p 0 3 := fun t => c1326 h h0 t _x19 _x24 h5 h1
  have h7 : ¬ p 0 1 := fun t => c1310 h h0 t h5 _x24 _x19 _x22
  have h8 : ¬ p 5 6 := fun t => c9893 h t _x24 _x19 _x22
  have h9 : p 1 5 := Classical.byContradiction (fun t => c9894 h t _x24 _x19 _x22)
  have h10 : ¬ p 4 5 := fun t => c9895 h t h9 h8 h5 _x24 h0 h1 h2 _x19
  have h11 : p 3 6 := Classical.byContradiction (fun t => c9047 h h8 h6 t h10 h4)
  have h12 : p 0 6 := Classical.byContradiction (fun t => c9070 h h7 h8 h3 h10 t)
  have h13 : p 3 5 := Classical.byContradiction (fun t => c9251 h t h3 h7 h10 h6)
  exact c1436 h h0 h12 h11 h13 h9 h1
theorem c9897 (_x6 : p 0 6) (_x11 : p 1 5) (_x3 : ¬ p 0 3) (_x26 : ¬ p 5 6) (_x12 : p 1 6) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 4 6 := fun t => c9896 h t _x19 _x22
  have h1 : p 0 7 := Classical.byContradiction (fun t => c9887 h t _x19 _x22)
  have h2 : p 1 7 := Classical.byContradiction (fun t => c9861 h t _x19 _x22)
  have h3 : p 2 6 := Classical.byContradiction (fun t => c9736 h t _x19 _x22)
  have h4 : ¬ p 1 4 := fun t => c1360 h h1 _x6 _x12 t _x19 _x22
  have h5 : ¬ p 0 4 := fun t => c1348 h _x6 t _x19 _x22 h2 _x12
  have h6 : ¬ p 3 5 := fun t => c1432 h h1 _x6 _x12 _x11 t _x22
  have h7 : ¬ p 2 5 := fun t => c1052 h h1 _x6 h3 t _x11 h2
  have h8 : p 0 1 := Classical.byContradiction (fun t => c1079 h _x3 t h4 h0 _x26 h6)
  have h9 : p 2 3 := Classical.byContradiction (fun t => c1567 h h5 _x3 t h7 _x26 h0)
  exact c610 h h1 h8 _x12 h3 h9 _x22
theorem c9898 (_x23 : ¬ p 4 5) (_x11 : p 1 5) (_x3 : ¬ p 0 3) (_x26 : ¬ p 5 6) (_x12 : p 1 6) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 0 6 := fun t => c9897 h t _x11 _x3 _x26 _x12 _x19 _x22
  have h1 : ¬ p 4 6 := fun t => c9896 h t _x19 _x22
  have h2 : p 0 7 := Classical.byContradiction (fun t => c9887 h t _x19 _x22)
  have h3 : p 1 7 := Classical.byContradiction (fun t => c9861 h t _x19 _x22)
  have h4 : p 2 6 := Classical.byContradiction (fun t => c9736 h t _x19 _x22)
  have h5 : p 2 3 := Classical.byContradiction (fun t => c9071 h _x26 t _x3 _x23 h0)
  have h6 : ¬ p 0 1 := fun t => c610 h h2 t _x12 h4 h5 _x22
  have h7 : ¬ p 4 7 := fun t => c2342 h h3 _x12 h4 h5 _x19 t
  have h8 : p 1 2 := Classical.byContradiction (fun t => c9070 h h6 _x26 t _x23 h0)
  have h9 : p 0 2 := Classical.byContradiction (fun t => c9054 h _x26 t h7 h0)
  have h10 : p 3 5 := Classical.byContradiction (fun t => c9267 h h1 _x3 h0 t h7)
  exact c534 h h2 h9 h8 _x11 h10 _x22
theorem c9899 (_x11 : p 1 5) (_x3 : ¬ p 0 3) (_x26 : ¬ p 5 6) (_x12 : p 1 6) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 4 6 := fun t => c9896 h t _x19 _x22
  have h1 : p 0 7 := Classical.byContradiction (fun t => c9887 h t _x19 _x22)
  have h2 : p 1 7 := Classical.byContradiction (fun t => c9861 h t _x19 _x22)
  have h3 : p 2 6 := Classical.byContradiction (fun t => c9736 h t _x19 _x22)
  have h4 : ¬ p 0 6 := fun t => c9897 h t _x11 _x3 _x26 _x12 _x19 _x22
  have h5 : p 4 5 := Classical.byContradiction (fun t => c9898 h t _x11 _x3 _x26 _x12 _x19 _x22)
  have h6 : ¬ p 0 1 := fun t => c1206 h h1 t _x11 h5 _x19 _x22
  have h7 : ¬ p 2 3 := fun t => c2160 h _x12 _x11 h5 _x19 t h3
  have h8 : p 0 5 := Classical.byContradiction (fun t => c9067 h h0 _x26 _x3 t h7)
  have h9 : p 1 3 := Classical.byContradiction (fun t => c9285 h h7 h0 h4 t h6)
  exact c1296 h h1 h8 h5 _x19 h9 h2
theorem c9900 (_x1 : ¬ p 0 1) (_x6 : ¬ p 0 6) (_x3 : ¬ p 0 3) (_x26 : ¬ p 5 6) (_x12 : p 1 6) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 1 5 := fun t => c9899 h t _x3 _x26 _x12 _x19 _x22
  have h1 : ¬ p 4 6 := fun t => c9896 h t _x19 _x22
  have h2 : p 0 7 := Classical.byContradiction (fun t => c9887 h t _x19 _x22)
  have h3 : p 1 7 := Classical.byContradiction (fun t => c9861 h t _x19 _x22)
  have h4 : p 2 6 := Classical.byContradiction (fun t => c9736 h t _x19 _x22)
  have h5 : p 2 5 := Classical.byContradiction (fun t => c9199 h h1 t _x6 h0 _x1)
  have h6 : p 0 2 := Classical.byContradiction (fun t => c9098 h h1 _x1 h0 t _x26)
  have h7 : p 4 7 := Classical.byContradiction (fun t => c9306 h h1 _x1 t _x6 h0)
  have h8 : ¬ p 3 5 := fun t => c2416 h h3 _x12 h4 h5 t _x22
  have h9 : ¬ p 1 4 := fun t => c946 h h2 h6 h4 _x12 t h7
  exact c1079 h _x3 _x1 h9 h1 _x26 h8
theorem c9901 (_x6 : ¬ p 0 6) (_x3 : ¬ p 0 3) (_x26 : ¬ p 5 6) (_x12 : p 1 6) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 1 5 := fun t => c9899 h t _x3 _x26 _x12 _x19 _x22
  have h1 : ¬ p 4 6 := fun t => c9896 h t _x19 _x22
  have h2 : p 0 7 := Classical.byContradiction (fun t => c9887 h t _x19 _x22)
  have h3 : p 1 7 := Classical.byContradiction (fun t => c9861 h t _x19 _x22)
  have h4 : p 2 6 := Classical.byContradiction (fun t => c9736 h t _x19 _x22)
  have h5 : p 0 1 := Classical.byContradiction (fun t => c9900 h t _x6 _x3 _x26 _x12 _x19 _x22)
  have h6 : ¬ p 2 3 := fun t => c610 h h2 h5 _x12 h4 t _x22
  have h7 : p 0 5 := Classical.byContradiction (fun t => c9067 h h1 _x26 _x3 t h6)
  have h8 : p 4 5 := Classical.byContradiction (fun t => c9071 h _x26 h6 _x3 t _x6)
  have h9 : p 1 3 := Classical.byContradiction (fun t => c9087 h h6 t _x26 h0 h1)
  exact c1296 h h2 h7 h8 _x19 h9 h3
theorem c9902 (_x3 : ¬ p 0 3) (_x26 : ¬ p 5 6) (_x12 : p 1 6) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 4 6 := fun t => c9896 h t _x19 _x22
  have h1 : p 0 7 := Classical.byContradiction (fun t => c9887 h t _x19 _x22)
  have h2 : p 1 7 := Classical.byContradiction (fun t => c9861 h t _x19 _x22)
  have h3 : p 2 6 := Classical.byContradiction (fun t => c9736 h t _x19 _x22)
  have h4 : ¬ p 1 5 := fun t => c9899 h t _x3 _x26 _x12 _x19 _x22
  have h5 : p 0 6 := Classical.byContradiction (fun t => c9901 h t _x3 _x26 _x12 _x19 _x22)
  have h6 : ¬ p 1 4 := fun t => c1360 h h1 h5 _x12 t _x19 _x22
  have h7 : ¬ p 0 4 := fun t => c1348 h h5 t _x19 _x22 h2 _x12
  have h8 : p 3 6 := Classical.byContradiction (fun t => c1139 h h7 _x3 t _x26 h4 h6)
  have h9 : p 1 3 := Classical.byContradiction (fun t => c1111 h h7 _x3 t h4 _x26 h0)
  have h10 : ¬ p 0 2 := fun t => c638 h h1 t h3 h8 h9 h2
  have h11 : ¬ p 1 2 := fun t => c666 h h1 h5 h3 t h9 _x22
  exact c727 h h7 h10 h11 h4 _x26 h0
theorem c9903 (_x11 : ¬ p 1 5) (_x26 : ¬ p 5 6) (_x12 : p 1 6) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : p 0 7 := Classical.byContradiction (fun t => c9887 h t _x19 _x22)
  have h1 : p 1 7 := Classical.byContradiction (fun t => c9861 h t _x19 _x22)
  have h2 : p 2 6 := Classical.byContradiction (fun t => c9736 h t _x19 _x22)
  have h3 : p 0 3 := Classical.byContradiction (fun t => c9902 h t _x26 _x12 _x19 _x22)
  have h4 : ¬ p 2 3 := fun t => c650 h h0 h3 t h2 _x12 h1
  have h5 : ¬ p 0 2 := fun t => c5541 h h3 t
  have h6 : ¬ p 4 6 := fun t => c9896 h t _x19 _x22
  have h7 : p 0 1 := Classical.byContradiction (fun t => c9098 h h6 t _x11 h5 _x26)
  have h8 : p 1 3 := Classical.byContradiction (fun t => c9087 h h4 t _x26 _x11 h6)
  have h9 : ¬ p 2 7 := fun t => c612 h h3 h7 _x12 h2 t _x22
  have h10 : p 0 4 := Classical.byContradiction (fun t => c9012 h h6 _x26 t h5 h9)
  have h11 : ¬ p 0 6 := fun t => c1348 h t h10 _x19 _x22 h1 _x12
  have h12 : ¬ p 3 6 := fun t => c1346 h h0 h10 _x19 t _x12 h1
  have h13 : p 4 7 := Classical.byContradiction (fun t => c9054 h _x26 h5 t h11)
  have h14 : p 0 5 := Classical.byContradiction (fun t => c9096 h h6 h9 h11 t)
  have h15 : p 3 5 := Classical.byContradiction (fun t => c8984 h t h9 h12 h6)
  exact c1282 h h14 h10 h13 h1 h8 h15
theorem c9904 (_x6 : ¬ p 0 6) (_x26 : ¬ p 5 6) (_x12 : p 1 6) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : p 1 7 := Classical.byContradiction (fun t => c9861 h t _x19 _x22)
  have h1 : p 0 3 := Classical.byContradiction (fun t => c9902 h t _x26 _x12 _x19 _x22)
  have h2 : p 0 7 := Classical.byContradiction (fun t => c9887 h t _x19 _x22)
  have h3 : p 1 5 := Classical.byContradiction (fun t => c9903 h t _x26 _x12 _x19 _x22)
  have h4 : ¬ p 4 5 := fun t => c1242 h h2 h1 _x19 t h3 h0
  have h5 : p 2 6 := Classical.byContradiction (fun t => c9736 h t _x19 _x22)
  have h6 : ¬ p 2 3 := fun t => c650 h h2 h1 t h5 _x12 h0
  have h7 : ¬ p 0 2 := fun t => c5541 h h1 t
  have h8 : ¬ p 4 6 := fun t => c9896 h t _x19 _x22
  have h9 : p 2 7 := Classical.byContradiction (fun t => c9011 h h8 t h4 _x6 h7)
  have h10 : p 3 5 := Classical.byContradiction (fun t => c1517 h _x6 h7 h6 t h4 h8)
  exact c2404 h _x12 h3 h10 _x22 h9 h5
theorem c9905 (_x26 : ¬ p 5 6) (_x12 : p 1 6) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 4 6 := fun t => c9896 h t _x19 _x22
  have h1 : p 0 7 := Classical.byContradiction (fun t => c9887 h t _x19 _x22)
  have h2 : p 1 7 := Classical.byContradiction (fun t => c9861 h t _x19 _x22)
  have h3 : p 2 6 := Classical.byContradiction (fun t => c9736 h t _x19 _x22)
  have h4 : p 0 3 := Classical.byContradiction (fun t => c9902 h t _x26 _x12 _x19 _x22)
  have h5 : ¬ p 2 3 := fun t => c650 h h1 h4 t h3 _x12 h2
  have h6 : p 1 5 := Classical.byContradiction (fun t => c9903 h t _x26 _x12 _x19 _x22)
  have h7 : p 0 6 := Classical.byContradiction (fun t => c9904 h t _x26 _x12 _x19 _x22)
  have h8 : ¬ p 1 4 := fun t => c1360 h h1 h7 _x12 t _x19 _x22
  have h9 : ¬ p 1 2 := fun t => c658 h h7 h4 _x22 h2 t h3
  have h10 : ¬ p 3 5 := fun t => c1432 h h1 h7 _x12 h6 t _x22
  exact c2047 h h8 h9 h5 h10 _x26 h0
theorem c9906 (_x6 : p 0 6) (_x11 : p 1 5) (_x12 : p 1 6) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : p 2 6 := Classical.byContradiction (fun t => c9736 h t _x19 _x22)
  have h1 : p 0 7 := Classical.byContradiction (fun t => c9887 h t _x19 _x22)
  have h2 : p 5 6 := Classical.byContradiction (fun t => c9905 h t _x12 _x19 _x22)
  have h3 : p 1 7 := Classical.byContradiction (fun t => c9861 h t _x19 _x22)
  have h4 : ¬ p 0 2 := fun t => c1022 h h1 t h0 h2 _x11 h3
  have h5 : ¬ p 1 4 := fun t => c1360 h h1 _x6 _x12 t _x19 _x22
  have h6 : ¬ p 1 3 := fun t => c1438 h h1 _x6 h2 _x11 t _x22
  have h7 : ¬ p 0 4 := fun t => c1348 h _x6 t _x19 _x22 h3 _x12
  have h8 : ¬ p 3 5 := fun t => c1432 h h1 _x6 _x12 _x11 t _x22
  have h9 : ¬ p 2 5 := fun t => c1052 h h1 _x6 h0 t _x11 h3
  exact c81 h h7 h4 h9 h8 h6 h5
theorem c9907 (_x11 : p 1 5) (_x12 : p 1 6) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : p 1 7 := Classical.byContradiction (fun t => c9861 h t _x19 _x22)
  have h1 : p 5 6 := Classical.byContradiction (fun t => c9905 h t _x12 _x19 _x22)
  have h2 : ¬ p 4 5 := fun t => c2568 h h0 _x12 h1 t _x19 _x22
  have h3 : ¬ p 4 6 := fun t => c9896 h t _x19 _x22
  have h4 : p 0 7 := Classical.byContradiction (fun t => c9887 h t _x19 _x22)
  have h5 : p 2 6 := Classical.byContradiction (fun t => c9736 h t _x19 _x22)
  have h6 : ¬ p 0 2 := fun t => c1022 h h4 t h5 h1 _x11 h0
  have h7 : ¬ p 2 3 := fun t => c2406 h h0 _x11 h1 h5 t _x22
  have h8 : ¬ p 0 6 := fun t => c9906 h t _x11 _x12 _x19 _x22
  have h9 : p 2 7 := Classical.byContradiction (fun t => c9011 h h3 t h2 h8 h6)
  have h10 : p 3 5 := Classical.byContradiction (fun t => c1517 h h8 h6 h7 t h2 h3)
  exact c2404 h _x12 _x11 h10 _x22 h9 h5
theorem c9908 (_x20 : p 3 5) (_x6 : ¬ p 0 6) (_x12 : p 1 6) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 1 5 := fun t => c9907 h t _x12 _x19 _x22
  have h1 : p 1 7 := Classical.byContradiction (fun t => c9861 h t _x19 _x22)
  have h2 : p 5 6 := Classical.byContradiction (fun t => c9905 h t _x12 _x19 _x22)
  have h3 : ¬ p 4 5 := fun t => c2568 h h1 _x12 h2 t _x19 _x22
  have h4 : ¬ p 4 6 := fun t => c9896 h t _x19 _x22
  have h5 : p 0 7 := Classical.byContradiction (fun t => c9887 h t _x19 _x22)
  have h6 : p 2 6 := Classical.byContradiction (fun t => c9736 h t _x19 _x22)
  have h7 : ¬ p 0 2 := fun t => c1838 h h5 t h6 h2 _x20 _x22
  have h8 : ¬ p 1 2 := fun t => c2366 h h1 t h6 h2 _x20 _x22
  exact c725 h _x6 h7 h8 h0 h3 h4
theorem c9909 (_x2 : ¬ p 0 2) (_x6 : ¬ p 0 6) (_x12 : p 1 6) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 3 5 := fun t => c9908 h t _x6 _x12 _x19 _x22
  have h1 : ¬ p 1 5 := fun t => c9907 h t _x12 _x19 _x22
  have h2 : p 1 7 := Classical.byContradiction (fun t => c9861 h t _x19 _x22)
  have h3 : p 5 6 := Classical.byContradiction (fun t => c9905 h t _x12 _x19 _x22)
  have h4 : ¬ p 4 5 := fun t => c2568 h h2 _x12 h3 t _x19 _x22
  have h5 : ¬ p 4 6 := fun t => c9896 h t _x19 _x22
  have h6 : p 2 6 := Classical.byContradiction (fun t => c9736 h t _x19 _x22)
  have h7 : p 2 7 := Classical.byContradiction (fun t => c9011 h h5 t h4 _x6 _x2)
  have h8 : p 2 3 := Classical.byContradiction (fun t => c1517 h _x6 _x2 t h0 h4 h5)
  have h9 : ¬ p 1 4 := fun t => c2332 h _x12 t _x19 _x22 h7 h6
  have h10 : ¬ p 2 5 := fun t => c2422 h h2 _x12 h3 t h8 _x22
  exact c741 h _x6 _x2 h10 h1 h9 h5
theorem c9910 (_x6 : ¬ p 0 6) (_x12 : p 1 6) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 1 5 := fun t => c9907 h t _x12 _x19 _x22
  have h1 : p 1 7 := Classical.byContradiction (fun t => c9861 h t _x19 _x22)
  have h2 : p 5 6 := Classical.byContradiction (fun t => c9905 h t _x12 _x19 _x22)
  have h3 : ¬ p 4 5 := fun t => c2568 h h1 _x12 h2 t _x19 _x22
  have h4 : ¬ p 4 6 := fun t => c9896 h t _x19 _x22
  have h5 : p 0 7 := Classical.byContradiction (fun t => c9887 h t _x19 _x22)
  have h6 : p 2 6 := Classical.byContradiction (fun t => c9736 h t _x19 _x22)
  have h7 : p 0 2 := Classical.byContradiction (fun t => c9909 h t _x6 _x12 _x19 _x22)
  have h8 : ¬ p 0 3 := fun t => c5541 h t h7
  have h9 : ¬ p 1 3 := fun t => c634 h h5 h7 h6 _x12 t _x22
  exact c1109 h _x6 h8 h9 h0 h3 h4
theorem c9911 (_x2 : p 0 2) (_x12 : p 1 6) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : p 1 7 := Classical.byContradiction (fun t => c9861 h t _x19 _x22)
  have h1 : p 0 6 := Classical.byContradiction (fun t => c9910 h t _x12 _x19 _x22)
  have h2 : ¬ p 0 4 := fun t => c1348 h h1 t _x19 _x22 h0 _x12
  have h3 : p 0 7 := Classical.byContradiction (fun t => c9887 h t _x19 _x22)
  have h4 : ¬ p 1 4 := fun t => c1360 h h3 h1 _x12 t _x19 _x22
  have h5 : ¬ p 1 5 := fun t => c9907 h t _x12 _x19 _x22
  have h6 : p 5 6 := Classical.byContradiction (fun t => c9905 h t _x12 _x19 _x22)
  have h7 : ¬ p 0 3 := fun t => c5541 h t _x2
  have h8 : ¬ p 2 5 := fun t => c1014 h h3 _x2 t h6 _x12 h0
  have h9 : ¬ p 2 3 := fun t => c632 h h1 _x2 t _x22 h0 _x12
  exact c99 h h2 h7 h9 h8 h5 h4
theorem c9912 (_x3 : ¬ p 0 3) (_x2 : ¬ p 0 2) (_x10 : ¬ p 1 4) (_x6 : p 0 6) (_x11 : ¬ p 1 5) (_x23 : ¬ p 4 5) (_x26 : p 5 6) (_x7 : p 0 7) (_x13 : p 1 7) : False := by
  have h0 : p 3 5 := Classical.byContradiction (fun t => c9396 h t _x2 _x10 _x11 _x3)
  have h1 : p 1 3 := Classical.byContradiction (fun t => c9019 h t _x3 _x11 _x2 _x23)
  exact c1440 h _x7 _x6 _x26 h0 h1 _x13
theorem c9913 (_x12 : p 1 6) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : p 0 7 := Classical.byContradiction (fun t => c9887 h t _x19 _x22)
  have h1 : p 1 7 := Classical.byContradiction (fun t => c9861 h t _x19 _x22)
  have h2 : p 2 6 := Classical.byContradiction (fun t => c9736 h t _x19 _x22)
  have h3 : p 5 6 := Classical.byContradiction (fun t => c9905 h t _x12 _x19 _x22)
  have h4 : ¬ p 4 5 := fun t => c2568 h h1 _x12 h3 t _x19 _x22
  have h5 : ¬ p 1 5 := fun t => c9907 h t _x12 _x19 _x22
  have h6 : p 0 6 := Classical.byContradiction (fun t => c9910 h t _x12 _x19 _x22)
  have h7 : ¬ p 1 4 := fun t => c1360 h h0 h6 _x12 t _x19 _x22
  have h8 : ¬ p 0 4 := fun t => c1348 h h6 t _x19 _x22 h1 _x12
  have h9 : ¬ p 0 2 := fun t => c9911 h t _x12 _x19 _x22
  have h10 : p 2 7 := Classical.byContradiction (fun t => c9128 h h8 t h9 h7 h5)
  have h11 : p 0 3 := Classical.byContradiction (fun t => c9912 h t h9 h7 h6 h5 h4 h3 h0 h1)
  have h12 : ¬ p 3 5 := fun t => c1398 h h0 h11 t h3 _x12 h1
  have h13 : ¬ p 2 3 := fun t => c650 h h0 h11 t h2 _x12 h1
  have h14 : ¬ p 0 1 := fun t => c612 h h11 t _x12 h2 h10 _x22
  exact c35 h h9 h14 h7 h4 h12 h13
theorem c9914 (_x2 : ¬ p 0 2) (_x6 : p 0 6) (_x11 : ¬ p 1 5) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : p 2 6 := Classical.byContradiction (fun t => c9736 h t _x19 _x22)
  have h1 : ¬ p 4 6 := fun t => c9896 h t _x19 _x22
  have h2 : ¬ p 1 6 := fun t => c9913 h t _x19 _x22
  have h3 : p 2 7 := Classical.byContradiction (fun t => c9099 h h1 t h2 _x11)
  have h4 : ¬ p 0 4 := fun t => c1804 h _x6 t _x19 _x22 h3 h0
  have h5 : p 0 7 := Classical.byContradiction (fun t => c9887 h t _x19 _x22)
  have h6 : p 1 7 := Classical.byContradiction (fun t => c9861 h t _x19 _x22)
  have h7 : p 0 5 := Classical.byContradiction (fun t => c9320 h h1 _x2 t h2 _x11)
  have h8 : p 2 5 := Classical.byContradiction (fun t => c743 h h4 _x2 t _x11 h2 h1)
  have h9 : ¬ p 3 5 := fun t => c1876 h _x6 h7 t _x22 h3 h0
  have h10 : ¬ p 3 6 := fun t => c1870 h h5 h7 h8 h0 t _x22
  have h11 : p 0 3 := Classical.byContradiction (fun t => c1127 h h4 t h9 _x11 h2 h1)
  have h12 : p 1 2 := Classical.byContradiction (fun t => c9327 h t h10 _x11 h1 h9)
  exact c658 h _x6 h11 _x22 h6 h12 h0
theorem c9915 (_x6 : p 0 6) (_x11 : ¬ p 1 5) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 4 6 := fun t => c9896 h t _x19 _x22
  have h1 : ¬ p 1 6 := fun t => c9913 h t _x19 _x22
  have h2 : p 2 7 := Classical.byContradiction (fun t => c9099 h h0 t h1 _x11)
  have h3 : p 0 7 := Classical.byContradiction (fun t => c9887 h t _x19 _x22)
  have h4 : p 1 7 := Classical.byContradiction (fun t => c9861 h t _x19 _x22)
  have h5 : p 2 6 := Classical.byContradiction (fun t => c9736 h t _x19 _x22)
  have h6 : ¬ p 0 4 := fun t => c1804 h _x6 t _x19 _x22 h2 h5
  have h7 : p 0 2 := Classical.byContradiction (fun t => c9914 h t _x6 _x11 _x19 _x22)
  have h8 : ¬ p 0 3 := fun t => c5541 h t h7
  have h9 : p 3 5 := Classical.byContradiction (fun t => c1127 h h6 h8 t _x11 h1 h0)
  have h10 : ¬ p 5 6 := fun t => c1838 h h3 h7 h5 t h9 _x22
  have h11 : ¬ p 2 5 := fun t => c1888 h h3 _x6 h5 t h9 _x22
  have h12 : p 1 3 := Classical.byContradiction (fun t => c1111 h h6 h8 t _x11 h10 h0)
  have h13 : p 3 6 := Classical.byContradiction (fun t => c9136 h h6 h10 h8 t h11)
  exact c638 h h3 h7 h5 h13 h12 h4
theorem c9916 (_x4 : ¬ p 0 4) (_x20 : p 3 5) (_x2 : p 0 2) (_x6 : ¬ p 0 6) (_x11 : ¬ p 1 5) (_x12 : ¬ p 1 6) (_x7 : p 0 7) (_x19 : p 3 4) : False := by
  have h0 : p 4 7 := Classical.byContradiction (fun t => c9264 h _x4 _x12 _x11 t _x6)
  have h1 : p 2 5 := Classical.byContradiction (fun t => c9280 h _x4 t _x11 _x6 _x12)
  exact c1658 h _x7 _x2 h1 _x20 _x19 h0
theorem c9917 (_x20 : p 3 5) (_x2 : p 0 2) (_x11 : ¬ p 1 5) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 0 3 := fun t => c5541 h t _x2
  have h1 : ¬ p 0 6 := fun t => c9915 h t _x11 _x19 _x22
  have h2 : ¬ p 4 6 := fun t => c9896 h t _x19 _x22
  have h3 : ¬ p 1 6 := fun t => c9913 h t _x19 _x22
  have h4 : p 2 7 := Classical.byContradiction (fun t => c9099 h h2 t h3 _x11)
  have h5 : p 0 7 := Classical.byContradiction (fun t => c9887 h t _x19 _x22)
  have h6 : p 1 7 := Classical.byContradiction (fun t => c9861 h t _x19 _x22)
  have h7 : p 2 6 := Classical.byContradiction (fun t => c9736 h t _x19 _x22)
  have h8 : ¬ p 5 6 := fun t => c1838 h h5 _x2 h7 t _x20 _x22
  have h9 : p 0 4 := Classical.byContradiction (fun t => c9916 h t _x20 _x2 h1 _x11 h3 h5 _x19)
  have h10 : ¬ p 2 5 := fun t => c1730 h h5 h9 _x19 _x20 t h4
  have h11 : ¬ p 1 2 := fun t => c298 h h9 _x2 t h6 _x22 _x19
  have h12 : ¬ p 1 3 := fun t => c318 h h9 _x2 h4 h6 t _x19
  exact c445 h h1 h0 h12 h11 h10 h8
theorem c9918 (_x2 : p 0 2) (_x11 : ¬ p 1 5) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 0 6 := fun t => c9915 h t _x11 _x19 _x22
  have h1 : ¬ p 1 6 := fun t => c9913 h t _x19 _x22
  have h2 : ¬ p 4 6 := fun t => c9896 h t _x19 _x22
  have h3 : p 0 7 := Classical.byContradiction (fun t => c9887 h t _x19 _x22)
  have h4 : p 1 7 := Classical.byContradiction (fun t => c9861 h t _x19 _x22)
  have h5 : ¬ p 0 3 := fun t => c5541 h t _x2
  have h6 : ¬ p 3 5 := fun t => c9917 h t _x2 _x11 _x19 _x22
  have h7 : p 2 3 := Classical.byContradiction (fun t => c9389 h t h1 _x11 h2 h6)
  have h8 : p 1 4 := Classical.byContradiction (fun t => c1125 h h0 h5 h6 _x11 t h2)
  exact c306 h h3 _x2 h7 _x19 h8 h4
theorem c9919 (_x11 : ¬ p 1 5) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 1 6 := fun t => c9913 h t _x19 _x22
  have h1 : ¬ p 4 6 := fun t => c9896 h t _x19 _x22
  have h2 : p 1 7 := Classical.byContradiction (fun t => c9861 h t _x19 _x22)
  have h3 : p 2 6 := Classical.byContradiction (fun t => c9736 h t _x19 _x22)
  have h4 : p 2 7 := Classical.byContradiction (fun t => c9099 h h1 t h0 _x11)
  have h5 : ¬ p 0 6 := fun t => c9915 h t _x11 _x19 _x22
  have h6 : ¬ p 0 2 := fun t => c9918 h t _x11 _x19 _x22
  have h7 : p 0 5 := Classical.byContradiction (fun t => c9320 h h1 h6 t h0 _x11)
  have h8 : p 4 5 := Classical.byContradiction (fun t => c9018 h t h6 _x11 h5 h0)
  have h9 : ¬ p 5 6 := fun t => c2640 h h4 h3 t h8 _x19 _x22
  have h10 : ¬ p 0 1 := fun t => c1214 h h7 t h2 _x22 _x19 h8
  exact c9098 h h1 h10 _x11 h6 h9
theorem c9920 (_x5 : p 0 5) (_x25 : p 4 7) (_x26 : ¬ p 5 6) (_x18 : p 2 7) (_x2 : ¬ p 0 2) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : p 1 5 := Classical.byContradiction (fun t => c9919 h t _x19 _x22)
  have h1 : ¬ p 1 6 := fun t => c9913 h t _x19 _x22
  have h2 : p 0 7 := Classical.byContradiction (fun t => c9887 h t _x19 _x22)
  have h3 : p 1 7 := Classical.byContradiction (fun t => c9861 h t _x19 _x22)
  have h4 : p 2 6 := Classical.byContradiction (fun t => c9736 h t _x19 _x22)
  have h5 : ¬ p 1 4 := fun t => c1288 h h2 _x5 h0 t _x19 _x22
  have h6 : ¬ p 0 3 := fun t => c1244 h _x5 t _x19 _x25 h3 h0
  have h7 : ¬ p 0 4 := fun t => c1276 h _x5 t _x19 _x22 h3 h0
  have h8 : p 3 6 := Classical.byContradiction (fun t => c9124 h t h6 h1 _x2 h5)
  exact c9532 h h7 _x26 h5 h8 _x18 h4 h6 _x5 h1
theorem c9921 (_x26 : ¬ p 5 6) (_x18 : p 2 7) (_x2 : ¬ p 0 2) (_x6 : ¬ p 0 6) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : p 1 5 := Classical.byContradiction (fun t => c9919 h t _x19 _x22)
  have h1 : ¬ p 1 6 := fun t => c9913 h t _x19 _x22
  have h2 : ¬ p 4 6 := fun t => c9896 h t _x19 _x22
  have h3 : p 0 7 := Classical.byContradiction (fun t => c9887 h t _x19 _x22)
  have h4 : p 1 7 := Classical.byContradiction (fun t => c9861 h t _x19 _x22)
  have h5 : p 2 6 := Classical.byContradiction (fun t => c9736 h t _x19 _x22)
  have h6 : p 4 7 := Classical.byContradiction (fun t => c9054 h _x26 _x2 t _x6)
  have h7 : ¬ p 0 5 := fun t => c9920 h t h6 _x26 _x18 _x2 _x19 _x22
  have h8 : p 1 4 := Classical.byContradiction (fun t => c9042 h _x26 _x2 t h1 h7)
  have h9 : ¬ p 3 6 := fun t => c2330 h h4 h8 _x19 t h5 _x18
  exact c9673 h h2 h8 h9 h3 h7 h6 _x6 h0 _x19 _x22
theorem c9922 (_x18 : p 2 7) (_x2 : ¬ p 0 2) (_x6 : ¬ p 0 6) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : p 1 5 := Classical.byContradiction (fun t => c9919 h t _x19 _x22)
  have h1 : ¬ p 4 6 := fun t => c9896 h t _x19 _x22
  have h2 : p 0 7 := Classical.byContradiction (fun t => c9887 h t _x19 _x22)
  have h3 : p 1 7 := Classical.byContradiction (fun t => c9861 h t _x19 _x22)
  have h4 : p 2 6 := Classical.byContradiction (fun t => c9736 h t _x19 _x22)
  have h5 : p 5 6 := Classical.byContradiction (fun t => c9921 h t _x18 _x2 _x6 _x19 _x22)
  have h6 : ¬ p 2 3 := fun t => c2406 h h3 h0 h5 h4 t _x22
  have h7 : ¬ p 0 1 := fun t => c990 h h2 t h0 h5 h4 _x18
  have h8 : ¬ p 1 3 := fun t => c2394 h h0 t _x22 _x18 h4 h5
  exact c9285 h h6 h1 _x6 h8 h7
theorem c9923 (_x2 : ¬ p 0 2) (_x6 : ¬ p 0 6) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : p 1 5 := Classical.byContradiction (fun t => c9919 h t _x19 _x22)
  have h1 : ¬ p 1 6 := fun t => c9913 h t _x19 _x22
  have h2 : ¬ p 4 6 := fun t => c9896 h t _x19 _x22
  have h3 : p 0 7 := Classical.byContradiction (fun t => c9887 h t _x19 _x22)
  have h4 : p 1 7 := Classical.byContradiction (fun t => c9861 h t _x19 _x22)
  have h5 : ¬ p 2 7 := fun t => c9922 h t _x2 _x6 _x19 _x22
  have h6 : p 4 5 := Classical.byContradiction (fun t => c9011 h h2 h5 t _x6 _x2)
  have h7 : p 0 5 := Classical.byContradiction (fun t => c9096 h h2 h5 _x6 t)
  have h8 : ¬ p 0 3 := fun t => c1242 h h3 t _x19 h6 h0 h4
  have h9 : ¬ p 1 3 := fun t => c1296 h h3 h7 h6 _x19 t h4
  exact c9022 h h2 h9 _x2 h1 h8
theorem c9924 (_x18 : ¬ p 2 7) (_x6 : ¬ p 0 6) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : p 2 6 := Classical.byContradiction (fun t => c9736 h t _x19 _x22)
  have h1 : p 0 7 := Classical.byContradiction (fun t => c9887 h t _x19 _x22)
  have h2 : p 1 5 := Classical.byContradiction (fun t => c9919 h t _x19 _x22)
  have h3 : p 1 7 := Classical.byContradiction (fun t => c9861 h t _x19 _x22)
  have h4 : p 0 2 := Classical.byContradiction (fun t => c9923 h t _x6 _x19 _x22)
  have h5 : ¬ p 5 6 := fun t => c1022 h h1 h4 h0 t h2 h3
  have h6 : ¬ p 1 6 := fun t => c9913 h t _x19 _x22
  have h7 : ¬ p 4 6 := fun t => c9896 h t _x19 _x22
  have h8 : p 0 5 := Classical.byContradiction (fun t => c9096 h h7 _x18 _x6 t)
  have h9 : p 1 4 := Classical.byContradiction (fun t => c9086 h h5 _x18 h6 t)
  exact c1288 h h1 h8 h2 h9 _x19 _x22
theorem c9925 (_x5 : p 0 5) (_x6 : ¬ p 0 6) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : p 0 2 := Classical.byContradiction (fun t => c9923 h t _x6 _x19 _x22)
  have h1 : ¬ p 0 3 := fun t => c5541 h t h0
  have h2 : p 1 5 := Classical.byContradiction (fun t => c9919 h t _x19 _x22)
  have h3 : ¬ p 1 6 := fun t => c9913 h t _x19 _x22
  have h4 : p 0 7 := Classical.byContradiction (fun t => c9887 h t _x19 _x22)
  have h5 : p 1 7 := Classical.byContradiction (fun t => c9861 h t _x19 _x22)
  have h6 : ¬ p 1 4 := fun t => c1288 h h4 _x5 h2 t _x19 _x22
  have h7 : ¬ p 2 3 := fun t => c548 h _x5 h0 t _x22 h5 h2
  exact c9114 h h7 h1 _x6 h6 h3
theorem c9926 (_x6 : ¬ p 0 6) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : p 1 5 := Classical.byContradiction (fun t => c9919 h t _x19 _x22)
  have h1 : ¬ p 1 6 := fun t => c9913 h t _x19 _x22
  have h2 : ¬ p 4 6 := fun t => c9896 h t _x19 _x22
  have h3 : p 0 7 := Classical.byContradiction (fun t => c9887 h t _x19 _x22)
  have h4 : p 1 7 := Classical.byContradiction (fun t => c9861 h t _x19 _x22)
  have h5 : p 2 6 := Classical.byContradiction (fun t => c9736 h t _x19 _x22)
  have h6 : p 0 2 := Classical.byContradiction (fun t => c9923 h t _x6 _x19 _x22)
  have h7 : ¬ p 0 3 := fun t => c5541 h t h6
  have h8 : ¬ p 5 6 := fun t => c1022 h h3 h6 h5 t h0 h4
  have h9 : p 2 7 := Classical.byContradiction (fun t => c9924 h t _x6 _x19 _x22)
  have h10 : ¬ p 0 5 := fun t => c9925 h t _x6 _x19 _x22
  have h11 : p 2 3 := Classical.byContradiction (fun t => c9067 h h2 h8 h7 h10 t)
  have h12 : ¬ p 4 5 := fun t => c2280 h h4 h0 t _x19 h11 h9
  have h13 : ¬ p 1 4 := fun t => c306 h h3 h6 h11 _x19 t h4
  have h14 : ¬ p 3 5 := fun t => c546 h h3 h6 h11 t h0 h4
  exact c1129 h _x6 h7 h14 h12 h13 h1
theorem c9927 (_x1 : p 0 1) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : p 0 7 := Classical.byContradiction (fun t => c9887 h t _x19 _x22)
  have h1 : p 1 7 := Classical.byContradiction (fun t => c9861 h t _x19 _x22)
  have h2 : p 2 6 := Classical.byContradiction (fun t => c9736 h t _x19 _x22)
  have h3 : p 1 5 := Classical.byContradiction (fun t => c9919 h t _x19 _x22)
  have h4 : p 0 6 := Classical.byContradiction (fun t => c9926 h t _x19 _x22)
  have h5 : ¬ p 2 5 := fun t => c1052 h h0 h4 h2 t h3 h1
  have h6 : ¬ p 1 6 := fun t => c9913 h t _x19 _x22
  have h7 : ¬ p 4 6 := fun t => c9896 h t _x19 _x22
  have h8 : ¬ p 2 3 := fun t => c622 h h4 _x1 h1 _x22 t h2
  have h9 : ¬ p 4 5 := fun t => c1206 h h0 _x1 h3 t _x19 _x22
  have h10 : p 1 3 := Classical.byContradiction (fun t => c2093 h h6 t h8 h5 h9 h7)
  have h11 : ¬ p 1 2 := fun t => c666 h h0 h4 h2 t h10 _x22
  have h12 : ¬ p 2 7 := fun t => c608 h h4 _x1 h10 _x22 t h2
  exact c9346 h h12 h11 h9 h6 h7
theorem c9928 (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : p 2 6 := Classical.byContradiction (fun t => c9736 h t _x19 _x22)
  have h1 : p 1 7 := Classical.byContradiction (fun t => c9861 h t _x19 _x22)
  have h2 : p 0 7 := Classical.byContradiction (fun t => c9887 h t _x19 _x22)
  have h3 : ¬ p 4 6 := fun t => c9896 h t _x19 _x22
  have h4 : ¬ p 1 6 := fun t => c9913 h t _x19 _x22
  have h5 : p 1 5 := Classical.byContradiction (fun t => c9919 h t _x19 _x22)
  have h6 : p 0 6 := Classical.byContradiction (fun t => c9926 h t _x19 _x22)
  have h7 : ¬ p 2 5 := fun t => c1052 h h2 h6 h0 t h5 h1
  have h8 : ¬ p 0 1 := fun t => c9927 h t _x19 _x22
  have h9 : p 0 5 := Classical.byContradiction (fun t => c9028 h h8 h4 h3 t h7)
  have h10 : ¬ p 0 4 := fun t => c1276 h h9 t _x19 _x22 h1 h5
  have h11 : ¬ p 3 6 := fun t => c1416 h h6 h9 h5 h1 _x22 t
  have h12 : p 5 6 := Classical.byContradiction (fun t => c9177 h h10 t h4 h7 h8)
  have h13 : p 2 3 := Classical.byContradiction (fun t => c9153 h h10 h8 h4 t h11)
  exact c2406 h h1 h5 h12 h0 h13 _x22
theorem c9929 (_x14 : p 2 3) (_x13 : p 1 7) (_x5 : p 0 5) (_x12 : ¬ p 1 6) (_x7 : p 0 7) (_x6 : p 0 6) (_x11 : p 1 5) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 3 6 := fun t => c1416 h _x6 _x5 _x11 _x13 _x22 t
  have h1 : ¬ p 3 4 := fun t => c9928 h t _x22
  have h2 : ¬ p 0 2 := fun t => c548 h _x5 t _x14 _x22 _x13 _x11
  have h3 : ¬ p 1 2 := fun t => c590 h _x7 _x5 _x11 t _x14 _x22
  have h4 : p 0 1 := Classical.byContradiction (fun t => c9227 h t h1 h2 _x12 h0)
  have h5 : p 0 4 := Classical.byContradiction (fun t => c177 h t h2 h3 _x12 h0 h1)
  have h6 : ¬ p 2 6 := fun t => c622 h _x6 h4 _x13 _x22 _x14 t
  have h7 : ¬ p 2 5 := fun t => c522 h _x5 h4 _x13 _x22 _x14 t
  have h8 : p 4 7 := Classical.byContradiction (fun t => c8938 h h0 t h7 h1 h6)
  have h9 : ¬ p 4 6 := fun t => c1488 h _x6 _x5 _x11 _x13 h8 t
  have h10 : ¬ p 3 5 := fun t => c1204 h h5 h4 _x11 t _x22 h8
  exact c2065 h _x12 h3 h7 h10 h1 h9
theorem c9930 (_x4 : p 0 4) (_x25 : p 4 7) (_x16 : ¬ p 2 5) (_x13 : p 1 7) (_x5 : p 0 5) (_x12 : ¬ p 1 6) (_x6 : p 0 6) (_x11 : p 1 5) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 3 4 := fun t => c9928 h t _x22
  have h1 : ¬ p 5 6 := fun t => c1480 h _x6 _x4 _x25 _x13 _x11 t
  have h2 : ¬ p 1 3 := fun t => c1284 h _x5 _x4 _x25 _x22 t _x11
  exact c9188 h _x12 h0 h2 h1 _x16
theorem c9931 (_x16 : ¬ p 2 5) (_x17 : ¬ p 2 6) (_x24 : ¬ p 4 6) (_x13 : p 1 7) (_x5 : p 0 5) (_x12 : ¬ p 1 6) (_x7 : p 0 7) (_x6 : p 0 6) (_x11 : p 1 5) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 2 3 := fun t => c9929 h t _x13 _x5 _x12 _x7 _x6 _x11 _x22
  have h1 : ¬ p 3 6 := fun t => c1416 h _x6 _x5 _x11 _x13 _x22 t
  have h2 : ¬ p 3 4 := fun t => c9928 h t _x22
  have h3 : p 4 7 := Classical.byContradiction (fun t => c9158 h h0 _x24 _x16 t h1)
  have h4 : ¬ p 0 4 := fun t => c9930 h t h3 _x16 _x13 _x5 _x12 _x6 _x11 _x22
  have h5 : p 1 3 := Classical.byContradiction (fun t => c9614 h h2 h4 _x17 _x12 t)
  have h6 : p 5 6 := Classical.byContradiction (fun t => c9621 h t h2 h4 _x16 h1)
  exact c1438 h _x7 _x6 h6 _x11 h5 _x22
theorem c9932 (_x4 : ¬ p 0 4) (_x16 : p 2 5) (_x17 : ¬ p 2 6) (_x21 : ¬ p 3 6) (_x5 : p 0 5) (_x12 : ¬ p 1 6) (_x7 : p 0 7) (_x11 : p 1 5) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 3 4 := fun t => c9928 h t _x22
  have h1 : p 1 3 := Classical.byContradiction (fun t => c9614 h h0 _x4 _x17 _x12 t)
  have h2 : ¬ p 0 2 := fun t => c550 h _x7 t _x16 _x11 h1 _x22
  have h3 : ¬ p 1 2 := fun t => c594 h _x7 _x5 _x16 t h1 _x22
  exact c177 h _x4 h2 h3 _x12 _x21 h0
theorem c9933 (_x9 : p 1 3) (_x1 : p 0 1) (_x16 : p 2 5) (_x24 : ¬ p 4 6) (_x14 : ¬ p 2 3) (_x5 : p 0 5) (_x7 : p 0 7) (_x6 : p 0 6) (_x11 : p 1 5) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 3 4 := fun t => c9928 h t _x22
  have h1 : ¬ p 5 6 := fun t => c1438 h _x7 _x6 t _x11 _x9 _x22
  have h2 : ¬ p 2 7 := fun t => c502 h _x5 _x1 _x9 _x22 t _x16
  exact c8980 h _x14 h1 _x24 h0 h2
theorem c9934 (_x26 : ¬ p 5 6) (_x9 : ¬ p 1 3) (_x1 : p 0 1) (_x4 : p 0 4) (_x16 : p 2 5) (_x24 : ¬ p 4 6) (_x14 : ¬ p 2 3) (_x21 : ¬ p 3 6) (_x13 : p 1 7) (_x12 : ¬ p 1 6) (_x7 : p 0 7) (_x19 : ¬ p 3 4) : False := by
  have h0 : p 2 7 := Classical.byContradiction (fun t => c8980 h _x14 _x26 _x24 _x19 t)
  have h1 : ¬ p 1 2 := fun t => c9634 h _x9 _x26 _x7 _x4 t _x13 _x19 _x12 _x14
  have h2 : p 4 5 := Classical.byContradiction (fun t => c8911 h _x9 _x26 h1 t _x21)
  exact c832 h _x4 _x1 _x13 h0 _x16 h2
theorem c9935 (_x1 : p 0 1) (_x17 : ¬ p 2 6) (_x24 : ¬ p 4 6) (_x13 : p 1 7) (_x5 : p 0 5) (_x12 : ¬ p 1 6) (_x7 : p 0 7) (_x6 : p 0 6) (_x11 : p 1 5) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 3 6 := fun t => c1416 h _x6 _x5 _x11 _x13 _x22 t
  have h1 : p 2 5 := Classical.byContradiction (fun t => c9931 h t _x17 _x24 _x13 _x5 _x12 _x7 _x6 _x11 _x22)
  have h2 : p 0 4 := Classical.byContradiction (fun t => c9932 h t h1 _x17 h0 _x5 _x12 _x7 _x11 _x22)
  have h3 : ¬ p 2 3 := fun t => c9929 h t _x13 _x5 _x12 _x7 _x6 _x11 _x22
  have h4 : ¬ p 3 4 := fun t => c9928 h t _x22
  have h5 : ¬ p 1 3 := fun t => c9933 h t _x1 h1 _x24 h3 _x5 _x7 _x6 _x11 _x22
  have h6 : p 5 6 := Classical.byContradiction (fun t => c9934 h t h5 _x1 h2 h1 _x24 h3 h0 _x13 _x12 _x7 h4)
  have h7 : ¬ p 3 5 := fun t => c1386 h _x6 _x1 _x13 _x22 t h6
  have h8 : ¬ p 2 7 := fun t => c1002 h _x6 _x1 _x13 t h1 h6
  exact c8987 h h7 h8 _x17 h4 _x24
theorem c9936 (_x17 : ¬ p 2 6) (_x24 : ¬ p 4 6) (_x13 : p 1 7) (_x5 : p 0 5) (_x12 : ¬ p 1 6) (_x7 : p 0 7) (_x6 : p 0 6) (_x11 : p 1 5) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 3 6 := fun t => c1416 h _x6 _x5 _x11 _x13 _x22 t
  have h1 : ¬ p 3 4 := fun t => c9928 h t _x22
  have h2 : ¬ p 0 1 := fun t => c9935 h t _x17 _x24 _x13 _x5 _x12 _x7 _x6 _x11 _x22
  have h3 : p 0 2 := Classical.byContradiction (fun t => c9227 h h2 h1 t _x12 h0)
  have h4 : p 0 3 := Classical.byContradiction (fun t => c9342 h h1 _x12 t _x17 h2)
  exact c9541 h h4 h3
theorem c9937 (_x24 : ¬ p 4 6) (_x13 : p 1 7) (_x5 : p 0 5) (_x12 : ¬ p 1 6) (_x7 : p 0 7) (_x6 : p 0 6) (_x11 : p 1 5) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 2 3 := fun t => c9929 h t _x13 _x5 _x12 _x7 _x6 _x11 _x22
  have h1 : ¬ p 3 6 := fun t => c1416 h _x6 _x5 _x11 _x13 _x22 t
  have h2 : ¬ p 3 4 := fun t => c9928 h t _x22
  have h3 : p 2 6 := Classical.byContradiction (fun t => c9936 h t _x24 _x13 _x5 _x12 _x7 _x6 _x11 _x22)
  have h4 : ¬ p 2 5 := fun t => c1052 h _x7 _x6 h3 t _x11 _x13
  have h5 : ¬ p 2 7 := fun t => c1032 h _x6 _x5 _x11 _x13 t h3
  have h6 : p 4 7 := Classical.byContradiction (fun t => c9158 h h0 _x24 h4 t h1)
  have h7 : p 5 6 := Classical.byContradiction (fun t => c8982 h h2 h5 t h1)
  have h8 : p 4 5 := Classical.byContradiction (fun t => c8981 h _x24 h0 h5 t h1)
  have h9 : ¬ p 0 4 := fun t => c9930 h t h6 h4 _x13 _x5 _x12 _x6 _x11 _x22
  have h10 : ¬ p 0 1 := fun t => c1458 h _x6 t _x13 h6 h8 h7
  exact c9153 h h9 h10 _x12 h0 h1
theorem c9938 (_x13 : p 1 7) (_x5 : p 0 5) (_x12 : ¬ p 1 6) (_x7 : p 0 7) (_x6 : p 0 6) (_x11 : p 1 5) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 3 6 := fun t => c1416 h _x6 _x5 _x11 _x13 _x22 t
  have h1 : ¬ p 2 3 := fun t => c9929 h t _x13 _x5 _x12 _x7 _x6 _x11 _x22
  have h2 : p 4 6 := Classical.byContradiction (fun t => c9937 h t _x13 _x5 _x12 _x7 _x6 _x11 _x22)
  have h3 : ¬ p 4 7 := fun t => c1488 h _x6 _x5 _x11 _x13 t h2
  have h4 : p 5 6 := Classical.byContradiction (fun t => c9039 h h1 t h0 h3)
  have h5 : ¬ p 1 3 := fun t => c1438 h _x7 _x6 h4 _x11 t _x22
  have h6 : ¬ p 0 3 := fun t => c1408 h _x6 t _x22 _x13 _x11 h4
  have h7 : ¬ p 1 4 := fun t => c1496 h _x7 _x5 h4 h2 t _x13
  have h8 : ¬ p 0 4 := fun t => c1478 h _x7 t h2 h4 _x11 _x13
  have h9 : p 2 5 := Classical.byContradiction (fun t => c9174 h h1 t h3 h5 h7)
  have h10 : p 2 6 := Classical.byContradiction (fun t => c9100 h h8 h5 t _x12 h6)
  exact c1052 h _x7 _x6 h10 h9 _x11 _x13
theorem c9939 (_x21 : ¬ p 3 6) (_x17 : p 2 6) (_x24 : p 4 6) (_x13 : ¬ p 1 7) (_x5 : p 0 5) (_x12 : ¬ p 1 6) (_x7 : p 0 7) (_x19 : ¬ p 3 4) : False := by
  have h0 : p 2 7 := Classical.byContradiction (fun t => c9360 h _x13 _x21 t _x19 _x12)
  have h1 : p 4 5 := Classical.byContradiction (fun t => c9355 h _x13 t _x19 _x12 _x21)
  exact c1946 h _x7 _x5 h1 _x24 _x17 h0
theorem c9940 (_x17 : p 2 6) (_x24 : p 4 6) (_x5 : p 0 5) (_x12 : ¬ p 1 6) (_x7 : p 0 7) (_x6 : p 0 6) (_x11 : p 1 5) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 1 7 := fun t => c9938 h t _x5 _x12 _x7 _x6 _x11 _x22
  have h1 : ¬ p 3 4 := fun t => c9928 h t _x22
  have h2 : p 3 6 := Classical.byContradiction (fun t => c9939 h t _x17 _x24 h0 _x5 _x12 _x7 h1)
  have h3 : ¬ p 2 5 := fun t => c1870 h _x7 _x5 t _x17 h2 _x22
  have h4 : p 1 3 := Classical.byContradiction (fun t => c9189 h h0 t h3 h1)
  have h5 : ¬ p 0 2 := fun t => c442 h _x5 t _x17 h2 h4 _x11
  have h6 : ¬ p 5 6 := fun t => c1438 h _x7 _x6 t _x11 h4 _x22
  have h7 : ¬ p 1 4 := fun t => c1366 h _x7 _x6 _x24 t h4 _x22
  have h8 : ¬ p 0 4 := fun t => c1164 h _x5 t _x24 h2 h4 _x11
  exact c747 h h8 h5 h3 h6 _x12 h7
theorem c9941 (_x24 : p 4 6) (_x5 : p 0 5) (_x12 : ¬ p 1 6) (_x7 : p 0 7) (_x6 : p 0 6) (_x11 : p 1 5) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 1 7 := fun t => c9938 h t _x5 _x12 _x7 _x6 _x11 _x22
  have h1 : ¬ p 3 4 := fun t => c9928 h t _x22
  have h2 : ¬ p 2 6 := fun t => c9940 h t _x24 _x5 _x12 _x7 _x6 _x11 _x22
  have h3 : p 4 5 := Classical.byContradiction (fun t => c8964 h h0 t h2 _x12)
  have h4 : ¬ p 3 5 := fun t => c2036 h _x7 _x6 _x24 h3 t _x22
  have h5 : p 1 2 := Classical.byContradiction (fun t => c9076 h h1 h4 t h0)
  have h6 : p 2 3 := Classical.byContradiction (fun t => c8963 h h0 t h4 _x12 h2)
  exact c590 h _x7 _x5 _x11 h5 h6 _x22
theorem c9942 (_x14 : p 2 3) (_x16 : p 2 5) (_x24 : ¬ p 4 6) (_x13 : ¬ p 1 7) (_x5 : p 0 5) (_x7 : p 0 7) (_x6 : p 0 6) (_x11 : p 1 5) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 1 2 := fun t => c590 h _x7 _x5 _x11 t _x14 _x22
  have h1 : ¬ p 5 6 := fun t => c1894 h _x7 _x6 t _x16 _x14 _x22
  exact c9079 h _x13 _x24 h0 h1
theorem c9943 (_x5 : p 0 5) (_x12 : ¬ p 1 6) (_x7 : p 0 7) (_x6 : p 0 6) (_x11 : p 1 5) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 3 4 := fun t => c9928 h t _x22
  have h1 : ¬ p 1 7 := fun t => c9938 h t _x5 _x12 _x7 _x6 _x11 _x22
  have h2 : ¬ p 4 6 := fun t => c9941 h t _x5 _x12 _x7 _x6 _x11 _x22
  have h3 : p 3 5 := Classical.byContradiction (fun t => c9356 h t h1 h2 _x12 h0)
  have h4 : p 2 5 := Classical.byContradiction (fun t => c9092 h h2 t h1 _x12)
  have h5 : ¬ p 2 6 := fun t => c1888 h _x7 _x6 t h4 h3 _x22
  have h6 : p 4 5 := Classical.byContradiction (fun t => c8964 h h1 t h5 _x12)
  have h7 : ¬ p 2 3 := fun t => c9942 h t h4 h2 h1 _x5 _x7 _x6 _x11 _x22
  have h8 : p 4 7 := Classical.byContradiction (fun t => c2341 h h1 _x12 h5 h7 h0 t)
  have h9 : p 2 7 := Classical.byContradiction (fun t => c2351 h h1 _x12 h2 h0 h7 t)
  have h10 : ¬ p 3 6 := fun t => c2020 h _x6 _x5 h6 h8 _x22 t
  have h11 : p 0 4 := Classical.byContradiction (fun t => c9932 h t h4 h5 h10 _x5 _x12 _x7 _x11 _x22)
  have h12 : ¬ p 1 4 := fun t => c882 h _x7 h11 t _x11 h4 h9
  have h13 : ¬ p 0 3 := fun t => c1704 h h11 t h3 h4 h9 h8
  have h14 : ¬ p 0 2 := fun t => c1672 h h11 t h9 _x22 h3 h6
  exact c199 h h13 h14 h5 _x12 h12 h0
theorem c9944 (_x24 : ¬ p 4 6) (_x13 : ¬ p 1 7) (_x12 : ¬ p 1 6) (_x7 : p 0 7) (_x6 : p 0 6) (_x11 : p 1 5) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 0 5 := fun t => c9943 h t _x12 _x7 _x6 _x11 _x22
  have h1 : ¬ p 3 4 := fun t => c9928 h t _x22
  have h2 : p 3 5 := Classical.byContradiction (fun t => c9356 h t _x13 _x24 _x12 h1)
  have h3 : p 2 5 := Classical.byContradiction (fun t => c9092 h _x24 t _x13 _x12)
  have h4 : p 0 4 := Classical.byContradiction (fun t => c9140 h _x13 t _x12 h0 _x24)
  have h5 : ¬ p 2 6 := fun t => c1888 h _x7 _x6 t h3 h2 _x22
  have h6 : ¬ p 1 4 := fun t => c1266 h _x7 h4 t _x11 h2 _x22
  have h7 : p 0 2 := Classical.byContradiction (fun t => c8940 h _x13 _x12 h5 t h0)
  have h8 : p 0 3 := Classical.byContradiction (fun t => c9365 h h0 _x13 h1 t h6)
  exact c9541 h h8 h7
theorem c9945 (_x2 : p 0 2) (_x16 : p 2 5) (_x24 : p 4 6) (_x13 : ¬ p 1 7) (_x5 : ¬ p 0 5) (_x6 : p 0 6) (_x11 : p 1 5) (_x19 : ¬ p 3 4) : False := by
  have h0 : ¬ p 0 3 := fun t => c5541 h t _x2
  have h1 : ¬ p 1 4 := fun t => c742 h _x6 _x2 _x16 _x11 t _x24
  exact c9365 h _x5 _x13 _x19 h0 h1
theorem c9946 (_x16 : p 2 5) (_x13 : ¬ p 1 7) (_x12 : ¬ p 1 6) (_x7 : p 0 7) (_x6 : p 0 6) (_x11 : p 1 5) (_x22 : p 3 7) : False := by
  have h0 : p 4 6 := Classical.byContradiction (fun t => c9944 h t _x13 _x12 _x7 _x6 _x11 _x22)
  have h1 : ¬ p 0 5 := fun t => c9943 h t _x12 _x7 _x6 _x11 _x22
  have h2 : ¬ p 3 4 := fun t => c9928 h t _x22
  have h3 : ¬ p 0 2 := fun t => c9945 h t _x16 h0 _x13 h1 _x6 _x11 h2
  have h4 : p 1 4 := Classical.byContradiction (fun t => c9044 h _x13 h3 h1 t)
  have h5 : p 2 6 := Classical.byContradiction (fun t => c8940 h _x13 _x12 t h3 h1)
  have h6 : ¬ p 1 3 := fun t => c1366 h _x7 _x6 h0 h4 t _x22
  have h7 : ¬ p 0 4 := fun t => c762 h _x6 t h4 _x11 _x16 h5
  exact c9146 h h7 h6 h2 _x13 h1
theorem c9947 (_x26 : ¬ p 5 6) (_x10 : ¬ p 1 4) (_x12 : ¬ p 1 6) (_x19 : ¬ p 3 4) (_x5 : ¬ p 0 5) : False := by
  have h0 : p 0 3 := Classical.byContradiction (fun t => c1119 h _x5 t _x19 _x10 _x12 _x26)
  have h1 : p 0 2 := Classical.byContradiction (fun t => c9042 h _x26 t _x10 _x12 _x5)
  exact c9541 h h0 h1
theorem c9948 (_x13 : ¬ p 1 7) (_x12 : ¬ p 1 6) (_x7 : p 0 7) (_x6 : p 0 6) (_x11 : p 1 5) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 0 5 := fun t => c9943 h t _x12 _x7 _x6 _x11 _x22
  have h1 : ¬ p 3 4 := fun t => c9928 h t _x22
  have h2 : p 4 6 := Classical.byContradiction (fun t => c9944 h t _x13 _x12 _x7 _x6 _x11 _x22)
  have h3 : ¬ p 2 5 := fun t => c9946 h t _x13 _x12 _x7 _x6 _x11 _x22
  have h4 : p 1 3 := Classical.byContradiction (fun t => c9189 h _x13 t h3 h1)
  have h5 : ¬ p 5 6 := fun t => c1438 h _x7 _x6 t _x11 h4 _x22
  have h6 : ¬ p 1 4 := fun t => c1366 h _x7 _x6 h2 t h4 _x22
  exact c9947 h h5 h6 _x12 h1 h0
theorem c9949 (_x10 : ¬ p 1 4) (_x12 : ¬ p 1 6) (_x7 : p 0 7) (_x6 : p 0 6) (_x11 : p 1 5) (_x22 : p 3 7) : False := by
  have h0 : p 1 7 := Classical.byContradiction (fun t => c9948 h t _x12 _x7 _x6 _x11 _x22)
  have h1 : ¬ p 0 5 := fun t => c9943 h t _x12 _x7 _x6 _x11 _x22
  have h2 : ¬ p 3 4 := fun t => c9928 h t _x22
  have h3 : p 5 6 := Classical.byContradiction (fun t => c9947 h t _x10 _x12 h2 h1)
  have h4 : ¬ p 1 3 := fun t => c1438 h _x7 _x6 h3 _x11 t _x22
  have h5 : ¬ p 0 3 := fun t => c1408 h _x6 t _x22 h0 _x11 h3
  have h6 : p 4 7 := Classical.byContradiction (fun t => c9425 h h1 h4 _x10 h5 t)
  have h7 : p 2 5 := Classical.byContradiction (fun t => c9111 h t h4 _x10 h1 h5)
  have h8 : ¬ p 0 4 := fun t => c1480 h _x6 t h6 h0 _x11 h3
  have h9 : ¬ p 2 6 := fun t => c1052 h _x7 _x6 t h7 _x11 h0
  exact c9614 h h2 h8 h9 _x12 h4
theorem c9950 (_x26 : p 5 6) (_x12 : ¬ p 1 6) (_x7 : p 0 7) (_x6 : p 0 6) (_x11 : p 1 5) (_x22 : p 3 7) : False := by
  have h0 : p 1 4 := Classical.byContradiction (fun t => c9949 h t _x12 _x7 _x6 _x11 _x22)
  have h1 : p 1 7 := Classical.byContradiction (fun t => c9948 h t _x12 _x7 _x6 _x11 _x22)
  have h2 : ¬ p 0 5 := fun t => c9943 h t _x12 _x7 _x6 _x11 _x22
  have h3 : ¬ p 3 4 := fun t => c9928 h t _x22
  have h4 : ¬ p 1 3 := fun t => c1438 h _x7 _x6 _x26 _x11 t _x22
  have h5 : ¬ p 0 3 := fun t => c1408 h _x6 t _x22 h1 _x11 _x26
  have h6 : ¬ p 4 5 := fun t => c1512 h _x7 _x6 _x26 t h0 h1
  have h7 : p 2 7 := Classical.byContradiction (fun t => c8990 h h2 h3 h5 t)
  have h8 : p 4 6 := Classical.byContradiction (fun t => c1113 h h2 h5 h4 _x12 t h6)
  have h9 : p 1 2 := Classical.byContradiction (fun t => c9115 h h4 t h5 h2 h6)
  exact c982 h _x7 _x6 h8 h0 h9 h7
theorem c9951 (_x9 : ¬ p 1 3) (_x12 : ¬ p 1 6) (_x7 : p 0 7) (_x6 : p 0 6) (_x11 : p 1 5) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 5 6 := fun t => c9950 h t _x12 _x7 _x6 _x11 _x22
  have h1 : p 1 4 := Classical.byContradiction (fun t => c9949 h t _x12 _x7 _x6 _x11 _x22)
  have h2 : p 1 7 := Classical.byContradiction (fun t => c9948 h t _x12 _x7 _x6 _x11 _x22)
  have h3 : ¬ p 0 5 := fun t => c9943 h t _x12 _x7 _x6 _x11 _x22
  have h4 : ¬ p 3 4 := fun t => c9928 h t _x22
  have h5 : p 0 4 := Classical.byContradiction (fun t => c1151 h h3 t h4 _x9 _x12 h0)
  have h6 : p 2 5 := Classical.byContradiction (fun t => c9188 h _x12 h4 _x9 h0 t)
  have h7 : p 4 7 := Classical.byContradiction (fun t => c8921 h t _x9 _x12 h4 h0)
  have h8 : ¬ p 2 6 := fun t => c762 h _x6 h5 h1 _x11 h6 t
  have h9 : ¬ p 3 5 := fun t => c1266 h _x7 h5 h1 _x11 t _x22
  have h10 : ¬ p 0 2 := fun t => c864 h h5 t h6 _x11 h2 h7
  exact c437 h h3 h10 h8 _x12 _x9 h9
theorem c9952 (_x16 : p 2 5) (_x12 : ¬ p 1 6) (_x7 : p 0 7) (_x6 : p 0 6) (_x11 : p 1 5) (_x22 : p 3 7) : False := by
  have h0 : p 1 4 := Classical.byContradiction (fun t => c9949 h t _x12 _x7 _x6 _x11 _x22)
  have h1 : p 1 3 := Classical.byContradiction (fun t => c9951 h t _x12 _x7 _x6 _x11 _x22)
  have h2 : ¬ p 4 6 := fun t => c1366 h _x7 _x6 t h0 h1 _x22
  have h3 : ¬ p 5 6 := fun t => c9950 h t _x12 _x7 _x6 _x11 _x22
  have h4 : p 1 7 := Classical.byContradiction (fun t => c9948 h t _x12 _x7 _x6 _x11 _x22)
  have h5 : ¬ p 0 5 := fun t => c9943 h t _x12 _x7 _x6 _x11 _x22
  have h6 : ¬ p 3 4 := fun t => c9928 h t _x22
  have h7 : ¬ p 2 6 := fun t => c1052 h _x7 _x6 t _x16 _x11 h4
  have h8 : ¬ p 0 2 := fun t => c550 h _x7 t _x16 _x11 h1 _x22
  have h9 : p 0 3 := Classical.byContradiction (fun t => c9068 h h6 h3 h7 h5 t)
  have h10 : p 4 7 := Classical.byContradiction (fun t => c9695 h h9 h0 _x12 t h5 _x6 h7 _x22)
  have h11 : p 3 5 := Classical.byContradiction (fun t => c1553 h h5 h8 h7 h2 h6 t)
  exact c1246 h _x7 h9 h11 _x11 h0 h10
theorem c9953 (_x17 : ¬ p 2 6) (_x16 : ¬ p 2 5) (_x24 : ¬ p 4 6) (_x26 : ¬ p 5 6) (_x10 : p 1 4) (_x5 : ¬ p 0 5) (_x12 : ¬ p 1 6) (_x6 : p 0 6) (_x22 : p 3 7) : False := by
  have h0 : p 0 1 := Classical.byContradiction (fun t => c9028 h t _x12 _x24 _x5 _x16)
  have h1 : ¬ p 3 4 := fun t => c9928 h t _x22
  have h2 : p 0 3 := Classical.byContradiction (fun t => c1579 h _x5 t h1 _x24 _x17 _x16)
  have h3 : p 4 7 := Classical.byContradiction (fun t => c9695 h h2 _x10 _x12 t _x5 _x6 _x17 _x22)
  have h4 : ¬ p 0 2 := fun t => c5541 h h2 t
  have h5 : ¬ p 3 6 := fun t => c1304 h _x6 h0 _x10 h3 _x22 t
  exact c9046 h _x26 h1 _x5 h5 h4
theorem c9954 (_x12 : ¬ p 1 6) (_x7 : p 0 7) (_x6 : p 0 6) (_x11 : p 1 5) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 3 4 := fun t => c9928 h t _x22
  have h1 : ¬ p 0 5 := fun t => c9943 h t _x12 _x7 _x6 _x11 _x22
  have h2 : p 1 7 := Classical.byContradiction (fun t => c9948 h t _x12 _x7 _x6 _x11 _x22)
  have h3 : p 1 4 := Classical.byContradiction (fun t => c9949 h t _x12 _x7 _x6 _x11 _x22)
  have h4 : ¬ p 5 6 := fun t => c9950 h t _x12 _x7 _x6 _x11 _x22
  have h5 : p 1 3 := Classical.byContradiction (fun t => c9951 h t _x12 _x7 _x6 _x11 _x22)
  have h6 : ¬ p 4 6 := fun t => c1366 h _x7 _x6 t h3 h5 _x22
  have h7 : ¬ p 2 5 := fun t => c9952 h t _x12 _x7 _x6 _x11 _x22
  have h8 : p 2 6 := Classical.byContradiction (fun t => c9953 h t h7 h6 h4 h3 h1 _x12 _x6 _x22)
  have h9 : ¬ p 1 2 := fun t => c666 h _x7 _x6 h8 t h5 _x22
  have h10 : ¬ p 2 3 := fun t => c668 h _x7 _x6 h8 t h5 h2
  have h11 : p 0 4 := Classical.byContradiction (fun t => c9056 h h4 h9 t _x12 h1)
  have h12 : p 0 3 := Classical.byContradiction (fun t => c455 h h1 t h10 h9 _x12 h4)
  exact c9611 h _x12 h4 h2 h0 h10 h11 h6 h12 h9
theorem c9955 (_x17 : p 2 6) (_x24 : ¬ p 4 6) (_x9 : p 1 3) (_x26 : ¬ p 5 6) (_x5 : ¬ p 0 5) (_x12 : p 1 6) (_x7 : p 0 7) (_x6 : p 0 6) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 3 4 := fun t => c9928 h t _x22
  have h1 : ¬ p 1 2 := fun t => c666 h _x7 _x6 _x17 t _x9 _x22
  have h2 : ¬ p 0 2 := fun t => c634 h _x7 t _x17 _x12 _x9 _x22
  have h3 : p 1 7 := Classical.byContradiction (fun t => c9079 h t _x24 h1 _x26)
  have h4 : p 2 3 := Classical.byContradiction (fun t => c1515 h _x5 h2 t h0 _x24 _x26)
  exact c668 h _x7 _x6 _x17 h4 _x9 h3
theorem c9956 (_x9 : p 1 3) (_x26 : ¬ p 5 6) (_x10 : p 1 4) (_x5 : ¬ p 0 5) (_x20 : ¬ p 3 5) (_x12 : p 1 6) (_x7 : p 0 7) (_x6 : p 0 6) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 3 4 := fun t => c9928 h t _x22
  have h1 : ¬ p 4 6 := fun t => c1366 h _x7 _x6 t _x10 _x9 _x22
  have h2 : ¬ p 2 6 := fun t => c9955 h t h1 _x9 _x26 _x5 _x12 _x7 _x6 _x22
  have h3 : p 0 2 := Classical.byContradiction (fun t => c1553 h _x5 t h2 h1 h0 _x20)
  have h4 : ¬ p 0 3 := fun t => c9541 h t h3
  exact c9068 h h0 _x26 h2 _x5 h4
theorem c9957 (_x17 : ¬ p 2 6) (_x26 : ¬ p 5 6) (_x10 : p 1 4) (_x5 : ¬ p 0 5) (_x20 : ¬ p 3 5) (_x12 : p 1 6) (_x7 : p 0 7) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 3 4 := fun t => c9928 h t _x22
  have h1 : p 0 3 := Classical.byContradiction (fun t => c9068 h h0 _x26 _x17 _x5 t)
  have h2 : ¬ p 0 2 := fun t => c5541 h h1 t
  have h3 : p 3 6 := Classical.byContradiction (fun t => c9046 h _x26 h0 _x5 t h2)
  have h4 : p 0 4 := Classical.byContradiction (fun t => c1557 h t h2 _x17 _x26 _x20 h0)
  exact c1342 h _x7 h4 _x10 _x12 h3 _x22
theorem c9958 (_x2 : ¬ p 0 2) (_x26 : ¬ p 5 6) (_x10 : p 1 4) (_x5 : ¬ p 0 5) (_x7 : p 0 7) (_x6 : p 0 6) (_x11 : p 1 5) (_x22 : p 3 7) : False := by
  have h0 : p 1 6 := Classical.byContradiction (fun t => c9954 h t _x7 _x6 _x11 _x22)
  have h1 : ¬ p 3 5 := fun t => c1432 h _x7 _x6 h0 _x11 t _x22
  have h2 : p 2 6 := Classical.byContradiction (fun t => c9957 h t _x26 _x10 _x5 h1 h0 _x7 _x22)
  have h3 : ¬ p 1 3 := fun t => c9956 h t _x26 _x10 _x5 h1 h0 _x7 _x6 _x22
  have h4 : ¬ p 3 4 := fun t => c9928 h t _x22
  have h5 : p 3 6 := Classical.byContradiction (fun t => c9046 h _x26 h4 _x5 t _x2)
  have h6 : ¬ p 0 4 := fun t => c1342 h _x7 t _x10 h0 h5 _x22
  have h7 : p 1 7 := Classical.byContradiction (fun t => c9146 h h6 h3 h4 t _x5)
  have h8 : p 2 7 := Classical.byContradiction (fun t => c9007 h h1 h6 h4 _x2 t)
  have h9 : p 1 2 := Classical.byContradiction (fun t => c9401 h h6 h3 h1 t _x5)
  have h10 : ¬ p 2 5 := fun t => c1052 h _x7 _x6 h2 t _x11 h7
  have h11 : ¬ p 0 1 := fun t => c604 h _x6 t h9 h8 _x22 h5
  exact c9200 h _x5 h11 h10 h4 h3
end A5.SixCert
