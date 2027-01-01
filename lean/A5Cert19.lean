import A5Cert18
namespace A5.SixCert
variable {p : I → I → Prop} (h : NoHex p)
include h
theorem c3815 (_x11 : ¬ p 1 5) (_x26 : p 5 6) (_x15 : ¬ p 2 4) (_x7 : p 0 7) (_x6 : p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 3 := fun t => c3716 h t _x7 _x2 _x3 _x4 _x6 _x5
  have h1 : ¬ p 3 4 := fun t => c3764 h t _x7 _x6 _x5 _x4 _x3 _x2
  have h2 : p 3 7 := Classical.byContradiction (fun t => c3802 h t _x7 _x6 _x5 _x4 _x3 _x2)
  have h3 : ¬ p 5 7 := fun t => c3807 h t _x15 _x7 _x6 _x5 _x4 _x3 _x2
  have h4 : p 1 4 := Classical.byContradiction (fun t => c3813 h t _x15 _x7 _x6 _x5 _x4 _x3 _x2)
  have h5 : ¬ p 2 6 := fun t => c3814 h t _x26 h4 h3 _x15 h2 h1 h0 _x5 _x4 _x3 _x2
  have h6 : p 2 7 := Classical.byContradiction (fun t => c2223 h _x11 h0 h1 _x15 t h3)
  have h7 : p 1 6 := Classical.byContradiction (fun t => c3693 h _x15 h5 t _x26 h3 _x11 h2 h1 _x6 _x4)
  have h8 : ¬ p 3 6 := fun t => c1844 h _x5 _x2 h6 h2 t _x26
  have h9 : ¬ p 2 5 := fun t => c1864 h _x6 _x3 h2 h6 t _x26
  have h10 : ¬ p 4 7 := fun t => c1340 h _x6 _x3 h2 t h4 h7
  exact c2627 h h5 h9 h3 h10 h1 h8
theorem c3816 (_x26 : p 5 6) (_x15 : ¬ p 2 4) (_x7 : p 0 7) (_x6 : p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 1 4 := Classical.byContradiction (fun t => c3813 h t _x15 _x7 _x6 _x5 _x4 _x3 _x2)
  have h1 : ¬ p 5 7 := fun t => c3807 h t _x15 _x7 _x6 _x5 _x4 _x3 _x2
  have h2 : p 3 7 := Classical.byContradiction (fun t => c3802 h t _x7 _x6 _x5 _x4 _x3 _x2)
  have h3 : ¬ p 3 4 := fun t => c3764 h t _x7 _x6 _x5 _x4 _x3 _x2
  have h4 : ¬ p 1 3 := fun t => c3716 h t _x7 _x2 _x3 _x4 _x6 _x5
  have h5 : ¬ p 2 6 := fun t => c3814 h t _x26 h0 h1 _x15 h2 h3 h4 _x5 _x4 _x3 _x2
  have h6 : p 1 5 := Classical.byContradiction (fun t => c3815 h t _x26 _x15 _x7 _x6 _x5 _x4 _x3 _x2)
  have h7 : ¬ p 4 7 := fun t => c1258 h _x5 _x3 h2 t h0 h6
  have h8 : ¬ p 1 7 := fun t => c1408 h _x6 _x3 h2 t h6 _x26
  have h9 : ¬ p 3 6 := fun t => c1140 h _x4 _x3 t _x26 h6 h0
  exact c2313 h h8 h4 h9 h5 _x15 h7
theorem c3817 (_x17 : p 2 6) (_x26 : ¬ p 5 6) (_x10 : p 1 4) (_x27 : ¬ p 5 7) (_x15 : ¬ p 2 4) (_x22 : p 3 7) (_x19 : ¬ p 3 4) (_x9 : ¬ p 1 3) (_x7 : p 0 7) (_x6 : p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) : False := by
  have h0 : ¬ p 2 7 := fun t => c3811 h t _x17 _x26 _x27 _x15 _x22 _x19 _x9 _x6 _x5 _x4 _x3
  have h1 : p 1 5 := Classical.byContradiction (fun t => c2223 h t _x9 _x19 _x15 h0 _x27)
  have h2 : p 3 6 := Classical.byContradiction (fun t => c2593 h h0 _x15 _x19 t _x26 _x27)
  have h3 : ¬ p 4 7 := fun t => c1258 h _x5 _x3 _x22 t _x10 h1
  have h4 : ¬ p 1 2 := fun t => c228 h _x4 _x3 h2 _x17 t _x10
  have h5 : ¬ p 1 6 := fun t => c1342 h _x7 _x4 _x10 t h2 _x22
  exact c2427 h h5 h4 _x15 h3 _x27 _x26
theorem c3818 (_x26 : ¬ p 5 6) (_x10 : p 1 4) (_x3 : p 0 3) (_x27 : ¬ p 5 7) (_x15 : ¬ p 2 4) (_x22 : p 3 7) (_x19 : ¬ p 3 4) (_x9 : ¬ p 1 3) (_x7 : p 0 7) (_x6 : p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) : False := by
  have h0 : ¬ p 2 6 := fun t => c3817 h t _x26 _x10 _x27 _x15 _x22 _x19 _x9 _x7 _x6 _x5 _x4 _x3
  have h1 : p 1 5 := Classical.byContradiction (fun t => c2103 h t _x9 _x19 _x15 h0 _x26)
  have h2 : ¬ p 4 7 := fun t => c1258 h _x5 _x3 _x22 t _x10 h1
  have h3 : ¬ p 3 5 := fun t => c1266 h _x7 _x4 _x10 h1 t _x22
  have h4 : p 1 6 := Classical.byContradiction (fun t => c2499 h t _x9 _x19 h2 _x27 _x26)
  have h5 : p 3 6 := Classical.byContradiction (fun t => c2611 h h0 _x15 h2 _x27 h3 t)
  exact c1342 h _x7 _x4 _x10 h4 h5 _x22
theorem c3819 (_x15 : ¬ p 2 4) (_x7 : p 0 7) (_x6 : p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 3 7 := Classical.byContradiction (fun t => c3802 h t _x7 _x6 _x5 _x4 _x3 _x2)
  have h1 : ¬ p 3 4 := fun t => c3764 h t _x7 _x6 _x5 _x4 _x3 _x2
  have h2 : ¬ p 1 3 := fun t => c3716 h t _x7 _x2 _x3 _x4 _x6 _x5
  have h3 : ¬ p 5 7 := fun t => c3807 h t _x15 _x7 _x6 _x5 _x4 _x3 _x2
  have h4 : p 1 4 := Classical.byContradiction (fun t => c3813 h t _x15 _x7 _x6 _x5 _x4 _x3 _x2)
  have h5 : ¬ p 5 6 := fun t => c3816 h t _x15 _x7 _x6 _x5 _x4 _x3 _x2
  exact c3818 h h5 h4 _x3 h3 _x15 h0 h1 h2 _x7 _x6 _x5 _x4
theorem c3820 (_x26 : p 5 6) (_x16 : ¬ p 2 5) (_x27 : p 5 7) (_x15 : p 2 4) (_x22 : p 3 7) (_x19 : ¬ p 3 4) (_x9 : ¬ p 1 3) (_x7 : p 0 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 4 6 := fun t => c1898 h _x7 _x2 _x15 t _x26 _x27
  have h1 : ¬ p 2 6 := fun t => c1840 h _x3 _x2 t _x26 _x27 _x22
  have h2 : ¬ p 1 5 := fun t => c3592 h t _x9 _x26 _x27
  exact c2107 h h2 _x9 _x19 h0 h1 _x16
theorem c3821 (_x10 : ¬ p 1 4) (_x26 : ¬ p 5 6) (_x14 : ¬ p 2 3) (_x16 : ¬ p 2 5) (_x27 : p 5 7) (_x15 : p 2 4) (_x22 : p 3 7) (_x19 : ¬ p 3 4) (_x9 : ¬ p 1 3) (_x6 : p 0 6) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 4 5 := fun t => c1652 h _x3 _x2 _x15 t _x27 _x22
  have h1 : p 1 6 := Classical.byContradiction (fun t => c2133 h t _x10 _x19 _x14 _x16 _x26)
  have h2 : p 4 6 := Classical.byContradiction (fun t => c2095 h _x10 _x9 _x14 _x16 _x26 t)
  have h3 : p 2 6 := Classical.byContradiction (fun t => c2099 h _x10 _x9 _x14 t _x26 h0)
  have h4 : ¬ p 1 5 := fun t => c1412 h _x6 _x3 _x22 _x27 t h1
  have h5 : ¬ p 1 7 := fun t => c636 h _x3 _x2 h3 h1 t _x22
  have h6 : ¬ p 2 7 := fun t => c1792 h _x6 _x3 _x22 t _x15 h2
  exact c2279 h h5 h4 h0 _x19 _x14 h6
theorem c3822 (_x27 : p 5 7) (_x7 : p 0 7) (_x6 : p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 4 := Classical.byContradiction (fun t => c3819 h t _x7 _x6 _x5 _x4 _x3 _x2)
  have h1 : p 3 7 := Classical.byContradiction (fun t => c3802 h t _x7 _x6 _x5 _x4 _x3 _x2)
  have h2 : ¬ p 3 4 := fun t => c3764 h t _x7 _x6 _x5 _x4 _x3 _x2
  have h3 : ¬ p 1 3 := fun t => c3716 h t _x7 _x2 _x3 _x4 _x6 _x5
  have h4 : ¬ p 2 5 := fun t => c1716 h _x4 _x3 h1 _x27 t h0
  have h5 : ¬ p 2 3 := fun t => c1720 h _x5 _x4 h0 t h1 _x27
  have h6 : ¬ p 4 5 := fun t => c1652 h _x3 _x2 h0 t _x27 h1
  have h7 : ¬ p 5 6 := fun t => c3820 h t h4 _x27 h0 h1 h2 h3 _x7 _x3 _x2
  have h8 : p 1 4 := Classical.byContradiction (fun t => c3821 h t h7 h5 h4 _x27 h0 h1 h2 h3 _x6 _x3 _x2)
  have h9 : ¬ p 1 5 := fun t => c1260 h _x4 _x3 h1 _x27 t h8
  have h10 : ¬ p 1 7 := fun t => c312 h _x3 _x2 h0 h8 t h1
  have h11 : p 2 7 := Classical.byContradiction (fun t => c2279 h h10 h9 h6 h2 h5 t)
  have h12 : ¬ p 1 2 := fun t => c880 h _x5 _x4 h8 t h11 _x27
  have h13 : ¬ p 4 6 := fun t => c1954 h _x6 _x5 _x27 h11 h0 t
  have h14 : ¬ p 1 6 := fun t => c976 h _x7 _x6 t h8 h0 h11
  have h15 : ¬ p 3 5 := fun t => c1708 h _x4 _x3 t _x27 h11 h0
  exact c2045 h h14 h12 h5 h15 h6 h13
theorem c3823 (_x18 : p 2 7) (_x17 : ¬ p 2 6) (_x11 : ¬ p 1 5) (_x10 : ¬ p 1 4) (_x26 : p 5 6) (_x22 : p 3 7) (_x19 : ¬ p 3 4) (_x6 : p 0 6) (_x5 : p 0 5) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 3 6 := fun t => c1844 h _x5 _x2 _x18 _x22 t _x26
  have h1 : ¬ p 2 5 := fun t => c1864 h _x6 _x3 _x22 _x18 t _x26
  exact c2139 h _x11 _x10 _x19 h0 _x17 h1
theorem c3824 (_x11 : ¬ p 1 5) (_x10 : ¬ p 1 4) (_x26 : p 5 6) (_x27 : ¬ p 5 7) (_x15 : p 2 4) (_x22 : p 3 7) (_x19 : ¬ p 3 4) (_x7 : p 0 7) (_x6 : p 0 6) (_x5 : p 0 5) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 2 6 := fun t => c3692 h t _x26 _x27 _x11 _x22 _x19 _x10 _x7 _x5 _x3
  have h1 : ¬ p 2 7 := fun t => c3823 h t h0 _x11 _x10 _x26 _x22 _x19 _x6 _x5 _x3 _x2
  have h2 : p 4 6 := Classical.byContradiction (fun t => c2459 h _x11 _x10 t h0 h1 _x27)
  have h3 : p 2 3 := Classical.byContradiction (fun t => c2255 h _x11 _x10 _x19 t h1 _x27)
  exact c1564 h _x5 _x3 h3 _x15 h2 _x26
theorem c3825 (_x17 : p 2 6) (_x11 : p 1 5) (_x10 : ¬ p 1 4) (_x26 : p 5 6) (_x27 : ¬ p 5 7) (_x15 : p 2 4) (_x22 : p 3 7) (_x7 : p 0 7) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) : False := by
  have h0 : ¬ p 4 7 := fun t => c1950 h _x7 _x5 _x26 _x17 _x15 t
  have h1 : ¬ p 3 5 := fun t => c1588 h _x4 _x3 t _x26 _x17 _x15
  have h2 : ¬ p 3 6 := fun t => c1798 h _x7 _x4 _x15 _x17 t _x22
  have h3 : ¬ p 1 6 := fun t => c772 h _x5 _x4 _x15 _x17 t _x11
  exact c2539 h h3 _x10 h0 _x27 h1 h2
theorem c3826 (_x18 : p 2 7) (_x17 : ¬ p 2 6) (_x10 : ¬ p 1 4) (_x26 : p 5 6) (_x15 : p 2 4) (_x22 : p 3 7) (_x9 : ¬ p 1 3) (_x7 : p 0 7) (_x6 : p 0 6) (_x5 : p 0 5) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 3 6 := fun t => c1844 h _x5 _x2 _x18 _x22 t _x26
  have h1 : ¬ p 2 5 := fun t => c1864 h _x6 _x3 _x22 _x18 t _x26
  have h2 : ¬ p 4 5 := fun t => c1968 h _x7 _x6 _x26 t _x15 _x18
  exact c2119 h _x10 _x9 h0 _x17 h1 h2
theorem c3827 (_x10 : ¬ p 1 4) (_x26 : p 5 6) (_x7 : p 0 7) (_x6 : p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 5 7 := fun t => c3822 h t _x7 _x6 _x5 _x4 _x3 _x2
  have h1 : p 2 4 := Classical.byContradiction (fun t => c3819 h t _x7 _x6 _x5 _x4 _x3 _x2)
  have h2 : p 3 7 := Classical.byContradiction (fun t => c3802 h t _x7 _x6 _x5 _x4 _x3 _x2)
  have h3 : ¬ p 3 4 := fun t => c3764 h t _x7 _x6 _x5 _x4 _x3 _x2
  have h4 : ¬ p 1 3 := fun t => c3716 h t _x7 _x2 _x3 _x4 _x6 _x5
  have h5 : p 1 5 := Classical.byContradiction (fun t => c3824 h t _x10 _x26 h0 h1 h2 h3 _x7 _x6 _x5 _x3 _x2)
  have h6 : ¬ p 1 7 := fun t => c1408 h _x6 _x3 h2 t h5 _x26
  have h7 : ¬ p 1 2 := fun t => c766 h _x6 _x4 h1 t h5 _x26
  have h8 : ¬ p 2 6 := fun t => c3825 h t h5 _x10 _x26 h0 h1 h2 _x7 _x5 _x4 _x3
  have h9 : ¬ p 2 7 := fun t => c3826 h t h8 _x10 _x26 h1 h2 h4 _x7 _x6 _x5 _x3 _x2
  have h10 : p 3 6 := Classical.byContradiction (fun t => c2329 h h6 _x10 h3 t h8 h9)
  have h11 : p 4 5 := Classical.byContradiction (fun t => c2207 h h4 h7 h9 h0 t h3)
  exact c1532 h _x3 _x2 h1 h11 _x26 h10
theorem c3828 (_x17 : p 2 6) (_x12 : ¬ p 1 6) (_x11 : ¬ p 1 5) (_x10 : p 1 4) (_x26 : p 5 6) (_x27 : ¬ p 5 7) (_x15 : p 2 4) (_x19 : ¬ p 3 4) (_x7 : p 0 7) (_x5 : p 0 5) (_x4 : p 0 4) : False := by
  have h0 : ¬ p 4 7 := fun t => c1950 h _x7 _x5 _x26 _x17 _x15 t
  have h1 : ¬ p 1 2 := fun t => c760 h _x5 _x4 _x10 t _x17 _x26
  exact c3694 h h0 h1 _x15 _x12 _x26 _x27 _x11 _x19 _x5 _x4
theorem c3829 (_x18 : p 2 7) (_x26 : p 5 6) (_x7 : p 0 7) (_x6 : p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 1 4 := Classical.byContradiction (fun t => c3827 h t _x26 _x7 _x6 _x5 _x4 _x3 _x2)
  have h1 : p 2 4 := Classical.byContradiction (fun t => c3819 h t _x7 _x6 _x5 _x4 _x3 _x2)
  have h2 : p 3 7 := Classical.byContradiction (fun t => c3802 h t _x7 _x6 _x5 _x4 _x3 _x2)
  have h3 : ¬ p 1 3 := fun t => c3716 h t _x7 _x2 _x3 _x4 _x6 _x5
  have h4 : ¬ p 3 6 := fun t => c1844 h _x5 _x2 _x18 h2 t _x26
  have h5 : ¬ p 2 5 := fun t => c1864 h _x6 _x3 h2 _x18 t _x26
  have h6 : ¬ p 4 6 := fun t => c1952 h _x7 _x5 _x26 t h1 _x18
  have h7 : ¬ p 4 5 := fun t => c1968 h _x7 _x6 _x26 t h1 _x18
  have h8 : ¬ p 1 2 := fun t => c348 h _x4 _x3 h2 _x18 t h0
  exact c2071 h h3 h8 h5 h7 h6 h4
theorem c3830 (_x26 : p 5 6) (_x7 : p 0 7) (_x6 : p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 5 7 := fun t => c3822 h t _x7 _x6 _x5 _x4 _x3 _x2
  have h1 : p 2 4 := Classical.byContradiction (fun t => c3819 h t _x7 _x6 _x5 _x4 _x3 _x2)
  have h2 : p 3 7 := Classical.byContradiction (fun t => c3802 h t _x7 _x6 _x5 _x4 _x3 _x2)
  have h3 : ¬ p 3 4 := fun t => c3764 h t _x7 _x6 _x5 _x4 _x3 _x2
  have h4 : ¬ p 1 3 := fun t => c3716 h t _x7 _x2 _x3 _x4 _x6 _x5
  have h5 : p 1 4 := Classical.byContradiction (fun t => c3827 h t _x26 _x7 _x6 _x5 _x4 _x3 _x2)
  have h6 : ¬ p 1 7 := fun t => c312 h _x3 _x2 h1 h5 t h2
  have h7 : ¬ p 1 5 := fun t => c734 h _x6 _x2 h1 h5 t _x26
  have h8 : ¬ p 1 6 := fun t => c736 h _x5 _x2 h1 h5 t _x26
  have h9 : ¬ p 2 6 := fun t => c3828 h t h8 h7 h5 _x26 h0 h1 h3 _x7 _x5 _x4
  have h10 : ¬ p 2 7 := fun t => c3829 h t _x26 _x7 _x6 _x5 _x4 _x3 _x2
  have h11 : p 3 6 := Classical.byContradiction (fun t => c2387 h h7 h4 t h9 h10 h0)
  have h12 : p 4 6 := Classical.byContradiction (fun t => c2309 h h6 h4 h3 t h9 h10)
  exact c1758 h _x7 _x2 h1 h12 h11 h2
theorem c3831 (_x17 : p 2 6) (_x10 : ¬ p 1 4) (_x26 : ¬ p 5 6) (_x27 : ¬ p 5 7) (_x15 : p 2 4) (_x22 : p 3 7) (_x9 : ¬ p 1 3) (_x7 : p 0 7) (_x6 : p 0 6) (_x4 : p 0 4) (_x3 : p 0 3) : False := by
  have h0 : ¬ p 3 6 := fun t => c1798 h _x7 _x4 _x15 _x17 t _x22
  have h1 : ¬ p 4 7 := fun t => c1796 h _x6 _x3 _x22 t _x15 _x17
  exact c2511 h _x10 _x9 h0 _x26 _x27 h1
theorem c3832 (_x11 : ¬ p 1 5) (_x17 : ¬ p 2 6) (_x10 : ¬ p 1 4) (_x26 : ¬ p 5 6) (_x27 : ¬ p 5 7) (_x15 : p 2 4) (_x22 : p 3 7) (_x19 : ¬ p 3 4) (_x9 : ¬ p 1 3) (_x7 : p 0 7) (_x6 : p 0 6) (_x5 : p 0 5) (_x3 : p 0 3) : False := by
  have h0 : p 2 3 := Classical.byContradiction (fun t => c2135 h _x11 _x10 _x19 t _x17 _x26)
  have h1 : ¬ p 4 5 := fun t => c1750 h _x7 _x5 t _x15 h0 _x22
  have h2 : ¬ p 4 6 := fun t => c1822 h _x7 _x6 t _x15 h0 _x22
  have h3 : p 1 2 := Classical.byContradiction (fun t => c2087 h _x9 t _x17 _x26 h1 _x19)
  have h4 : p 1 7 := Classical.byContradiction (fun t => c2497 h t _x9 _x19 h2 _x26 _x27)
  have h5 : p 2 5 := Classical.byContradiction (fun t => c2107 h _x11 _x9 _x19 h2 _x17 t)
  exact c586 h _x5 _x3 _x22 h4 h3 h5
theorem c3833 (_x18 : p 2 7) (_x11 : p 1 5) (_x10 : ¬ p 1 4) (_x26 : ¬ p 5 6) (_x27 : ¬ p 5 7) (_x15 : p 2 4) (_x22 : p 3 7) (_x19 : ¬ p 3 4) (_x6 : p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) : False := by
  have h0 : ¬ p 3 6 := fun t => c1800 h _x6 _x4 _x15 _x18 _x22 t
  have h1 : ¬ p 1 7 := fun t => c892 h _x5 _x4 _x15 _x18 t _x11
  exact c2521 h h1 _x10 _x19 h0 _x26 _x27
theorem c3834 (_x21 : ¬ p 3 6) (_x18 : ¬ p 2 7) (_x11 : p 1 5) (_x17 : ¬ p 2 6) (_x10 : ¬ p 1 4) (_x26 : ¬ p 5 6) (_x27 : ¬ p 5 7) (_x15 : p 2 4) (_x19 : ¬ p 3 4) (_x7 : p 0 7) (_x2 : p 0 2) : False := by
  have h0 : p 1 7 := Classical.byContradiction (fun t => c2521 h t _x10 _x19 _x21 _x26 _x27)
  have h1 : p 4 5 := Classical.byContradiction (fun t => c2629 h _x18 _x17 _x21 _x19 t _x27)
  exact c858 h _x7 _x2 _x15 h1 _x11 h0
theorem c3835 (_x10 : ¬ p 1 4) (_x7 : p 0 7) (_x6 : p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 5 6 := fun t => c3830 h t _x7 _x6 _x5 _x4 _x3 _x2
  have h1 : ¬ p 5 7 := fun t => c3822 h t _x7 _x6 _x5 _x4 _x3 _x2
  have h2 : p 2 4 := Classical.byContradiction (fun t => c3819 h t _x7 _x6 _x5 _x4 _x3 _x2)
  have h3 : p 3 7 := Classical.byContradiction (fun t => c3802 h t _x7 _x6 _x5 _x4 _x3 _x2)
  have h4 : ¬ p 3 4 := fun t => c3764 h t _x7 _x6 _x5 _x4 _x3 _x2
  have h5 : ¬ p 1 3 := fun t => c3716 h t _x7 _x2 _x3 _x4 _x6 _x5
  have h6 : ¬ p 2 6 := fun t => c3831 h t _x10 h0 h1 h2 h3 h5 _x7 _x6 _x4 _x3
  have h7 : p 1 5 := Classical.byContradiction (fun t => c3832 h t h6 _x10 h0 h1 h2 h3 h4 h5 _x7 _x6 _x5 _x3)
  have h8 : ¬ p 2 7 := fun t => c3833 h t h7 _x10 h0 h1 h2 h3 h4 _x6 _x5 _x4
  have h9 : p 3 6 := Classical.byContradiction (fun t => c3834 h t h8 h7 h6 _x10 h0 h1 h2 h4 _x7 _x2)
  have h10 : ¬ p 4 6 := fun t => c1758 h _x7 _x2 h2 t h9 h3
  have h11 : ¬ p 1 7 := fun t => c1416 h _x6 _x5 h7 t h3 h9
  exact c2497 h h11 h5 h4 h10 h0 h1
theorem c3836 (_x7 : p 0 7) (_x6 : p 0 6) (_x2 : p 0 2) (_x3 : p 0 3) (_x4 : p 0 4) (_x5 : p 0 5) : False := by
  have h0 : ¬ p 1 3 := fun t => c3716 h t _x7 _x2 _x3 _x4 _x6 _x5
  have h1 : ¬ p 3 4 := fun t => c3764 h t _x7 _x6 _x5 _x4 _x3 _x2
  have h2 : p 3 7 := Classical.byContradiction (fun t => c3802 h t _x7 _x6 _x5 _x4 _x3 _x2)
  have h3 : p 2 4 := Classical.byContradiction (fun t => c3819 h t _x7 _x6 _x5 _x4 _x3 _x2)
  have h4 : ¬ p 5 7 := fun t => c3822 h t _x7 _x6 _x5 _x4 _x3 _x2
  have h5 : ¬ p 5 6 := fun t => c3830 h t _x7 _x6 _x5 _x4 _x3 _x2
  have h6 : p 1 4 := Classical.byContradiction (fun t => c3835 h t _x7 _x6 _x5 _x4 _x3 _x2)
  have h7 : ¬ p 1 7 := fun t => c312 h _x3 _x2 h3 h6 t h2
  have h8 : p 4 6 := Classical.byContradiction (fun t => c2497 h h7 h0 h1 t h5 h4)
  have h9 : ¬ p 3 6 := fun t => c1758 h _x7 _x2 h3 h8 t h2
  have h10 : ¬ p 2 3 := fun t => c1822 h _x7 _x6 h8 h3 t h2
  have h11 : ¬ p 2 7 := fun t => c1792 h _x6 _x3 h2 t h3 h8
  have h12 : p 1 2 := Classical.byContradiction (fun t => c2375 h h0 t h11 h4 h5 h9)
  have h13 : p 1 5 := Classical.byContradiction (fun t => c2407 h h7 t h5 h9 h10 h11)
  exact c782 h _x6 _x5 h13 h12 h3 h8
theorem c3837 (_x18 : p 2 7) (_x17 : p 2 6) (_x11 : ¬ p 1 5) (_x27 : p 5 7) (_x22 : ¬ p 3 7) (_x10 : ¬ p 1 4) (_x26 : p 5 6) (_x7 : ¬ p 0 7) (_x6 : p 0 6) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h1 : ¬ p 3 6 := fun t => c1848 h _x3 _x2 _x18 _x27 _x26 t
  have h2 : ¬ p 4 6 := fun t => c1920 h _x4 _x2 _x18 _x27 _x26 t
  have h3 : ¬ p 4 5 := fun t => c1928 h _x6 _x4 t _x27 _x18 _x17
  have h4 : p 0 1 := Classical.byContradiction (fun t => c1301 h _x7 t _x10 h2 h1 _x22)
  have h5 : p 1 6 := Classical.byContradiction (fun t => c2547 h t _x11 h3 h0 _x22 h1)
  exact c1000 h _x2 h4 h5 _x26 _x27 _x18
theorem c3838 (_x17 : p 2 6) (_x9 : ¬ p 1 3) (_x11 : ¬ p 1 5) (_x19 : ¬ p 3 4) (_x27 : p 5 7) (_x22 : ¬ p 3 7) (_x15 : ¬ p 2 4) (_x10 : ¬ p 1 4) (_x26 : p 5 6) (_x7 : ¬ p 0 7) (_x6 : p 0 6) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h1 : p 2 5 := Classical.byContradiction (fun t => c2241 h _x11 _x9 _x22 h0 _x15 t)
  have h2 : ¬ p 2 7 := fun t => c3837 h t _x17 _x11 _x27 _x22 _x10 _x26 _x7 _x6 _x4 _x3 _x2
  have h3 : ¬ p 3 6 := fun t => c3620 h t h2 _x4 _x9 _x26 _x27
  have h4 : p 3 5 := Classical.byContradiction (fun t => c2251 h _x11 _x10 _x15 h2 _x22 t)
  have h5 : p 0 1 := Classical.byContradiction (fun t => c257 h _x7 t _x9 _x19 _x15 h2)
  have h6 : p 1 6 := Classical.byContradiction (fun t => c2327 h t _x10 _x15 h2 _x22 h3)
  exact c400 h _x3 h5 h6 _x17 h1 h4
theorem c3839 (_x9 : ¬ p 1 3) (_x11 : ¬ p 1 5) (_x19 : ¬ p 3 4) (_x27 : p 5 7) (_x22 : ¬ p 3 7) (_x15 : ¬ p 2 4) (_x10 : ¬ p 1 4) (_x26 : p 5 6) (_x7 : ¬ p 0 7) (_x6 : p 0 6) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h1 : p 2 5 := Classical.byContradiction (fun t => c2241 h _x11 _x9 _x22 h0 _x15 t)
  have h2 : ¬ p 2 6 := fun t => c3838 h t _x9 _x11 _x19 _x27 _x22 _x15 _x10 _x26 _x7 _x6 _x4 _x3 _x2
  have h3 : p 1 6 := Classical.byContradiction (fun t => c2323 h t _x9 _x22 h0 _x15 h2)
  have h4 : ¬ p 1 7 := fun t => c1016 h _x6 _x2 h1 _x27 t h3
  have h5 : p 3 6 := Classical.byContradiction (fun t => c2325 h h4 _x10 _x15 h2 t _x22)
  have h6 : ¬ p 2 7 := fun t => c1848 h _x3 _x2 t _x27 _x26 h5
  exact c3595 h _x22 h2 _x10 _x3 _x2 h5 h6 _x4 _x11 _x9 h0 _x26
theorem c3840 (_x11 : ¬ p 1 5) (_x19 : ¬ p 3 4) (_x27 : p 5 7) (_x22 : ¬ p 3 7) (_x15 : ¬ p 2 4) (_x10 : ¬ p 1 4) (_x26 : p 5 6) (_x7 : ¬ p 0 7) (_x6 : p 0 6) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h1 : p 1 3 := Classical.byContradiction (fun t => c3839 h t _x11 _x19 _x27 _x22 _x15 _x10 _x26 _x7 _x6 _x4 _x3 _x2)
  have h2 : ¬ p 1 7 := fun t => c1396 h _x6 _x3 h1 t _x27 _x26
  have h3 : p 2 5 := Classical.byContradiction (fun t => c2271 h h2 _x11 t _x15 _x19 _x22)
  have h4 : ¬ p 1 6 := fun t => c436 h _x3 _x2 h3 _x26 t h1
  have h5 : ¬ p 1 2 := fun t => c446 h _x6 _x3 h1 t h3 _x26
  have h6 : p 2 6 := Classical.byContradiction (fun t => c2343 h h2 h4 t _x15 _x19 _x22)
  have h7 : p 0 1 := Classical.byContradiction (fun t => c245 h _x7 t h5 _x15 _x19 _x22)
  have h8 : p 3 5 := Classical.byContradiction (fun t => c2181 h _x11 h5 _x15 h0 _x22 t)
  exact c380 h _x2 h7 h1 h8 _x26 h6
theorem c3841 (_x11 : p 1 5) (_x27 : p 5 7) (_x22 : ¬ p 3 7) (_x10 : ¬ p 1 4) (_x26 : p 5 6) (_x6 : p 0 6) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 1 3 := Classical.byContradiction (fun t => c3592 h _x11 t _x26 _x27)
  have h1 : ¬ p 4 6 := fun t => c1112 h _x4 _x3 h0 _x11 _x26 t
  have h2 : ¬ p 2 6 := fun t => c444 h _x3 _x2 t _x26 _x11 h0
  have h3 : ¬ p 2 3 := fun t => c422 h _x6 _x2 t h0 _x11 _x26
  have h4 : ¬ p 1 7 := fun t => c1396 h _x6 _x3 h0 t _x27 _x26
  exact c2333 h h4 _x10 h1 h2 h3 _x22
theorem c3842 (_x17 : p 2 6) (_x27 : p 5 7) (_x22 : ¬ p 3 7) (_x15 : ¬ p 2 4) (_x10 : ¬ p 1 4) (_x26 : p 5 6) (_x7 : ¬ p 0 7) (_x6 : p 0 6) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 5 := fun t => c3841 h t _x27 _x22 _x10 _x26 _x6 _x4 _x3 _x2
  have h1 : p 3 4 := Classical.byContradiction (fun t => c3840 h h0 t _x27 _x22 _x15 _x10 _x26 _x7 _x6 _x4 _x3 _x2)
  have h2 : ¬ p 3 5 := fun t => c1558 h _x4 _x2 _x17 _x26 t h1
  have h3 : ¬ p 2 7 := fun t => c3837 h t _x17 h0 _x27 _x22 _x10 _x26 _x7 _x6 _x4 _x3 _x2
  exact c2251 h h0 _x10 _x15 h3 _x22 h2
theorem c3843 (_x9 : ¬ p 1 3) (_x17 : ¬ p 2 6) (_x19 : p 3 4) (_x11 : ¬ p 1 5) (_x27 : p 5 7) (_x22 : ¬ p 3 7) (_x15 : ¬ p 2 4) (_x10 : ¬ p 1 4) (_x26 : p 5 6) (_x6 : p 0 6) (_x4 : p 0 4) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h1 : p 2 5 := Classical.byContradiction (fun t => c2241 h _x11 _x9 _x22 h0 _x15 t)
  have h2 : p 1 6 := Classical.byContradiction (fun t => c2323 h t _x9 _x22 h0 _x15 _x17)
  have h3 : ¬ p 3 6 := fun t => c1546 h _x4 _x2 h1 _x26 t _x19
  have h4 : ¬ p 1 7 := fun t => c1016 h _x6 _x2 h1 _x27 t h2
  exact c2325 h h4 _x10 _x15 _x17 h3 _x22
theorem c3844 (_x27 : p 5 7) (_x22 : ¬ p 3 7) (_x15 : ¬ p 2 4) (_x10 : ¬ p 1 4) (_x26 : p 5 6) (_x6 : p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 0 7 := fun t => c3836 h t _x6 _x2 _x3 _x4 _x5
  have h1 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h2 : ¬ p 1 5 := fun t => c3841 h t _x27 _x22 _x10 _x26 _x6 _x4 _x3 _x2
  have h3 : p 3 4 := Classical.byContradiction (fun t => c3840 h h2 t _x27 _x22 _x15 _x10 _x26 h0 _x6 _x4 _x3 _x2)
  have h4 : ¬ p 2 6 := fun t => c3842 h t _x27 _x22 _x15 _x10 _x26 h0 _x6 _x4 _x3 _x2
  have h5 : p 1 3 := Classical.byContradiction (fun t => c3843 h t h4 h3 h2 _x27 _x22 _x15 _x10 _x26 _x6 _x4 _x2)
  have h6 : ¬ p 1 6 := fun t => c1152 h _x5 _x4 h3 h5 t _x26
  have h7 : p 2 3 := Classical.byContradiction (fun t => c2339 h h6 _x10 h1 _x22 t h4)
  have h8 : ¬ p 2 7 := fun t => c1852 h _x6 _x3 h7 t _x27 _x26
  have h9 : ¬ p 4 5 := fun t => c1514 h _x6 _x2 h7 h3 t _x26
  exact c2475 h h6 h2 h9 h1 h8 h4
theorem c3845 (_x19 : ¬ p 3 4) (_x11 : ¬ p 1 5) (_x22 : ¬ p 3 7) (_x15 : ¬ p 2 4) (_x10 : ¬ p 1 4) (_x26 : p 5 6) (_x6 : p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 5 7 := fun t => c3844 h t _x22 _x15 _x10 _x26 _x6 _x5 _x4 _x3 _x2
  have h1 : p 2 3 := Classical.byContradiction (fun t => c2247 h _x11 _x10 _x15 t _x22 h0)
  have h2 : p 1 2 := Classical.byContradiction (fun t => c2175 h _x11 t _x15 _x19 _x22 h0)
  have h3 : ¬ p 1 3 := fun t => c3677 h _x15 _x26 h0 _x11 _x22 _x19 _x10 t _x6 _x5 _x3 _x2
  have h4 : ¬ p 1 6 := fun t => c456 h _x5 _x3 h1 h2 t _x26
  have h5 : p 2 5 := Classical.byContradiction (fun t => c2243 h _x10 h3 _x22 h0 t _x15)
  have h6 : p 4 6 := Classical.byContradiction (fun t => c2553 h h4 _x11 h0 _x22 _x19 t)
  exact c1568 h _x4 _x3 h1 h5 _x26 h6
theorem c3846 (_x11 : ¬ p 1 5) (_x22 : ¬ p 3 7) (_x15 : ¬ p 2 4) (_x10 : ¬ p 1 4) (_x26 : p 5 6) (_x6 : p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 5 7 := fun t => c3844 h t _x22 _x15 _x10 _x26 _x6 _x5 _x4 _x3 _x2
  have h1 : p 2 3 := Classical.byContradiction (fun t => c2247 h _x11 _x10 _x15 t _x22 h0)
  have h2 : p 3 4 := Classical.byContradiction (fun t => c3845 h t _x11 _x22 _x15 _x10 _x26 _x6 _x5 _x4 _x3 _x2)
  have h3 : p 1 3 := Classical.byContradiction (fun t => c3733 h _x15 h0 _x11 _x26 _x10 _x22 h2 t _x6 _x4)
  have h4 : ¬ p 4 6 := fun t => c1516 h _x5 _x2 h1 h2 t _x26
  have h5 : ¬ p 2 5 := fun t => c1606 h _x6 _x4 h2 h1 t _x26
  have h6 : ¬ p 2 6 := fun t => c1608 h _x5 _x4 h2 h1 t _x26
  have h7 : p 3 6 := Classical.byContradiction (fun t => c3664 h t _x15 h6 h0 _x22 h2 _x11 h3 _x5 _x2)
  have h8 : p 2 7 := Classical.byContradiction (fun t => c2459 h _x11 _x10 h4 h6 t h0)
  have h9 : p 1 7 := Classical.byContradiction (fun t => c2457 h t _x10 h4 h6 h5 h0)
  exact c640 h _x6 _x2 h8 h9 h3 h7
theorem c3847 (_x12 : p 1 6) (_x13 : ¬ p 1 7) (_x9 : ¬ p 1 3) (_x17 : p 2 6) (_x11 : p 1 5) (_x27 : ¬ p 5 7) (_x15 : ¬ p 2 4) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 4 5 := fun t => c752 h _x4 _x2 _x17 _x12 _x11 t
  have h1 : ¬ p 2 3 := fun t => c460 h _x5 _x3 t _x17 _x12 _x11
  exact c2209 h _x13 _x9 h1 _x15 h0 _x27
theorem c3848 (_x21 : ¬ p 3 6) (_x12 : ¬ p 1 6) (_x25 : ¬ p 4 7) (_x17 : p 2 6) (_x11 : p 1 5) (_x27 : ¬ p 5 7) (_x22 : ¬ p 3 7) (_x15 : ¬ p 2 4) (_x10 : ¬ p 1 4) (_x6 : p 0 6) (_x4 : p 0 4) : False := by
  have h0 : p 4 5 := Classical.byContradiction (fun t => c2527 h _x12 _x10 t _x27 _x22 _x21)
  have h1 : p 1 2 := Classical.byContradiction (fun t => c2287 h _x12 t _x15 _x25 _x22 _x21)
  exact c774 h _x6 _x4 h0 _x11 h1 _x17
theorem c3849 (_x21 : p 3 6) (_x16 : p 2 5) (_x17 : p 2 6) (_x19 : ¬ p 3 4) (_x11 : p 1 5) (_x22 : ¬ p 3 7) (_x15 : ¬ p 2 4) (_x7 : ¬ p 0 7) (_x5 : p 0 5) (_x3 : p 0 3) : False := by
  have h0 : ¬ p 1 2 := fun t => c468 h _x5 _x3 _x21 _x17 t _x11
  have h1 : ¬ p 0 1 := fun t => c388 h _x3 t _x11 _x16 _x17 _x21
  exact c245 h _x7 h1 h0 _x15 _x19 _x22
theorem c3850 (_x18 : p 2 7) (_x21 : ¬ p 3 6) (_x17 : p 2 6) (_x22 : ¬ p 3 7) (_x15 : ¬ p 2 4) (_x10 : ¬ p 1 4) (_x26 : p 5 6) (_x6 : p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 1 5 := Classical.byContradiction (fun t => c3846 h t _x22 _x15 _x10 _x26 _x6 _x5 _x4 _x3 _x2)
  have h1 : ¬ p 1 3 := fun t => c444 h _x3 _x2 _x17 _x26 h0 t
  have h2 : ¬ p 5 7 := fun t => c3844 h t _x22 _x15 _x10 _x26 _x6 _x5 _x4 _x3 _x2
  have h3 : ¬ p 1 7 := fun t => c1032 h _x6 _x5 h0 t _x18 _x17
  have h4 : ¬ p 4 7 := fun t => c1938 h _x5 _x4 t _x18 _x17 _x26
  have h5 : ¬ p 1 6 := fun t => c3847 h t h3 h1 _x17 h0 h2 _x15 _x5 _x4 _x3 _x2
  exact c3848 h _x21 h5 h4 _x17 h0 h2 _x22 _x15 _x10 _x6 _x4
theorem c3851 (_x17 : p 2 6) (_x19 : ¬ p 3 4) (_x22 : ¬ p 3 7) (_x15 : ¬ p 2 4) (_x10 : ¬ p 1 4) (_x26 : p 5 6) (_x6 : p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 1 5 := Classical.byContradiction (fun t => c3846 h t _x22 _x15 _x10 _x26 _x6 _x5 _x4 _x3 _x2)
  have h1 : ¬ p 5 7 := fun t => c3844 h t _x22 _x15 _x10 _x26 _x6 _x5 _x4 _x3 _x2
  have h2 : ¬ p 0 7 := fun t => c3836 h t _x6 _x2 _x3 _x4 _x5
  have h3 : ¬ p 1 3 := fun t => c444 h _x3 _x2 _x17 _x26 h0 t
  have h4 : p 2 5 := Classical.byContradiction (fun t => c2243 h _x10 h3 _x22 h1 t _x15)
  have h5 : ¬ p 3 6 := fun t => c3849 h t h4 _x17 _x19 h0 _x22 _x15 h2 _x5 _x3
  have h6 : ¬ p 2 7 := fun t => c3850 h t h5 _x17 _x22 _x15 _x10 _x26 _x6 _x5 _x4 _x3 _x2
  have h7 : p 3 5 := Classical.byContradiction (fun t => c2235 h _x10 h3 t h1 h6 _x15)
  have h8 : p 1 6 := Classical.byContradiction (fun t => c2327 h t _x10 _x15 h6 _x22 h5)
  exact c440 h _x3 _x2 _x17 h8 h0 h7
theorem c3852 (_x13 : ¬ p 1 7) (_x16 : p 2 5) (_x17 : ¬ p 2 6) (_x19 : ¬ p 3 4) (_x11 : p 1 5) (_x22 : ¬ p 3 7) (_x15 : ¬ p 2 4) (_x10 : ¬ p 1 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 1 6 := Classical.byContradiction (fun t => c2343 h _x13 t _x17 _x15 _x19 _x22)
  have h1 : p 3 6 := Classical.byContradiction (fun t => c2325 h _x13 _x10 _x15 _x17 t _x22)
  exact c432 h _x3 _x2 _x16 _x11 h0 h1
theorem c3853 (_x9 : ¬ p 1 3) (_x17 : ¬ p 2 6) (_x19 : ¬ p 3 4) (_x11 : p 1 5) (_x27 : ¬ p 5 7) (_x22 : ¬ p 3 7) (_x15 : ¬ p 2 4) (_x10 : ¬ p 1 4) (_x26 : p 5 6) (_x6 : p 0 6) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 5 := Classical.byContradiction (fun t => c2243 h _x10 _x9 _x22 _x27 t _x15)
  have h1 : p 1 7 := Classical.byContradiction (fun t => c3852 h t h0 _x17 _x19 _x11 _x22 _x15 _x10 _x3 _x2)
  have h2 : ¬ p 2 7 := fun t => c1024 h _x6 _x2 t h1 _x11 _x26
  have h3 : ¬ p 4 7 := fun t => c1480 h _x6 _x4 t h1 _x11 _x26
  have h4 : p 1 6 := Classical.byContradiction (fun t => c2331 h t _x10 _x19 _x22 h2 _x17)
  have h5 : p 3 6 := Classical.byContradiction (fun t => c2315 h _x10 _x9 t _x17 h2 h3)
  exact c432 h _x3 _x2 h0 _x11 h4 h5
theorem c3854 (_x19 : ¬ p 3 4) (_x22 : ¬ p 3 7) (_x15 : ¬ p 2 4) (_x10 : ¬ p 1 4) (_x26 : p 5 6) (_x6 : p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 1 5 := Classical.byContradiction (fun t => c3846 h t _x22 _x15 _x10 _x26 _x6 _x5 _x4 _x3 _x2)
  have h1 : ¬ p 5 7 := fun t => c3844 h t _x22 _x15 _x10 _x26 _x6 _x5 _x4 _x3 _x2
  have h2 : ¬ p 0 7 := fun t => c3836 h t _x6 _x2 _x3 _x4 _x5
  have h3 : ¬ p 2 6 := fun t => c3851 h t _x19 _x22 _x15 _x10 _x26 _x6 _x5 _x4 _x3 _x2
  have h4 : p 1 3 := Classical.byContradiction (fun t => c3853 h t h3 _x19 h0 h1 _x22 _x15 _x10 _x26 _x6 _x4 _x3 _x2)
  have h5 : ¬ p 4 6 := fun t => c1112 h _x4 _x3 h4 h0 _x26 t
  have h6 : ¬ p 2 3 := fun t => c422 h _x6 _x2 t h4 h0 _x26
  have h7 : p 2 5 := Classical.byContradiction (fun t => c2625 h h3 t h1 _x22 _x19 h5)
  have h8 : p 0 1 := Classical.byContradiction (fun t => c265 h h2 t _x10 _x15 h6 _x22)
  have h9 : p 4 5 := Classical.byContradiction (fun t => c2589 h h3 h6 _x22 h1 t h5)
  have h10 : p 1 7 := Classical.byContradiction (fun t => c2333 h t _x10 h5 h3 h6 _x22)
  have h11 : ¬ p 1 6 := fun t => c436 h _x3 _x2 h7 _x26 t h4
  have h12 : ¬ p 4 7 := fun t => c836 h _x2 h8 h10 t h9 h7
  exact c2339 h h11 _x10 h12 _x22 h6 h3
theorem c3855 (_x17 : p 2 6) (_x22 : ¬ p 3 7) (_x15 : ¬ p 2 4) (_x10 : ¬ p 1 4) (_x26 : p 5 6) (_x6 : p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 3 4 := Classical.byContradiction (fun t => c3854 h t _x22 _x15 _x10 _x26 _x6 _x5 _x4 _x3 _x2)
  have h1 : ¬ p 5 7 := fun t => c3844 h t _x22 _x15 _x10 _x26 _x6 _x5 _x4 _x3 _x2
  have h2 : p 1 5 := Classical.byContradiction (fun t => c3846 h t _x22 _x15 _x10 _x26 _x6 _x5 _x4 _x3 _x2)
  have h3 : ¬ p 1 3 := fun t => c1150 h _x6 _x4 h0 t h2 _x26
  have h4 : p 2 5 := Classical.byContradiction (fun t => c2243 h _x10 h3 _x22 h1 t _x15)
  have h5 : ¬ p 2 3 := fun t => c1606 h _x6 _x4 h0 t h4 _x26
  have h6 : ¬ p 3 6 := fun t => c1546 h _x4 _x2 h4 _x26 t h0
  have h7 : ¬ p 4 5 := fun t => c1560 h _x3 _x2 _x17 _x26 t h0
  have h8 : ¬ p 2 7 := fun t => c3850 h t h6 _x17 _x22 _x15 _x10 _x26 _x6 _x5 _x4 _x3 _x2
  exact c2219 h _x10 h3 h5 h8 h1 h7
theorem c3856 (_x22 : ¬ p 3 7) (_x15 : ¬ p 2 4) (_x2 : p 0 2) (_x10 : ¬ p 1 4) (_x26 : p 5 6) (_x6 : p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) : False := by
  have h0 : ¬ p 5 7 := fun t => c3844 h t _x22 _x15 _x10 _x26 _x6 _x5 _x4 _x3 _x2
  have h1 : p 1 5 := Classical.byContradiction (fun t => c3846 h t _x22 _x15 _x10 _x26 _x6 _x5 _x4 _x3 _x2)
  have h2 : p 3 4 := Classical.byContradiction (fun t => c3854 h t _x22 _x15 _x10 _x26 _x6 _x5 _x4 _x3 _x2)
  have h3 : ¬ p 1 3 := fun t => c1150 h _x6 _x4 h2 t h1 _x26
  have h4 : p 2 5 := Classical.byContradiction (fun t => c2243 h _x10 h3 _x22 h0 t _x15)
  have h5 : ¬ p 3 6 := fun t => c1546 h _x4 _x2 h4 _x26 t h2
  have h6 : ¬ p 4 6 := fun t => c1548 h _x3 _x2 h4 _x26 t h2
  have h7 : ¬ p 2 6 := fun t => c3855 h t _x22 _x15 _x10 _x26 _x6 _x5 _x4 _x3 _x2
  have h8 : p 1 7 := Classical.byContradiction (fun t => c2325 h t _x10 _x15 h7 h5 _x22)
  have h9 : p 2 7 := Classical.byContradiction (fun t => c2321 h _x10 h3 _x22 t h7 h6)
  exact c1024 h _x6 _x2 h9 h8 h1 _x26
theorem c3857 (_x27 : p 5 7) (_x15 : ¬ p 2 4) (_x10 : ¬ p 1 4) (_x26 : p 5 6) (_x6 : p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 3 7 := Classical.byContradiction (fun t => c3856 h t _x15 _x2 _x10 _x26 _x6 _x5 _x4 _x3)
  have h1 : ¬ p 0 7 := fun t => c3836 h t _x6 _x2 _x3 _x4 _x5
  have h2 : ¬ p 3 4 := fun t => c1996 h _x6 _x4 t h0 _x27 _x26
  have h3 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h4 : ¬ p 2 3 := fun t => c1828 h _x6 _x2 t h0 _x27 _x26
  have h5 : p 1 3 := Classical.byContradiction (fun t => c3803 h _x26 _x10 _x27 _x15 h0 h2 t _x6 _x4 _x3 _x2)
  have h6 : ¬ p 0 1 := fun t => c1372 h _x6 t h5 h0 _x27 _x26
  have h7 : ¬ p 1 2 := fun t => c532 h _x5 _x2 t h5 h0 _x27
  exact c241 h h1 h6 h7 h4 h2 h3
theorem c3858 (_x17 : p 2 6) (_x19 : ¬ p 3 4) (_x9 : ¬ p 1 3) (_x15 : ¬ p 2 4) (_x10 : ¬ p 1 4) (_x26 : p 5 6) (_x6 : p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 5 7 := fun t => c3857 h t _x15 _x10 _x26 _x6 _x5 _x4 _x3 _x2
  have h1 : p 3 7 := Classical.byContradiction (fun t => c3856 h t _x15 _x2 _x10 _x26 _x6 _x5 _x4 _x3)
  have h2 : ¬ p 0 7 := fun t => c3836 h t _x6 _x2 _x3 _x4 _x5
  have h3 : ¬ p 2 7 := fun t => c1866 h _x5 _x3 h1 t _x17 _x26
  have h4 : p 1 5 := Classical.byContradiction (fun t => c2223 h t _x9 _x19 _x15 h3 h0)
  have h5 : p 3 5 := Classical.byContradiction (fun t => c2235 h _x10 _x9 t h0 h3 _x15)
  have h6 : p 0 1 := Classical.byContradiction (fun t => c257 h h2 t _x9 _x19 _x15 h3)
  have h7 : ¬ p 1 7 := fun t => c1408 h _x6 _x3 h1 t h4 _x26
  have h8 : ¬ p 1 6 := fun t => c440 h _x3 _x2 _x17 t h4 h5
  have h9 : ¬ p 4 7 := fun t => c2008 h _x6 _x4 t h1 h5 _x26
  have h10 : ¬ p 2 3 := fun t => c394 h _x3 h6 h4 _x26 _x17 t
  have h11 : ¬ p 3 6 := fun t => c392 h _x2 h6 h4 h5 t _x17
  exact c2345 h h7 h8 h11 h10 _x15 h9
theorem c3859 (_x19 : ¬ p 3 4) (_x9 : ¬ p 1 3) (_x15 : ¬ p 2 4) (_x10 : ¬ p 1 4) (_x26 : p 5 6) (_x6 : p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 5 7 := fun t => c3857 h t _x15 _x10 _x26 _x6 _x5 _x4 _x3 _x2
  have h1 : p 3 7 := Classical.byContradiction (fun t => c3856 h t _x15 _x2 _x10 _x26 _x6 _x5 _x4 _x3)
  have h2 : ¬ p 2 6 := fun t => c3858 h t _x19 _x9 _x15 _x10 _x26 _x6 _x5 _x4 _x3 _x2
  have h3 : p 1 5 := Classical.byContradiction (fun t => c3809 h t h2 _x26 _x10 h0 _x15 h1 _x19 _x9 _x6 _x5 _x3 _x2)
  have h4 : ¬ p 1 7 := fun t => c1408 h _x6 _x3 h1 t h3 _x26
  have h5 : p 2 5 := Classical.byContradiction (fun t => c2221 h h4 _x9 _x19 _x15 t h0)
  have h6 : ¬ p 2 7 := fun t => c1864 h _x6 _x3 h1 t h5 _x26
  have h7 : p 3 5 := Classical.byContradiction (fun t => c2235 h _x10 _x9 t h0 h6 _x15)
  have h8 : p 4 6 := Classical.byContradiction (fun t => c2309 h h4 _x9 _x19 t h2 h6)
  have h9 : p 3 6 := Classical.byContradiction (fun t => c2329 h h4 _x10 _x19 t h2 h6)
  exact c1540 h _x4 _x2 h5 h7 h9 h8
theorem c3860 (_x18 : p 2 7) (_x11 : ¬ p 1 5) (_x17 : ¬ p 2 6) (_x19 : p 3 4) (_x9 : ¬ p 1 3) (_x27 : ¬ p 5 7) (_x22 : p 3 7) (_x10 : ¬ p 1 4) (_x26 : p 5 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 3 6 := fun t => c1844 h _x5 _x2 _x18 _x22 t _x26
  have h1 : ¬ p 2 5 := fun t => c1732 h _x5 _x4 _x19 _x22 _x18 t
  exact c3755 h h0 _x11 _x17 _x27 h1 _x10 _x22 _x19 _x9 _x5 _x2
theorem c3861 (_x11 : ¬ p 1 5) (_x19 : p 3 4) (_x9 : ¬ p 1 3) (_x27 : ¬ p 5 7) (_x22 : p 3 7) (_x15 : ¬ p 2 4) (_x10 : ¬ p 1 4) (_x26 : p 5 6) (_x6 : p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 2 6 := fun t => c3748 h t _x15 _x26 _x10 _x22 _x19 _x9 _x6 _x4 _x2
  have h1 : ¬ p 2 7 := fun t => c3860 h t _x11 h0 _x19 _x9 _x27 _x22 _x10 _x26 _x5 _x4 _x2
  have h2 : p 3 5 := Classical.byContradiction (fun t => c2235 h _x10 _x9 t _x27 h1 _x15)
  have h3 : p 4 6 := Classical.byContradiction (fun t => c2459 h _x11 _x10 t h0 h1 _x27)
  have h4 : ¬ p 4 7 := fun t => c2008 h _x6 _x4 t _x22 h2 _x26
  have h5 : ¬ p 2 3 := fun t => c1516 h _x5 _x2 t _x19 h3 _x26
  exact c2211 h _x11 _x9 h5 _x15 h4 _x27
theorem c3862 (_x18 : p 2 7) (_x17 : ¬ p 2 6) (_x19 : p 3 4) (_x9 : ¬ p 1 3) (_x22 : p 3 7) (_x10 : ¬ p 1 4) (_x26 : p 5 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 3 6 := fun t => c1844 h _x5 _x2 _x18 _x22 t _x26
  have h1 : ¬ p 2 5 := fun t => c1732 h _x5 _x4 _x19 _x22 _x18 t
  have h2 : ¬ p 4 5 := fun t => c1670 h _x5 _x2 _x18 _x22 _x19 t
  exact c2119 h _x10 _x9 h0 _x17 h1 h2
theorem c3863 (_x9 : ¬ p 1 3) (_x15 : ¬ p 2 4) (_x10 : ¬ p 1 4) (_x26 : p 5 6) (_x6 : p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 5 7 := fun t => c3857 h t _x15 _x10 _x26 _x6 _x5 _x4 _x3 _x2
  have h1 : p 3 7 := Classical.byContradiction (fun t => c3856 h t _x15 _x2 _x10 _x26 _x6 _x5 _x4 _x3)
  have h2 : p 3 4 := Classical.byContradiction (fun t => c3859 h t _x9 _x15 _x10 _x26 _x6 _x5 _x4 _x3 _x2)
  have h3 : ¬ p 2 6 := fun t => c3748 h t _x15 _x26 _x10 h1 h2 _x9 _x6 _x4 _x2
  have h4 : p 1 5 := Classical.byContradiction (fun t => c3861 h t h2 _x9 h0 h1 _x15 _x10 _x26 _x6 _x5 _x4 _x2)
  have h5 : ¬ p 2 7 := fun t => c3862 h t h3 h2 _x9 h1 _x10 _x26 _x5 _x4 _x2
  have h6 : p 3 5 := Classical.byContradiction (fun t => c2235 h _x10 _x9 t h0 h5 _x15)
  have h7 : ¬ p 1 6 := fun t => c1154 h _x6 _x4 h2 h6 h4 t
  have h8 : ¬ p 4 7 := fun t => c2008 h _x6 _x4 t h1 h6 _x26
  have h9 : p 2 5 := Classical.byContradiction (fun t => c2467 h h7 _x10 h8 h0 t h3)
  have h10 : p 3 6 := Classical.byContradiction (fun t => c2315 h _x10 _x9 t h3 h5 h8)
  exact c1546 h _x4 _x2 h9 _x26 h10 h2
theorem c3864 (_x17 : p 2 6) (_x19 : ¬ p 3 4) (_x9 : p 1 3) (_x27 : ¬ p 5 7) (_x22 : p 3 7) (_x15 : ¬ p 2 4) (_x10 : ¬ p 1 4) (_x26 : p 5 6) (_x7 : ¬ p 0 7) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 5 := fun t => c444 h _x3 _x2 _x17 _x26 t _x9
  have h1 : ¬ p 2 7 := fun t => c1866 h _x5 _x3 _x22 t _x17 _x26
  have h2 : p 2 3 := Classical.byContradiction (fun t => c2255 h h0 _x10 _x19 t h1 _x27)
  have h3 : ¬ p 0 1 := fun t => c376 h _x5 t _x9 h2 _x17 _x26
  have h4 : ¬ p 4 5 := fun t => c1572 h _x4 _x3 h2 _x17 _x26 t
  exact c821 h _x7 h3 h0 h4 _x15 h1
theorem c3865 (_x11 : ¬ p 1 5) (_x19 : ¬ p 3 4) (_x15 : ¬ p 2 4) (_x10 : ¬ p 1 4) (_x26 : p 5 6) (_x6 : p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 0 7 := fun t => c3836 h t _x6 _x2 _x3 _x4 _x5
  have h1 : p 3 7 := Classical.byContradiction (fun t => c3856 h t _x15 _x2 _x10 _x26 _x6 _x5 _x4 _x3)
  have h2 : ¬ p 5 7 := fun t => c3857 h t _x15 _x10 _x26 _x6 _x5 _x4 _x3 _x2
  have h3 : p 1 3 := Classical.byContradiction (fun t => c3863 h t _x15 _x10 _x26 _x6 _x5 _x4 _x3 _x2)
  have h4 : ¬ p 2 6 := fun t => c3864 h t _x19 h3 h2 h1 _x15 _x10 _x26 h0 _x5 _x4 _x3 _x2
  have h5 : ¬ p 2 7 := fun t => c3823 h t h4 _x11 _x10 _x26 h1 _x19 _x6 _x5 _x3 _x2
  have h6 : p 1 6 := Classical.byContradiction (fun t => c3693 h _x15 h4 t _x26 h2 _x11 h1 _x19 _x6 _x4)
  have h7 : p 2 3 := Classical.byContradiction (fun t => c2255 h _x11 _x10 _x19 t h5 h2)
  exact c424 h _x5 _x2 h7 h3 h6 _x26
theorem c3866 (_x19 : ¬ p 3 4) (_x15 : ¬ p 2 4) (_x10 : ¬ p 1 4) (_x26 : p 5 6) (_x6 : p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 1 3 := Classical.byContradiction (fun t => c3863 h t _x15 _x10 _x26 _x6 _x5 _x4 _x3 _x2)
  have h1 : ¬ p 5 7 := fun t => c3857 h t _x15 _x10 _x26 _x6 _x5 _x4 _x3 _x2
  have h2 : p 3 7 := Classical.byContradiction (fun t => c3856 h t _x15 _x2 _x10 _x26 _x6 _x5 _x4 _x3)
  have h3 : ¬ p 0 7 := fun t => c3836 h t _x6 _x2 _x3 _x4 _x5
  have h4 : ¬ p 2 6 := fun t => c3864 h t _x19 h0 h1 h2 _x15 _x10 _x26 h3 _x5 _x4 _x3 _x2
  have h5 : p 1 5 := Classical.byContradiction (fun t => c3865 h t _x19 _x15 _x10 _x26 _x6 _x5 _x4 _x3 _x2)
  have h6 : ¬ p 2 7 := fun t => c562 h _x5 _x2 t h2 h0 h5
  have h7 : ¬ p 1 7 := fun t => c1408 h _x6 _x3 h2 t h5 _x26
  have h8 : ¬ p 4 6 := fun t => c1112 h _x4 _x3 h0 h5 _x26 t
  have h9 : ¬ p 2 3 := fun t => c422 h _x6 _x2 t h0 h5 _x26
  have h10 : p 0 1 := Classical.byContradiction (fun t => c269 h h3 t _x10 _x19 h9 h6)
  have h11 : p 3 6 := Classical.byContradiction (fun t => c2329 h h7 _x10 _x19 t h4 h6)
  have h12 : p 2 5 := Classical.byContradiction (fun t => c2457 h h7 _x10 h8 h4 t h1)
  exact c384 h _x2 h10 h0 h11 _x26 h12
theorem c3867 (_x17 : p 2 6) (_x15 : ¬ p 2 4) (_x10 : ¬ p 1 4) (_x26 : p 5 6) (_x6 : p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 1 3 := Classical.byContradiction (fun t => c3863 h t _x15 _x10 _x26 _x6 _x5 _x4 _x3 _x2)
  have h1 : p 3 4 := Classical.byContradiction (fun t => c3866 h t _x15 _x10 _x26 _x6 _x5 _x4 _x3 _x2)
  have h2 : ¬ p 1 6 := fun t => c1152 h _x5 _x4 h1 h0 t _x26
  have h3 : ¬ p 1 5 := fun t => c1150 h _x6 _x4 h1 h0 t _x26
  have h4 : ¬ p 5 7 := fun t => c3857 h t _x15 _x10 _x26 _x6 _x5 _x4 _x3 _x2
  have h5 : p 3 7 := Classical.byContradiction (fun t => c3856 h t _x15 _x2 _x10 _x26 _x6 _x5 _x4 _x3)
  have h6 : ¬ p 0 7 := fun t => c3836 h t _x6 _x2 _x3 _x4 _x5
  have h7 : ¬ p 4 5 := fun t => c1560 h _x3 _x2 _x17 _x26 t h1
  have h8 : ¬ p 2 7 := fun t => c1804 h _x6 _x4 h1 h5 t _x17
  have h9 : ¬ p 3 5 := fun t => c1558 h _x4 _x2 _x17 _x26 t h1
  have h10 : ¬ p 2 3 := fun t => c1608 h _x5 _x4 h1 t _x17 _x26
  have h11 : p 0 1 := Classical.byContradiction (fun t => c821 h h6 t h3 h7 _x15 h8)
  have h12 : p 4 6 := Classical.byContradiction (fun t => c2481 h h2 h3 h4 h8 _x15 t)
  have h13 : p 4 7 := Classical.byContradiction (fun t => c2265 h h3 _x10 t h8 h10 h9)
  have h14 : p 1 7 := Classical.byContradiction (fun t => c2263 h t _x10 h7 h9 h10 h8)
  exact c1460 h _x5 h11 h14 h13 h12 _x26
theorem c3868 (_x15 : ¬ p 2 4) (_x10 : ¬ p 1 4) (_x2 : p 0 2) (_x3 : p 0 3) (_x26 : p 5 6) (_x6 : p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) : False := by
  have h0 : p 3 7 := Classical.byContradiction (fun t => c3856 h t _x15 _x2 _x10 _x26 _x6 _x5 _x4 _x3)
  have h1 : ¬ p 5 7 := fun t => c3857 h t _x15 _x10 _x26 _x6 _x5 _x4 _x3 _x2
  have h2 : p 1 3 := Classical.byContradiction (fun t => c3863 h t _x15 _x10 _x26 _x6 _x5 _x4 _x3 _x2)
  have h3 : p 3 4 := Classical.byContradiction (fun t => c3866 h t _x15 _x10 _x26 _x6 _x5 _x4 _x3 _x2)
  have h4 : ¬ p 1 5 := fun t => c1150 h _x6 _x4 h3 h2 t _x26
  have h5 : ¬ p 1 6 := fun t => c1152 h _x5 _x4 h3 h2 t _x26
  have h6 : ¬ p 2 6 := fun t => c3867 h t _x15 _x10 _x26 _x6 _x5 _x4 _x3 _x2
  have h7 : p 4 7 := Classical.byContradiction (fun t => c2483 h h5 h4 h1 t _x15 h6)
  have h8 : ¬ p 3 6 := fun t => c2010 h _x5 _x4 h7 h0 t _x26
  have h9 : ¬ p 3 5 := fun t => c2008 h _x6 _x4 h7 h0 t _x26
  exact c2131 h h4 _x10 _x15 h6 h8 h9
theorem c3869 (_x20 : ¬ p 3 5) (_x19 : ¬ p 3 4) (_x11 : ¬ p 1 5) (_x18 : ¬ p 2 7) (_x25 : ¬ p 4 7) (_x22 : ¬ p 3 7) (_x15 : p 2 4) (_x10 : ¬ p 1 4) (_x26 : p 5 6) (_x6 : p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) : False := by
  have h0 : p 2 5 := Classical.byContradiction (fun t => c2259 h _x11 _x10 _x19 _x22 _x18 t)
  have h1 : ¬ p 3 6 := fun t => c1596 h _x4 _x3 t _x26 h0 _x15
  have h2 : p 2 3 := Classical.byContradiction (fun t => c2265 h _x11 _x10 _x25 _x18 t _x20)
  have h3 : p 1 2 := Classical.byContradiction (fun t => c2201 h _x11 t _x18 _x25 _x19 _x20)
  have h4 : ¬ p 4 5 := fun t => c1562 h _x6 _x3 h2 _x15 t _x26
  have h5 : ¬ p 1 6 := fun t => c768 h _x5 _x4 _x15 h3 t _x26
  exact c2547 h h5 _x11 h4 _x25 _x22 h1
theorem c3870 (_x19 : ¬ p 3 4) (_x27 : p 5 7) (_x22 : ¬ p 3 7) (_x10 : ¬ p 1 4) (_x26 : p 5 6) (_x6 : p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 5 := fun t => c3841 h t _x27 _x22 _x10 _x26 _x6 _x4 _x3 _x2
  have h1 : p 2 4 := Classical.byContradiction (fun t => c3868 h t _x10 _x2 _x3 _x26 _x6 _x5 _x4)
  have h2 : ¬ p 2 7 := fun t => c1924 h _x6 _x4 h1 t _x27 _x26
  have h3 : ¬ p 4 7 := fun t => c1900 h _x6 _x2 h1 t _x27 _x26
  have h4 : p 2 5 := Classical.byContradiction (fun t => c2259 h h0 _x10 _x19 _x22 h2 t)
  have h5 : ¬ p 3 6 := fun t => c1596 h _x4 _x3 t _x26 h4 h1
  have h6 : p 3 5 := Classical.byContradiction (fun t => c3869 h t _x19 h0 h2 h3 _x22 h1 _x10 _x26 _x6 _x5 _x4 _x3)
  have h7 : ¬ p 2 3 := fun t => c1598 h _x6 _x4 h1 t h6 _x26
  have h8 : ¬ p 4 6 := fun t => c1536 h _x3 _x2 h1 t _x26 h6
  have h9 : p 1 6 := Classical.byContradiction (fun t => c2337 h t _x10 h3 h2 h7 h5)
  have h10 : p 1 3 := Classical.byContradiction (fun t => c3125 h h1 _x10 _x3 t _x22 h6 _x4 h8 _x26 _x27)
  exact c436 h _x3 _x2 h4 _x26 h9 h10
theorem c3871 (_x27 : p 5 7) (_x22 : ¬ p 3 7) (_x10 : ¬ p 1 4) (_x26 : p 5 6) (_x6 : p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 4 := Classical.byContradiction (fun t => c3868 h t _x10 _x2 _x3 _x26 _x6 _x5 _x4)
  have h1 : ¬ p 4 7 := fun t => c1900 h _x6 _x2 h0 t _x27 _x26
  have h2 : ¬ p 2 7 := fun t => c1924 h _x6 _x4 h0 t _x27 _x26
  have h3 : ¬ p 1 5 := fun t => c3841 h t _x27 _x22 _x10 _x26 _x6 _x4 _x3 _x2
  have h4 : p 3 4 := Classical.byContradiction (fun t => c3870 h t _x27 _x22 _x10 _x26 _x6 _x5 _x4 _x3 _x2)
  have h5 : ¬ p 3 5 := fun t => c1526 h _x6 _x2 h0 h4 t _x26
  have h6 : ¬ p 3 6 := fun t => c1528 h _x5 _x2 h0 h4 t _x26
  have h7 : ¬ p 2 6 := fun t => c1576 h _x5 _x3 h4 h0 t _x26
  have h8 : p 2 3 := Classical.byContradiction (fun t => c2265 h h3 _x10 h1 h2 t h5)
  have h9 : p 4 5 := Classical.byContradiction (fun t => c2631 h h2 h7 h6 h5 t h1)
  exact c1562 h _x6 _x3 h8 h0 h9 _x26
theorem c3872 (_x11 : ¬ p 1 5) (_x19 : ¬ p 3 4) (_x27 : ¬ p 5 7) (_x22 : ¬ p 3 7) (_x15 : p 2 4) (_x10 : ¬ p 1 4) (_x26 : p 5 6) (_x7 : ¬ p 0 7) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 4 6 := Classical.byContradiction (fun t => c3784 h t _x11 _x26 _x27 _x15 _x10 _x22 _x19 _x5 _x4 _x3)
  have h1 : ¬ p 3 5 := fun t => c1536 h _x3 _x2 _x15 h0 _x26 t
  have h2 : ¬ p 2 3 := fun t => c1564 h _x5 _x3 t _x15 h0 _x26
  have h3 : p 0 1 := Classical.byContradiction (fun t => c1189 h _x7 t _x10 _x19 h1 _x27)
  have h4 : p 2 7 := Classical.byContradiction (fun t => c2255 h _x11 _x10 _x19 h2 t _x27)
  have h5 : ¬ p 1 2 := fun t => c676 h _x5 h3 t _x15 h0 _x26
  have h6 : ¬ p 4 7 := fun t => c1916 h _x5 _x2 h4 t h0 _x26
  exact c2163 h _x11 h5 h2 _x19 h6 _x27
theorem c3873 (_x17 : p 2 6) (_x11 : p 1 5) (_x19 : ¬ p 3 4) (_x27 : ¬ p 5 7) (_x15 : p 2 4) (_x10 : ¬ p 1 4) (_x26 : p 5 6) (_x7 : ¬ p 0 7) (_x4 : p 0 4) (_x3 : p 0 3) : False := by
  have h0 : ¬ p 3 5 := fun t => c1588 h _x4 _x3 t _x26 _x17 _x15
  have h1 : ¬ p 0 1 := fun t => c706 h _x4 t _x11 _x26 _x17 _x15
  exact c1189 h _x7 h1 _x10 _x19 h0 _x27
theorem c3874 (_x19 : ¬ p 3 4) (_x22 : ¬ p 3 7) (_x10 : ¬ p 1 4) (_x26 : p 5 6) (_x6 : p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 5 7 := fun t => c3871 h t _x22 _x10 _x26 _x6 _x5 _x4 _x3 _x2
  have h1 : p 2 4 := Classical.byContradiction (fun t => c3868 h t _x10 _x2 _x3 _x26 _x6 _x5 _x4)
  have h2 : ¬ p 0 7 := fun t => c3836 h t _x6 _x2 _x3 _x4 _x5
  have h3 : p 1 5 := Classical.byContradiction (fun t => c3872 h t _x19 h0 _x22 h1 _x10 _x26 h2 _x5 _x4 _x3 _x2)
  have h4 : ¬ p 1 2 := fun t => c766 h _x6 _x4 h1 t h3 _x26
  have h5 : p 2 5 := Classical.byContradiction (fun t => c2193 h _x10 h4 t h0 _x22 _x19)
  have h6 : ¬ p 3 6 := fun t => c1596 h _x4 _x3 t _x26 h5 h1
  have h7 : ¬ p 1 6 := fun t => c770 h _x6 _x4 h1 h5 h3 t
  have h8 : ¬ p 2 6 := fun t => c3873 h t h3 _x19 h0 h1 _x10 _x26 h2 _x4 _x3
  have h9 : p 2 7 := Classical.byContradiction (fun t => c2331 h h7 _x10 _x19 _x22 t h8)
  have h10 : p 4 7 := Classical.byContradiction (fun t => c2291 h _x10 h4 h8 h6 _x22 t)
  exact c1936 h _x6 _x4 h10 h9 h5 _x26
theorem c3875 (_x11 : ¬ p 1 5) (_x22 : ¬ p 3 7) (_x10 : ¬ p 1 4) (_x26 : p 5 6) (_x6 : p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 4 := Classical.byContradiction (fun t => c3868 h t _x10 _x2 _x3 _x26 _x6 _x5 _x4)
  have h1 : p 3 4 := Classical.byContradiction (fun t => c3874 h t _x22 _x10 _x26 _x6 _x5 _x4 _x3 _x2)
  have h2 : ¬ p 2 6 := fun t => c1576 h _x5 _x3 h1 h0 t _x26
  have h3 : ¬ p 2 5 := fun t => c1574 h _x6 _x3 h1 h0 t _x26
  have h4 : ¬ p 3 6 := fun t => c1528 h _x5 _x2 h0 h1 t _x26
  have h5 : ¬ p 5 7 := fun t => c3871 h t _x22 _x10 _x26 _x6 _x5 _x4 _x3 _x2
  have h6 : ¬ p 1 3 := fun t => c3704 h h0 h5 _x11 _x26 _x22 h1 _x10 t _x6 _x5 _x3 _x2
  have h7 : p 1 2 := Classical.byContradiction (fun t => c2363 h _x11 t h2 h4 _x22 h5)
  have h8 : p 1 6 := Classical.byContradiction (fun t => c2395 h t h6 _x22 h5 h3 h2)
  exact c768 h _x5 _x4 h0 h7 h8 _x26
theorem c3876 (_x22 : ¬ p 3 7) (_x10 : ¬ p 1 4) (_x26 : p 5 6) (_x6 : p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 4 := Classical.byContradiction (fun t => c3868 h t _x10 _x2 _x3 _x26 _x6 _x5 _x4)
  have h1 : ¬ p 5 7 := fun t => c3871 h t _x22 _x10 _x26 _x6 _x5 _x4 _x3 _x2
  have h2 : p 3 4 := Classical.byContradiction (fun t => c3874 h t _x22 _x10 _x26 _x6 _x5 _x4 _x3 _x2)
  have h3 : ¬ p 3 5 := fun t => c1526 h _x6 _x2 h0 h2 t _x26
  have h4 : ¬ p 2 5 := fun t => c1574 h _x6 _x3 h2 h0 t _x26
  have h5 : ¬ p 2 6 := fun t => c1576 h _x5 _x3 h2 h0 t _x26
  have h6 : p 1 5 := Classical.byContradiction (fun t => c3875 h t _x22 _x10 _x26 _x6 _x5 _x4 _x3 _x2)
  have h7 : ¬ p 1 3 := fun t => c74 h _x5 _x2 h0 h2 t h6
  have h8 : p 4 6 := Classical.byContradiction (fun t => c2111 h _x10 h7 h3 h4 h5 t)
  have h9 : p 1 6 := Classical.byContradiction (fun t => c2395 h t h7 _x22 h1 h4 h5)
  exact c1124 h _x5 _x3 h2 h8 h9 h6
theorem c3877 (_x27 : p 5 7) (_x22 : p 3 7) (_x15 : p 2 4) (_x10 : ¬ p 1 4) (_x26 : p 5 6) (_x7 : ¬ p 0 7) (_x6 : p 0 6) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 3 4 := fun t => c1996 h _x6 _x4 t _x22 _x27 _x26
  have h1 : ¬ p 2 5 := fun t => c1716 h _x4 _x3 _x22 _x27 t _x15
  have h2 : ¬ p 4 5 := fun t => c1652 h _x3 _x2 _x15 t _x27 _x22
  have h3 : ¬ p 2 6 := fun t => c1840 h _x3 _x2 t _x26 _x27 _x22
  have h4 : ¬ p 4 7 := fun t => c1900 h _x6 _x2 _x15 t _x27 _x26
  have h5 : ¬ p 2 7 := fun t => c1924 h _x6 _x4 _x15 t _x27 _x26
  have h6 : p 0 1 := Classical.byContradiction (fun t => c809 h _x7 t _x10 h2 h1 h5)
  have h7 : ¬ p 1 6 := fun t => c1384 h _x3 h6 t _x26 _x27 _x22
  have h8 : ¬ p 1 3 := fun t => c1372 h _x6 h6 t _x22 _x27 _x26
  exact c2311 h h7 h8 h0 h4 h5 h3
theorem c3878 (_x17 : p 2 6) (_x19 : ¬ p 3 4) (_x27 : ¬ p 5 7) (_x22 : p 3 7) (_x15 : p 2 4) (_x10 : ¬ p 1 4) (_x26 : p 5 6) (_x7 : ¬ p 0 7) (_x6 : p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) : False := by
  have h0 : ¬ p 2 7 := fun t => c1866 h _x5 _x3 _x22 t _x17 _x26
  have h1 : ¬ p 3 5 := fun t => c1588 h _x4 _x3 t _x26 _x17 _x15
  have h2 : ¬ p 4 7 := fun t => c1796 h _x6 _x3 _x22 t _x15 _x17
  have h3 : ¬ p 1 5 := fun t => c3873 h _x17 t _x19 _x27 _x15 _x10 _x26 _x7 _x4 _x3
  have h4 : p 0 1 := Classical.byContradiction (fun t => c1189 h _x7 t _x10 _x19 h1 _x27)
  have h5 : p 1 2 := Classical.byContradiction (fun t => c2201 h h3 t h0 h2 _x19 h1)
  have h6 : p 2 3 := Classical.byContradiction (fun t => c2255 h h3 _x10 _x19 t h0 _x27)
  have h7 : ¬ p 1 3 := fun t => c376 h _x5 h4 t h6 _x17 _x26
  have h8 : ¬ p 4 6 := fun t => c676 h _x5 h4 h5 _x15 t _x26
  have h9 : ¬ p 3 6 := fun t => c364 h _x5 h4 h5 h6 t _x26
  exact c2507 h h3 h7 h9 h8 h2 _x27
theorem c3879 (_x11 : ¬ p 1 5) (_x17 : ¬ p 2 6) (_x19 : ¬ p 3 4) (_x27 : ¬ p 5 7) (_x22 : p 3 7) (_x15 : p 2 4) (_x10 : ¬ p 1 4) (_x26 : p 5 6) (_x6 : p 0 6) (_x5 : p 0 5) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 2 7 := fun t => c3823 h t _x17 _x11 _x10 _x26 _x22 _x19 _x6 _x5 _x3 _x2
  have h1 : p 2 3 := Classical.byContradiction (fun t => c2255 h _x11 _x10 _x19 t h0 _x27)
  have h2 : p 4 6 := Classical.byContradiction (fun t => c2459 h _x11 _x10 t _x17 h0 _x27)
  exact c1564 h _x5 _x3 h1 _x15 h2 _x26
theorem c3880 (_x18 : p 2 7) (_x11 : p 1 5) (_x17 : ¬ p 2 6) (_x22 : p 3 7) (_x15 : p 2 4) (_x10 : ¬ p 1 4) (_x26 : p 5 6) (_x6 : p 0 6) (_x5 : p 0 5) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 3 := fun t => c562 h _x5 _x2 _x18 _x22 t _x11
  have h1 : ¬ p 3 5 := fun t => c1842 h _x6 _x2 _x18 _x22 t _x26
  have h2 : ¬ p 2 5 := fun t => c1864 h _x6 _x3 _x22 _x18 t _x26
  have h3 : ¬ p 4 6 := fun t => c1792 h _x6 _x3 _x22 _x18 _x15 t
  exact c2111 h _x10 h0 h1 h2 _x17 h3
theorem c3881 (_x19 : ¬ p 3 4) (_x10 : ¬ p 1 4) (_x26 : p 5 6) (_x6 : p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 0 7 := fun t => c3836 h t _x6 _x2 _x3 _x4 _x5
  have h1 : p 2 4 := Classical.byContradiction (fun t => c3868 h t _x10 _x2 _x3 _x26 _x6 _x5 _x4)
  have h2 : p 3 7 := Classical.byContradiction (fun t => c3876 h t _x10 _x26 _x6 _x5 _x4 _x3 _x2)
  have h3 : ¬ p 5 7 := fun t => c3877 h t h2 h1 _x10 _x26 h0 _x6 _x4 _x3 _x2
  have h4 : ¬ p 2 6 := fun t => c3878 h t _x19 h3 h2 h1 _x10 _x26 h0 _x6 _x5 _x4 _x3
  have h5 : p 1 5 := Classical.byContradiction (fun t => c3879 h t h4 _x19 h3 h2 h1 _x10 _x26 _x6 _x5 _x3 _x2)
  have h6 : ¬ p 1 7 := fun t => c1408 h _x6 _x3 h2 t h5 _x26
  have h7 : ¬ p 2 7 := fun t => c3880 h t h5 h4 h2 h1 _x10 _x26 _x6 _x5 _x3 _x2
  have h8 : p 3 6 := Classical.byContradiction (fun t => c2329 h h6 _x10 _x19 t h4 h7)
  have h9 : ¬ p 2 3 := fun t => c1600 h _x5 _x4 h1 t h8 _x26
  have h10 : ¬ p 2 5 := fun t => c1596 h _x4 _x3 h8 _x26 t h1
  exact c2253 h h6 _x10 _x19 h9 h10 h3
theorem c3882 (_x9 : p 1 3) (_x17 : ¬ p 2 6) (_x16 : ¬ p 2 5) (_x21 : ¬ p 3 6) (_x20 : ¬ p 3 5) (_x19 : p 3 4) (_x27 : ¬ p 5 7) (_x22 : p 3 7) (_x15 : p 2 4) (_x10 : ¬ p 1 4) (_x7 : ¬ p 0 7) (_x6 : p 0 6) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 6 := fun t => c194 h _x6 _x2 _x15 _x19 _x9 t
  have h1 : p 4 7 := Classical.byContradiction (fun t => c2467 h h0 _x10 t _x27 _x16 _x17)
  have h2 : p 0 1 := Classical.byContradiction (fun t => c1377 h _x7 t h0 _x21 _x20 _x27)
  exact c264 h _x2 h2 _x9 _x22 h1 _x15
theorem c3883 (_x10 : ¬ p 1 4) (_x26 : p 5 6) (_x6 : p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 0 7 := fun t => c3836 h t _x6 _x2 _x3 _x4 _x5
  have h1 : p 2 4 := Classical.byContradiction (fun t => c3868 h t _x10 _x2 _x3 _x26 _x6 _x5 _x4)
  have h2 : p 3 7 := Classical.byContradiction (fun t => c3876 h t _x10 _x26 _x6 _x5 _x4 _x3 _x2)
  have h3 : ¬ p 5 7 := fun t => c3877 h t h2 h1 _x10 _x26 h0 _x6 _x4 _x3 _x2
  have h4 : p 3 4 := Classical.byContradiction (fun t => c3881 h t _x10 _x26 _x6 _x5 _x4 _x3 _x2)
  have h5 : ¬ p 3 5 := fun t => c1526 h _x6 _x2 h1 h4 t _x26
  have h6 : ¬ p 3 6 := fun t => c1528 h _x5 _x2 h1 h4 t _x26
  have h7 : ¬ p 2 5 := fun t => c1574 h _x6 _x3 h4 h1 t _x26
  have h8 : ¬ p 2 6 := fun t => c1576 h _x5 _x3 h4 h1 t _x26
  have h9 : ¬ p 1 3 := fun t => c3882 h t h8 h7 h6 h5 h4 h3 h2 h1 _x10 h0 _x6 _x2
  have h10 : p 4 6 := Classical.byContradiction (fun t => c2111 h _x10 h9 h5 h7 h8 t)
  have h11 : p 1 5 := Classical.byContradiction (fun t => c3755 h h6 t h8 h3 h7 _x10 h2 h4 h9 _x5 _x2)
  have h12 : p 1 7 := Classical.byContradiction (fun t => c2385 h t h9 h6 h8 h7 h3)
  exact c2552 h h12 h11 _x26 h10 h4 h2
theorem c3884 (_x17 : p 2 6) (_x19 : ¬ p 3 4) (_x27 : p 5 7) (_x15 : ¬ p 2 4) (_x22 : ¬ p 3 7) (_x26 : p 5 6) (_x6 : p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 1 4 := Classical.byContradiction (fun t => c3883 h t _x26 _x6 _x5 _x4 _x3 _x2)
  have h1 : ¬ p 1 7 := fun t => c1468 h _x6 _x4 h0 t _x27 _x26
  have h2 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h3 : ¬ p 0 7 := fun t => c3836 h t _x6 _x2 _x3 _x4 _x5
  have h4 : ¬ p 1 5 := fun t => c756 h _x4 _x2 _x17 _x26 t h0
  have h5 : ¬ p 1 2 := fun t => c760 h _x5 _x4 h0 t _x17 _x26
  have h6 : p 2 5 := Classical.byContradiction (fun t => c2271 h h1 h4 t _x15 _x19 _x22)
  have h7 : p 0 1 := Classical.byContradiction (fun t => c245 h h3 t h5 _x15 _x19 _x22)
  have h8 : p 3 5 := Classical.byContradiction (fun t => c2181 h h4 h5 _x15 h2 _x22 t)
  have h9 : ¬ p 1 6 := fun t => c748 h _x4 _x2 h6 _x26 t h0
  have h10 : ¬ p 4 6 := fun t => c696 h _x2 h7 h0 t _x26 h6
  have h11 : ¬ p 2 7 := fun t => c1856 h _x6 _x3 h8 _x27 t _x17
  exact c2297 h h9 h5 h11 _x22 _x19 h10
theorem c3885 (_x19 : ¬ p 3 4) (_x27 : p 5 7) (_x15 : ¬ p 2 4) (_x22 : ¬ p 3 7) (_x26 : p 5 6) (_x6 : p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 1 4 := Classical.byContradiction (fun t => c3883 h t _x26 _x6 _x5 _x4 _x3 _x2)
  have h1 : ¬ p 1 7 := fun t => c1468 h _x6 _x4 h0 t _x27 _x26
  have h2 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h3 : ¬ p 2 6 := fun t => c3884 h t _x19 _x27 _x15 _x22 _x26 _x6 _x5 _x4 _x3 _x2
  have h4 : p 1 6 := Classical.byContradiction (fun t => c2343 h h1 t h3 _x15 _x19 _x22)
  have h5 : ¬ p 2 5 := fun t => c748 h _x4 _x2 t _x26 h4 h0
  have h6 : ¬ p 3 5 := fun t => c1132 h _x4 _x3 t _x26 h4 h0
  have h7 : p 1 2 := Classical.byContradiction (fun t => c2185 h h1 t h5 h6 _x19 h2)
  have h8 : p 4 6 := Classical.byContradiction (fun t => c2615 h h3 h5 h6 _x22 h2 t)
  exact c724 h _x5 _x2 h7 h0 h8 _x26
theorem c3886 (_x17 : p 2 6) (_x11 : ¬ p 1 5) (_x19 : p 3 4) (_x13 : ¬ p 1 7) (_x15 : ¬ p 2 4) (_x22 : ¬ p 3 7) (_x26 : p 5 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 4 5 := fun t => c1560 h _x3 _x2 _x17 _x26 t _x19
  have h1 : ¬ p 2 3 := fun t => c1608 h _x5 _x4 _x19 t _x17 _x26
  exact c2277 h _x13 _x11 h0 _x15 h1 _x22
theorem c3887 (_x27 : p 5 7) (_x15 : ¬ p 2 4) (_x22 : ¬ p 3 7) (_x26 : p 5 6) (_x6 : p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 1 4 := Classical.byContradiction (fun t => c3883 h t _x26 _x6 _x5 _x4 _x3 _x2)
  have h1 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h2 : ¬ p 1 7 := fun t => c1468 h _x6 _x4 h0 t _x27 _x26
  have h3 : p 3 4 := Classical.byContradiction (fun t => c3885 h t _x27 _x15 _x22 _x26 _x6 _x5 _x4 _x3 _x2)
  have h4 : ¬ p 1 5 := fun t => c1118 h _x6 _x3 h3 h0 t _x26
  have h5 : ¬ p 1 6 := fun t => c1120 h _x5 _x3 h3 h0 t _x26
  have h6 : ¬ p 2 6 := fun t => c3886 h t h4 h3 h2 _x15 _x22 _x26 _x5 _x4 _x3 _x2
  have h7 : p 1 3 := Classical.byContradiction (fun t => c3601 h _x22 _x15 h6 h0 _x2 _x4 h4 t h1 _x26)
  have h8 : ¬ p 3 6 := fun t => c1144 h _x5 _x4 h0 h7 t _x26
  have h9 : ¬ p 4 5 := fun t => c1106 h _x6 _x3 h7 h0 t _x26
  exact c2547 h h5 h4 h9 h1 _x22 h8
theorem c3888 (_x17 : p 2 6) (_x19 : ¬ p 3 4) (_x27 : ¬ p 5 7) (_x15 : ¬ p 2 4) (_x22 : ¬ p 3 7) (_x10 : p 1 4) (_x26 : p 5 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 5 := fun t => c756 h _x4 _x2 _x17 _x26 t _x10
  have h1 : ¬ p 1 2 := fun t => c760 h _x5 _x4 _x10 t _x17 _x26
  exact c2175 h h0 h1 _x15 _x19 _x22 _x27
theorem c3889 (_x9 : p 1 3) (_x17 : ¬ p 2 6) (_x27 : ¬ p 5 7) (_x15 : ¬ p 2 4) (_x22 : ¬ p 3 7) (_x10 : p 1 4) (_x26 : p 5 6) (_x6 : p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) : False := by
  have h0 : ¬ p 3 6 := fun t => c1144 h _x5 _x4 _x10 _x9 t _x26
  have h1 : ¬ p 4 5 := fun t => c1106 h _x6 _x3 _x9 _x10 t _x26
  exact c2599 h _x17 _x15 h1 _x27 _x22 h0
theorem c3890 (_x18 : p 2 7) (_x21 : ¬ p 3 6) (_x11 : p 1 5) (_x9 : ¬ p 1 3) (_x17 : ¬ p 2 6) (_x15 : ¬ p 2 4) (_x10 : p 1 4) (_x26 : p 5 6) (_x6 : p 0 6) (_x5 : p 0 5) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 4 7 := fun t => c874 h _x5 _x2 _x18 t _x10 _x11
  have h1 : ¬ p 1 7 := fun t => c1024 h _x6 _x2 _x18 t _x11 _x26
  exact c2313 h h1 _x9 _x21 _x17 _x15 h0
theorem c3891 (_x25 : ¬ p 4 7) (_x21 : ¬ p 3 6) (_x9 : ¬ p 1 3) (_x17 : ¬ p 2 6) (_x19 : ¬ p 3 4) (_x27 : ¬ p 5 7) (_x15 : ¬ p 2 4) (_x22 : ¬ p 3 7) (_x10 : p 1 4) (_x26 : p 5 6) (_x4 : p 0 4) (_x2 : p 0 2) : False := by
  have h0 : p 1 6 := Classical.byContradiction (fun t => c2323 h t _x9 _x22 _x25 _x15 _x17)
  have h1 : p 2 5 := Classical.byContradiction (fun t => c2627 h _x17 t _x27 _x25 _x19 _x21)
  exact c748 h _x4 _x2 h1 _x26 h0 _x10
theorem c3892 (_x19 : ¬ p 3 4) (_x15 : ¬ p 2 4) (_x22 : ¬ p 3 7) (_x26 : p 5 6) (_x6 : p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 5 7 := fun t => c3887 h t _x15 _x22 _x26 _x6 _x5 _x4 _x3 _x2
  have h1 : p 1 4 := Classical.byContradiction (fun t => c3883 h t _x26 _x6 _x5 _x4 _x3 _x2)
  have h2 : ¬ p 2 6 := fun t => c3888 h t _x19 h0 _x15 _x22 h1 _x26 _x5 _x4 _x2
  have h3 : ¬ p 1 3 := fun t => c3889 h t h2 h0 _x15 _x22 h1 _x26 _x6 _x5 _x4 _x3
  have h4 : p 1 5 := Classical.byContradiction (fun t => c3791 h t _x26 h0 _x15 h1 _x22 _x19 h3 _x6 _x5 _x4 _x2)
  have h5 : ¬ p 3 6 := fun t => c1140 h _x4 _x3 t _x26 h4 h1
  have h6 : p 4 7 := Classical.byContradiction (fun t => c3891 h t h5 h3 h2 _x19 h0 _x15 _x22 h1 _x26 _x4 _x2)
  have h7 : ¬ p 1 7 := fun t => c1480 h _x6 _x4 h6 t h4 _x26
  have h8 : p 2 5 := Classical.byContradiction (fun t => c2221 h h7 h3 _x19 _x15 t h0)
  have h9 : p 1 6 := Classical.byContradiction (fun t => c2343 h h7 t h2 _x15 _x19 _x22)
  exact c748 h _x4 _x2 h8 _x26 h9 h1
theorem c3893 (_x17 : p 2 6) (_x15 : ¬ p 2 4) (_x22 : ¬ p 3 7) (_x26 : p 5 6) (_x6 : p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 1 4 := Classical.byContradiction (fun t => c3883 h t _x26 _x6 _x5 _x4 _x3 _x2)
  have h1 : p 3 4 := Classical.byContradiction (fun t => c3892 h t _x15 _x22 _x26 _x6 _x5 _x4 _x3 _x2)
  have h2 : ¬ p 1 6 := fun t => c1120 h _x5 _x3 h1 h0 t _x26
  have h3 : ¬ p 1 5 := fun t => c1118 h _x6 _x3 h1 h0 t _x26
  have h4 : ¬ p 5 7 := fun t => c3887 h t _x15 _x22 _x26 _x6 _x5 _x4 _x3 _x2
  have h5 : ¬ p 4 5 := fun t => c1560 h _x3 _x2 _x17 _x26 t h1
  have h6 : ¬ p 2 3 := fun t => c1608 h _x5 _x4 h1 t _x17 _x26
  have h7 : p 1 3 := Classical.byContradiction (fun t => c3739 h _x17 _x15 h4 _x26 h0 _x22 h1 t _x6 _x3 _x2)
  have h8 : p 3 6 := Classical.byContradiction (fun t => c2157 h h2 h3 h5 _x15 h6 t)
  exact c1144 h _x5 _x4 h0 h7 h8 _x26
theorem c3894 (_x15 : ¬ p 2 4) (_x22 : ¬ p 3 7) (_x26 : p 5 6) (_x6 : p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 1 4 := Classical.byContradiction (fun t => c3883 h t _x26 _x6 _x5 _x4 _x3 _x2)
  have h1 : ¬ p 5 7 := fun t => c3887 h t _x15 _x22 _x26 _x6 _x5 _x4 _x3 _x2
  have h2 : p 3 4 := Classical.byContradiction (fun t => c3892 h t _x15 _x22 _x26 _x6 _x5 _x4 _x3 _x2)
  have h3 : ¬ p 1 5 := fun t => c1118 h _x6 _x3 h2 h0 t _x26
  have h4 : ¬ p 1 6 := fun t => c1120 h _x5 _x3 h2 h0 t _x26
  have h5 : ¬ p 2 6 := fun t => c3893 h t _x15 _x22 _x26 _x6 _x5 _x4 _x3 _x2
  have h6 : ¬ p 1 3 := fun t => c3889 h t h5 h1 _x15 _x22 h0 _x26 _x6 _x5 _x4 _x3
  have h7 : p 2 3 := Classical.byContradiction (fun t => c2411 h h4 h3 h1 _x22 t h5)
  have h8 : p 2 5 := Classical.byContradiction (fun t => c2395 h h4 h6 _x22 h1 t h5)
  exact c1606 h _x6 _x4 h2 h7 h8 _x26
theorem c3895 (_x17 : p 2 6) (_x19 : ¬ p 3 4) (_x25 : ¬ p 4 7) (_x11 : ¬ p 1 5) (_x15 : p 2 4) (_x10 : p 1 4) (_x26 : p 5 6) (_x7 : ¬ p 0 7) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) : False := by
  have h0 : ¬ p 0 1 := fun t => c688 h _x5 t _x10 _x15 _x17 _x26
  have h1 : ¬ p 3 5 := fun t => c1588 h _x4 _x3 t _x26 _x17 _x15
  exact c1201 h _x7 h0 _x11 h1 _x19 _x25
theorem c3896 (_x19 : ¬ p 3 4) (_x18 : ¬ p 2 7) (_x25 : ¬ p 4 7) (_x12 : ¬ p 1 6) (_x11 : ¬ p 1 5) (_x15 : p 2 4) (_x10 : p 1 4) (_x26 : p 5 6) (_x7 : ¬ p 0 7) (_x6 : p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) : False := by
  have h0 : ¬ p 2 6 := fun t => c3895 h t _x19 _x25 _x11 _x15 _x10 _x26 _x7 _x5 _x4 _x3
  have h1 : p 1 3 := Classical.byContradiction (fun t => c2311 h _x12 t _x19 _x25 _x18 h0)
  have h2 : p 4 5 := Classical.byContradiction (fun t => c2475 h _x12 _x11 t _x25 _x18 h0)
  exact c1106 h _x6 _x3 h1 _x10 h2 _x26
theorem c3897 (_x27 : p 5 7) (_x22 : ¬ p 3 7) (_x26 : p 5 6) (_x6 : p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 1 4 := Classical.byContradiction (fun t => c3883 h t _x26 _x6 _x5 _x4 _x3 _x2)
  have h1 : p 2 4 := Classical.byContradiction (fun t => c3894 h t _x22 _x26 _x6 _x5 _x4 _x3 _x2)
  have h2 : ¬ p 1 6 := fun t => c736 h _x5 _x2 h1 h0 t _x26
  have h3 : ¬ p 1 5 := fun t => c734 h _x6 _x2 h1 h0 t _x26
  have h4 : ¬ p 0 7 := fun t => c3836 h t _x6 _x2 _x3 _x4 _x5
  have h5 : ¬ p 4 7 := fun t => c1900 h _x6 _x2 h1 t _x27 _x26
  have h6 : ¬ p 2 7 := fun t => c1924 h _x6 _x4 h1 t _x27 _x26
  have h7 : ¬ p 1 7 := fun t => c856 h _x5 _x2 h1 h0 t _x27
  have h8 : p 3 4 := Classical.byContradiction (fun t => c3896 h t h6 h5 h2 h3 h1 h0 _x26 h4 _x6 _x5 _x4 _x3)
  have h9 : ¬ p 3 5 := fun t => c1526 h _x6 _x2 h1 h8 t _x26
  have h10 : ¬ p 2 5 := fun t => c1574 h _x6 _x3 h8 h1 t _x26
  have h11 : ¬ p 2 6 := fun t => c1576 h _x5 _x3 h8 h1 t _x26
  exact c2415 h h7 h2 h11 h10 h9 _x22
theorem c3898 (_x24 : p 4 6) (_x27 : ¬ p 5 7) (_x11 : ¬ p 1 5) (_x15 : p 2 4) (_x22 : ¬ p 3 7) (_x10 : p 1 4) (_x26 : p 5 6) (_x7 : ¬ p 0 7) (_x5 : p 0 5) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 6 := fun t => c736 h _x5 _x2 _x15 _x10 t _x26
  have h1 : ¬ p 3 5 := fun t => c1536 h _x3 _x2 _x15 _x24 _x26 t
  have h2 : ¬ p 2 3 := fun t => c1564 h _x5 _x3 t _x15 _x24 _x26
  have h3 : ¬ p 1 2 := fun t => c724 h _x5 _x2 t _x10 _x24 _x26
  have h4 : p 2 6 := Classical.byContradiction (fun t => c2411 h h0 _x11 _x27 _x22 h2 t)
  have h5 : p 0 1 := Classical.byContradiction (fun t => c481 h _x7 t h3 h2 h1 _x27)
  exact c688 h _x5 h5 _x10 _x15 h4 _x26
theorem c3899 (_x22 : ¬ p 3 7) (_x26 : p 5 6) (_x6 : p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 1 4 := Classical.byContradiction (fun t => c3883 h t _x26 _x6 _x5 _x4 _x3 _x2)
  have h1 : ¬ p 0 7 := fun t => c3836 h t _x6 _x2 _x3 _x4 _x5
  have h2 : p 2 4 := Classical.byContradiction (fun t => c3894 h t _x22 _x26 _x6 _x5 _x4 _x3 _x2)
  have h3 : ¬ p 1 5 := fun t => c734 h _x6 _x2 h2 h0 t _x26
  have h4 : ¬ p 1 6 := fun t => c736 h _x5 _x2 h2 h0 t _x26
  have h5 : ¬ p 5 7 := fun t => c3897 h t _x22 _x26 _x6 _x5 _x4 _x3 _x2
  have h6 : ¬ p 4 6 := fun t => c3898 h t h5 h3 h2 _x22 h0 _x26 h1 _x5 _x3 _x2
  have h7 : p 3 4 := Classical.byContradiction (fun t => c2553 h h4 h3 h5 _x22 t h6)
  have h8 : ¬ p 3 5 := fun t => c1526 h _x6 _x2 h2 h7 t _x26
  have h9 : ¬ p 3 6 := fun t => c1528 h _x5 _x2 h2 h7 t _x26
  have h10 : ¬ p 2 5 := fun t => c1574 h _x6 _x3 h7 h2 t _x26
  have h11 : ¬ p 2 6 := fun t => c1576 h _x5 _x3 h7 h2 t _x26
  have h12 : p 4 7 := Classical.byContradiction (fun t => c2615 h h11 h10 h8 _x22 t h6)
  have h13 : p 1 7 := Classical.byContradiction (fun t => c2397 h t h3 h10 h11 h9 _x22)
  have h14 : p 1 3 := Classical.byContradiction (fun t => c2395 h h4 t _x22 h5 h10 h11)
  exact c316 h _x3 _x2 h2 h12 h13 h14
theorem c3900 (_x27 : p 5 7) (_x26 : p 5 6) (_x6 : p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 3 7 := Classical.byContradiction (fun t => c3899 h t _x26 _x6 _x5 _x4 _x3 _x2)
  have h1 : p 1 4 := Classical.byContradiction (fun t => c3883 h t _x26 _x6 _x5 _x4 _x3 _x2)
  have h2 : ¬ p 1 3 := fun t => c1264 h _x5 _x4 h1 t h0 _x27
  have h3 : ¬ p 2 6 := fun t => c1840 h _x3 _x2 t _x26 _x27 h0
  have h4 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h5 : ¬ p 2 3 := fun t => c1828 h _x6 _x2 t h0 _x27 _x26
  have h6 : ¬ p 4 6 := fun t => c1992 h _x4 _x3 h0 _x27 _x26 t
  have h7 : ¬ p 1 7 := fun t => c1468 h _x6 _x4 h1 t _x27 _x26
  exact c2305 h h7 h2 h5 h3 h6 h4
theorem c3901 (_x9 : p 1 3) (_x8 : ¬ p 1 2) (_x11 : ¬ p 1 5) (_x15 : ¬ p 2 4) (_x10 : p 1 4) (_x26 : p 5 6) (_x6 : p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) : False := by
  have h0 : ¬ p 3 6 := fun t => c1144 h _x5 _x4 _x10 _x9 t _x26
  have h1 : ¬ p 3 5 := fun t => c1142 h _x6 _x4 _x10 _x9 t _x26
  have h2 : ¬ p 4 6 := fun t => c1108 h _x5 _x3 _x9 _x10 t _x26
  exact c2061 h _x11 _x8 _x15 h2 h0 h1
theorem c3902 (_x17 : p 2 6) (_x15 : ¬ p 2 4) (_x26 : p 5 6) (_x6 : p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 5 7 := fun t => c3900 h t _x26 _x6 _x5 _x4 _x3 _x2
  have h1 : p 3 7 := Classical.byContradiction (fun t => c3899 h t _x26 _x6 _x5 _x4 _x3 _x2)
  have h2 : p 1 4 := Classical.byContradiction (fun t => c3883 h t _x26 _x6 _x5 _x4 _x3 _x2)
  have h3 : ¬ p 1 5 := fun t => c756 h _x4 _x2 _x17 _x26 t h2
  have h4 : ¬ p 2 7 := fun t => c1866 h _x5 _x3 h1 t _x17 _x26
  have h5 : ¬ p 1 2 := fun t => c760 h _x5 _x4 h2 t _x17 _x26
  have h6 : ¬ p 1 3 := fun t => c3901 h t h5 h3 _x15 h2 _x26 _x6 _x5 _x4 _x3
  have h7 : p 3 4 := Classical.byContradiction (fun t => c2223 h h3 h6 t _x15 h4 h0)
  have h8 : ¬ p 1 6 := fun t => c1120 h _x5 _x3 h7 h2 t _x26
  have h9 : ¬ p 4 5 := fun t => c1560 h _x3 _x2 _x17 _x26 t h7
  have h10 : ¬ p 2 3 := fun t => c1608 h _x5 _x4 h7 t _x17 _x26
  have h11 : p 4 6 := Classical.byContradiction (fun t => c2481 h h8 h3 h0 h4 _x15 t)
  have h12 : p 4 7 := Classical.byContradiction (fun t => c2217 h h3 h6 h10 h4 t h9)
  exact c1988 h _x5 _x3 h1 h12 h11 _x26
theorem c3903 (_x11 : ¬ p 1 5) (_x19 : ¬ p 3 4) (_x15 : ¬ p 2 4) (_x26 : p 5 6) (_x6 : p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 2 6 := fun t => c3902 h t _x15 _x26 _x6 _x5 _x4 _x3 _x2
  have h1 : ¬ p 5 7 := fun t => c3900 h t _x26 _x6 _x5 _x4 _x3 _x2
  have h2 : p 3 7 := Classical.byContradiction (fun t => c3899 h t _x26 _x6 _x5 _x4 _x3 _x2)
  have h3 : p 1 4 := Classical.byContradiction (fun t => c3883 h t _x26 _x6 _x5 _x4 _x3 _x2)
  have h4 : ¬ p 0 7 := fun t => c3836 h t _x6 _x2 _x3 _x4 _x5
  have h5 : p 1 6 := Classical.byContradiction (fun t => c3693 h _x15 h0 t _x26 h1 _x11 h2 _x19 _x6 _x4)
  have h6 : ¬ p 4 7 := fun t => c1340 h _x6 _x3 h2 t h3 h5
  have h7 : ¬ p 2 5 := fun t => c748 h _x4 _x2 t _x26 h5 h3
  have h8 : ¬ p 3 5 := fun t => c1132 h _x4 _x3 t _x26 h5 h3
  have h9 : ¬ p 1 7 := fun t => c1410 h _x5 _x3 h2 t h5 _x26
  have h10 : p 0 1 := Classical.byContradiction (fun t => c1201 h h4 t _x11 h8 _x19 h6)
  have h11 : p 3 6 := Classical.byContradiction (fun t => c2627 h h0 h7 h1 h6 _x19 t)
  have h12 : p 2 7 := Classical.byContradiction (fun t => c2275 h h9 _x11 h8 _x19 _x15 t)
  exact c616 h _x2 h10 h5 h11 h2 h12
theorem c3904 (_x11 : p 1 5) (_x17 : ¬ p 2 6) (_x15 : ¬ p 2 4) (_x27 : ¬ p 5 7) (_x22 : p 3 7) (_x10 : p 1 4) (_x26 : p 5 6) (_x6 : p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) : False := by
  have h0 : ¬ p 4 7 := fun t => c1258 h _x5 _x3 _x22 t _x10 _x11
  have h1 : ¬ p 1 7 := fun t => c1408 h _x6 _x3 _x22 t _x11 _x26
  have h2 : ¬ p 3 6 := fun t => c1140 h _x4 _x3 t _x26 _x11 _x10
  have h3 : p 1 3 := Classical.byContradiction (fun t => c2313 h h1 t h2 _x17 _x15 h0)
  have h4 : p 3 5 := Classical.byContradiction (fun t => c2611 h _x17 _x15 h0 _x27 t h2)
  exact c1142 h _x6 _x4 _x10 h3 h4 _x26
theorem c3905 (_x15 : ¬ p 2 4) (_x26 : p 5 6) (_x6 : p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 5 7 := fun t => c3900 h t _x26 _x6 _x5 _x4 _x3 _x2
  have h1 : p 3 7 := Classical.byContradiction (fun t => c3899 h t _x26 _x6 _x5 _x4 _x3 _x2)
  have h2 : p 1 4 := Classical.byContradiction (fun t => c3883 h t _x26 _x6 _x5 _x4 _x3 _x2)
  have h3 : ¬ p 2 6 := fun t => c3902 h t _x15 _x26 _x6 _x5 _x4 _x3 _x2
  have h4 : ¬ p 1 5 := fun t => c3904 h t h3 _x15 h0 h1 h2 _x26 _x6 _x5 _x4 _x3
  have h5 : p 3 4 := Classical.byContradiction (fun t => c3903 h h4 t _x15 _x26 _x6 _x5 _x4 _x3 _x2)
  have h6 : ¬ p 1 6 := fun t => c1120 h _x5 _x3 h5 h2 t _x26
  have h7 : p 4 7 := Classical.byContradiction (fun t => c2483 h h6 h4 h0 t _x15 h3)
  have h8 : ¬ p 3 6 := fun t => c2010 h _x5 _x4 h7 h1 t _x26
  have h9 : ¬ p 4 6 := fun t => c1988 h _x5 _x3 h1 h7 t _x26
  have h10 : ¬ p 3 5 := fun t => c2008 h _x6 _x4 h7 h1 t _x26
  have h11 : ¬ p 1 2 := fun t => c296 h _x3 _x2 t h2 h7 h1
  exact c2061 h h4 h11 _x15 h9 h8 h10
theorem c3906 (_x17 : p 2 6) (_x11 : ¬ p 1 5) (_x15 : p 2 4) (_x22 : p 3 7) (_x10 : p 1 4) (_x26 : p 5 6) (_x7 : ¬ p 0 7) (_x6 : p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) : False := by
  have h0 : ¬ p 3 4 := fun t => c1576 h _x5 _x3 t _x15 _x17 _x26
  have h1 : ¬ p 4 7 := fun t => c1796 h _x6 _x3 _x22 t _x15 _x17
  exact c3895 h _x17 h0 h1 _x11 _x15 _x10 _x26 _x7 _x5 _x4 _x3
theorem c3907 (_x25 : ¬ p 4 7) (_x19 : ¬ p 3 4) (_x12 : ¬ p 1 6) (_x11 : ¬ p 1 5) (_x15 : p 2 4) (_x27 : ¬ p 5 7) (_x22 : p 3 7) (_x10 : p 1 4) (_x26 : p 5 6) (_x7 : ¬ p 0 7) (_x6 : p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) : False := by
  have h0 : p 1 2 := Classical.byContradiction (fun t => c3694 h _x25 t _x15 _x12 _x26 _x27 _x11 _x19 _x5 _x4)
  have h1 : p 2 7 := Classical.byContradiction (fun t => c3896 h _x19 t _x25 _x12 _x11 _x15 _x10 _x26 _x7 _x6 _x5 _x4 _x3)
  exact c348 h _x4 _x3 _x22 h1 h0 _x10
theorem c3908 (_x25 : p 4 7) (_x17 : ¬ p 2 6) (_x15 : p 2 4) (_x27 : ¬ p 5 7) (_x22 : p 3 7) (_x10 : p 1 4) (_x26 : p 5 6) (_x6 : p 0 6) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 7 := fun t => c312 h _x3 _x2 _x15 _x10 t _x22
  have h1 : ¬ p 3 6 := fun t => c1760 h _x6 _x2 _x15 _x25 _x22 t
  have h2 : ¬ p 3 5 := fun t => c2008 h _x6 _x4 _x25 _x22 t _x26
  have h3 : ¬ p 1 2 := fun t => c296 h _x3 _x2 t _x10 _x25 _x22
  exact c2361 h h0 h3 _x17 h1 h2 _x27
theorem c3909 (_x26 : p 5 6) (_x6 : p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 0 7 := fun t => c3836 h t _x6 _x2 _x3 _x4 _x5
  have h1 : p 1 4 := Classical.byContradiction (fun t => c3883 h t _x26 _x6 _x5 _x4 _x3 _x2)
  have h2 : p 3 7 := Classical.byContradiction (fun t => c3899 h t _x26 _x6 _x5 _x4 _x3 _x2)
  have h3 : ¬ p 5 7 := fun t => c3900 h t _x26 _x6 _x5 _x4 _x3 _x2
  have h4 : p 2 4 := Classical.byContradiction (fun t => c3905 h t _x26 _x6 _x5 _x4 _x3 _x2)
  have h5 : ¬ p 1 7 := fun t => c312 h _x3 _x2 h4 h1 t h2
  have h6 : ¬ p 1 5 := fun t => c734 h _x6 _x2 h4 h1 t _x26
  have h7 : ¬ p 1 6 := fun t => c736 h _x5 _x2 h4 h1 t _x26
  have h8 : ¬ p 2 6 := fun t => c3906 h t h6 h4 h2 h1 _x26 h0 _x6 _x5 _x4 _x3
  have h9 : ¬ p 4 7 := fun t => c3908 h t h8 h4 h3 h2 h1 _x26 _x6 _x4 _x3 _x2
  have h10 : p 3 4 := Classical.byContradiction (fun t => c3907 h h9 t h7 h6 h4 h3 h2 h1 _x26 h0 _x6 _x5 _x4 _x3)
  have h11 : ¬ p 3 5 := fun t => c1526 h _x6 _x2 h4 h10 t _x26
  have h12 : ¬ p 3 6 := fun t => c1528 h _x5 _x2 h4 h10 t _x26
  have h13 : p 4 6 := Classical.byContradiction (fun t => c2541 h h5 h6 h11 h12 t h9)
  have h14 : p 2 3 := Classical.byContradiction (fun t => c2413 h h5 h7 h8 t h11 h3)
  exact c1564 h _x5 _x3 h14 h4 h13 _x26
theorem c3910 (_x11 : ¬ p 1 5) (_x17 : p 2 6) (_x27 : p 5 7) (_x19 : ¬ p 3 4) (_x15 : ¬ p 2 4) (_x22 : ¬ p 3 7) (_x10 : ¬ p 1 4) (_x26 : ¬ p 5 6) (_x6 : p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) : False := by
  have h0 : ¬ p 2 7 := fun t => c3768 h t _x17 _x11 _x26 _x27 _x15 _x22 _x19 _x6 _x5 _x4 _x3
  have h1 : p 3 5 := Classical.byContradiction (fun t => c2251 h _x11 _x10 _x15 h0 _x22 t)
  have h2 : p 2 5 := Classical.byContradiction (fun t => c2259 h _x11 _x10 _x19 _x22 h0 t)
  have h3 : ¬ p 4 6 := fun t => c1584 h _x4 _x3 h1 h2 _x17 t
  have h4 : ¬ p 4 7 := fun t => c1940 h _x6 _x4 t _x27 h2 _x17
  have h5 : p 1 3 := Classical.byContradiction (fun t => c2515 h _x11 t _x22 h4 h3 _x26)
  have h6 : p 1 2 := Classical.byContradiction (fun t => c2443 h _x11 t h0 h4 h3 _x26)
  exact c478 h _x6 _x5 h1 h5 h6 _x17
theorem c3911 (_x12 : p 1 6) (_x11 : p 1 5) (_x17 : p 2 6) (_x27 : p 5 7) (_x10 : ¬ p 1 4) (_x6 : p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 7 := fun t => c1020 h _x5 _x2 _x17 _x12 t _x27
  have h1 : ¬ p 4 5 := fun t => c752 h _x4 _x2 _x17 _x12 _x11 t
  have h2 : ¬ p 2 3 := fun t => c460 h _x5 _x3 t _x17 _x12 _x11
  have h3 : ¬ p 3 5 := fun t => c440 h _x3 _x2 _x17 _x12 _x11 t
  have h4 : ¬ p 2 7 := fun t => c1028 h _x6 _x2 t _x27 _x11 _x12
  exact c2263 h h0 _x10 h1 h3 h2 h4
theorem c3912 (_x25 : ¬ p 4 7) (_x12 : ¬ p 1 6) (_x11 : p 1 5) (_x17 : p 2 6) (_x27 : p 5 7) (_x15 : ¬ p 2 4) (_x22 : ¬ p 3 7) (_x10 : ¬ p 1 4) (_x26 : ¬ p 5 6) (_x6 : p 0 6) (_x4 : p 0 4) (_x3 : p 0 3) : False := by
  have h0 : p 3 5 := Classical.byContradiction (fun t => c2535 h _x12 _x10 _x25 _x22 t _x26)
  have h1 : ¬ p 2 7 := fun t => c1856 h _x6 _x3 h0 _x27 t _x17
  have h2 : ¬ p 1 2 := fun t => c462 h _x6 _x3 h0 _x11 t _x17
  have h3 : p 3 6 := Classical.byContradiction (fun t => c2327 h _x12 _x10 _x15 h1 _x22 t)
  have h4 : p 4 5 := Classical.byContradiction (fun t => c2441 h _x12 h2 h1 _x25 t _x26)
  have h5 : p 2 5 := Classical.byContradiction (fun t => c2463 h _x12 _x10 _x25 h1 t _x26)
  exact c1592 h _x4 _x3 h3 _x17 h5 h4
theorem c3913 (_x17 : p 2 6) (_x27 : p 5 7) (_x19 : ¬ p 3 4) (_x15 : ¬ p 2 4) (_x22 : ¬ p 3 7) (_x10 : ¬ p 1 4) (_x6 : p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 5 6 := fun t => c3909 h t _x6 _x5 _x4 _x3 _x2
  have h1 : p 1 5 := Classical.byContradiction (fun t => c3910 h t _x17 _x27 _x19 _x15 _x22 _x10 h0 _x6 _x5 _x4 _x3)
  have h2 : ¬ p 1 6 := fun t => c3911 h t h1 _x17 _x27 _x10 _x6 _x5 _x4 _x3 _x2
  have h3 : p 4 7 := Classical.byContradiction (fun t => c3912 h t h2 h1 _x17 _x27 _x15 _x22 _x10 h0 _x6 _x4 _x3)
  have h4 : ¬ p 1 2 := fun t => c848 h _x4 _x2 t h1 _x27 h3
  have h5 : ¬ p 1 3 := fun t => c1232 h _x4 _x3 t h1 _x27 h3
  have h6 : ¬ p 4 6 := fun t => c1908 h _x5 _x2 _x17 t h3 _x27
  have h7 : ¬ p 2 5 := fun t => c1940 h _x6 _x4 h3 _x27 t _x17
  exact c2075 h h5 h4 h7 h0 h6 _x19
theorem c3914 (_x11 : ¬ p 1 5) (_x17 : ¬ p 2 6) (_x27 : p 5 7) (_x19 : ¬ p 3 4) (_x15 : ¬ p 2 4) (_x22 : ¬ p 3 7) (_x10 : ¬ p 1 4) (_x26 : ¬ p 5 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x2 : p 0 2) : False := by
  have h0 : p 1 3 := Classical.byContradiction (fun t => c2103 h _x11 t _x19 _x15 _x17 _x26)
  have h1 : p 2 3 := Classical.byContradiction (fun t => c2135 h _x11 _x10 _x19 t _x17 _x26)
  have h2 : ¬ p 1 7 := fun t => c544 h _x5 _x2 h1 h0 t _x27
  have h3 : p 4 6 := Classical.byContradiction (fun t => c2551 h h2 _x11 _x26 t _x19 _x22)
  have h4 : p 1 6 := Classical.byContradiction (fun t => c2343 h h2 t _x17 _x15 _x19 _x22)
  exact c184 h _x4 _x2 h1 h0 h4 h3
theorem c3915 (_x25 : ¬ p 4 7) (_x11 : p 1 5) (_x17 : ¬ p 2 6) (_x27 : p 5 7) (_x19 : ¬ p 3 4) (_x15 : ¬ p 2 4) (_x22 : ¬ p 3 7) (_x10 : ¬ p 1 4) (_x26 : ¬ p 5 6) (_x6 : p 0 6) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 3 5 := Classical.byContradiction (fun t => c2607 h _x17 _x15 _x25 _x22 t _x26)
  have h1 : ¬ p 2 7 := fun t => c3771 h t h0 _x17 _x11 _x27 _x15 _x22 _x19 _x6 _x3 _x2
  have h2 : p 4 5 := Classical.byContradiction (fun t => c2639 h h1 _x17 _x26 t _x19 _x22)
  have h3 : p 1 6 := Classical.byContradiction (fun t => c2331 h t _x10 _x19 _x22 h1 _x17)
  have h4 : ¬ p 3 6 := fun t => c1136 h _x4 _x3 t h3 _x11 h2
  have h5 : ¬ p 1 7 := fun t => c1472 h _x6 _x4 h2 _x27 t h3
  have h6 : ¬ p 1 3 := fun t => c1160 h _x6 _x4 h2 h0 t h3
  exact c2313 h h5 h6 h4 _x17 _x15 _x25
theorem c3916 (_x11 : p 1 5) (_x17 : ¬ p 2 6) (_x2 : p 0 2) (_x27 : p 5 7) (_x19 : ¬ p 3 4) (_x15 : ¬ p 2 4) (_x22 : ¬ p 3 7) (_x10 : ¬ p 1 4) (_x26 : ¬ p 5 6) (_x6 : p 0 6) (_x4 : p 0 4) (_x3 : p 0 3) : False := by
  have h0 : p 4 7 := Classical.byContradiction (fun t => c3915 h t _x11 _x17 _x27 _x19 _x15 _x22 _x10 _x26 _x6 _x4 _x3 _x2)
  have h1 : ¬ p 1 2 := fun t => c848 h _x4 _x2 t _x11 _x27 h0
  have h2 : ¬ p 1 6 := fun t => c1484 h _x6 _x4 h0 _x27 _x11 t
  have h3 : p 3 5 := Classical.byContradiction (fun t => c2053 h h2 h1 _x15 _x19 t _x26)
  have h4 : p 2 7 := Classical.byContradiction (fun t => c2331 h h2 _x10 _x19 _x22 t _x17)
  exact c3771 h h4 h3 _x17 _x11 _x27 _x15 _x22 _x19 _x6 _x3 _x2
theorem c3917 (_x27 : p 5 7) (_x19 : ¬ p 3 4) (_x15 : ¬ p 2 4) (_x22 : ¬ p 3 7) (_x10 : ¬ p 1 4) (_x6 : p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 5 6 := fun t => c3909 h t _x6 _x5 _x4 _x3 _x2
  have h1 : ¬ p 2 6 := fun t => c3913 h t _x27 _x19 _x15 _x22 _x10 _x6 _x5 _x4 _x3 _x2
  have h2 : p 1 5 := Classical.byContradiction (fun t => c3914 h t h1 _x27 _x19 _x15 _x22 _x10 h0 _x5 _x4 _x2)
  exact c3916 h h2 h1 _x2 _x27 _x19 _x15 _x22 _x10 h0 _x6 _x4 _x3
theorem c3918 (_x11 : ¬ p 1 5) (_x27 : ¬ p 5 7) (_x19 : ¬ p 3 4) (_x15 : ¬ p 2 4) (_x22 : ¬ p 3 7) (_x10 : ¬ p 1 4) (_x26 : ¬ p 5 6) (_x6 : p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) : False := by
  have h0 : p 2 6 := Classical.byContradiction (fun t => c2595 h t _x15 _x19 _x22 _x27 _x26)
  have h1 : p 1 6 := Classical.byContradiction (fun t => c2523 h t _x10 _x19 _x22 _x27 _x26)
  have h2 : p 2 3 := Classical.byContradiction (fun t => c2247 h _x11 _x10 _x15 t _x22 _x27)
  have h3 : p 1 2 := Classical.byContradiction (fun t => c2175 h _x11 t _x15 _x19 _x22 _x27)
  have h4 : ¬ p 4 6 := fun t => c216 h _x4 _x3 h2 h3 h1 t
  have h5 : ¬ p 3 5 := fun t => c480 h _x6 _x5 t h2 h3 h1
  have h6 : p 1 7 := Classical.byContradiction (fun t => c2551 h t _x11 _x26 h4 _x19 _x22)
  have h7 : p 1 3 := Classical.byContradiction (fun t => c2519 h _x10 t _x22 _x27 _x26 h4)
  have h8 : p 2 7 := Classical.byContradiction (fun t => c2251 h _x11 _x10 _x15 t _x22 h5)
  exact c648 h _x6 _x3 h7 h6 h8 h0
theorem c3919 (_x19 : ¬ p 3 4) (_x15 : ¬ p 2 4) (_x22 : ¬ p 3 7) (_x10 : ¬ p 1 4) (_x6 : p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 5 6 := fun t => c3909 h t _x6 _x5 _x4 _x3 _x2
  have h1 : ¬ p 5 7 := fun t => c3917 h t _x19 _x15 _x22 _x10 _x6 _x5 _x4 _x3 _x2
  have h2 : p 1 6 := Classical.byContradiction (fun t => c2523 h t _x10 _x19 _x22 h1 h0)
  have h3 : p 2 6 := Classical.byContradiction (fun t => c2595 h t _x15 _x19 _x22 h1 h0)
  have h4 : p 1 5 := Classical.byContradiction (fun t => c3918 h t h1 _x19 _x15 _x22 _x10 h0 _x6 _x5 _x4 _x3)
  have h5 : ¬ p 4 5 := fun t => c752 h _x4 _x2 h3 h2 h4 t
  have h6 : ¬ p 2 3 := fun t => c460 h _x5 _x3 t h3 h2 h4
  have h7 : p 4 6 := Classical.byContradiction (fun t => c2591 h _x15 h6 _x22 h1 h0 t)
  have h8 : p 1 2 := Classical.byContradiction (fun t => c2171 h _x10 t h6 _x22 h1 h5)
  exact c780 h _x5 _x4 h7 h3 h8 h4
theorem c3920 (_x11 : ¬ p 1 5) (_x17 : p 2 6) (_x27 : p 5 7) (_x15 : ¬ p 2 4) (_x22 : ¬ p 3 7) (_x10 : ¬ p 1 4) (_x6 : p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 3 4 := Classical.byContradiction (fun t => c3919 h t _x15 _x22 _x10 _x6 _x5 _x4 _x3 _x2)
  have h1 : ¬ p 5 6 := fun t => c3909 h t _x6 _x5 _x4 _x3 _x2
  have h2 : ¬ p 4 7 := fun t => c3718 h t _x15 _x27 _x11 h1 _x10 h0 _x6 _x5 _x2
  have h3 : p 3 6 := Classical.byContradiction (fun t => c2537 h _x11 _x10 h2 _x22 t h1)
  have h4 : p 1 3 := Classical.byContradiction (fun t => c3717 h h2 _x17 _x15 _x11 h1 _x10 _x22 h0 t _x5 _x4)
  have h5 : ¬ p 2 5 := fun t => c1612 h _x5 _x4 h0 h3 _x17 t
  have h6 : ¬ p 2 7 := fun t => c1860 h _x5 _x3 h3 _x17 t _x27
  have h7 : ¬ p 1 6 := fun t => c198 h _x4 _x2 _x17 t h4 h0
  exact c2463 h h7 _x10 h2 h6 h5 h1
theorem c3921 (_x17 : p 2 6) (_x27 : p 5 7) (_x15 : ¬ p 2 4) (_x22 : ¬ p 3 7) (_x10 : ¬ p 1 4) (_x6 : p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 3 4 := Classical.byContradiction (fun t => c3919 h t _x15 _x22 _x10 _x6 _x5 _x4 _x3 _x2)
  have h1 : ¬ p 5 6 := fun t => c3909 h t _x6 _x5 _x4 _x3 _x2
  have h2 : ¬ p 0 7 := fun t => c3836 h t _x6 _x2 _x3 _x4 _x5
  have h3 : p 1 5 := Classical.byContradiction (fun t => c3920 h t _x17 _x27 _x15 _x22 _x10 _x6 _x5 _x4 _x3 _x2)
  have h4 : ¬ p 1 6 := fun t => c3911 h t h3 _x17 _x27 _x10 _x6 _x5 _x4 _x3 _x2
  have h5 : p 4 7 := Classical.byContradiction (fun t => c3912 h t h4 h3 _x17 _x27 _x15 _x22 _x10 h1 _x6 _x4 _x3)
  have h6 : ¬ p 2 3 := fun t => c1636 h _x5 _x2 t h0 h5 _x27
  have h7 : ¬ p 0 1 := fun t => c1212 h _x3 t h3 _x27 h5 h0
  exact c265 h h2 h7 _x10 _x15 h6 _x22
theorem c3922 (_x11 : ¬ p 1 5) (_x27 : p 5 7) (_x15 : ¬ p 2 4) (_x22 : ¬ p 3 7) (_x10 : ¬ p 1 4) (_x6 : p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 2 6 := fun t => c3921 h t _x27 _x15 _x22 _x10 _x6 _x5 _x4 _x3 _x2
  have h1 : p 3 4 := Classical.byContradiction (fun t => c3919 h t _x15 _x22 _x10 _x6 _x5 _x4 _x3 _x2)
  have h2 : ¬ p 5 6 := fun t => c3909 h t _x6 _x5 _x4 _x3 _x2
  have h3 : p 1 7 := Classical.byContradiction (fun t => c3712 h h0 _x15 t _x27 _x11 h2 _x22 h1 _x5 _x2)
  have h4 : ¬ p 4 7 := fun t => c3718 h t _x15 _x27 _x11 h2 _x10 h1 _x6 _x5 _x2
  have h5 : ¬ p 1 3 := fun t => c1272 h _x5 _x4 h1 t h3 _x27
  have h6 : p 3 6 := Classical.byContradiction (fun t => c2537 h _x11 _x10 h4 _x22 t h2)
  have h7 : p 2 7 := Classical.byContradiction (fun t => c2465 h _x11 _x10 h4 t h0 h2)
  have h8 : p 1 6 := Classical.byContradiction (fun t => c2323 h t h5 _x22 h4 _x15 h0)
  exact c642 h _x3 _x2 h7 h3 h8 h6
theorem c3923 (_x12 : p 1 6) (_x11 : p 1 5) (_x17 : ¬ p 2 6) (_x27 : p 5 7) (_x19 : p 3 4) (_x15 : ¬ p 2 4) (_x22 : ¬ p 3 7) (_x26 : ¬ p 5 6) (_x6 : p 0 6) (_x4 : p 0 4) : False := by
  have h0 : ¬ p 3 5 := fun t => c1154 h _x6 _x4 _x19 t _x11 _x12
  have h1 : ¬ p 4 7 := fun t => c1484 h _x6 _x4 t _x27 _x11 _x12
  exact c2607 h _x17 _x15 h1 _x22 h0 _x26
theorem c3924 (_x25 : ¬ p 4 7) (_x12 : ¬ p 1 6) (_x11 : p 1 5) (_x17 : ¬ p 2 6) (_x27 : p 5 7) (_x19 : p 3 4) (_x15 : ¬ p 2 4) (_x22 : ¬ p 3 7) (_x10 : ¬ p 1 4) (_x26 : ¬ p 5 6) (_x7 : ¬ p 0 7) (_x5 : p 0 5) (_x4 : p 0 4) (_x2 : p 0 2) : False := by
  have h0 : p 3 5 := Classical.byContradiction (fun t => c2607 h _x17 _x15 _x25 _x22 t _x26)
  have h1 : p 1 3 := Classical.byContradiction (fun t => c2323 h _x12 t _x22 _x25 _x15 _x17)
  have h2 : p 0 1 := Classical.byContradiction (fun t => c921 h _x7 t _x12 _x17 _x15 _x25)
  have h3 : p 2 3 := Classical.byContradiction (fun t => c2339 h _x12 _x10 _x25 _x22 t _x17)
  have h4 : ¬ p 1 2 := fun t => c58 h _x4 _x2 t _x11 h0 _x19
  have h5 : ¬ p 1 7 := fun t => c1272 h _x5 _x4 _x19 h1 t _x27
  have h6 : ¬ p 4 5 := fun t => c48 h _x2 h2 _x11 t _x19 h3
  exact c2437 h h5 h4 _x17 _x26 h6 _x25
theorem c3925 (_x27 : p 5 7) (_x15 : ¬ p 2 4) (_x22 : ¬ p 3 7) (_x10 : ¬ p 1 4) (_x6 : p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 3 4 := Classical.byContradiction (fun t => c3919 h t _x15 _x22 _x10 _x6 _x5 _x4 _x3 _x2)
  have h1 : ¬ p 5 6 := fun t => c3909 h t _x6 _x5 _x4 _x3 _x2
  have h2 : ¬ p 0 7 := fun t => c3836 h t _x6 _x2 _x3 _x4 _x5
  have h3 : ¬ p 2 6 := fun t => c3921 h t _x27 _x15 _x22 _x10 _x6 _x5 _x4 _x3 _x2
  have h4 : p 1 5 := Classical.byContradiction (fun t => c3922 h t _x27 _x15 _x22 _x10 _x6 _x5 _x4 _x3 _x2)
  have h5 : ¬ p 1 6 := fun t => c3923 h t h4 h3 _x27 h0 _x15 _x22 h1 _x6 _x4
  have h6 : p 4 7 := Classical.byContradiction (fun t => c3924 h t h5 h4 h3 _x27 h0 _x15 _x22 _x10 h1 h2 _x5 _x4 _x2)
  have h7 : ¬ p 2 3 := fun t => c1636 h _x5 _x2 t h0 h6 _x27
  have h8 : ¬ p 0 1 := fun t => c1212 h _x3 t h4 _x27 h6 h0
  exact c265 h h2 h8 _x10 _x15 h7 _x22
theorem c3926 (_x9 : ¬ p 1 3) (_x11 : ¬ p 1 5) (_x27 : ¬ p 5 7) (_x19 : p 3 4) (_x15 : ¬ p 2 4) (_x22 : ¬ p 3 7) (_x10 : ¬ p 1 4) (_x26 : ¬ p 5 6) (_x6 : p 0 6) (_x5 : p 0 5) : False := by
  have h0 : ¬ p 4 6 := fun t => c3721 h _x15 t _x27 _x11 _x10 _x22 _x19 _x9 _x6 _x5
  exact c2519 h _x10 _x9 _x22 _x27 _x26 h0
theorem c3927 (_x9 : p 1 3) (_x17 : p 2 6) (_x27 : ¬ p 5 7) (_x19 : p 3 4) (_x15 : ¬ p 2 4) (_x10 : ¬ p 1 4) (_x26 : ¬ p 5 6) (_x6 : p 0 6) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 2 := fun t => c238 h _x6 _x4 _x19 _x9 t _x17
  have h1 : ¬ p 1 6 := fun t => c198 h _x4 _x2 _x17 t _x9 _x19
  have h2 : p 2 7 := Classical.byContradiction (fun t => c2451 h h1 _x10 _x15 t _x27 _x26)
  have h3 : p 4 7 := Classical.byContradiction (fun t => c2427 h h1 h0 _x15 t _x27 _x26)
  exact c1784 h _x6 _x3 _x19 h3 h2 _x17
theorem c3928 (_x17 : p 2 6) (_x15 : ¬ p 2 4) (_x22 : ¬ p 3 7) (_x10 : ¬ p 1 4) (_x6 : p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 5 7 := fun t => c3925 h t _x15 _x22 _x10 _x6 _x5 _x4 _x3 _x2
  have h1 : p 3 4 := Classical.byContradiction (fun t => c3919 h t _x15 _x22 _x10 _x6 _x5 _x4 _x3 _x2)
  have h2 : ¬ p 5 6 := fun t => c3909 h t _x6 _x5 _x4 _x3 _x2
  have h3 : ¬ p 1 3 := fun t => c3927 h t _x17 h0 h1 _x15 _x10 h2 _x6 _x4 _x3 _x2
  have h4 : p 2 5 := Classical.byContradiction (fun t => c2243 h _x10 h3 _x22 h0 t _x15)
  have h5 : p 4 6 := Classical.byContradiction (fun t => c2519 h _x10 h3 _x22 h0 h2 t)
  exact c1580 h _x5 _x3 h1 h5 _x17 h4
theorem c3929 (_x11 : ¬ p 1 5) (_x17 : ¬ p 2 6) (_x27 : ¬ p 5 7) (_x19 : p 3 4) (_x15 : ¬ p 2 4) (_x22 : ¬ p 3 7) (_x10 : ¬ p 1 4) (_x26 : ¬ p 5 6) (_x6 : p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x2 : p 0 2) : False := by
  have h0 : p 1 7 := Classical.byContradiction (fun t => c2449 h t _x10 _x15 _x17 _x26 _x27)
  have h1 : p 2 3 := Classical.byContradiction (fun t => c2247 h _x11 _x10 _x15 t _x22 _x27)
  have h2 : p 1 3 := Classical.byContradiction (fun t => c3926 h t _x11 _x27 _x19 _x15 _x22 _x10 _x26 _x6 _x5)
  have h3 : ¬ p 4 7 := fun t => c304 h _x4 _x2 h1 h2 h0 t
  have h4 : ¬ p 2 7 := fun t => c318 h _x4 _x2 t h0 h2 _x19
  exact c2465 h _x11 _x10 h3 h4 _x17 _x26
theorem c3930 (_x15 : ¬ p 2 4) (_x22 : ¬ p 3 7) (_x10 : ¬ p 1 4) (_x6 : p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 5 6 := fun t => c3909 h t _x6 _x5 _x4 _x3 _x2
  have h1 : p 3 4 := Classical.byContradiction (fun t => c3919 h t _x15 _x22 _x10 _x6 _x5 _x4 _x3 _x2)
  have h2 : ¬ p 5 7 := fun t => c3925 h t _x15 _x22 _x10 _x6 _x5 _x4 _x3 _x2
  have h3 : ¬ p 2 6 := fun t => c3928 h t _x15 _x22 _x10 _x6 _x5 _x4 _x3 _x2
  have h4 : p 1 7 := Classical.byContradiction (fun t => c2449 h t _x10 _x15 h3 h0 h2)
  have h5 : p 1 5 := Classical.byContradiction (fun t => c3929 h t h3 h2 h1 _x15 _x22 _x10 h0 _x6 _x5 _x4 _x2)
  have h6 : ¬ p 4 7 := fun t => c1244 h _x5 _x3 h1 t h4 h5
  have h7 : p 1 2 := Classical.byContradiction (fun t => c2439 h _x10 t h3 h0 h2 h6)
  have h8 : p 3 5 := Classical.byContradiction (fun t => c2607 h h3 _x15 h6 _x22 t h0)
  exact c58 h _x4 _x2 h7 h5 h8 h1
theorem c3931 (_x11 : ¬ p 1 5) (_x25 : ¬ p 4 7) (_x17 : p 2 6) (_x27 : p 5 7) (_x19 : ¬ p 3 4) (_x15 : p 2 4) (_x22 : ¬ p 3 7) (_x10 : ¬ p 1 4) (_x26 : ¬ p 5 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) : False := by
  have h0 : p 3 6 := Classical.byContradiction (fun t => c2537 h _x11 _x10 _x25 _x22 t _x26)
  have h1 : ¬ p 2 7 := fun t => c1860 h _x5 _x3 h0 _x17 t _x27
  have h2 : ¬ p 3 5 := fun t => c1604 h _x5 _x4 _x15 _x17 h0 t
  have h3 : ¬ p 4 5 := fun t => c1590 h _x5 _x3 h0 _x17 _x15 t
  have h4 : p 2 5 := Classical.byContradiction (fun t => c2259 h _x11 _x10 _x19 _x22 h1 t)
  have h5 : p 1 2 := Classical.byContradiction (fun t => c2197 h _x11 t h1 _x22 _x19 h3)
  have h6 : p 1 6 := Classical.byContradiction (fun t => c2535 h t _x10 _x25 _x22 h2 _x26)
  exact c466 h _x5 _x3 h0 h6 h5 h4
theorem c3932 (_x17 : p 2 6) (_x27 : p 5 7) (_x19 : ¬ p 3 4) (_x15 : p 2 4) (_x22 : ¬ p 3 7) (_x10 : ¬ p 1 4) (_x26 : ¬ p 5 6) (_x6 : p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) : False := by
  have h0 : ¬ p 4 7 := fun t => c1956 h _x6 _x5 _x27 t _x15 _x17
  have h1 : p 1 5 := Classical.byContradiction (fun t => c3931 h t h0 _x17 _x27 _x19 _x15 _x22 _x10 _x26 _x5 _x4 _x3)
  have h2 : ¬ p 1 6 := fun t => c772 h _x5 _x4 _x15 _x17 t h1
  have h3 : p 3 5 := Classical.byContradiction (fun t => c2535 h h2 _x10 h0 _x22 t _x26)
  have h4 : ¬ p 1 2 := fun t => c106 h _x4 _x3 h3 h1 t _x15
  have h5 : ¬ p 2 7 := fun t => c1856 h _x6 _x3 h3 _x27 t _x17
  have h6 : ¬ p 4 5 := fun t => c1586 h _x6 _x3 h3 t _x15 _x17
  exact c2441 h h2 h4 h5 h0 h6 _x26
theorem c3933 (_x11 : ¬ p 1 5) (_x17 : ¬ p 2 6) (_x27 : p 5 7) (_x19 : ¬ p 3 4) (_x15 : p 2 4) (_x22 : ¬ p 3 7) (_x10 : ¬ p 1 4) (_x26 : ¬ p 5 6) (_x6 : p 0 6) (_x5 : p 0 5) (_x3 : p 0 3) : False := by
  have h0 : p 2 3 := Classical.byContradiction (fun t => c2135 h _x11 _x10 _x19 t _x17 _x26)
  have h1 : ¬ p 4 7 := fun t => c1684 h _x5 _x3 h0 _x15 t _x27
  have h2 : p 3 6 := Classical.byContradiction (fun t => c2537 h _x11 _x10 h1 _x22 t _x26)
  have h3 : p 2 7 := Classical.byContradiction (fun t => c2465 h _x11 _x10 h1 t _x17 _x26)
  exact c1882 h _x6 _x5 _x27 h3 h0 h2
theorem c3934 (_x12 : p 1 6) (_x11 : p 1 5) (_x27 : p 5 7) (_x19 : ¬ p 3 4) (_x15 : p 2 4) (_x22 : ¬ p 3 7) (_x26 : ¬ p 5 6) (_x6 : p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 2 5 := fun t => c770 h _x6 _x4 _x15 t _x11 _x12
  have h1 : ¬ p 4 6 := fun t => c740 h _x5 _x2 _x15 t _x12 _x11
  have h2 : ¬ p 2 7 := fun t => c1028 h _x6 _x2 t _x27 _x11 _x12
  exact c2623 h h2 h0 _x26 h1 _x19 _x22
theorem c3935 (_x27 : p 5 7) (_x19 : ¬ p 3 4) (_x22 : ¬ p 3 7) (_x10 : ¬ p 1 4) (_x6 : p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 4 := Classical.byContradiction (fun t => c3930 h t _x22 _x10 _x6 _x5 _x4 _x3 _x2)
  have h1 : ¬ p 5 6 := fun t => c3909 h t _x6 _x5 _x4 _x3 _x2
  have h2 : ¬ p 2 6 := fun t => c3932 h t _x27 _x19 h0 _x22 _x10 h1 _x6 _x5 _x4 _x3
  have h3 : p 1 5 := Classical.byContradiction (fun t => c3933 h t h2 _x27 _x19 h0 _x22 _x10 h1 _x6 _x5 _x3)
  have h4 : ¬ p 1 6 := fun t => c3934 h t h3 _x27 _x19 h0 _x22 h1 _x6 _x5 _x4 _x2
  have h5 : p 2 7 := Classical.byContradiction (fun t => c2331 h h4 _x10 _x19 _x22 t h2)
  have h6 : ¬ p 4 6 := fun t => c1954 h _x6 _x5 _x27 h5 h0 t
  have h7 : ¬ p 3 5 := fun t => c1708 h _x4 _x3 t _x27 h5 h0
  have h8 : ¬ p 1 7 := fun t => c892 h _x5 _x4 h0 h5 t h3
  exact c2533 h h8 _x10 h6 h1 h7 _x22
theorem c3936 (_x25 : ¬ p 4 7) (_x24 : p 4 6) (_x17 : p 2 6) (_x12 : p 1 6) (_x15 : p 2 4) (_x22 : ¬ p 3 7) (_x10 : ¬ p 1 4) (_x26 : ¬ p 5 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) : False := by
  have h0 : ¬ p 1 5 := fun t => c772 h _x5 _x4 _x15 _x17 _x12 t
  have h1 : p 3 6 := Classical.byContradiction (fun t => c2537 h h0 _x10 _x25 _x22 t _x26)
  have h2 : ¬ p 3 5 := fun t => c1604 h _x5 _x4 _x15 _x17 h1 t
  have h3 : ¬ p 1 2 := fun t => c226 h _x4 _x3 h1 _x12 t _x15
  have h4 : ¬ p 2 5 := fun t => c1594 h _x5 _x3 h1 _x24 _x15 t
  exact c2187 h _x10 h3 h4 h2 _x22 _x25
theorem c3937 (_x17 : p 2 6) (_x19 : ¬ p 3 4) (_x22 : ¬ p 3 7) (_x10 : ¬ p 1 4) (_x6 : p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 5 6 := fun t => c3909 h t _x6 _x5 _x4 _x3 _x2
  have h1 : ¬ p 5 7 := fun t => c3935 h t _x19 _x22 _x10 _x6 _x5 _x4 _x3 _x2
  have h2 : p 1 6 := Classical.byContradiction (fun t => c2523 h t _x10 _x19 _x22 h1 h0)
  have h3 : p 2 4 := Classical.byContradiction (fun t => c3930 h t _x22 _x10 _x6 _x5 _x4 _x3 _x2)
  have h4 : ¬ p 1 3 := fun t => c212 h _x4 _x3 t h2 _x17 h3
  have h5 : ¬ p 1 5 := fun t => c772 h _x5 _x4 h3 _x17 h2 t
  have h6 : p 4 6 := Classical.byContradiction (fun t => c2519 h _x10 h4 _x22 h1 h0 t)
  have h7 : p 4 7 := Classical.byContradiction (fun t => c3936 h t h6 _x17 h2 h3 _x22 _x10 h0 _x5 _x4 _x3)
  have h8 : ¬ p 1 7 := fun t => c944 h _x6 _x2 h3 h7 t h2
  have h9 : p 3 6 := Classical.byContradiction (fun t => c2521 h h8 _x10 _x19 t h0 h1)
  have h10 : ¬ p 2 7 := fun t => c1776 h _x3 _x2 t h7 h6 h9
  have h11 : ¬ p 2 5 := fun t => c1594 h _x5 _x3 h9 h6 h3 t
  exact c2259 h h5 _x10 _x19 _x22 h10 h11
theorem c3938 (_x14 : p 2 3) (_x17 : ¬ p 2 6) (_x12 : p 1 6) (_x27 : ¬ p 5 7) (_x15 : p 2 4) (_x22 : ¬ p 3 7) (_x10 : ¬ p 1 4) (_x26 : ¬ p 5 6) (_x6 : p 0 6) (_x4 : p 0 4) (_x3 : p 0 3) : False := by
  have h0 : ¬ p 1 3 := fun t => c236 h _x6 _x4 _x15 _x14 t _x12
  have h1 : p 1 2 := Classical.byContradiction (fun t => c2367 h h0 t _x17 _x26 _x27 _x22)
  have h2 : p 4 6 := Classical.byContradiction (fun t => c2519 h _x10 h0 _x22 _x27 _x26 t)
  exact c216 h _x4 _x3 _x14 h1 _x12 h2
theorem c3939 (_x19 : ¬ p 3 4) (_x22 : ¬ p 3 7) (_x10 : ¬ p 1 4) (_x6 : p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 4 := Classical.byContradiction (fun t => c3930 h t _x22 _x10 _x6 _x5 _x4 _x3 _x2)
  have h1 : ¬ p 5 6 := fun t => c3909 h t _x6 _x5 _x4 _x3 _x2
  have h2 : ¬ p 5 7 := fun t => c3935 h t _x19 _x22 _x10 _x6 _x5 _x4 _x3 _x2
  have h3 : p 1 6 := Classical.byContradiction (fun t => c2523 h t _x10 _x19 _x22 h2 h1)
  have h4 : ¬ p 2 6 := fun t => c3937 h t _x19 _x22 _x10 _x6 _x5 _x4 _x3 _x2
  have h5 : ¬ p 2 3 := fun t => c3938 h t h4 h3 h2 h0 _x22 _x10 h1 _x6 _x4 _x3
  have h6 : p 1 5 := Classical.byContradiction (fun t => c2135 h t _x10 _x19 h5 h4 h1)
  have h7 : ¬ p 2 5 := fun t => c770 h _x6 _x4 h0 t h6 h3
  have h8 : ¬ p 4 6 := fun t => c740 h _x5 _x2 h0 t h3 h6
  exact c2625 h h4 h7 h2 _x22 _x19 h8
theorem c3940 (_x17 : p 2 6) (_x27 : p 5 7) (_x22 : ¬ p 3 7) (_x10 : ¬ p 1 4) (_x6 : p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 3 4 := Classical.byContradiction (fun t => c3939 h t _x22 _x10 _x6 _x5 _x4 _x3 _x2)
  have h1 : p 2 4 := Classical.byContradiction (fun t => c3930 h t _x22 _x10 _x6 _x5 _x4 _x3 _x2)
  have h2 : ¬ p 5 6 := fun t => c3909 h t _x6 _x5 _x4 _x3 _x2
  have h3 : ¬ p 4 7 := fun t => c1956 h _x6 _x5 _x27 t h1 _x17
  have h4 : ¬ p 3 5 := fun t => c1628 h _x6 _x5 t h0 h1 _x17
  have h5 : p 1 6 := Classical.byContradiction (fun t => c2535 h t _x10 h3 _x22 h4 h2)
  have h6 : ¬ p 1 3 := fun t => c194 h _x6 _x2 h1 h0 t h5
  have h7 : ¬ p 1 5 := fun t => c772 h _x5 _x4 h1 _x17 h5 t
  have h8 : ¬ p 4 6 := fun t => c3936 h h3 t _x17 h5 h1 _x22 _x10 h2 _x5 _x4 _x3
  exact c2515 h h7 h6 _x22 h3 h8 h2
theorem c3941 (_x11 : ¬ p 1 5) (_x17 : ¬ p 2 6) (_x18 : ¬ p 2 7) (_x27 : p 5 7) (_x19 : p 3 4) (_x22 : ¬ p 3 7) (_x10 : ¬ p 1 4) (_x26 : ¬ p 5 6) (_x7 : ¬ p 0 7) (_x5 : p 0 5) : False := by
  have h0 : p 0 1 := Classical.byContradiction (fun t => c989 h _x7 t _x11 _x26 _x17 _x18)
  have h1 : p 1 3 := Classical.byContradiction (fun t => c2393 h _x11 t _x22 _x18 _x17 _x26)
  have h2 : p 4 7 := Classical.byContradiction (fun t => c2465 h _x11 _x10 t _x18 _x17 _x26)
  exact c1180 h _x5 h0 h1 _x19 h2 _x27
theorem c3942 (_x27 : p 5 7) (_x22 : ¬ p 3 7) (_x10 : ¬ p 1 4) (_x6 : p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 3 4 := Classical.byContradiction (fun t => c3939 h t _x22 _x10 _x6 _x5 _x4 _x3 _x2)
  have h1 : p 2 4 := Classical.byContradiction (fun t => c3930 h t _x22 _x10 _x6 _x5 _x4 _x3 _x2)
  have h2 : ¬ p 5 6 := fun t => c3909 h t _x6 _x5 _x4 _x3 _x2
  have h3 : ¬ p 0 7 := fun t => c3836 h t _x6 _x2 _x3 _x4 _x5
  have h4 : ¬ p 2 7 := fun t => c1696 h _x5 _x3 h0 h1 t _x27
  have h5 : ¬ p 2 6 := fun t => c3940 h t _x27 _x22 _x10 _x6 _x5 _x4 _x3 _x2
  have h6 : p 1 5 := Classical.byContradiction (fun t => c3941 h t h5 h4 _x27 h0 _x22 _x10 h2 h3 _x5)
  have h7 : ¬ p 1 3 := fun t => c74 h _x5 _x2 h1 h0 t h6
  have h8 : ¬ p 1 2 := fun t => c104 h _x5 _x3 h0 h1 t h6
  have h9 : p 4 6 := Classical.byContradiction (fun t => c2321 h _x10 h7 _x22 h4 h5 t)
  have h10 : ¬ p 1 6 := fun t => c1124 h _x5 _x3 h0 h9 t h6
  have h11 : p 3 5 := Classical.byContradiction (fun t => c2369 h h10 h8 h4 _x22 t h2)
  have h12 : p 2 5 := Classical.byContradiction (fun t => c2391 h h10 h7 _x22 h4 t h2)
  exact c1538 h _x6 _x2 h12 h11 h0 h9
theorem c3943 (_x12 : p 1 6) (_x17 : p 2 6) (_x27 : ¬ p 5 7) (_x19 : p 3 4) (_x15 : p 2 4) (_x22 : ¬ p 3 7) (_x10 : ¬ p 1 4) (_x26 : ¬ p 5 6) (_x7 : ¬ p 0 7) (_x6 : p 0 6) (_x5 : p 0 5) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 3 5 := fun t => c1628 h _x6 _x5 t _x19 _x15 _x17
  have h1 : ¬ p 1 3 := fun t => c194 h _x6 _x2 _x15 _x19 t _x12
  have h2 : ¬ p 1 2 := fun t => c224 h _x6 _x3 _x19 _x15 t _x12
  have h3 : ¬ p 0 1 := fun t => c160 h _x3 t _x12 _x17 _x15 _x19
  have h4 : p 4 6 := Classical.byContradiction (fun t => c2519 h _x10 h1 _x22 _x27 _x26 t)
  have h5 : p 2 5 := Classical.byContradiction (fun t => c485 h _x7 h3 h2 t h0 _x22)
  exact c1580 h _x5 _x3 _x19 h4 _x17 h5
theorem c3944 (_x17 : p 2 6) (_x27 : ¬ p 5 7) (_x19 : p 3 4) (_x15 : p 2 4) (_x22 : ¬ p 3 7) (_x10 : ¬ p 1 4) (_x26 : ¬ p 5 6) (_x7 : ¬ p 0 7) (_x6 : p 0 6) (_x5 : p 0 5) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 3 5 := fun t => c1628 h _x6 _x5 t _x19 _x15 _x17
  have h1 : ¬ p 1 6 := fun t => c3943 h t _x17 _x27 _x19 _x15 _x22 _x10 _x26 _x7 _x6 _x5 _x3 _x2
  have h2 : p 4 7 := Classical.byContradiction (fun t => c2535 h h1 _x10 t _x22 h0 _x26)
  have h3 : p 0 1 := Classical.byContradiction (fun t => c1381 h _x7 t h1 _x26 h0 _x22)
  have h4 : ¬ p 2 7 := fun t => c1784 h _x6 _x3 _x19 h2 t _x17
  have h5 : ¬ p 1 7 := fun t => c934 h _x6 h3 t h2 _x15 _x17
  have h6 : ¬ p 1 3 := fun t => c138 h _x6 h3 t _x19 _x15 _x17
  have h7 : p 1 2 := Classical.byContradiction (fun t => c2369 h h1 t h4 _x22 h0 _x26)
  have h8 : p 2 3 := Classical.byContradiction (fun t => c2379 h h1 h6 t h4 _x27 _x26)
  have h9 : p 4 6 := Classical.byContradiction (fun t => c2533 h h5 _x10 t _x26 h0 _x22)
  exact c122 h _x6 h3 h7 h8 _x19 h9
theorem c3945 (_x12 : p 1 6) (_x17 : ¬ p 2 6) (_x27 : ¬ p 5 7) (_x19 : p 3 4) (_x15 : p 2 4) (_x22 : ¬ p 3 7) (_x26 : ¬ p 5 6) (_x6 : p 0 6) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 3 := fun t => c194 h _x6 _x2 _x15 _x19 t _x12
  have h1 : ¬ p 1 2 := fun t => c224 h _x6 _x3 _x19 _x15 t _x12
  exact c2367 h h0 h1 _x17 _x26 _x27 _x22
theorem c3946 (_x9 : ¬ p 1 3) (_x14 : p 2 3) (_x12 : ¬ p 1 6) (_x17 : ¬ p 2 6) (_x27 : ¬ p 5 7) (_x19 : p 3 4) (_x22 : ¬ p 3 7) (_x10 : ¬ p 1 4) (_x26 : ¬ p 5 6) (_x6 : p 0 6) (_x5 : p 0 5) : False := by
  have h0 : p 4 6 := Classical.byContradiction (fun t => c2519 h _x10 _x9 _x22 _x27 _x26 t)
  have h1 : p 2 5 := Classical.byContradiction (fun t => c2395 h _x12 _x9 _x22 _x27 t _x17)
  exact c1622 h _x6 _x5 h1 _x14 _x19 h0
theorem c3947 (_x11 : ¬ p 1 5) (_x22 : ¬ p 3 7) (_x10 : ¬ p 1 4) (_x6 : p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 5 6 := fun t => c3909 h t _x6 _x5 _x4 _x3 _x2
  have h1 : p 2 4 := Classical.byContradiction (fun t => c3930 h t _x22 _x10 _x6 _x5 _x4 _x3 _x2)
  have h2 : p 3 4 := Classical.byContradiction (fun t => c3939 h t _x22 _x10 _x6 _x5 _x4 _x3 _x2)
  have h3 : ¬ p 5 7 := fun t => c3942 h t _x22 _x10 _x6 _x5 _x4 _x3 _x2
  have h4 : ¬ p 0 7 := fun t => c3836 h t _x6 _x2 _x3 _x4 _x5
  have h5 : ¬ p 2 6 := fun t => c3944 h t h3 h2 h1 _x22 _x10 h0 h4 _x6 _x5 _x3 _x2
  have h6 : ¬ p 1 6 := fun t => c3945 h t h5 h3 h2 h1 _x22 h0 _x6 _x3 _x2
  have h7 : p 2 3 := Classical.byContradiction (fun t => c2411 h h6 _x11 h3 _x22 t h5)
  have h8 : p 1 3 := Classical.byContradiction (fun t => c3946 h t h7 h6 h5 h3 h2 _x22 _x10 h0 _x6 _x5)
  have h9 : p 3 6 := Classical.byContradiction (fun t => c3679 h t h5 h1 h3 _x11 _x22 _x10 h8 _x6 _x3)
  have h10 : ¬ p 1 2 := fun t => c234 h _x6 _x4 h1 t h8 h9
  have h11 : ¬ p 4 5 := fun t => c1630 h _x6 _x5 t h1 h7 h9
  have h12 : p 0 1 := Classical.byContradiction (fun t => c985 h h4 t h10 h5 h0 h3)
  have h13 : p 4 7 := Classical.byContradiction (fun t => c2439 h _x10 h10 h5 h0 h3 t)
  have h14 : p 2 7 := Classical.byContradiction (fun t => c2455 h h6 _x10 h11 h3 t h5)
  exact c260 h _x2 h12 h8 h2 h13 h14
theorem c3948 (_x22 : ¬ p 3 7) (_x10 : ¬ p 1 4) (_x6 : p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 5 6 := fun t => c3909 h t _x6 _x5 _x4 _x3 _x2
  have h1 : ¬ p 0 7 := fun t => c3836 h t _x6 _x2 _x3 _x4 _x5
  have h2 : p 2 4 := Classical.byContradiction (fun t => c3930 h t _x22 _x10 _x6 _x5 _x4 _x3 _x2)
  have h3 : p 3 4 := Classical.byContradiction (fun t => c3939 h t _x22 _x10 _x6 _x5 _x4 _x3 _x2)
  have h4 : ¬ p 5 7 := fun t => c3942 h t _x22 _x10 _x6 _x5 _x4 _x3 _x2
  have h5 : ¬ p 2 6 := fun t => c3944 h t h4 h3 h2 _x22 _x10 h0 h1 _x6 _x5 _x3 _x2
  have h6 : p 1 5 := Classical.byContradiction (fun t => c3947 h t _x22 _x10 _x6 _x5 _x4 _x3 _x2)
  have h7 : ¬ p 1 3 := fun t => c74 h _x5 _x2 h2 h3 t h6
  have h8 : ¬ p 1 2 := fun t => c104 h _x5 _x3 h3 h2 t h6
  exact c2367 h h7 h8 h5 h0 h4 _x22
theorem c3949 (_x17 : p 2 6) (_x27 : p 5 7) (_x19 : ¬ p 3 4) (_x15 : ¬ p 2 4) (_x22 : p 3 7) (_x10 : ¬ p 1 4) (_x26 : ¬ p 5 6) (_x6 : p 0 6) (_x5 : p 0 5) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 2 5 := fun t => c1868 h _x6 _x3 _x22 _x27 t _x17
  have h1 : ¬ p 2 3 := fun t => c1884 h _x6 _x5 _x27 _x22 t _x17
  have h2 : p 1 3 := Classical.byContradiction (fun t => c3804 h _x17 _x26 _x10 _x27 _x15 _x22 t _x6 _x5 _x3 _x2)
  have h3 : p 1 6 := Classical.byContradiction (fun t => c2133 h t _x10 _x19 h1 h0 _x26)
  exact c1428 h _x6 _x5 _x27 _x22 h2 h3
theorem c3950 (_x11 : ¬ p 1 5) (_x27 : p 5 7) (_x19 : ¬ p 3 4) (_x15 : ¬ p 2 4) (_x10 : ¬ p 1 4) (_x6 : p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 5 6 := fun t => c3909 h t _x6 _x5 _x4 _x3 _x2
  have h1 : p 3 7 := Classical.byContradiction (fun t => c3948 h t _x10 _x6 _x5 _x4 _x3 _x2)
  have h2 : ¬ p 2 6 := fun t => c3949 h t _x27 _x19 _x15 h1 _x10 h0 _x6 _x5 _x3 _x2
  have h3 : p 1 3 := Classical.byContradiction (fun t => c2103 h _x11 t _x19 _x15 h2 h0)
  exact c3687 h _x27 _x11 h1 _x19 _x10 h3 _x6 _x5 _x4 _x3 _x2
theorem c3951 (_x9 : ¬ p 1 3) (_x11 : p 1 5) (_x17 : ¬ p 2 6) (_x27 : p 5 7) (_x19 : ¬ p 3 4) (_x15 : ¬ p 2 4) (_x22 : p 3 7) (_x10 : ¬ p 1 4) (_x26 : ¬ p 5 6) (_x6 : p 0 6) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 6 := fun t => c1412 h _x6 _x3 _x22 _x27 _x11 t
  have h1 : ¬ p 1 2 := fun t => c536 h _x3 _x2 t _x11 _x27 _x22
  have h2 : p 2 5 := Classical.byContradiction (fun t => c2101 h h0 _x9 _x19 _x15 t _x26)
  have h3 : p 4 5 := Classical.byContradiction (fun t => c2087 h _x9 h1 _x17 _x26 t _x19)
  have h4 : ¬ p 1 7 := fun t => c552 h _x3 _x2 h2 _x11 t _x22
  have h5 : ¬ p 3 6 := fun t => c1832 h _x6 _x2 h2 _x27 _x22 t
  have h6 : ¬ p 2 7 := fun t => c1712 h _x4 _x3 _x22 t h2 h3
  exact c2329 h h4 _x10 _x19 h5 _x17 h6
theorem c3952 (_x27 : p 5 7) (_x19 : ¬ p 3 4) (_x15 : ¬ p 2 4) (_x10 : ¬ p 1 4) (_x6 : p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 3 7 := Classical.byContradiction (fun t => c3948 h t _x10 _x6 _x5 _x4 _x3 _x2)
  have h1 : ¬ p 5 6 := fun t => c3909 h t _x6 _x5 _x4 _x3 _x2
  have h2 : ¬ p 0 7 := fun t => c3836 h t _x6 _x2 _x3 _x4 _x5
  have h3 : ¬ p 2 6 := fun t => c3949 h t _x27 _x19 _x15 h0 _x10 h1 _x6 _x5 _x3 _x2
  have h4 : p 1 5 := Classical.byContradiction (fun t => c3950 h t _x27 _x19 _x15 _x10 _x6 _x5 _x4 _x3 _x2)
  have h5 : ¬ p 1 2 := fun t => c536 h _x3 _x2 t h4 _x27 h0
  have h6 : ¬ p 1 6 := fun t => c1412 h _x6 _x3 h0 _x27 h4 t
  have h7 : p 1 3 := Classical.byContradiction (fun t => c3951 h t h4 h3 _x27 _x19 _x15 h0 _x10 h1 _x6 _x4 _x3 _x2)
  have h8 : ¬ p 4 7 := fun t => c1232 h _x4 _x3 h7 h4 _x27 t
  have h9 : ¬ p 2 7 := fun t => c562 h _x5 _x2 t h0 h7 h4
  have h10 : p 4 5 := Classical.byContradiction (fun t => c2441 h h6 h5 h9 h8 t h1)
  have h11 : p 0 1 := Classical.byContradiction (fun t => c921 h h2 t h6 h3 _x15 h8)
  exact c1188 h _x4 h11 h7 h0 _x27 h10
theorem c3953 (_x9 : ¬ p 1 3) (_x11 : ¬ p 1 5) (_x17 : p 2 6) (_x27 : ¬ p 5 7) (_x19 : ¬ p 3 4) (_x15 : ¬ p 2 4) (_x22 : p 3 7) (_x26 : ¬ p 5 6) (_x6 : p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) : False := by
  have h0 : p 2 7 := Classical.byContradiction (fun t => c2223 h _x11 _x9 _x19 _x15 t _x27)
  exact c3811 h h0 _x17 _x26 _x27 _x15 _x22 _x19 _x9 _x6 _x5 _x4 _x3
theorem c3954 (_x12 : p 1 6) (_x9 : p 1 3) (_x17 : p 2 6) (_x19 : ¬ p 3 4) (_x22 : p 3 7) (_x10 : ¬ p 1 4) (_x6 : p 0 6) (_x5 : p 0 5) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 7 := fun t => c636 h _x3 _x2 _x17 _x12 t _x22
  have h1 : ¬ p 2 5 := fun t => c452 h _x5 _x3 _x9 _x12 _x17 t
  have h2 : ¬ p 3 5 := fun t => c438 h _x5 _x2 _x17 _x12 _x9 t
  have h3 : ¬ p 2 7 := fun t => c644 h _x6 _x2 t _x22 _x9 _x12
  exact c2257 h h0 _x10 _x19 h2 h1 h3
theorem c3955 (_x9 : p 1 3) (_x17 : p 2 6) (_x27 : ¬ p 5 7) (_x19 : ¬ p 3 4) (_x15 : ¬ p 2 4) (_x22 : p 3 7) (_x10 : ¬ p 1 4) (_x26 : ¬ p 5 6) (_x7 : ¬ p 0 7) (_x6 : p 0 6) (_x5 : p 0 5) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 6 := fun t => c3954 h t _x9 _x17 _x19 _x22 _x10 _x6 _x5 _x3 _x2
  have h1 : p 2 7 := Classical.byContradiction (fun t => c2451 h h0 _x10 _x15 t _x27 _x26)
  have h2 : ¬ p 0 1 := fun t => c608 h _x6 t _x9 _x22 h1 _x17
  have h3 : ¬ p 3 5 := fun t => c1876 h _x6 _x5 t _x22 h1 _x17
  exact c1189 h _x7 h2 _x10 _x19 h3 _x27
theorem c3956 (_x17 : p 2 6) (_x19 : ¬ p 3 4) (_x15 : ¬ p 2 4) (_x10 : ¬ p 1 4) (_x6 : p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 5 7 := fun t => c3952 h t _x19 _x15 _x10 _x6 _x5 _x4 _x3 _x2
  have h1 : p 3 7 := Classical.byContradiction (fun t => c3948 h t _x10 _x6 _x5 _x4 _x3 _x2)
  have h2 : ¬ p 5 6 := fun t => c3909 h t _x6 _x5 _x4 _x3 _x2
  have h3 : ¬ p 0 7 := fun t => c3836 h t _x6 _x2 _x3 _x4 _x5
  have h4 : ¬ p 1 3 := fun t => c3955 h t _x17 h0 _x19 _x15 h1 _x10 h2 h3 _x6 _x5 _x3 _x2
  have h5 : ¬ p 2 7 := fun t => c3811 h t _x17 h2 h0 _x15 h1 _x19 h4 _x6 _x5 _x4 _x3
  have h6 : p 1 5 := Classical.byContradiction (fun t => c3953 h h4 t _x17 h0 _x19 _x15 h1 h2 _x6 _x5 _x4 _x3)
  have h7 : p 1 6 := Classical.byContradiction (fun t => c2451 h t _x10 _x15 h5 h0 h2)
  have h8 : p 3 5 := Classical.byContradiction (fun t => c2235 h _x10 h4 t h0 h5 _x15)
  exact c440 h _x3 _x2 _x17 h7 h6 h8
theorem c3957 (_x11 : ¬ p 1 5) (_x17 : ¬ p 2 6) (_x27 : ¬ p 5 7) (_x19 : ¬ p 3 4) (_x15 : ¬ p 2 4) (_x22 : p 3 7) (_x10 : ¬ p 1 4) (_x26 : ¬ p 5 6) (_x6 : p 0 6) (_x4 : p 0 4) (_x2 : p 0 2) : False := by
  have h0 : p 1 7 := Classical.byContradiction (fun t => c2449 h t _x10 _x15 _x17 _x26 _x27)
  have h1 : p 1 3 := Classical.byContradiction (fun t => c2103 h _x11 t _x19 _x15 _x17 _x26)
  have h2 : p 2 3 := Classical.byContradiction (fun t => c2135 h _x11 _x10 _x19 t _x17 _x26)
  have h3 : ¬ p 1 6 := fun t => c632 h _x6 _x2 h2 _x22 h0 t
  have h4 : ¬ p 4 7 := fun t => c304 h _x4 _x2 h2 h1 h0 t
  exact c2483 h h3 _x11 _x27 h4 _x15 _x17
theorem c3958 (_x19 : ¬ p 3 4) (_x15 : ¬ p 2 4) (_x10 : ¬ p 1 4) (_x6 : p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 3 7 := Classical.byContradiction (fun t => c3948 h t _x10 _x6 _x5 _x4 _x3 _x2)
  have h1 : ¬ p 5 6 := fun t => c3909 h t _x6 _x5 _x4 _x3 _x2
  have h2 : ¬ p 5 7 := fun t => c3952 h t _x19 _x15 _x10 _x6 _x5 _x4 _x3 _x2
  have h3 : ¬ p 2 6 := fun t => c3956 h t _x19 _x15 _x10 _x6 _x5 _x4 _x3 _x2
  have h4 : p 1 7 := Classical.byContradiction (fun t => c2449 h t _x10 _x15 h3 h1 h2)
  have h5 : p 1 5 := Classical.byContradiction (fun t => c3957 h t h3 h2 _x19 _x15 h0 _x10 h1 _x6 _x4 _x2)
  have h6 : ¬ p 3 6 := fun t => c1416 h _x6 _x5 h5 h4 h0 t
  have h7 : ¬ p 2 3 := fun t => c548 h _x5 _x2 t h0 h4 h5
  have h8 : ¬ p 4 5 := fun t => c1256 h _x4 _x3 h0 h4 h5 t
  have h9 : p 2 7 := Classical.byContradiction (fun t => c2593 h t _x15 _x19 h6 h1 h2)
  have h10 : p 1 3 := Classical.byContradiction (fun t => c2099 h _x10 t h7 h3 h1 h8)
  exact c562 h _x5 _x2 h9 h0 h10 h5
theorem c3959 (_x17 : p 2 6) (_x27 : p 5 7) (_x15 : ¬ p 2 4) (_x10 : ¬ p 1 4) (_x6 : p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 3 4 := Classical.byContradiction (fun t => c3958 h t _x15 _x10 _x6 _x5 _x4 _x3 _x2)
  have h1 : p 3 7 := Classical.byContradiction (fun t => c3948 h t _x10 _x6 _x5 _x4 _x3 _x2)
  have h2 : ¬ p 4 6 := fun t => c2026 h _x6 _x5 _x27 h1 h0 t
  have h3 : ¬ p 5 6 := fun t => c3909 h t _x6 _x5 _x4 _x3 _x2
  have h4 : ¬ p 3 6 := fun t => c1836 h _x5 _x2 _x17 t h1 _x27
  have h5 : ¬ p 2 3 := fun t => c1884 h _x6 _x5 _x27 h1 t _x17
  have h6 : p 1 3 := Classical.byContradiction (fun t => c3804 h _x17 h3 _x10 _x27 _x15 h1 t _x6 _x5 _x3 _x2)
  have h7 : ¬ p 2 7 := fun t => c1804 h _x6 _x4 h0 h1 t _x17
  have h8 : ¬ p 1 7 := fun t => c1272 h _x5 _x4 h0 h6 t _x27
  exact c2335 h h8 _x10 h2 h4 h5 h7
theorem c3960 (_x11 : ¬ p 1 5) (_x17 : ¬ p 2 6) (_x24 : ¬ p 4 6) (_x16 : ¬ p 2 5) (_x27 : p 5 7) (_x19 : p 3 4) (_x15 : ¬ p 2 4) (_x10 : ¬ p 1 4) (_x26 : ¬ p 5 6) (_x6 : p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 4 7 := fun t => c3718 h t _x15 _x27 _x11 _x26 _x10 _x19 _x6 _x5 _x2
  have h1 : p 1 7 := Classical.byContradiction (fun t => c2469 h t _x11 _x16 _x17 _x24 h0)
  have h2 : p 2 7 := Classical.byContradiction (fun t => c2465 h _x11 _x10 h0 t _x17 _x26)
  have h3 : ¬ p 1 3 := fun t => c1272 h _x5 _x4 _x19 t h1 _x27
  have h4 : ¬ p 3 5 := fun t => c1678 h _x4 _x2 h2 _x27 t _x19
  exact c2115 h _x10 h3 h4 _x26 _x17 _x15
theorem c3961 (_x27 : p 5 7) (_x15 : ¬ p 2 4) (_x10 : ¬ p 1 4) (_x6 : p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 3 4 := Classical.byContradiction (fun t => c3958 h t _x15 _x10 _x6 _x5 _x4 _x3 _x2)
  have h1 : p 3 7 := Classical.byContradiction (fun t => c3948 h t _x10 _x6 _x5 _x4 _x3 _x2)
  have h2 : ¬ p 5 6 := fun t => c3909 h t _x6 _x5 _x4 _x3 _x2
  have h3 : ¬ p 2 5 := fun t => c1666 h _x4 _x2 t _x27 h1 h0
  have h4 : ¬ p 4 6 := fun t => c2026 h _x6 _x5 _x27 h1 h0 t
  have h5 : ¬ p 2 6 := fun t => c3959 h t _x27 _x15 _x10 _x6 _x5 _x4 _x3 _x2
  have h6 : p 1 5 := Classical.byContradiction (fun t => c3960 h t h5 h4 h3 _x27 h0 _x15 _x10 h2 _x6 _x5 _x4 _x2)
  have h7 : ¬ p 1 2 := fun t => c536 h _x3 _x2 t h6 _x27 h1
  have h8 : ¬ p 1 6 := fun t => c1412 h _x6 _x3 h1 _x27 h6 t
  have h9 : ¬ p 1 7 := fun t => c1276 h _x5 _x4 h0 h1 t h6
  have h10 : p 4 7 := Classical.byContradiction (fun t => c2493 h h9 h8 h2 h3 _x15 t)
  have h11 : p 2 7 := Classical.byContradiction (fun t => c2461 h h9 _x10 h4 h2 h3 t)
  have h12 : ¬ p 1 3 := fun t => c1284 h _x5 _x4 h10 h1 t h6
  exact c3761 h h11 h10 h7 h1 h0 h12 _x6 _x5 _x4 _x2
theorem c3962 (_x17 : p 2 6) (_x15 : ¬ p 2 4) (_x10 : ¬ p 1 4) (_x6 : p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 5 7 := fun t => c3961 h t _x15 _x10 _x6 _x5 _x4 _x3 _x2
  have h1 : p 3 4 := Classical.byContradiction (fun t => c3958 h t _x15 _x10 _x6 _x5 _x4 _x3 _x2)
  have h2 : p 3 7 := Classical.byContradiction (fun t => c3948 h t _x10 _x6 _x5 _x4 _x3 _x2)
  have h3 : ¬ p 5 6 := fun t => c3909 h t _x6 _x5 _x4 _x3 _x2
  have h4 : ¬ p 2 7 := fun t => c1804 h _x6 _x4 h1 h2 t _x17
  have h5 : ¬ p 1 3 := fun t => c3927 h t _x17 h0 h1 _x15 _x10 h3 _x6 _x4 _x3 _x2
  have h6 : p 1 6 := Classical.byContradiction (fun t => c2451 h t _x10 _x15 h4 h0 h3)
  have h7 : p 3 5 := Classical.byContradiction (fun t => c2235 h _x10 h5 t h0 h4 _x15)
  have h8 : ¬ p 1 7 := fun t => c1348 h _x6 _x4 h1 h2 t h6
  have h9 : ¬ p 1 5 := fun t => c1154 h _x6 _x4 h1 h7 t h6
  have h10 : ¬ p 4 6 := fun t => c1554 h _x5 _x2 _x17 t h1 h7
  exact c2479 h h8 h9 h3 h10 _x15 h4
theorem c3963 (_x15 : ¬ p 2 4) (_x10 : ¬ p 1 4) (_x6 : p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 3 7 := Classical.byContradiction (fun t => c3948 h t _x10 _x6 _x5 _x4 _x3 _x2)
  have h1 : ¬ p 5 6 := fun t => c3909 h t _x6 _x5 _x4 _x3 _x2
  have h2 : p 3 4 := Classical.byContradiction (fun t => c3958 h t _x15 _x10 _x6 _x5 _x4 _x3 _x2)
  have h3 : ¬ p 5 7 := fun t => c3961 h t _x15 _x10 _x6 _x5 _x4 _x3 _x2
  have h4 : ¬ p 2 6 := fun t => c3962 h t _x15 _x10 _x6 _x5 _x4 _x3 _x2
  have h5 : p 1 7 := Classical.byContradiction (fun t => c2449 h t _x10 _x15 h4 h1 h3)
  have h6 : ¬ p 1 2 := fun t => c298 h _x4 _x2 t h5 h0 h2
  have h7 : ¬ p 1 6 := fun t => c1348 h _x6 _x4 h2 h0 h5 t
  have h8 : p 4 7 := Classical.byContradiction (fun t => c2439 h _x10 h6 h4 h1 h3 t)
  have h9 : p 2 7 := Classical.byContradiction (fun t => c2451 h h7 _x10 _x15 t h3 h1)
  have h10 : ¬ p 1 3 := fun t => c318 h _x4 _x2 h9 h5 t h2
  exact c3761 h h9 h8 h6 h0 h2 h10 _x6 _x5 _x4 _x2
theorem c3964 (_x27 : p 5 7) (_x19 : ¬ p 3 4) (_x10 : ¬ p 1 4) (_x6 : p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 4 := Classical.byContradiction (fun t => c3963 h t _x10 _x6 _x5 _x4 _x3 _x2)
  have h1 : p 3 7 := Classical.byContradiction (fun t => c3948 h t _x10 _x6 _x5 _x4 _x3 _x2)
  have h2 : ¬ p 5 6 := fun t => c3909 h t _x6 _x5 _x4 _x3 _x2
  have h3 : ¬ p 2 5 := fun t => c1716 h _x4 _x3 h1 _x27 t h0
  have h4 : ¬ p 2 3 := fun t => c1720 h _x5 _x4 h0 t h1 _x27
  have h5 : p 1 6 := Classical.byContradiction (fun t => c2133 h t _x10 _x19 h4 h3 h2)
  have h6 : p 1 3 := Classical.byContradiction (fun t => c3821 h _x10 h2 h4 h3 _x27 h0 h1 _x19 t _x6 _x3 _x2)
  exact c1428 h _x6 _x5 _x27 h1 h6 h5
theorem c3965 (_x9 : ¬ p 1 3) (_x17 : p 2 6) (_x27 : ¬ p 5 7) (_x19 : ¬ p 3 4) (_x15 : p 2 4) (_x22 : p 3 7) (_x10 : ¬ p 1 4) (_x26 : ¬ p 5 6) (_x6 : p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) : False := by
  have h0 : ¬ p 4 7 := fun t => c1796 h _x6 _x3 _x22 t _x15 _x17
  have h1 : p 1 6 := Classical.byContradiction (fun t => c2499 h t _x9 _x19 h0 _x27 _x26)
  have h2 : p 3 6 := Classical.byContradiction (fun t => c2511 h _x10 _x9 t _x26 _x27 h0)
  have h3 : ¬ p 2 7 := fun t => c1800 h _x6 _x4 _x15 t _x22 h2
  have h4 : ¬ p 4 5 := fun t => c1590 h _x5 _x3 h2 _x17 _x15 t
  have h5 : ¬ p 1 2 := fun t => c226 h _x4 _x3 h2 h1 t _x15
  exact c2207 h _x9 h5 h3 _x27 h4 _x19
theorem c3966 (_x11 : ¬ p 1 5) (_x12 : ¬ p 1 6) (_x9 : p 1 3) (_x25 : ¬ p 4 7) (_x17 : p 2 6) (_x27 : ¬ p 5 7) (_x19 : ¬ p 3 4) (_x15 : p 2 4) (_x22 : p 3 7) (_x6 : p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) : False := by
  have h0 : p 3 6 := Classical.byContradiction (fun t => c2555 h _x12 _x11 _x27 _x25 _x19 t)
  have h1 : ¬ p 2 7 := fun t => c1800 h _x6 _x4 _x15 t _x22 h0
  have h2 : ¬ p 3 5 := fun t => c1604 h _x5 _x4 _x15 _x17 h0 t
  have h3 : ¬ p 1 2 := fun t => c234 h _x6 _x4 _x15 t _x9 h0
  exact c2201 h _x11 h3 h1 _x25 _x19 h2
theorem c3967 (_x17 : p 2 6) (_x19 : ¬ p 3 4) (_x10 : ¬ p 1 4) (_x6 : p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 5 7 := fun t => c3964 h t _x19 _x10 _x6 _x5 _x4 _x3 _x2
  have h1 : p 2 4 := Classical.byContradiction (fun t => c3963 h t _x10 _x6 _x5 _x4 _x3 _x2)
  have h2 : p 3 7 := Classical.byContradiction (fun t => c3948 h t _x10 _x6 _x5 _x4 _x3 _x2)
  have h3 : ¬ p 5 6 := fun t => c3909 h t _x6 _x5 _x4 _x3 _x2
  have h4 : ¬ p 4 7 := fun t => c1796 h _x6 _x3 h2 t h1 _x17
  have h5 : p 1 3 := Classical.byContradiction (fun t => c3965 h t _x17 h0 _x19 h1 h2 _x10 h3 _x6 _x5 _x4 _x3)
  have h6 : ¬ p 1 6 := fun t => c212 h _x4 _x3 h5 t _x17 h1
  have h7 : p 1 5 := Classical.byContradiction (fun t => c3966 h t h6 h5 h4 _x17 h0 _x19 h1 h2 _x6 _x5 _x4)
  have h8 : ¬ p 2 7 := fun t => c3833 h t h7 _x10 h3 h0 h1 h2 _x19 _x6 _x5 _x4
  have h9 : ¬ p 2 5 := fun t => c92 h _x4 _x3 h5 h7 t h1
  have h10 : ¬ p 3 6 := fun t => c442 h _x5 _x2 _x17 t h5 h7
  exact c2621 h h8 h9 h3 h10 _x19 h4
theorem c3968 (_x11 : ¬ p 1 5) (_x12 : p 1 6) (_x17 : ¬ p 2 6) (_x27 : ¬ p 5 7) (_x19 : ¬ p 3 4) (_x15 : p 2 4) (_x22 : p 3 7) (_x10 : ¬ p 1 4) (_x26 : ¬ p 5 6) (_x6 : p 0 6) (_x4 : p 0 4) (_x2 : p 0 2) : False := by
  have h0 : p 2 3 := Classical.byContradiction (fun t => c2135 h _x11 _x10 _x19 t _x17 _x26)
  have h1 : ¬ p 1 7 := fun t => c632 h _x6 _x2 h0 _x22 t _x12
  have h2 : p 3 6 := Classical.byContradiction (fun t => c2521 h h1 _x10 _x19 t _x26 _x27)
  have h3 : ¬ p 2 7 := fun t => c1800 h _x6 _x4 _x15 t _x22 h2
  have h4 : ¬ p 4 7 := fun t => c1760 h _x6 _x2 _x15 t _x22 h2
  exact c2465 h _x11 _x10 h4 h3 _x17 _x26
theorem c3969 (_x12 : p 1 6) (_x9 : ¬ p 1 3) (_x17 : ¬ p 2 6) (_x27 : ¬ p 5 7) (_x19 : ¬ p 3 4) (_x15 : p 2 4) (_x22 : p 3 7) (_x10 : ¬ p 1 4) (_x26 : ¬ p 5 6) (_x7 : ¬ p 0 7) (_x6 : p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x2 : p 0 2) : False := by
  have h0 : p 1 5 := Classical.byContradiction (fun t => c3968 h t _x12 _x17 _x27 _x19 _x15 _x22 _x10 _x26 _x6 _x4 _x2)
  have h1 : ¬ p 2 7 := fun t => c3833 h t h0 _x10 _x26 _x27 _x15 _x22 _x19 _x6 _x5 _x4
  have h2 : ¬ p 2 5 := fun t => c770 h _x6 _x4 _x15 t h0 _x12
  have h3 : ¬ p 4 5 := fun t => c738 h _x6 _x2 _x15 t h0 _x12
  have h4 : ¬ p 4 6 := fun t => c740 h _x5 _x2 _x15 t _x12 h0
  have h5 : p 0 1 := Classical.byContradiction (fun t => c917 h _x7 t _x10 h4 _x17 h1)
  have h6 : p 2 3 := Classical.byContradiction (fun t => c2099 h _x10 _x9 t _x17 _x26 h3)
  have h7 : p 1 7 := Classical.byContradiction (fun t => c2225 h t _x9 _x19 h3 h2 h1)
  exact c282 h _x4 h5 h7 _x22 h6 _x15
theorem c3970 (_x9 : ¬ p 1 3) (_x19 : ¬ p 3 4) (_x10 : ¬ p 1 4) (_x6 : p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 2 6 := fun t => c3967 h t _x19 _x10 _x6 _x5 _x4 _x3 _x2
  have h1 : ¬ p 5 7 := fun t => c3964 h t _x19 _x10 _x6 _x5 _x4 _x3 _x2
  have h2 : p 2 4 := Classical.byContradiction (fun t => c3963 h t _x10 _x6 _x5 _x4 _x3 _x2)
  have h3 : p 3 7 := Classical.byContradiction (fun t => c3948 h t _x10 _x6 _x5 _x4 _x3 _x2)
  have h4 : ¬ p 5 6 := fun t => c3909 h t _x6 _x5 _x4 _x3 _x2
  have h5 : ¬ p 0 7 := fun t => c3836 h t _x6 _x2 _x3 _x4 _x5
  have h6 : ¬ p 1 6 := fun t => c3969 h t _x9 h0 h1 _x19 h2 h3 _x10 h4 h5 _x6 _x5 _x4 _x2
  have h7 : p 4 7 := Classical.byContradiction (fun t => c2499 h h6 _x9 _x19 t h1 h4)
  have h8 : ¬ p 2 5 := fun t => c1714 h _x5 _x3 h3 h7 h2 t
  have h9 : ¬ p 3 5 := fun t => c1654 h _x5 _x2 h2 h7 h3 t
  exact c2137 h h6 _x10 _x19 h9 h8 h0
theorem c3971 (_x12 : p 1 6) (_x9 : p 1 3) (_x17 : ¬ p 2 6) (_x27 : ¬ p 5 7) (_x19 : ¬ p 3 4) (_x15 : p 2 4) (_x22 : p 3 7) (_x26 : ¬ p 5 6) (_x6 : p 0 6) (_x4 : p 0 4) : False := by
  have h0 : ¬ p 4 7 := fun t => c1356 h _x6 _x4 t _x22 _x9 _x12
  have h1 : ¬ p 2 3 := fun t => c236 h _x6 _x4 _x15 t _x9 _x12
  exact c2571 h _x17 h1 _x19 h0 _x27 _x26
theorem c3972 (_x18 : p 2 7) (_x9 : p 1 3) (_x27 : ¬ p 5 7) (_x19 : ¬ p 3 4) (_x15 : p 2 4) (_x22 : p 3 7) (_x10 : ¬ p 1 4) (_x26 : ¬ p 5 6) (_x6 : p 0 6) (_x4 : p 0 4) (_x3 : p 0 3) : False := by
  have h0 : ¬ p 3 6 := fun t => c1800 h _x6 _x4 _x15 _x18 _x22 t
  have h1 : ¬ p 1 7 := fun t => c332 h _x4 _x3 _x9 t _x18 _x15
  exact c2521 h h1 _x10 _x19 h0 _x26 _x27
theorem c3973 (_x11 : ¬ p 1 5) (_x18 : ¬ p 2 7) (_x9 : p 1 3) (_x17 : ¬ p 2 6) (_x27 : ¬ p 5 7) (_x19 : ¬ p 3 4) (_x15 : p 2 4) (_x10 : ¬ p 1 4) (_x26 : ¬ p 5 6) (_x7 : ¬ p 0 7) (_x6 : p 0 6) : False := by
  have h0 : p 2 3 := Classical.byContradiction (fun t => c2135 h _x11 _x10 _x19 t _x17 _x26)
  have h1 : p 4 6 := Classical.byContradiction (fun t => c2459 h _x11 _x10 t _x17 _x18 _x27)
  have h2 : p 0 1 := Classical.byContradiction (fun t => c989 h _x7 t _x11 _x26 _x17 _x18)
  exact c134 h _x6 h2 _x9 h0 _x15 h1
theorem c3974 (_x19 : ¬ p 3 4) (_x10 : ¬ p 1 4) (_x6 : p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 4 := Classical.byContradiction (fun t => c3963 h t _x10 _x6 _x5 _x4 _x3 _x2)
  have h1 : p 3 7 := Classical.byContradiction (fun t => c3948 h t _x10 _x6 _x5 _x4 _x3 _x2)
  have h2 : ¬ p 5 6 := fun t => c3909 h t _x6 _x5 _x4 _x3 _x2
  have h3 : ¬ p 0 7 := fun t => c3836 h t _x6 _x2 _x3 _x4 _x5
  have h4 : ¬ p 5 7 := fun t => c3964 h t _x19 _x10 _x6 _x5 _x4 _x3 _x2
  have h5 : ¬ p 2 6 := fun t => c3967 h t _x19 _x10 _x6 _x5 _x4 _x3 _x2
  have h6 : p 1 3 := Classical.byContradiction (fun t => c3970 h t _x19 _x10 _x6 _x5 _x4 _x3 _x2)
  have h7 : ¬ p 1 6 := fun t => c3971 h t h6 h5 h4 _x19 h0 h1 h2 _x6 _x4
  have h8 : ¬ p 2 7 := fun t => c3972 h t h6 h4 _x19 h0 h1 _x10 h2 _x6 _x4 _x3
  have h9 : p 4 5 := Classical.byContradiction (fun t => c2455 h h7 _x10 t h4 h8 h5)
  have h10 : p 1 5 := Classical.byContradiction (fun t => c3973 h t h8 h6 h5 h4 _x19 h0 _x10 h2 h3 _x6)
  exact c76 h _x3 _x2 h0 h9 h10 h6
theorem c3975 (_x9 : ¬ p 1 3) (_x20 : ¬ p 3 5) (_x18 : ¬ p 2 7) (_x25 : ¬ p 4 7) (_x17 : p 2 6) (_x27 : ¬ p 5 7) (_x19 : p 3 4) (_x10 : ¬ p 1 4) (_x26 : ¬ p 5 6) (_x5 : p 0 5) (_x4 : p 0 4) : False := by
  have h0 : p 3 6 := Classical.byContradiction (fun t => c2511 h _x10 _x9 t _x26 _x27 _x25)
  have h1 : p 2 5 := Classical.byContradiction (fun t => c2231 h _x10 _x9 _x20 t _x18 _x25)
  exact c1612 h _x5 _x4 _x19 h0 _x17 h1
theorem c3976 (_x17 : p 2 6) (_x10 : ¬ p 1 4) (_x6 : p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 3 7 := Classical.byContradiction (fun t => c3948 h t _x10 _x6 _x5 _x4 _x3 _x2)
  have h1 : p 2 4 := Classical.byContradiction (fun t => c3963 h t _x10 _x6 _x5 _x4 _x3 _x2)
  have h2 : p 3 4 := Classical.byContradiction (fun t => c3974 h t _x10 _x6 _x5 _x4 _x3 _x2)
  have h3 : ¬ p 5 7 := fun t => c1648 h _x5 _x2 h1 h2 h0 t
  have h4 : ¬ p 5 6 := fun t => c3909 h t _x6 _x5 _x4 _x3 _x2
  have h5 : ¬ p 4 7 := fun t => c1796 h _x6 _x3 h0 t h1 _x17
  have h6 : ¬ p 2 7 := fun t => c1804 h _x6 _x4 h2 h0 t _x17
  have h7 : ¬ p 3 5 := fun t => c1628 h _x6 _x5 t h2 h1 _x17
  have h8 : p 1 3 := Classical.byContradiction (fun t => c3975 h t h7 h6 h5 _x17 h3 h2 _x10 h4 _x5 _x4)
  have h9 : ¬ p 1 6 := fun t => c194 h _x6 _x2 h1 h2 h8 t
  have h10 : p 2 5 := Classical.byContradiction (fun t => c2463 h h9 _x10 h5 h6 t h4)
  have h11 : p 3 6 := Classical.byContradiction (fun t => c2539 h h9 _x10 h5 h3 h7 t)
  exact c1624 h _x6 _x5 h10 h1 h2 h11
theorem c3977 (_x18 : p 2 7) (_x9 : ¬ p 1 3) (_x17 : ¬ p 2 6) (_x19 : p 3 4) (_x15 : p 2 4) (_x22 : p 3 7) (_x10 : ¬ p 1 4) (_x6 : p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 2 5 := fun t => c1732 h _x5 _x4 _x19 _x22 _x18 t
  have h1 : ¬ p 4 6 := fun t => c1770 h _x6 _x2 _x18 _x22 _x19 t
  have h2 : ¬ p 3 5 := fun t => c1724 h _x5 _x4 _x15 _x18 _x22 t
  exact c2111 h _x10 _x9 h2 h0 _x17 h1
theorem c3978 (_x12 : p 1 6) (_x18 : ¬ p 2 7) (_x9 : ¬ p 1 3) (_x17 : ¬ p 2 6) (_x27 : ¬ p 5 7) (_x19 : p 3 4) (_x15 : p 2 4) (_x22 : p 3 7) (_x10 : ¬ p 1 4) (_x26 : ¬ p 5 6) (_x6 : p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) : False := by
  have h0 : ¬ p 1 7 := fun t => c1348 h _x6 _x4 _x19 _x22 t _x12
  have h1 : ¬ p 1 2 := fun t => c224 h _x6 _x3 _x19 _x15 t _x12
  have h2 : p 2 3 := Classical.byContradiction (fun t => c2377 h h0 _x9 t _x17 _x26 _x27)
  have h3 : p 4 5 := Classical.byContradiction (fun t => c2453 h h0 _x10 t _x26 _x17 _x18)
  have h4 : p 3 6 := Classical.byContradiction (fun t => c2375 h _x9 h1 _x18 _x27 _x26 t)
  exact c1630 h _x6 _x5 h3 _x15 h2 h4
theorem c3979 (_x9 : ¬ p 1 3) (_x10 : ¬ p 1 4) (_x6 : p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 2 6 := fun t => c3976 h t _x10 _x6 _x5 _x4 _x3 _x2
  have h1 : p 3 7 := Classical.byContradiction (fun t => c3948 h t _x10 _x6 _x5 _x4 _x3 _x2)
  have h2 : p 2 4 := Classical.byContradiction (fun t => c3963 h t _x10 _x6 _x5 _x4 _x3 _x2)
  have h3 : p 3 4 := Classical.byContradiction (fun t => c3974 h t _x10 _x6 _x5 _x4 _x3 _x2)
  have h4 : ¬ p 5 7 := fun t => c1648 h _x5 _x2 h2 h3 h1 t
  have h5 : ¬ p 5 6 := fun t => c3909 h t _x6 _x5 _x4 _x3 _x2
  have h6 : ¬ p 2 7 := fun t => c3977 h t _x9 h0 h3 h2 h1 _x10 _x6 _x5 _x4 _x2
  have h7 : ¬ p 1 6 := fun t => c3978 h t h6 _x9 h0 h4 h3 h2 h1 _x10 h5 _x6 _x5 _x4 _x3
  have h8 : p 4 5 := Classical.byContradiction (fun t => c2455 h h7 _x10 t h4 h6 h0)
  have h9 : p 2 3 := Classical.byContradiction (fun t => c2379 h h7 _x9 t h6 h4 h5)
  have h10 : ¬ p 3 6 := fun t => c1630 h _x6 _x5 h8 h2 h9 t
  have h11 : ¬ p 4 7 := fun t => c1642 h _x5 _x2 h9 h1 t h8
  exact c2315 h _x10 _x9 h10 h0 h6 h11
theorem c3980 (_x18 : p 2 7) (_x9 : p 1 3) (_x17 : ¬ p 2 6) (_x19 : p 3 4) (_x15 : p 2 4) (_x22 : p 3 7) (_x10 : ¬ p 1 4) (_x7 : ¬ p 0 7) (_x6 : p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 5 7 := fun t => c1648 h _x5 _x2 _x15 _x19 _x22 t
  have h1 : ¬ p 2 5 := fun t => c1732 h _x5 _x4 _x19 _x22 _x18 t
  have h2 : ¬ p 3 6 := fun t => c1800 h _x6 _x4 _x15 _x18 _x22 t
  have h3 : ¬ p 3 5 := fun t => c1724 h _x5 _x4 _x15 _x18 _x22 t
  exact c3882 h _x9 _x17 h1 h2 h3 _x19 h0 _x22 _x15 _x10 _x7 _x6 _x2
theorem c3981 (_x10 : ¬ p 1 4) (_x6 : p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 5 6 := fun t => c3909 h t _x6 _x5 _x4 _x3 _x2
  have h1 : ¬ p 0 7 := fun t => c3836 h t _x6 _x2 _x3 _x4 _x5
  have h2 : p 3 7 := Classical.byContradiction (fun t => c3948 h t _x10 _x6 _x5 _x4 _x3 _x2)
  have h3 : p 2 4 := Classical.byContradiction (fun t => c3963 h t _x10 _x6 _x5 _x4 _x3 _x2)
  have h4 : p 3 4 := Classical.byContradiction (fun t => c3974 h t _x10 _x6 _x5 _x4 _x3 _x2)
  have h5 : ¬ p 5 7 := fun t => c1648 h _x5 _x2 h3 h4 h2 t
  have h6 : ¬ p 2 6 := fun t => c3976 h t _x10 _x6 _x5 _x4 _x3 _x2
  have h7 : p 1 3 := Classical.byContradiction (fun t => c3979 h t _x10 _x6 _x5 _x4 _x3 _x2)
  have h8 : ¬ p 1 6 := fun t => c194 h _x6 _x2 h3 h4 h7 t
  have h9 : ¬ p 1 5 := fun t => c74 h _x5 _x2 h3 h4 h7 t
  have h10 : ¬ p 2 7 := fun t => c3980 h t h7 h6 h4 h3 h2 _x10 h1 _x6 _x5 _x4 _x2
  have h11 : p 4 5 := Classical.byContradiction (fun t => c2455 h h8 _x10 t h5 h10 h6)
  have h12 : p 4 7 := Classical.byContradiction (fun t => c2465 h h9 _x10 t h10 h6 h0)
  have h13 : p 0 1 := Classical.byContradiction (fun t => c989 h h1 t h9 h0 h6 h10)
  exact c1186 h _x5 h13 h7 h2 h12 h11
theorem c3982 (_x18 : p 2 7) (_x17 : p 2 6) (_x27 : p 5 7) (_x19 : ¬ p 3 4) (_x15 : ¬ p 2 4) (_x22 : ¬ p 3 7) (_x6 : p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 1 4 := Classical.byContradiction (fun t => c3981 h t _x6 _x5 _x4 _x3 _x2)
  have h1 : ¬ p 5 6 := fun t => c3909 h t _x6 _x5 _x4 _x3 _x2
  have h2 : ¬ p 1 5 := fun t => c876 h _x4 _x2 _x18 _x27 t h0
  exact c3768 h _x18 _x17 h2 h1 _x27 _x15 _x22 _x19 _x6 _x5 _x4 _x3
theorem c3983 (_x12 : p 1 6) (_x9 : ¬ p 1 3) (_x18 : ¬ p 2 7) (_x17 : p 2 6) (_x27 : p 5 7) (_x19 : ¬ p 3 4) (_x10 : p 1 4) (_x5 : p 0 5) (_x4 : p 0 4) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 2 5 := fun t => c764 h _x5 _x4 _x10 _x12 _x17 t
  have h1 : ¬ p 4 5 := fun t => c750 h _x5 _x2 _x17 _x12 _x10 t
  have h2 : ¬ p 1 7 := fun t => c1020 h _x5 _x2 _x17 _x12 t _x27
  exact c2225 h h2 _x9 _x19 h1 h0 _x18
theorem c3984 (_x9 : ¬ p 1 3) (_x18 : ¬ p 2 7) (_x17 : p 2 6) (_x27 : p 5 7) (_x19 : ¬ p 3 4) (_x15 : ¬ p 2 4) (_x22 : ¬ p 3 7) (_x10 : p 1 4) (_x26 : ¬ p 5 6) (_x7 : ¬ p 0 7) (_x5 : p 0 5) (_x4 : p 0 4) (_x2 : p 0 2) : False := by
  have h0 : p 0 1 := Classical.byContradiction (fun t => c257 h _x7 t _x9 _x19 _x15 _x18)
  have h1 : ¬ p 1 6 := fun t => c3983 h t _x9 _x18 _x17 _x27 _x19 _x10 _x5 _x4 _x2
  have h2 : p 2 5 := Classical.byContradiction (fun t => c2101 h h1 _x9 _x19 _x15 t _x26)
  have h3 : p 4 6 := Classical.byContradiction (fun t => c2319 h h1 _x9 _x22 _x18 _x15 t)
  exact c694 h _x5 h0 _x10 h3 _x17 h2
theorem c3985 (_x17 : p 2 6) (_x27 : p 5 7) (_x19 : ¬ p 3 4) (_x15 : ¬ p 2 4) (_x22 : ¬ p 3 7) (_x6 : p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 1 4 := Classical.byContradiction (fun t => c3981 h t _x6 _x5 _x4 _x3 _x2)
  have h1 : ¬ p 5 6 := fun t => c3909 h t _x6 _x5 _x4 _x3 _x2
  have h2 : ¬ p 0 7 := fun t => c3836 h t _x6 _x2 _x3 _x4 _x5
  have h3 : ¬ p 2 7 := fun t => c3982 h t _x17 _x27 _x19 _x15 _x22 _x6 _x5 _x4 _x3 _x2
  have h4 : p 1 3 := Classical.byContradiction (fun t => c3984 h t h3 _x17 _x27 _x19 _x15 _x22 h0 h1 h2 _x5 _x4 _x2)
  have h5 : ¬ p 4 7 := fun t => c1228 h _x5 _x3 h4 h0 t _x27
  have h6 : ¬ p 2 3 := fun t => c232 h _x6 _x4 h0 h4 t _x17
  have h7 : ¬ p 3 6 := fun t => c202 h _x4 _x2 _x17 t h4 h0
  have h8 : ¬ p 4 6 := fun t => c204 h _x3 _x2 _x17 t h0 h4
  have h9 : p 4 5 := Classical.byContradiction (fun t => c2581 h h3 h6 h7 h1 t h5)
  have h10 : p 3 5 := Classical.byContradiction (fun t => c2605 h h3 _x15 h8 h1 t _x22)
  exact c3093 h h4 _x15 _x2 h7 _x3 h9 _x22 h10 _x4 h8 _x27
theorem c3986 (_x12 : p 1 6) (_x23 : p 4 5) (_x17 : ¬ p 2 6) (_x27 : p 5 7) (_x15 : ¬ p 2 4) (_x22 : ¬ p 3 7) (_x10 : p 1 4) (_x26 : ¬ p 5 6) (_x6 : p 0 6) (_x5 : p 0 5) (_x3 : p 0 3) : False := by
  have h0 : ¬ p 4 7 := fun t => c1500 h _x6 _x5 _x27 t _x10 _x12
  have h1 : ¬ p 3 5 := fun t => c1130 h _x6 _x3 t _x23 _x10 _x12
  exact c2607 h _x17 _x15 h0 _x22 h1 _x26
theorem c3987 (_x9 : ¬ p 1 3) (_x27 : p 5 7) (_x19 : ¬ p 3 4) (_x15 : ¬ p 2 4) (_x22 : ¬ p 3 7) (_x6 : p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 2 6 := fun t => c3985 h t _x27 _x19 _x15 _x22 _x6 _x5 _x4 _x3 _x2
  have h1 : p 1 4 := Classical.byContradiction (fun t => c3981 h t _x6 _x5 _x4 _x3 _x2)
  have h2 : ¬ p 5 6 := fun t => c3909 h t _x6 _x5 _x4 _x3 _x2
  have h3 : p 1 5 := Classical.byContradiction (fun t => c2103 h t _x9 _x19 _x15 h0 h2)
  have h4 : ¬ p 2 7 := fun t => c876 h _x4 _x2 t _x27 h3 h1
  have h5 : p 4 5 := Classical.byContradiction (fun t => c2639 h h4 h0 h2 t _x19 _x22)
  have h6 : ¬ p 1 6 := fun t => c3986 h t h5 h0 _x27 _x15 _x22 h1 h2 _x6 _x5 _x3
  have h7 : p 1 7 := Classical.byContradiction (fun t => c2343 h t h6 h0 _x15 _x19 _x22)
  have h8 : p 4 6 := Classical.byContradiction (fun t => c2319 h h6 _x9 _x22 h4 _x15 t)
  exact c1498 h _x6 _x5 _x27 h7 h1 h8
theorem c3988 (_x27 : p 5 7) (_x19 : ¬ p 3 4) (_x15 : ¬ p 2 4) (_x22 : ¬ p 3 7) (_x6 : p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 1 4 := Classical.byContradiction (fun t => c3981 h t _x6 _x5 _x4 _x3 _x2)
  have h1 : ¬ p 5 6 := fun t => c3909 h t _x6 _x5 _x4 _x3 _x2
  have h2 : ¬ p 2 6 := fun t => c3985 h t _x27 _x19 _x15 _x22 _x6 _x5 _x4 _x3 _x2
  have h3 : p 1 3 := Classical.byContradiction (fun t => c3987 h t _x27 _x19 _x15 _x22 _x6 _x5 _x4 _x3 _x2)
  have h4 : ¬ p 4 7 := fun t => c1228 h _x5 _x3 h3 h0 t _x27
  have h5 : p 3 5 := Classical.byContradiction (fun t => c2607 h h2 _x15 h4 _x22 t h1)
  have h6 : ¬ p 2 5 := fun t => c82 h _x4 _x2 t h5 h3 h0
  have h7 : ¬ p 1 7 := fun t => c1252 h _x4 _x3 h5 _x27 t h0
  have h8 : ¬ p 4 6 := fun t => c1170 h _x6 _x5 h5 h3 h0 t
  have h9 : p 3 6 := Classical.byContradiction (fun t => c2609 h h6 _x15 h4 _x22 t h1)
  have h10 : p 1 5 := Classical.byContradiction (fun t => c2551 h h7 t h1 h8 _x19 _x22)
  exact c1146 h _x6 _x4 h0 h10 h5 h9
theorem c3989 (_x13 : ¬ p 1 7) (_x9 : ¬ p 1 3) (_x27 : ¬ p 5 7) (_x19 : ¬ p 3 4) (_x15 : ¬ p 2 4) (_x22 : ¬ p 3 7) (_x10 : p 1 4) (_x26 : ¬ p 5 6) (_x6 : p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) : False := by
  have h0 : p 2 6 := Classical.byContradiction (fun t => c2595 h t _x15 _x19 _x22 _x27 _x26)
  have h1 : p 2 5 := Classical.byContradiction (fun t => c2221 h _x13 _x9 _x19 _x15 t _x27)
  have h2 : p 4 6 := Classical.byContradiction (fun t => c2497 h _x13 _x9 _x19 t _x26 _x27)
  have h3 : ¬ p 1 5 := fun t => c762 h _x6 _x4 _x10 t h1 h0
  have h4 : ¬ p 1 2 := fun t => c786 h _x6 _x5 h1 t _x10 h2
  exact c2175 h h3 h4 _x15 _x19 _x22 _x27
theorem c3990 (_x19 : ¬ p 3 4) (_x15 : ¬ p 2 4) (_x22 : ¬ p 3 7) (_x6 : p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 1 4 := Classical.byContradiction (fun t => c3981 h t _x6 _x5 _x4 _x3 _x2)
  have h1 : ¬ p 5 6 := fun t => c3909 h t _x6 _x5 _x4 _x3 _x2
  have h2 : ¬ p 0 7 := fun t => c3836 h t _x6 _x2 _x3 _x4 _x5
  have h3 : ¬ p 5 7 := fun t => c3988 h t _x19 _x15 _x22 _x6 _x5 _x4 _x3 _x2
  have h4 : ¬ p 1 3 := fun t => c3654 h _x15 h1 h3 _x22 _x19 h0 t _x6 _x4 _x3 _x2
  have h5 : p 2 6 := Classical.byContradiction (fun t => c2595 h t _x15 _x19 _x22 h3 h1)
  have h6 : p 1 7 := Classical.byContradiction (fun t => c3989 h t h4 h3 _x19 _x15 _x22 h0 h1 _x6 _x5 _x4)
  have h7 : ¬ p 2 7 := fun t => c960 h _x6 _x4 h0 h6 t h5
  have h8 : p 3 6 := Classical.byContradiction (fun t => c2593 h h7 _x15 _x19 t h1 h3)
  have h9 : p 0 1 := Classical.byContradiction (fun t => c257 h h2 t h4 _x19 _x15 h7)
  have h10 : p 1 5 := Classical.byContradiction (fun t => c2223 h t h4 _x19 _x15 h7 h3)
  have h11 : ¬ p 1 2 := fun t => c228 h _x4 _x3 h8 h5 t h0
  have h12 : ¬ p 4 6 := fun t => c1138 h _x5 _x3 h8 t h0 h10
  have h13 : ¬ p 2 5 := fun t => c388 h _x3 h9 h10 t h5 h8
  exact c2075 h h4 h11 h13 h1 h12 _x19
theorem c3991 (_x9 : ¬ p 1 3) (_x17 : p 2 6) (_x27 : p 5 7) (_x15 : ¬ p 2 4) (_x22 : ¬ p 3 7) (_x6 : p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 3 4 := Classical.byContradiction (fun t => c3990 h t _x15 _x22 _x6 _x5 _x4 _x3 _x2)
  have h1 : p 1 4 := Classical.byContradiction (fun t => c3981 h t _x6 _x5 _x4 _x3 _x2)
  have h2 : ¬ p 1 6 := fun t => c200 h _x3 _x2 _x17 t h1 h0
  have h3 : ¬ p 5 6 := fun t => c3909 h t _x6 _x5 _x4 _x3 _x2
  have h4 : p 1 5 := Classical.byContradiction (fun t => c3742 h _x15 t _x27 h3 h1 _x22 h0 _x9 _x6 _x5 _x4 _x3 _x2)
  have h5 : ¬ p 2 7 := fun t => c876 h _x4 _x2 t _x27 h4 h1
  have h6 : ¬ p 2 5 := fun t => c762 h _x6 _x4 h1 h4 t _x17
  exact c2391 h h2 _x9 _x22 h5 h6 h3
theorem c3992 (_x17 : p 2 6) (_x27 : p 5 7) (_x15 : ¬ p 2 4) (_x22 : ¬ p 3 7) (_x6 : p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 1 4 := Classical.byContradiction (fun t => c3981 h t _x6 _x5 _x4 _x3 _x2)
  have h1 : p 3 4 := Classical.byContradiction (fun t => c3990 h t _x15 _x22 _x6 _x5 _x4 _x3 _x2)
  have h2 : ¬ p 1 7 := fun t => c1240 h _x5 _x3 h1 h0 t _x27
  have h3 : ¬ p 1 6 := fun t => c200 h _x3 _x2 _x17 t h0 h1
  have h4 : p 1 3 := Classical.byContradiction (fun t => c3991 h t _x17 _x27 _x15 _x22 _x6 _x5 _x4 _x3 _x2)
  have h5 : ¬ p 4 7 := fun t => c1228 h _x5 _x3 h4 h0 t _x27
  have h6 : ¬ p 2 3 := fun t => c232 h _x6 _x4 h0 h4 t _x17
  have h7 : ¬ p 3 6 := fun t => c202 h _x4 _x2 _x17 t h4 h0
  exact c2345 h h2 h3 h7 h6 _x15 h5
theorem c3993 (_x27 : p 5 7) (_x15 : ¬ p 2 4) (_x22 : ¬ p 3 7) (_x6 : p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 3 4 := Classical.byContradiction (fun t => c3990 h t _x15 _x22 _x6 _x5 _x4 _x3 _x2)
  have h1 : p 1 4 := Classical.byContradiction (fun t => c3981 h t _x6 _x5 _x4 _x3 _x2)
  have h2 : ¬ p 5 6 := fun t => c3909 h t _x6 _x5 _x4 _x3 _x2
  have h3 : ¬ p 1 7 := fun t => c1240 h _x5 _x3 h0 h1 t _x27
  have h4 : ¬ p 2 6 := fun t => c3992 h t _x27 _x15 _x22 _x6 _x5 _x4 _x3 _x2
  have h5 : p 1 5 := Classical.byContradiction (fun t => c3712 h h4 _x15 h3 _x27 t h2 _x22 h0 _x5 _x2)
  have h6 : ¬ p 2 5 := fun t => c80 h _x3 _x2 t h5 h1 h0
  have h7 : ¬ p 2 3 := fun t => c66 h _x5 _x2 t h0 h1 h5
  have h8 : ¬ p 1 6 := fun t => c3923 h t h5 h4 _x27 h0 _x15 _x22 h2 _x6 _x4
  exact c2421 h h3 h8 h2 h6 h7 _x22
theorem c3994 (_x17 : p 2 6) (_x15 : ¬ p 2 4) (_x22 : ¬ p 3 7) (_x6 : p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 5 7 := fun t => c3993 h t _x15 _x22 _x6 _x5 _x4 _x3 _x2
  have h1 : p 3 4 := Classical.byContradiction (fun t => c3990 h t _x15 _x22 _x6 _x5 _x4 _x3 _x2)
  have h2 : p 1 4 := Classical.byContradiction (fun t => c3981 h t _x6 _x5 _x4 _x3 _x2)
  have h3 : ¬ p 5 6 := fun t => c3909 h t _x6 _x5 _x4 _x3 _x2
  have h4 : ¬ p 1 3 := fun t => c3663 h _x17 h3 h0 _x22 h1 h2 t _x6 _x4 _x3 _x2
  have h5 : ¬ p 1 6 := fun t => c200 h _x3 _x2 _x17 t h2 h1
  have h6 : ¬ p 1 2 := fun t => c222 h _x6 _x3 h1 h2 t _x17
  have h7 : p 2 3 := Classical.byContradiction (fun t => c2355 h h5 h6 t _x22 h0 h3)
  have h8 : p 4 5 := Classical.byContradiction (fun t => c2179 h h4 h6 _x15 t h0 _x22)
  exact c1632 h _x6 _x5 h8 h1 h7 _x17
theorem c3995 (_x9 : ¬ p 1 3) (_x17 : ¬ p 2 6) (_x27 : ¬ p 5 7) (_x19 : p 3 4) (_x15 : ¬ p 2 4) (_x22 : ¬ p 3 7) (_x10 : p 1 4) (_x26 : ¬ p 5 6) (_x6 : p 0 6) (_x5 : p 0 5) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 1 2 := Classical.byContradiction (fun t => c2367 h _x9 t _x17 _x26 _x27 _x22)
  have h1 : ¬ p 3 6 := fun t => c174 h _x6 _x2 h0 _x10 _x19 t
  have h2 : ¬ p 2 5 := fun t => c102 h _x5 _x3 _x19 _x10 h0 t
  have h3 : p 4 5 := Classical.byContradiction (fun t => c2599 h _x17 _x15 t _x27 _x22 h1)
  have h4 : p 4 7 := Classical.byContradiction (fun t => c2609 h h2 _x15 t _x22 h1 _x26)
  have h5 : p 1 7 := Classical.byContradiction (fun t => c2385 h t _x9 h1 _x17 h2 _x27)
  exact c850 h _x5 _x2 h0 h5 h4 h3
theorem c3996 (_x18 : p 2 7) (_x15 : ¬ p 2 4) (_x22 : ¬ p 3 7) (_x6 : p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 5 6 := fun t => c3909 h t _x6 _x5 _x4 _x3 _x2
  have h1 : p 1 4 := Classical.byContradiction (fun t => c3981 h t _x6 _x5 _x4 _x3 _x2)
  have h2 : p 3 4 := Classical.byContradiction (fun t => c3990 h t _x15 _x22 _x6 _x5 _x4 _x3 _x2)
  have h3 : ¬ p 5 7 := fun t => c3993 h t _x15 _x22 _x6 _x5 _x4 _x3 _x2
  have h4 : ¬ p 2 6 := fun t => c3994 h t _x15 _x22 _x6 _x5 _x4 _x3 _x2
  have h5 : p 1 3 := Classical.byContradiction (fun t => c3995 h t h4 h3 h2 _x15 _x22 h1 h0 _x6 _x5 _x3 _x2)
  have h6 : ¬ p 4 7 := fun t => c324 h _x3 _x2 _x18 t h1 h5
  have h7 : ¬ p 1 7 := fun t => c318 h _x4 _x2 _x18 t h5 h2
  have h8 : p 3 5 := Classical.byContradiction (fun t => c2607 h h4 _x15 h6 _x22 t h0)
  have h9 : p 1 5 := Classical.byContradiction (fun t => c2477 h h7 t h0 h4 _x15 h6)
  have h10 : ¬ p 2 5 := fun t => c82 h _x4 _x2 t h8 h5 h1
  have h11 : ¬ p 4 6 := fun t => c1170 h _x6 _x5 h8 h5 h1 t
  have h12 : ¬ p 3 6 := fun t => c1168 h _x6 _x5 h9 h1 h2 t
  exact c2603 h h10 _x15 h11 h12 _x22 h3
theorem c3997 (_x12 : p 1 6) (_x17 : ¬ p 2 6) (_x27 : ¬ p 5 7) (_x19 : p 3 4) (_x15 : ¬ p 2 4) (_x22 : ¬ p 3 7) (_x10 : p 1 4) (_x26 : ¬ p 5 6) (_x6 : p 0 6) (_x5 : p 0 5) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 1 3 := Classical.byContradiction (fun t => c3995 h t _x17 _x27 _x19 _x15 _x22 _x10 _x26 _x6 _x5 _x3 _x2)
  have h1 : ¬ p 2 3 := fun t => c186 h _x6 _x2 t _x19 _x10 _x12
  have h2 : ¬ p 3 5 := fun t => c1172 h _x6 _x5 t _x19 _x10 _x12
  have h3 : p 4 6 := Classical.byContradiction (fun t => c2591 h _x15 h1 _x22 _x27 _x26 t)
  have h4 : p 4 7 := Classical.byContradiction (fun t => c2607 h _x17 _x15 t _x22 h2 _x26)
  have h5 : ¬ p 1 5 := fun t => c1166 h _x6 _x5 t h0 _x19 h3
  have h6 : ¬ p 1 7 := fun t => c1324 h _x6 _x3 h0 t h4 h3
  exact c2405 h h6 h5 _x26 _x17 h1 _x22
theorem c3998 (_x11 : ¬ p 1 5) (_x12 : ¬ p 1 6) (_x18 : ¬ p 2 7) (_x9 : p 1 3) (_x17 : ¬ p 2 6) (_x27 : ¬ p 5 7) (_x15 : ¬ p 2 4) (_x22 : ¬ p 3 7) (_x10 : p 1 4) (_x6 : p 0 6) (_x5 : p 0 5) : False := by
  have h0 : p 4 6 := Classical.byContradiction (fun t => c2481 h _x12 _x11 _x27 _x18 _x15 t)
  have h1 : p 3 5 := Classical.byContradiction (fun t => c2403 h _x12 _x11 t _x22 _x18 _x17)
  exact c1170 h _x6 _x5 h1 _x9 _x10 h0
theorem c3999 (_x15 : ¬ p 2 4) (_x22 : ¬ p 3 7) (_x6 : p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 1 4 := Classical.byContradiction (fun t => c3981 h t _x6 _x5 _x4 _x3 _x2)
  have h1 : ¬ p 5 6 := fun t => c3909 h t _x6 _x5 _x4 _x3 _x2
  have h2 : p 3 4 := Classical.byContradiction (fun t => c3990 h t _x15 _x22 _x6 _x5 _x4 _x3 _x2)
  have h3 : ¬ p 5 7 := fun t => c3993 h t _x15 _x22 _x6 _x5 _x4 _x3 _x2
  have h4 : ¬ p 2 6 := fun t => c3994 h t _x15 _x22 _x6 _x5 _x4 _x3 _x2
  have h5 : p 1 3 := Classical.byContradiction (fun t => c3995 h t h4 h3 h2 _x15 _x22 h0 h1 _x6 _x5 _x3 _x2)
  have h6 : ¬ p 2 7 := fun t => c3996 h t _x15 _x22 _x6 _x5 _x4 _x3 _x2
  have h7 : ¬ p 1 6 := fun t => c3997 h t h4 h3 h2 _x15 _x22 h0 h1 _x6 _x5 _x3 _x2
  have h8 : p 1 5 := Classical.byContradiction (fun t => c3998 h t h7 h6 h5 h4 h3 _x15 _x22 h0 _x6 _x5)
  have h9 : ¬ p 2 5 := fun t => c80 h _x3 _x2 t h8 h0 h2
  have h10 : ¬ p 3 6 := fun t => c1168 h _x6 _x5 h8 h0 h2 t
  have h11 : ¬ p 4 6 := fun t => c1166 h _x6 _x5 h8 h5 h2 t
  exact c2603 h h9 _x15 h11 h10 _x22 h3
theorem c4000 (_x17 : p 2 6) (_x13 : ¬ p 1 7) (_x27 : p 5 7) (_x19 : ¬ p 3 4) (_x15 : p 2 4) (_x22 : ¬ p 3 7) (_x10 : p 1 4) (_x26 : ¬ p 5 6) (_x6 : p 0 6) (_x5 : p 0 5) (_x3 : p 0 3) : False := by
  have h0 : ¬ p 4 7 := fun t => c1956 h _x6 _x5 _x27 t _x15 _x17
  have h1 : ¬ p 1 3 := fun t => c210 h _x6 _x3 t _x10 _x15 _x17
  have h2 : ¬ p 1 5 := fun t => c784 h _x6 _x5 t _x10 _x15 _x17
  have h3 : p 4 6 := Classical.byContradiction (fun t => c2515 h h2 h1 _x22 h0 t _x26)
  have h4 : p 3 6 := Classical.byContradiction (fun t => c2549 h _x13 h2 _x26 t _x19 h0)
  have h5 : ¬ p 2 7 := fun t => c1954 h _x6 _x5 _x27 t _x15 h3
  have h6 : ¬ p 4 5 := fun t => c1590 h _x5 _x3 h4 _x17 _x15 t
  have h7 : ¬ p 2 5 := fun t => c1594 h _x5 _x3 h4 h3 _x15 t
  exact c2225 h _x13 h1 _x19 h6 h7 h5
theorem c4001 (_x18 : p 2 7) (_x27 : p 5 7) (_x19 : ¬ p 3 4) (_x15 : p 2 4) (_x22 : ¬ p 3 7) (_x10 : p 1 4) (_x26 : ¬ p 5 6) (_x6 : p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 7 := fun t => c856 h _x5 _x2 _x15 _x10 t _x27
  have h1 : ¬ p 1 5 := fun t => c876 h _x4 _x2 _x18 _x27 t _x10
  have h2 : ¬ p 4 6 := fun t => c1954 h _x6 _x5 _x27 _x18 _x15 t
  exact c2551 h h0 h1 _x26 h2 _x19 _x22
theorem c4002 (_x9 : ¬ p 1 3) (_x18 : ¬ p 2 7) (_x17 : ¬ p 2 6) (_x13 : ¬ p 1 7) (_x15 : p 2 4) (_x22 : ¬ p 3 7) (_x10 : p 1 4) (_x26 : ¬ p 5 6) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 1 5 := Classical.byContradiction (fun t => c2393 h t _x9 _x22 _x18 _x17 _x26)
  have h1 : p 3 5 := Classical.byContradiction (fun t => c2381 h _x13 _x9 t _x26 _x17 _x18)
  exact c72 h _x3 _x2 _x15 _x10 h0 h1
theorem c4003 (_x27 : p 5 7) (_x19 : ¬ p 3 4) (_x22 : ¬ p 3 7) (_x6 : p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 4 := Classical.byContradiction (fun t => c3999 h t _x22 _x6 _x5 _x4 _x3 _x2)
  have h1 : p 1 4 := Classical.byContradiction (fun t => c3981 h t _x6 _x5 _x4 _x3 _x2)
  have h2 : ¬ p 5 6 := fun t => c3909 h t _x6 _x5 _x4 _x3 _x2
  have h3 : ¬ p 1 7 := fun t => c856 h _x5 _x2 h0 h1 t _x27
  have h4 : ¬ p 2 6 := fun t => c4000 h t h3 _x27 _x19 h0 _x22 h1 h2 _x6 _x5 _x3
  have h5 : ¬ p 2 7 := fun t => c4001 h t _x27 _x19 h0 _x22 h1 h2 _x6 _x5 _x4 _x2
  have h6 : p 4 5 := Classical.byContradiction (fun t => c2639 h h5 h4 h2 t _x19 _x22)
  have h7 : p 1 3 := Classical.byContradiction (fun t => c4002 h t h5 h4 h3 h0 _x22 h1 h2 _x3 _x2)
  have h8 : ¬ p 1 5 := fun t => c76 h _x3 _x2 h0 h6 t h7
  have h9 : ¬ p 2 3 := fun t => c62 h _x5 _x2 t h7 h1 h6
  exact c2405 h h3 h8 h2 h4 h9 _x22
theorem c4004 (_x12 : p 1 6) (_x13 : ¬ p 1 7) (_x18 : p 2 7) (_x17 : p 2 6) (_x15 : p 2 4) (_x10 : p 1 4) (_x26 : ¬ p 5 6) (_x6 : p 0 6) (_x5 : p 0 5) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 3 := fun t => c210 h _x6 _x3 t _x10 _x15 _x17
  have h1 : ¬ p 3 6 := fun t => c192 h _x3 _x2 _x15 _x10 _x12 t
  have h2 : ¬ p 4 5 := fun t => c750 h _x5 _x2 _x17 _x12 _x10 t
  have h3 : ¬ p 4 7 := fun t => c956 h _x6 _x2 _x18 t _x10 _x12
  exact c2509 h _x13 h0 h1 _x26 h2 h3
theorem c4005 (_x18 : p 2 7) (_x17 : p 2 6) (_x19 : ¬ p 3 4) (_x22 : ¬ p 3 7) (_x6 : p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 1 4 := Classical.byContradiction (fun t => c3981 h t _x6 _x5 _x4 _x3 _x2)
  have h1 : p 2 4 := Classical.byContradiction (fun t => c3999 h t _x22 _x6 _x5 _x4 _x3 _x2)
  have h2 : ¬ p 1 3 := fun t => c210 h _x6 _x3 t h0 h1 _x17
  have h3 : ¬ p 5 7 := fun t => c4003 h t _x19 _x22 _x6 _x5 _x4 _x3 _x2
  have h4 : ¬ p 5 6 := fun t => c3909 h t _x6 _x5 _x4 _x3 _x2
  have h5 : ¬ p 1 7 := fun t => c960 h _x6 _x4 h0 t _x18 _x17
  have h6 : ¬ p 1 6 := fun t => c4004 h t h5 _x18 _x17 h1 h0 h4 _x6 _x5 _x3 _x2
  have h7 : p 4 7 := Classical.byContradiction (fun t => c2499 h h6 h2 _x19 t h3 h4)
  have h8 : p 4 5 := Classical.byContradiction (fun t => c2567 h h5 h6 h4 t _x19 _x22)
  exact c1948 h _x6 _x5 h8 h7 _x18 _x17
theorem c4006 (_x12 : p 1 6) (_x13 : p 1 7) (_x18 : ¬ p 2 7) (_x17 : p 2 6) (_x15 : p 2 4) (_x10 : p 1 4) (_x26 : ¬ p 5 6) (_x6 : p 0 6) (_x5 : p 0 5) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 3 6 := fun t => c192 h _x3 _x2 _x15 _x10 _x12 t
  have h1 : ¬ p 2 3 := fun t => c218 h _x6 _x3 t _x15 _x10 _x12
  have h2 : ¬ p 4 5 := fun t => c750 h _x5 _x2 _x17 _x12 _x10 t
  have h3 : ¬ p 4 7 := fun t => c944 h _x6 _x2 _x15 t _x13 _x12
  exact c2581 h _x18 h1 h0 _x26 h2 h3
theorem c4007 (_x13 : p 1 7) (_x18 : ¬ p 2 7) (_x17 : p 2 6) (_x27 : ¬ p 5 7) (_x19 : ¬ p 3 4) (_x15 : p 2 4) (_x22 : ¬ p 3 7) (_x10 : p 1 4) (_x26 : ¬ p 5 6) (_x7 : ¬ p 0 7) (_x6 : p 0 6) (_x5 : p 0 5) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 5 := fun t => c784 h _x6 _x5 t _x10 _x15 _x17
  have h1 : ¬ p 1 3 := fun t => c210 h _x6 _x3 t _x10 _x15 _x17
  have h2 : ¬ p 1 6 := fun t => c4006 h t _x13 _x18 _x17 _x15 _x10 _x26 _x6 _x5 _x3 _x2
  have h3 : p 4 7 := Classical.byContradiction (fun t => c2499 h h2 h1 _x19 t _x27 _x26)
  have h4 : p 4 6 := Classical.byContradiction (fun t => c2553 h h2 h0 _x27 _x22 _x19 t)
  have h5 : p 2 5 := Classical.byContradiction (fun t => c2391 h h2 h1 _x22 _x18 t _x26)
  have h6 : ¬ p 0 1 := fun t => c934 h _x6 t _x13 h3 _x15 _x17
  have h7 : ¬ p 3 6 := fun t => c1594 h _x5 _x3 t h4 _x15 h5
  exact c1373 h _x7 h6 h0 _x26 h7 _x22
theorem c4008 (_x12 : p 1 6) (_x13 : ¬ p 1 7) (_x18 : ¬ p 2 7) (_x11 : ¬ p 1 5) (_x15 : p 2 4) (_x10 : p 1 4) (_x26 : ¬ p 5 6) (_x6 : p 0 6) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 3 6 := fun t => c192 h _x3 _x2 _x15 _x10 _x12 t
  have h1 : ¬ p 2 3 := fun t => c218 h _x6 _x3 t _x15 _x10 _x12
  exact c2407 h _x13 _x11 _x26 h0 h1 _x18
theorem c4009 (_x17 : p 2 6) (_x19 : ¬ p 3 4) (_x22 : ¬ p 3 7) (_x6 : p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 5 7 := fun t => c4003 h t _x19 _x22 _x6 _x5 _x4 _x3 _x2
  have h1 : p 2 4 := Classical.byContradiction (fun t => c3999 h t _x22 _x6 _x5 _x4 _x3 _x2)
  have h2 : p 1 4 := Classical.byContradiction (fun t => c3981 h t _x6 _x5 _x4 _x3 _x2)
  have h3 : ¬ p 5 6 := fun t => c3909 h t _x6 _x5 _x4 _x3 _x2
  have h4 : ¬ p 0 7 := fun t => c3836 h t _x6 _x2 _x3 _x4 _x5
  have h5 : ¬ p 1 3 := fun t => c210 h _x6 _x3 t h2 h1 _x17
  have h6 : ¬ p 1 5 := fun t => c784 h _x6 _x5 t h2 h1 _x17
  have h7 : ¬ p 2 7 := fun t => c4005 h t _x17 _x19 _x22 _x6 _x5 _x4 _x3 _x2
  have h8 : ¬ p 1 7 := fun t => c4007 h t h7 _x17 h0 _x19 h1 _x22 h2 h3 h4 _x6 _x5 _x3 _x2
  have h9 : p 4 6 := Classical.byContradiction (fun t => c2497 h h8 h5 _x19 t h3 h0)
  have h10 : ¬ p 1 6 := fun t => c4008 h t h8 h7 h6 h1 h2 h3 _x6 _x3 _x2
  have h11 : p 4 5 := Classical.byContradiction (fun t => c2567 h h8 h10 h3 t _x19 _x22)
  have h12 : p 2 3 := Classical.byContradiction (fun t => c2379 h h10 h5 t h7 h0 h3)
  exact c1570 h _x5 _x3 h12 _x17 h9 h11
theorem c4010 (_x13 : p 1 7) (_x9 : ¬ p 1 3) (_x18 : p 2 7) (_x17 : ¬ p 2 6) (_x27 : ¬ p 5 7) (_x15 : p 2 4) (_x22 : ¬ p 3 7) (_x10 : p 1 4) (_x6 : p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) : False := by
  have h0 : ¬ p 1 6 := fun t => c964 h _x6 _x4 _x15 _x18 _x13 t
  have h1 : ¬ p 2 5 := fun t => c884 h _x5 _x4 _x10 _x13 _x18 t
  exact c2395 h h0 _x9 _x22 _x27 h1 _x17
theorem c4011 (_x9 : ¬ p 1 3) (_x18 : p 2 7) (_x17 : ¬ p 2 6) (_x27 : ¬ p 5 7) (_x19 : ¬ p 3 4) (_x15 : p 2 4) (_x22 : ¬ p 3 7) (_x10 : p 1 4) (_x26 : ¬ p 5 6) (_x6 : p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) : False := by
  have h0 : p 1 2 := Classical.byContradiction (fun t => c2367 h _x9 t _x17 _x26 _x27 _x22)
  have h1 : ¬ p 1 7 := fun t => c4010 h t _x9 _x18 _x17 _x27 _x15 _x22 _x10 _x6 _x5 _x4
  have h2 : p 4 6 := Classical.byContradiction (fun t => c2497 h h1 _x9 _x19 t _x26 _x27)
  have h3 : p 2 3 := Classical.byContradiction (fun t => c2377 h h1 _x9 t _x17 _x26 _x27)
  exact c214 h _x6 _x3 h3 h0 _x10 h2
theorem c4012 (_x18 : p 2 7) (_x19 : ¬ p 3 4) (_x22 : ¬ p 3 7) (_x6 : p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 2 6 := fun t => c4009 h t _x19 _x22 _x6 _x5 _x4 _x3 _x2
  have h1 : ¬ p 5 7 := fun t => c4003 h t _x19 _x22 _x6 _x5 _x4 _x3 _x2
  have h2 : p 2 4 := Classical.byContradiction (fun t => c3999 h t _x22 _x6 _x5 _x4 _x3 _x2)
  have h3 : p 1 4 := Classical.byContradiction (fun t => c3981 h t _x6 _x5 _x4 _x3 _x2)
  have h4 : ¬ p 5 6 := fun t => c3909 h t _x6 _x5 _x4 _x3 _x2
  have h5 : p 1 3 := Classical.byContradiction (fun t => c4011 h t _x18 h0 h1 _x19 h2 _x22 h3 h4 _x6 _x5 _x4 _x3)
  have h6 : ¬ p 3 6 := fun t => c190 h _x6 _x2 h2 h3 h5 t
  have h7 : ¬ p 2 5 := fun t => c90 h _x5 _x3 h5 h3 h2 t
  have h8 : ¬ p 4 7 := fun t => c324 h _x3 _x2 _x18 t h3 h5
  exact c2627 h h0 h7 h1 h8 _x19 h6
theorem c4013 (_x9 : ¬ p 1 3) (_x18 : ¬ p 2 7) (_x17 : ¬ p 2 6) (_x27 : ¬ p 5 7) (_x19 : ¬ p 3 4) (_x22 : ¬ p 3 7) (_x10 : p 1 4) (_x26 : ¬ p 5 6) (_x6 : p 0 6) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 4 5 := Classical.byContradiction (fun t => c2639 h _x18 _x17 _x26 t _x19 _x22)
  have h1 : p 1 2 := Classical.byContradiction (fun t => c2367 h _x9 t _x17 _x26 _x27 _x22)
  have h2 : p 1 5 := Classical.byContradiction (fun t => c2393 h t _x9 _x22 _x18 _x17 _x26)
  have h3 : ¬ p 3 5 := fun t => c56 h _x3 _x2 h1 _x10 h0 t
  have h4 : ¬ p 4 6 := fun t => c726 h _x6 _x2 h1 h2 h0 t
  exact c2633 h _x18 _x17 h4 _x19 h3 _x27
theorem c4014 (_x19 : ¬ p 3 4) (_x22 : ¬ p 3 7) (_x6 : p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 4 := Classical.byContradiction (fun t => c3999 h t _x22 _x6 _x5 _x4 _x3 _x2)
  have h1 : p 1 4 := Classical.byContradiction (fun t => c3981 h t _x6 _x5 _x4 _x3 _x2)
  have h2 : ¬ p 5 6 := fun t => c3909 h t _x6 _x5 _x4 _x3 _x2
  have h3 : ¬ p 5 7 := fun t => c4003 h t _x19 _x22 _x6 _x5 _x4 _x3 _x2
  have h4 : ¬ p 2 6 := fun t => c4009 h t _x19 _x22 _x6 _x5 _x4 _x3 _x2
  have h5 : ¬ p 2 7 := fun t => c4012 h t _x19 _x22 _x6 _x5 _x4 _x3 _x2
  have h6 : p 4 5 := Classical.byContradiction (fun t => c2639 h h5 h4 h2 t _x19 _x22)
  have h7 : p 1 3 := Classical.byContradiction (fun t => c4013 h t h5 h4 h3 _x19 _x22 h1 h2 _x6 _x3 _x2)
  have h8 : ¬ p 3 6 := fun t => c190 h _x6 _x2 h0 h1 h7 t
  have h9 : ¬ p 1 5 := fun t => c76 h _x3 _x2 h0 h6 t h7
  have h10 : ¬ p 1 2 := fun t => c86 h _x5 _x3 h7 t h0 h6
  exact c2363 h h9 h10 h4 h8 _x22 h3
end A5.SixCert
