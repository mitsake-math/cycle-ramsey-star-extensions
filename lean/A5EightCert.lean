import A5EightS03
namespace A5.Eight
variable {p : P} {q : Q} (h : Bad p q)
include h
theorem c831 (_x10 : ¬ p 1 2) (_x16 : ¬ p 2 1) (_x20 : ¬ p 2 5) (_x36 : q 2 6) (_x30 : q 1 4) (_x12 : ¬ p 1 4) : False := by
  have h0 : ¬ p 0 5 := fun t => c802 h t
  exact c484 h _x30 _x12 _x10 _x36 h0 _x20 _x16
theorem c833 (_x17 : ¬ p 2 2) (_x10 : ¬ p 1 2) (_x14 : ¬ p 1 6) (_x16 : ¬ p 2 1) (_x31 : q 1 5) (_x39 : q 3 6) (_x4 : ¬ p 0 3) : False := by
  have h0 : ¬ p 0 5 := fun t => c802 h t
  exact c396 h _x31 h0 _x4 _x39 _x14 _x10 _x17 _x16
theorem c836 (_x19 : ¬ p 2 4) (_x12 : ¬ p 1 4) (_x9 : ¬ p 1 1) (_x39 : q 3 6) (_x20 : ¬ p 2 5) (_x29 : q 1 3) : False := by
  have h0 : ¬ p 0 5 := fun t => c802 h t
  exact c489 h _x29 _x39 h0 _x20 _x19 _x12 _x9
theorem c838 (_x17 : ¬ p 2 2) (_x10 : ¬ p 1 2) (_x21 : ¬ p 2 6) (_x4 : ¬ p 0 3) (_x39 : q 3 6) (_x31 : q 1 5) (_x9 : ¬ p 1 1) : False := by
  have h0 : ¬ p 0 5 := fun t => c802 h t
  exact c403 h _x31 h0 _x4 _x39 _x21 _x17 _x10 _x9
theorem c846 (_x18 : ¬ p 2 3) (_x31 : q 1 5) (_x16 : ¬ p 2 1) (_x30 : q 1 4) (_x13 : ¬ p 1 5) (_x10 : ¬ p 1 2) (_x21 : ¬ p 2 6) (_x36 : q 2 6) : False := by
  have h0 : ¬ p 0 5 := fun t => c802 h t
  exact c554 h _x10 h0 _x13 _x21 _x18 _x16 _x30 _x31 _x36
theorem c851 (_x8 : ¬ p 1 0) (_x35 : q 2 5) (_x31 : q 1 5) (_x16 : p 2 1) (_x34 : q 2 4) (_x10 : ¬ p 1 2) (_x36 : q 2 6) (_x39 : q 3 6) : False := by
  have h0 : ¬ p 0 5 := fun t => c802 h t
  exact c676 h _x8 _x10 _x31 _x16 h0 _x34 _x35 _x36 _x39
theorem c856 (_x34 : ¬ q 2 4) (_x35 : q 2 5) (_x31 : q 1 5) (_x16 : p 2 1) (_x3 : ¬ p 0 2) (_x10 : ¬ p 1 2) (_x8 : ¬ p 1 0) (_x36 : q 2 6) (_x39 : q 3 6) : False := by
  have h0 : ¬ p 0 5 := fun t => c802 h t
  exact c686 h _x8 _x10 _x31 _x16 h0 _x3 _x34 _x35 _x36 _x39
theorem c858 (_x35 : ¬ q 2 5) (_x11 : p 1 3) (_x31 : q 1 5) (_x17 : ¬ p 2 2) (_x3 : ¬ p 0 2) (_x18 : ¬ p 2 3) (_x39 : q 3 6) : False := by
  have h0 : ¬ p 0 5 := fun t => c802 h t
  exact c752 h _x11 _x31 _x18 _x17 h0 _x3 _x35 _x39
theorem c861 (_x15 : ¬ p 2 0) (_x12 : ¬ p 1 4) (_x8 : ¬ p 1 0) (_x9 : ¬ p 1 1) (_x3 : ¬ p 0 2) (_x4 : ¬ p 0 3) (_x39 : q 3 6) : False := by
  have h0 : ¬ p 0 5 := fun t => c802 h t
  exact c758 h _x15 _x8 _x12 _x9 _x3 h0 _x4 _x39
theorem c865 (_x18 : ¬ p 2 3) (_x10 : p 1 2) (_x3 : ¬ p 0 2) (_x20 : ¬ p 2 5) (_x15 : p 2 0) (_x9 : ¬ p 1 1) (_x31 : q 1 5) (_x39 : q 3 6) : False := by
  have h0 : ¬ p 0 5 := fun t => c802 h t
  exact c772 h _x3 _x10 _x20 _x18 _x15 _x9 _x31 h0 _x39
theorem c869 (_x39 : ¬ q 3 6) (_x11 : ¬ p 1 3) (_x36 : q 2 6) (_x30 : q 1 4) (_x20 : p 2 5) : False := by
  have h0 : ¬ p 2 4 := fun t => c266 h t _x20
  have h1 : ¬ p 2 0 := fun t => c808 h _x20 t
  have h2 : ¬ p 1 1 := fun t => c508 h t h1 h0 _x30 _x36
  have h3 : ¬ p 2 3 := fun t => c809 h t _x20
  have h4 : ¬ p 2 6 := fun t => c267 h _x20 t
  have h5 : ¬ p 0 4 := fun t => c444 h t _x39
  have h6 : p 0 3 := Classical.byContradiction (fun t => c789 h _x20 t _x39)
  have h7 : p 0 2 := Classical.byContradiction (fun t => c365 h _x30 h5 t _x36 h4 h3 _x11 h2)
  exact c40 h h7 h6
theorem c870 (_x24 : q 0 3) (_x39 : q 3 6) (_x10 : p 1 2) (_x13 : ¬ p 1 5) (_x9 : ¬ p 1 1) (_x20 : p 2 5) : False := by
  have h0 : ¬ p 2 0 := fun t => c808 h _x20 t
  have h1 : ¬ p 2 6 := fun t => c267 h _x20 t
  have h2 : ¬ p 2 4 := fun t => c266 h t _x20
  have h3 : p 1 4 := Classical.byContradiction (fun t => c480 h _x24 _x39 _x9 t h2 h0)
  have h4 : ¬ p 1 6 := fun t => c144 h _x10 h3 t
  have h5 : q 1 3 := Classical.byContradiction (fun t => c182 h _x10 h3 t)
  exact c816 h _x24 h5 _x13 h0 h1 h4
theorem c871 (_x10 : p 1 2) (_x16 : ¬ p 2 1) (_x13 : ¬ p 1 5) (_x36 : q 2 6) (_x30 : q 1 4) (_x20 : p 2 5) : False := by
  have h0 : ¬ p 2 4 := fun t => c266 h t _x20
  have h1 : ¬ p 2 0 := fun t => c808 h _x20 t
  have h2 : ¬ p 1 1 := fun t => c508 h t h1 h0 _x30 _x36
  have h3 : ¬ p 2 3 := fun t => c809 h t _x20
  have h4 : ¬ p 2 6 := fun t => c267 h _x20 t
  have h5 : ¬ p 1 3 := fun t => c152 h _x10 t
  have h6 : q 3 6 := Classical.byContradiction (fun t => c869 h t h5 _x36 _x30 _x20)
  have h7 : ¬ q 0 3 := fun t => c870 h t h6 _x10 _x13 h2 _x20
  have h8 : ¬ p 1 4 := fun t => c207 h _x10 t h7
  have h9 : ¬ q 1 3 := fun t => c813 h h0 _x16 h8 t h6 _x13
  have h10 : ¬ p 0 2 := fun t => c439 h t h9
  have h11 : ¬ q 1 6 := fun t => c616 h _x10 _x20 h0 _x16 h9 _x30 t _x36 h6
  have h12 : p 0 4 := Classical.byContradiction (fun t => c365 h _x30 t h10 _x36 h4 h3 h5 h2)
  have h13 : ¬ q 1 5 := fun t => c671 h _x10 h1 h3 t h11 h6
  exact c443 h h12 h13
theorem c872 (_x16 : ¬ p 2 1) (_x13 : ¬ p 1 5) (_x36 : q 2 6) (_x30 : q 1 4) (_x20 : p 2 5) : False := by
  have h0 : ¬ p 2 3 := fun t => c809 h t _x20
  have h1 : ¬ p 2 6 := fun t => c267 h _x20 t
  have h2 : ¬ p 1 2 := fun t => c871 h t _x16 _x13 _x36 _x30 _x20
  have h3 : p 0 4 := Classical.byContradiction (fun t => c821 h _x16 h2 h1 _x13 t _x36 _x30)
  have h4 : ¬ q 1 5 := fun t => c846 h h0 t _x16 _x30 _x13 h2 h1 _x36
  exact c443 h h3 h4
theorem c873 (_x14 : p 1 6) (_x36 : q 2 6) (_x30 : q 1 4) (_x20 : p 2 5) : False := by
  have h0 : ¬ p 2 4 := fun t => c266 h t _x20
  have h1 : ¬ p 2 0 := fun t => c808 h _x20 t
  have h2 : ¬ p 1 1 := fun t => c508 h t h1 h0 _x30 _x36
  have h3 : ¬ p 1 0 := fun t => c156 h _x14 t
  have h4 : p 1 2 := Classical.byContradiction (fun t => c470 h h3 t _x36 _x30 h0 h1)
  have h5 : ¬ p 1 3 := fun t => c152 h h4 t
  have h6 : ¬ p 1 4 := fun t => c144 h h4 t _x14
  have h7 : q 0 3 := Classical.byContradiction (fun t => c185 h h4 _x14 t)
  have h8 : q 3 6 := Classical.byContradiction (fun t => c869 h t h5 _x36 _x30 _x20)
  exact c480 h h7 h8 h2 h6 h0 h1
theorem c874 (_x13 : ¬ p 1 5) (_x36 : q 2 6) (_x30 : q 1 4) (_x20 : p 2 5) : False := by
  have h0 : ¬ p 1 6 := fun t => c873 h t _x36 _x30 _x20
  have h1 : ¬ p 2 0 := fun t => c808 h _x20 t
  have h2 : ¬ p 2 6 := fun t => c267 h _x20 t
  have h3 : p 2 1 := Classical.byContradiction (fun t => c872 h t _x13 _x36 _x30 _x20)
  have h4 : ¬ q 0 4 := fun t => c820 h t h0 h1 _x13 h2 _x30
  exact c288 h h3 _x20 h4
theorem c875 (_x11 : ¬ p 1 3) (_x36 : q 2 6) (_x30 : q 1 4) (_x20 : p 2 5) : False := by
  have h0 : p 1 5 := Classical.byContradiction (fun t => c874 h t _x36 _x30 _x20)
  have h1 : ¬ p 1 0 := fun t => c804 h h0 t
  have h2 : ¬ p 2 4 := fun t => c266 h t _x20
  have h3 : ¬ p 2 0 := fun t => c808 h _x20 t
  have h4 : ¬ p 1 1 := fun t => c508 h t h3 h2 _x30 _x36
  have h5 : ¬ p 2 3 := fun t => c809 h t _x20
  have h6 : ¬ p 2 6 := fun t => c267 h _x20 t
  have h7 : q 3 6 := Classical.byContradiction (fun t => c869 h t _x11 _x36 _x30 _x20)
  have h8 : ¬ q 1 5 := fun t => c827 h h5 h1 h4 h3 h7 t
  have h9 : ¬ p 0 4 := fun t => c443 h t h8
  have h10 : ¬ p 0 2 := fun t => c449 h t h8
  exact c365 h _x30 h9 h10 _x36 h6 h5 _x11 h4
theorem c876 (_x36 : q 2 6) (_x30 : q 1 4) (_x20 : p 2 5) : False := by
  have h0 : p 1 5 := Classical.byContradiction (fun t => c874 h t _x36 _x30 _x20)
  have h1 : p 1 3 := Classical.byContradiction (fun t => c875 h t _x36 _x30 _x20)
  exact c806 h h1 h0
theorem c877 (_x36 : ¬ q 2 6) : False := by
  have h0 : ¬ p 0 3 := fun t => c442 h t _x36
  have h1 : q 3 6 := Classical.byContradiction (fun t => c788 h _x36 t)
  have h2 : ¬ q 1 5 := fun t => c781 h t _x36 h1
  have h3 : ¬ p 0 4 := fun t => c443 h t h2
  have h4 : ¬ p 0 2 := fun t => c449 h t h2
  exact c803 h h4 h0 h3
theorem c878 (_x11 : p 1 3) (_x20 : p 2 5) : False := by
  have h0 : q 2 6 := Classical.byContradiction (fun t => c877 h t)
  have h1 : ¬ q 1 4 := fun t => c876 h h0 t _x20
  have h2 : ¬ p 0 3 := fun t => c441 h t h1
  have h3 : ¬ p 0 2 := fun t => c448 h t h1
  have h4 : p 0 4 := Classical.byContradiction (fun t => c803 h h3 h2 t)
  have h5 : q 1 5 := Classical.byContradiction (fun t => c443 h h4 t)
  have h6 : q 3 6 := Classical.byContradiction (fun t => c789 h _x20 h2 t)
  have h7 : ¬ p 2 2 := fun t => c296 h t _x20 h1
  have h8 : ¬ p 2 3 := fun t => c809 h t _x20
  have h9 : ¬ p 2 0 := fun t => c808 h _x20 t
  have h10 : ¬ p 1 2 := fun t => c152 h t _x11
  have h11 : ¬ p 1 5 := fun t => c805 h _x11 t
  have h12 : ¬ q 1 6 := fun t => c629 h _x11 h8 h9 h1 t h0
  have h13 : ¬ p 1 0 := fun t => c161 h t _x11 h1
  have h14 : q 2 5 := Classical.byContradiction (fun t => c858 h t _x11 h5 h7 h3 h8 h6)
  have h15 : p 2 1 := Classical.byContradiction (fun t => c492 h h5 h11 h10 h0 h2 h8 t)
  have h16 : ¬ q 2 4 := fun t => c678 h h5 h15 h12 t h14 h0 h6
  exact c856 h h16 h14 h5 h15 h3 h10 h13 h0 h6
theorem c879 (_x10 : ¬ p 1 2) (_x20 : p 2 5) : False := by
  have h0 : q 2 6 := Classical.byContradiction (fun t => c877 h t)
  have h1 : ¬ p 1 3 := fun t => c878 h t _x20
  have h2 : ¬ q 1 4 := fun t => c876 h h0 t _x20
  have h3 : ¬ p 0 3 := fun t => c441 h t h2
  have h4 : ¬ p 0 2 := fun t => c448 h t h2
  have h5 : p 0 4 := Classical.byContradiction (fun t => c803 h h4 h3 t)
  have h6 : q 1 5 := Classical.byContradiction (fun t => c443 h h5 t)
  have h7 : q 3 6 := Classical.byContradiction (fun t => c789 h _x20 h3 t)
  have h8 : ¬ p 2 2 := fun t => c296 h t _x20 h2
  have h9 : ¬ p 2 3 := fun t => c809 h t _x20
  have h10 : ¬ p 2 0 := fun t => c808 h _x20 t
  have h11 : ¬ p 2 6 := fun t => c267 h _x20 t
  have h12 : p 1 1 := Classical.byContradiction (fun t => c838 h h8 _x10 h11 h3 h7 h6 t)
  have h13 : p 2 1 := Classical.byContradiction (fun t => c826 h t _x10 h4 h1 h7 h6 h11)
  have h14 : ¬ p 1 0 := fun t => c150 h t h12
  have h15 : ¬ q 1 6 := fun t => c692 h h10 h9 h1 h12 h6 t h0 h7
  have h16 : q 2 5 := Classical.byContradiction (fun t => c754 h h6 h13 h15 t h0 h7)
  have h17 : ¬ q 2 4 := fun t => c678 h h6 h13 h15 t h16 h0 h7
  exact c856 h h17 h16 h6 h13 h4 _x10 h14 h0 h7
theorem c880 (_x20 : p 2 5) : False := by
  have h0 : q 2 6 := Classical.byContradiction (fun t => c877 h t)
  have h1 : ¬ p 2 6 := fun t => c267 h _x20 t
  have h2 : ¬ p 2 0 := fun t => c808 h _x20 t
  have h3 : ¬ q 1 4 := fun t => c876 h h0 t _x20
  have h4 : ¬ p 0 3 := fun t => c441 h t h3
  have h5 : ¬ p 0 2 := fun t => c448 h t h3
  have h6 : q 3 6 := Classical.byContradiction (fun t => c789 h _x20 h4 t)
  have h7 : p 0 4 := Classical.byContradiction (fun t => c803 h h5 h4 t)
  have h8 : q 1 5 := Classical.byContradiction (fun t => c443 h h7 t)
  have h9 : p 1 2 := Classical.byContradiction (fun t => c879 h t _x20)
  have h10 : ¬ p 1 1 := fun t => c151 h t h9
  have h11 : ¬ p 1 0 := fun t => c200 h t h9 h3
  exact c825 h h1 h11 h10 h2 h6 h8 h4
theorem c881 (_x8 : ¬ p 1 0) (_x39 : q 3 6) (_x10 : p 1 2) (_x15 : ¬ p 2 0) (_x11 : ¬ p 1 3) : False := by
  have h0 : ¬ p 2 5 := fun t => c880 h t
  have h1 : q 2 6 := Classical.byContradiction (fun t => c877 h t)
  have h2 : ¬ p 1 1 := fun t => c151 h t _x10
  have h3 : ¬ q 1 5 := fun t => c481 h _x8 _x11 _x39 t h0 _x15
  have h4 : ¬ p 0 4 := fun t => c443 h t h3
  have h5 : ¬ p 0 2 := fun t => c449 h t h3
  have h6 : ¬ p 1 6 := fun t => c186 h _x10 t h3
  have h7 : p 0 3 := Classical.byContradiction (fun t => c803 h h5 t h4)
  have h8 : q 1 4 := Classical.byContradiction (fun t => c441 h h7 t)
  have h9 : p 2 2 := Classical.byContradiction (fun t => c819 h h2 h6 h0 h8 h4 h1 t)
  have h10 : p 2 6 := Classical.byContradiction (fun t => c361 h _x8 h2 h8 h4 h5 h1 t _x15)
  exact c298 h h9 h10 h3
theorem c882 (_x39 : q 3 6) (_x10 : p 1 2) (_x15 : ¬ p 2 0) (_x11 : ¬ p 1 3) : False := by
  have h0 : q 2 6 := Classical.byContradiction (fun t => c877 h t)
  have h1 : ¬ p 2 5 := fun t => c880 h t
  have h2 : ¬ p 1 1 := fun t => c151 h t _x10
  have h3 : p 1 0 := Classical.byContradiction (fun t => c881 h t _x39 _x10 _x15 _x11)
  have h4 : ¬ p 1 5 := fun t => c804 h t h3
  have h5 : ¬ p 1 4 := fun t => c121 h h3 _x10 t
  have h6 : q 1 4 := Classical.byContradiction (fun t => c200 h h3 _x10 t)
  have h7 : q 1 5 := Classical.byContradiction (fun t => c201 h h3 _x10 t)
  have h8 : q 1 3 := Classical.byContradiction (fun t => c199 h h3 _x10 t)
  have h9 : ¬ q 0 3 := fun t => c487 h t _x39 h2 h4 h1 _x15
  have h10 : p 2 4 := Classical.byContradiction (fun t => c836 h t h5 h2 _x39 h1 h8)
  have h11 : ¬ p 2 1 := fun t => c286 h t h10 h9
  have h12 : ¬ p 2 2 := fun t => c319 h t h10 h9
  exact c566 h h12 _x11 h2 h5 h1 h11 h6 h7 h0 _x39
theorem c883 (_x8 : p 1 0) (_x39 : ¬ q 3 6) (_x10 : p 1 2) : False := by
  have h0 : q 2 6 := Classical.byContradiction (fun t => c877 h t)
  have h1 : ¬ p 2 5 := fun t => c880 h t
  have h2 : ¬ p 1 5 := fun t => c183 h _x10 t _x39
  have h3 : ¬ p 0 4 := fun t => c444 h t _x39
  have h4 : ¬ p 1 1 := fun t => c151 h t _x10
  have h5 : ¬ p 1 6 := fun t => c156 h t _x8
  have h6 : q 1 4 := Classical.byContradiction (fun t => c200 h _x8 _x10 t)
  have h7 : q 1 6 := Classical.byContradiction (fun t => c160 h _x8 _x10 t)
  have h8 : q 1 3 := Classical.byContradiction (fun t => c199 h _x8 _x10 t)
  have h9 : p 2 2 := Classical.byContradiction (fun t => c819 h h4 h5 h1 h6 h3 h0 t)
  have h10 : ¬ p 2 1 := fun t => c263 h t h9
  have h11 : ¬ p 2 4 := fun t => c322 h h9 t _x39
  have h12 : p 0 2 := Classical.byContradiction (fun t => c608 h h5 h2 h1 h10 t h6 h7 h0)
  have h13 : p 0 3 := Classical.byContradiction (fun t => c348 h h8 t h3 h11 h1 h2 h5 h7)
  exact c40 h h12 h13
theorem c884 (_x30 : q 1 4) (_x17 : p 2 2) (_x10 : p 1 2) (_x15 : ¬ p 2 0) (_x11 : ¬ p 1 3) : False := by
  have h0 : ¬ p 2 5 := fun t => c880 h t
  have h1 : q 2 6 := Classical.byContradiction (fun t => c877 h t)
  have h2 : ¬ p 2 3 := fun t => c264 h _x17 t
  have h3 : ¬ p 2 1 := fun t => c263 h t _x17
  have h4 : ¬ q 3 6 := fun t => c882 h t _x10 _x15 _x11
  have h5 : ¬ p 1 0 := fun t => c883 h t h4 _x10
  have h6 : ¬ p 0 4 := fun t => c444 h t h4
  have h7 : ¬ p 1 1 := fun t => c151 h t _x10
  have h8 : ¬ q 0 3 := fun t => c823 h t h7 _x11 _x30 _x15 h6 h0
  have h9 : ¬ q 1 3 := fun t => c812 h t h5 h6 _x15 _x11 _x30 h0
  have h10 : ¬ p 1 6 := fun t => c185 h _x10 t h8
  have h11 : ¬ p 0 2 := fun t => c439 h t h9
  exact c362 h _x30 h6 h11 h1 h10 _x11 h2 h3
theorem c885 (_x30 : ¬ q 1 4) (_x5 : ¬ p 0 4) : False := by
  have h0 : ¬ p 0 3 := fun t => c441 h t _x30
  have h1 : ¬ p 0 2 := fun t => c448 h t _x30
  exact c803 h h1 h0 _x5
theorem c886 (_x10 : p 1 2) (_x15 : ¬ p 2 0) (_x11 : ¬ p 1 3) : False := by
  have h0 : q 2 6 := Classical.byContradiction (fun t => c877 h t)
  have h1 : ¬ p 2 5 := fun t => c880 h t
  have h2 : ¬ p 1 1 := fun t => c151 h t _x10
  have h3 : ¬ q 3 6 := fun t => c882 h t _x10 _x15 _x11
  have h4 : ¬ p 0 4 := fun t => c444 h t h3
  have h5 : q 1 4 := Classical.byContradiction (fun t => c885 h t h4)
  have h6 : ¬ q 0 3 := fun t => c823 h t h2 _x11 h5 _x15 h4 h1
  have h7 : ¬ p 2 2 := fun t => c884 h h5 t _x10 _x15 _x11
  have h8 : ¬ p 1 6 := fun t => c185 h _x10 t h6
  exact c819 h h2 h8 h1 h5 h4 h0 h7
theorem c887 (_x9 : ¬ p 1 1) (_x5 : ¬ p 0 4) (_x30 : q 1 4) (_x17 : ¬ p 2 2) (_x15 : ¬ p 2 0) (_x11 : ¬ p 1 3) : False := by
  have h0 : q 2 6 := Classical.byContradiction (fun t => c877 h t)
  have h1 : ¬ p 2 5 := fun t => c880 h t
  have h2 : ¬ p 1 2 := fun t => c886 h t _x15 _x11
  have h3 : p 1 6 := Classical.byContradiction (fun t => c819 h _x9 t h1 _x30 _x5 h0 _x17)
  have h4 : ¬ q 0 3 := fun t => c823 h t _x9 _x11 _x30 _x15 _x5 h1
  have h5 : ¬ p 1 0 := fun t => c156 h h3 t
  have h6 : p 2 4 := Classical.byContradiction (fun t => c470 h h5 h2 h0 _x30 t _x15)
  have h7 : ¬ q 1 3 := fun t => c812 h t h5 _x5 _x15 _x11 _x30 h1
  have h8 : ¬ p 2 3 := fun t => c265 h t h6
  have h9 : ¬ p 2 1 := fun t => c286 h t h6 h4
  have h10 : ¬ p 0 2 := fun t => c439 h t h7
  have h11 : p 1 4 := Classical.byContradiction (fun t => c831 h h2 h9 h1 h0 _x30 t)
  have h12 : q 0 5 := Classical.byContradiction (fun t => c195 h h11 h3 t)
  have h13 : q 1 5 := Classical.byContradiction (fun t => c216 h h11 h3 t)
  exact c477 h h12 h13 h10 h2 _x11 h8 _x15
theorem c888 (_x14 : p 1 6) (_x3 : ¬ p 0 2) (_x9 : p 1 1) (_x30 : q 1 4) (_x10 : ¬ p 1 2) (_x15 : ¬ p 2 0) : False := by
  have h0 : ¬ p 2 5 := fun t => c880 h t
  have h1 : ¬ p 1 5 := fun t => c155 h t _x14
  have h2 : q 0 4 := Classical.byContradiction (fun t => c225 h _x14 _x9 t)
  exact c476 h h2 _x30 _x3 _x10 h1 h0 _x15
theorem c889 (_x5 : ¬ p 0 4) (_x30 : q 1 4) (_x17 : ¬ p 2 2) (_x15 : ¬ p 2 0) (_x11 : ¬ p 1 3) : False := by
  have h0 : ¬ p 2 5 := fun t => c880 h t
  have h1 : q 2 6 := Classical.byContradiction (fun t => c877 h t)
  have h2 : ¬ p 1 2 := fun t => c886 h t _x15 _x11
  have h3 : p 1 1 := Classical.byContradiction (fun t => c887 h t _x5 _x30 _x17 _x15 _x11)
  have h4 : ¬ p 1 0 := fun t => c150 h t h3
  have h5 : p 2 4 := Classical.byContradiction (fun t => c508 h h3 _x15 t _x30 h1)
  have h6 : ¬ q 1 3 := fun t => c812 h t h4 _x5 _x15 _x11 _x30 h0
  have h7 : ¬ p 2 3 := fun t => c265 h t h5
  have h8 : ¬ p 0 2 := fun t => c439 h t h6
  have h9 : ¬ p 1 6 := fun t => c888 h t h8 h3 _x30 h2 _x15
  have h10 : p 2 1 := Classical.byContradiction (fun t => c362 h _x30 _x5 h8 h1 h9 _x11 h7 t)
  have h11 : q 0 3 := Classical.byContradiction (fun t => c286 h h10 h5 t)
  have h12 : ¬ p 2 6 := fun t => c250 h h10 h5 t
  have h13 : q 2 5 := Classical.byContradiction (fun t => c285 h h10 h5 t)
  exact c818 h h13 h11 _x11 _x15 h12 h2
theorem c890 (_x5 : p 0 4) (_x17 : ¬ p 2 2) (_x15 : ¬ p 2 0) (_x11 : ¬ p 1 3) : False := by
  have h0 : q 2 6 := Classical.byContradiction (fun t => c877 h t)
  have h1 : ¬ p 2 5 := fun t => c880 h t
  have h2 : ¬ p 1 2 := fun t => c886 h t _x15 _x11
  have h3 : ¬ p 0 3 := fun t => c431 h t _x5
  have h4 : q 1 5 := Classical.byContradiction (fun t => c443 h _x5 t)
  have h5 : q 3 6 := Classical.byContradiction (fun t => c444 h _x5 t)
  have h6 : ¬ p 2 1 := fun t => c626 h _x11 h1 t h3 h4 h0 h5
  have h7 : p 1 0 := Classical.byContradiction (fun t => c481 h t _x11 h5 h4 h1 _x15)
  have h8 : p 1 6 := Classical.byContradiction (fun t => c833 h _x17 h2 t h6 h4 h5 h3)
  exact c156 h h8 h7
theorem c891 (_x17 : ¬ p 2 2) (_x15 : ¬ p 2 0) (_x11 : ¬ p 1 3) : False := by
  have h0 : ¬ p 0 4 := fun t => c890 h t _x17 _x15 _x11
  have h1 : q 1 4 := Classical.byContradiction (fun t => c885 h t h0)
  exact c889 h h0 h1 _x17 _x15 _x11
theorem c892 (_x5 : ¬ p 0 4) (_x30 : q 1 4) (_x15 : ¬ p 2 0) (_x11 : ¬ p 1 3) : False := by
  have h0 : ¬ p 2 5 := fun t => c880 h t
  have h1 : q 2 6 := Classical.byContradiction (fun t => c877 h t)
  have h2 : p 2 2 := Classical.byContradiction (fun t => c891 h t _x15 _x11)
  have h3 : ¬ p 2 1 := fun t => c263 h t h2
  have h4 : ¬ p 1 2 := fun t => c886 h t _x15 _x11
  have h5 : p 1 4 := Classical.byContradiction (fun t => c831 h h4 h3 h0 h1 _x30 t)
  have h6 : ¬ p 1 5 := fun t => c154 h h5 t
  have h7 : p 2 6 := Classical.byContradiction (fun t => c821 h h3 h4 t h6 _x5 h1 _x30)
  have h8 : q 0 3 := Classical.byContradiction (fun t => c297 h h2 h7 t)
  have h9 : ¬ p 2 4 := fun t => c256 h h2 t h7
  have h10 : p 1 1 := Classical.byContradiction (fun t => c823 h h8 t _x11 _x30 _x15 _x5 h0)
  exact c508 h h10 _x15 h9 _x30 h1
theorem c893 (_x30 : q 1 4) (_x15 : ¬ p 2 0) (_x11 : ¬ p 1 3) : False := by
  have h0 : ¬ p 2 5 := fun t => c880 h t
  have h1 : q 2 6 := Classical.byContradiction (fun t => c877 h t)
  have h2 : p 2 2 := Classical.byContradiction (fun t => c891 h t _x15 _x11)
  have h3 : ¬ p 2 3 := fun t => c264 h h2 t
  have h4 : ¬ p 2 1 := fun t => c263 h t h2
  have h5 : ¬ p 1 2 := fun t => c886 h t _x15 _x11
  have h6 : p 1 4 := Classical.byContradiction (fun t => c831 h h5 h4 h0 h1 _x30 t)
  have h7 : ¬ p 1 5 := fun t => c154 h h6 t
  have h8 : p 0 4 := Classical.byContradiction (fun t => c892 h t _x30 _x15 _x11)
  have h9 : ¬ p 0 3 := fun t => c431 h t h8
  have h10 : q 1 5 := Classical.byContradiction (fun t => c443 h h8 t)
  exact c492 h h10 h7 h5 h1 h9 h3 h4
theorem c894 (_x15 : ¬ p 2 0) (_x11 : ¬ p 1 3) : False := by
  have h0 : ¬ p 2 5 := fun t => c880 h t
  have h1 : q 2 6 := Classical.byContradiction (fun t => c877 h t)
  have h2 : ¬ p 1 2 := fun t => c886 h t _x15 _x11
  have h3 : p 2 2 := Classical.byContradiction (fun t => c891 h t _x15 _x11)
  have h4 : ¬ p 2 1 := fun t => c263 h t h3
  have h5 : ¬ p 2 3 := fun t => c264 h h3 t
  have h6 : ¬ q 1 4 := fun t => c893 h t _x15 _x11
  have h7 : ¬ p 0 3 := fun t => c441 h t h6
  have h8 : p 0 4 := Classical.byContradiction (fun t => c885 h h6 t)
  have h9 : q 1 5 := Classical.byContradiction (fun t => c443 h h8 t)
  have h10 : q 3 6 := Classical.byContradiction (fun t => c444 h h8 t)
  have h11 : p 1 5 := Classical.byContradiction (fun t => c492 h h9 t h2 h1 h7 h5 h4)
  have h12 : p 1 0 := Classical.byContradiction (fun t => c481 h t _x11 h10 h9 h0 _x15)
  exact c807 h h11 h12
theorem c895 (_x30 : ¬ q 1 4) (_x11 : ¬ p 1 3) : False := by
  have h0 : q 2 6 := Classical.byContradiction (fun t => c877 h t)
  have h1 : ¬ p 2 5 := fun t => c880 h t
  have h2 : p 2 0 := Classical.byContradiction (fun t => c894 h t _x11)
  have h3 : ¬ p 2 6 := fun t => c268 h t h2
  have h4 : ¬ p 2 1 := fun t => c262 h h2 t
  have h5 : ¬ p 0 2 := fun t => c448 h t _x30
  have h6 : ¬ p 2 2 := fun t => c312 h h2 t _x30
  have h7 : p 0 4 := Classical.byContradiction (fun t => c885 h _x30 t)
  have h8 : q 1 5 := Classical.byContradiction (fun t => c443 h h7 t)
  have h9 : q 3 6 := Classical.byContradiction (fun t => c444 h h7 t)
  have h10 : q 1 6 := Classical.byContradiction (fun t => c670 h h6 _x30 h8 h4 t h0 h9)
  have h11 : p 1 2 := Classical.byContradiction (fun t => c826 h h4 t h5 _x11 h9 h8 h3)
  exact c622 h h11 h1 h4 _x30 h10 h0
theorem c896 (_x5 : p 0 4) (_x11 : ¬ p 1 3) : False := by
  have h0 : q 2 6 := Classical.byContradiction (fun t => c877 h t)
  have h1 : ¬ p 2 5 := fun t => c880 h t
  have h2 : p 2 0 := Classical.byContradiction (fun t => c894 h t _x11)
  have h3 : ¬ p 2 6 := fun t => c268 h t h2
  have h4 : ¬ p 2 1 := fun t => c262 h h2 t
  have h5 : ¬ p 0 2 := fun t => c428 h t _x5
  have h6 : ¬ p 0 3 := fun t => c431 h t _x5
  have h7 : q 1 5 := Classical.byContradiction (fun t => c443 h _x5 t)
  have h8 : q 3 6 := Classical.byContradiction (fun t => c444 h _x5 t)
  have h9 : p 1 2 := Classical.byContradiction (fun t => c826 h h4 t h5 _x11 h8 h7 h3)
  have h10 : ¬ p 1 1 := fun t => c151 h t h9
  have h11 : p 2 2 := Classical.byContradiction (fun t => c494 h h7 h1 t h0 h6 _x11 h10)
  have h12 : p 2 3 := Classical.byContradiction (fun t => c865 h t h9 h5 h1 h2 h10 h7 h8)
  exact c264 h h11 h12
theorem c897 (_x17 : p 2 2) (_x31 : q 1 5) (_x10 : p 1 2) (_x11 : ¬ p 1 3) : False := by
  have h0 : q 2 6 := Classical.byContradiction (fun t => c877 h t)
  have h1 : ¬ p 2 5 := fun t => c880 h t
  have h2 : p 2 0 := Classical.byContradiction (fun t => c894 h t _x11)
  have h3 : ¬ p 0 4 := fun t => c896 h t _x11
  have h4 : ¬ p 1 1 := fun t => c151 h t _x10
  have h5 : q 1 6 := Classical.byContradiction (fun t => c657 h h4 h2 h3 t h0)
  have h6 : q 1 4 := Classical.byContradiction (fun t => c895 h t _x11)
  have h7 : ¬ p 2 6 := fun t => c268 h t h2
  have h8 : ¬ p 2 3 := fun t => c264 h _x17 t
  have h9 : ¬ p 2 4 := fun t => c233 h h2 _x17 t
  have h10 : q 1 3 := Classical.byContradiction (fun t => c271 h h2 _x17 t)
  have h11 : p 0 2 := Classical.byContradiction (fun t => c365 h h6 h3 t h0 h7 h8 _x11 h4)
  have h12 : ¬ p 0 3 := fun t => c427 h h11 t
  have h13 : p 1 4 := Classical.byContradiction (fun t => c783 h t h1 h7 _x31 h5 h10 h12 h3)
  have h14 : ¬ p 1 5 := fun t => c154 h h13 t
  have h15 : ¬ p 1 6 := fun t => c144 h _x10 h13 t
  exact c351 h h10 h12 h3 h9 h7 h15 h14 _x31
theorem c898 (_x31 : q 1 5) (_x10 : p 1 2) (_x11 : ¬ p 1 3) : False := by
  have h0 : ¬ p 2 5 := fun t => c880 h t
  have h1 : q 2 6 := Classical.byContradiction (fun t => c877 h t)
  have h2 : ¬ p 1 1 := fun t => c151 h t _x10
  have h3 : ¬ p 0 4 := fun t => c896 h t _x11
  have h4 : q 1 4 := Classical.byContradiction (fun t => c895 h t _x11)
  have h5 : p 2 0 := Classical.byContradiction (fun t => c894 h t _x11)
  have h6 : ¬ p 2 6 := fun t => c268 h t h5
  have h7 : ¬ p 2 2 := fun t => c897 h t _x31 _x10 _x11
  have h8 : p 0 3 := Classical.byContradiction (fun t => c494 h _x31 h0 h7 h1 t _x11 h2)
  have h9 : p 1 6 := Classical.byContradiction (fun t => c819 h h2 t h0 h4 h3 h1 h7)
  have h10 : ¬ p 0 2 := fun t => c427 h t h8
  have h11 : ¬ p 1 5 := fun t => c155 h t h9
  exact c372 h h4 h3 h10 h1 h6 h0 h11 h2
theorem c899 (_x10 : p 1 2) (_x11 : ¬ p 1 3) : False := by
  have h0 : q 2 6 := Classical.byContradiction (fun t => c877 h t)
  have h1 : ¬ p 2 5 := fun t => c880 h t
  have h2 : ¬ p 0 4 := fun t => c896 h t _x11
  have h3 : q 1 4 := Classical.byContradiction (fun t => c895 h t _x11)
  have h4 : p 2 0 := Classical.byContradiction (fun t => c894 h t _x11)
  have h5 : ¬ p 1 1 := fun t => c151 h t _x10
  have h6 : ¬ q 1 5 := fun t => c898 h t _x10 _x11
  have h7 : ¬ p 1 6 := fun t => c186 h _x10 t h6
  have h8 : ¬ p 2 2 := fun t => c313 h h4 t h6
  exact c819 h h5 h7 h1 h3 h2 h0 h8
theorem c900 (_x11 : ¬ p 1 3) : False := by
  have h0 : ¬ p 2 5 := fun t => c880 h t
  have h1 : q 2 6 := Classical.byContradiction (fun t => c877 h t)
  have h2 : p 2 0 := Classical.byContradiction (fun t => c894 h t _x11)
  have h3 : ¬ p 2 1 := fun t => c262 h h2 t
  have h4 : ¬ p 2 6 := fun t => c268 h t h2
  have h5 : q 1 4 := Classical.byContradiction (fun t => c895 h t _x11)
  have h6 : ¬ p 0 4 := fun t => c896 h t _x11
  have h7 : ¬ p 1 2 := fun t => c899 h t _x11
  have h8 : p 1 4 := Classical.byContradiction (fun t => c831 h h7 h3 h0 h1 h5 t)
  have h9 : p 1 5 := Classical.byContradiction (fun t => c821 h h3 h7 h4 t h6 h1 h5)
  exact c154 h h8 h9
theorem c901 (_x10 : p 1 2) : False := by
  have h0 : p 1 3 := Classical.byContradiction (fun t => c900 h t)
  exact c152 h _x10 h0
theorem c902 (_x12 : p 1 4) : False := by
  have h0 : p 1 3 := Classical.byContradiction (fun t => c900 h t)
  exact c153 h h0 _x12
theorem c903 (_x13 : p 1 5) : False := by
  have h0 : p 1 3 := Classical.byContradiction (fun t => c900 h t)
  exact c805 h h0 _x13
theorem c904 (_x3 : ¬ p 0 2) (_x5 : ¬ p 0 4) : False := by
  have h0 : ¬ p 1 4 := fun t => c902 h t
  have h1 : ¬ p 1 2 := fun t => c901 h t
  have h2 : ¬ p 2 5 := fun t => c880 h t
  have h3 : q 2 6 := Classical.byContradiction (fun t => c877 h t)
  have h4 : p 1 3 := Classical.byContradiction (fun t => c900 h t)
  have h5 : ¬ p 1 5 := fun t => c903 h t
  have h6 : q 1 4 := Classical.byContradiction (fun t => c885 h t _x5)
  have h7 : p 2 1 := Classical.byContradiction (fun t => c831 h h1 t h2 h3 h6 h0)
  have h8 : ¬ p 2 0 := fun t => c262 h t h7
  have h9 : ¬ q 0 4 := fun t => c476 h t h6 _x3 h1 h5 h2 h8
  have h10 : ¬ p 2 6 := fun t => c337 h t h7 h9
  have h11 : ¬ p 1 6 := fun t => c191 h h4 t h9
  have h12 : p 1 1 := Classical.byContradiction (fun t => c372 h h6 _x5 _x3 h3 h10 h2 h5 t)
  have h13 : q 0 2 := Classical.byContradiction (fun t => c172 h h12 h4 t)
  have h14 : q 2 4 := Classical.byContradiction (fun t => c171 h h12 h4 t)
  exact c822 h h13 h14 h11 h10 h8 h5 _x5
theorem c905 (_x5 : ¬ p 0 4) : False := by
  have h0 : q 2 6 := Classical.byContradiction (fun t => c877 h t)
  have h1 : ¬ p 1 4 := fun t => c902 h t
  have h2 : ¬ p 1 2 := fun t => c901 h t
  have h3 : ¬ p 2 5 := fun t => c880 h t
  have h4 : q 1 4 := Classical.byContradiction (fun t => c885 h t _x5)
  have h5 : p 2 1 := Classical.byContradiction (fun t => c831 h h2 t h3 h0 h4 h1)
  have h6 : ¬ p 2 2 := fun t => c263 h h5 t
  have h7 : p 0 2 := Classical.byContradiction (fun t => c904 h t _x5)
  have h8 : ¬ p 0 3 := fun t => c427 h h7 t
  have h9 : q 1 3 := Classical.byContradiction (fun t => c439 h h7 t)
  have h10 : q 1 5 := Classical.byContradiction (fun t => c449 h h7 t)
  exact c340 h h9 h8 _x5 h1 h2 h6 h3 h10
theorem c906 (_x3 : p 0 2) : False := by
  have h0 : p 0 4 := Classical.byContradiction (fun t => c905 h t)
  exact c428 h _x3 h0
theorem c907 (_x4 : p 0 3) : False := by
  have h0 : p 0 4 := Classical.byContradiction (fun t => c905 h t)
  exact c431 h _x4 h0
theorem c908 (_x31 : ¬ q 1 5) : False := by
  have h0 : p 0 4 := Classical.byContradiction (fun t => c905 h t)
  exact c443 h h0 _x31
theorem c909 (_x39 : ¬ q 3 6) : False := by
  have h0 : p 0 4 := Classical.byContradiction (fun t => c905 h t)
  exact c444 h h0 _x39
theorem c910 (_x9 : p 1 1) : False := by
  have h0 : p 1 3 := Classical.byContradiction (fun t => c900 h t)
  have h1 : q 2 6 := Classical.byContradiction (fun t => c877 h t)
  have h2 : ¬ p 1 5 := fun t => c903 h t
  have h3 : ¬ p 0 3 := fun t => c907 h t
  have h4 : q 1 5 := Classical.byContradiction (fun t => c908 h t)
  have h5 : q 3 6 := Classical.byContradiction (fun t => c909 h t)
  have h6 : ¬ p 1 2 := fun t => c901 h t
  have h7 : ¬ p 1 0 := fun t => c150 h t _x9
  have h8 : ¬ p 1 6 := fun t => c136 h _x9 h0 t
  have h9 : q 2 4 := Classical.byContradiction (fun t => c171 h _x9 h0 t)
  have h10 : q 2 5 := Classical.byContradiction (fun t => c205 h _x9 h0 t)
  have h11 : ¬ p 2 1 := fun t => c851 h h7 h10 h4 t h9 h6 h1 h5
  have h12 : p 2 3 := Classical.byContradiction (fun t => c492 h h4 h2 h6 h1 h3 t h11)
  have h13 : p 2 2 := Classical.byContradiction (fun t => c833 h t h6 h8 h11 h4 h5 h3)
  exact c264 h h13 h12
theorem c911 (_x30 : ¬ q 1 4) : False := by
  have h0 : p 1 3 := Classical.byContradiction (fun t => c900 h t)
  have h1 : ¬ p 1 1 := fun t => c910 h t
  have h2 : ¬ p 1 4 := fun t => c902 h t
  have h3 : ¬ p 0 2 := fun t => c906 h t
  have h4 : q 3 6 := Classical.byContradiction (fun t => c909 h t)
  have h5 : ¬ p 1 2 := fun t => c901 h t
  have h6 : q 1 5 := Classical.byContradiction (fun t => c908 h t)
  have h7 : ¬ p 0 3 := fun t => c907 h t
  have h8 : q 2 6 := Classical.byContradiction (fun t => c877 h t)
  have h9 : ¬ p 1 5 := fun t => c903 h t
  have h10 : ¬ p 1 0 := fun t => c161 h t h0 _x30
  have h11 : p 2 0 := Classical.byContradiction (fun t => c861 h t h2 h10 h1 h3 h7 h4)
  have h12 : ¬ p 2 1 := fun t => c262 h h11 t
  have h13 : ¬ p 2 3 := fun t => c273 h h11 t _x30
  exact c492 h h6 h9 h5 h8 h7 h13 h12
theorem c912 (_x16 : ¬ p 2 1) : False := by
  have h0 : q 1 4 := Classical.byContradiction (fun t => c911 h t)
  have h1 : ¬ p 2 5 := fun t => c880 h t
  have h2 : q 2 6 := Classical.byContradiction (fun t => c877 h t)
  have h3 : ¬ p 1 2 := fun t => c901 h t
  have h4 : ¬ p 1 4 := fun t => c902 h t
  exact c831 h h3 _x16 h1 h2 h0 h4
theorem c913 (_x15 : p 2 0) : False := by
  have h0 : p 2 1 := Classical.byContradiction (fun t => c912 h t)
  exact c262 h _x15 h0
theorem c914 (_x17 : p 2 2) : False := by
  have h0 : p 2 1 := Classical.byContradiction (fun t => c912 h t)
  exact c263 h h0 _x17
theorem c915 (_x25 : q 0 4) : False := by
  have h0 : ¬ p 2 0 := fun t => c913 h t
  have h1 : ¬ p 1 5 := fun t => c903 h t
  have h2 : ¬ p 1 2 := fun t => c901 h t
  have h3 : ¬ p 0 2 := fun t => c906 h t
  have h4 : ¬ p 2 5 := fun t => c880 h t
  have h5 : q 1 4 := Classical.byContradiction (fun t => c911 h t)
  exact c476 h _x25 h5 h3 h2 h1 h4 h0
theorem c918 (_x21 : ¬ p 2 6) : False := by
  have h0 : ¬ p 2 2 := fun t => c914 h t
  have h1 : q 1 5 := Classical.byContradiction (fun t => c908 h t)
  have h2 : ¬ p 0 3 := fun t => c907 h t
  have h3 : q 3 6 := Classical.byContradiction (fun t => c909 h t)
  have h4 : ¬ p 1 1 := fun t => c910 h t
  have h5 : ¬ p 1 2 := fun t => c901 h t
  exact c838 h h0 h5 _x21 h2 h3 h1 h4
theorem impossible  : False := by
  have h0 : ¬ q 0 4 := fun t => c915 h t
  have h1 : p 2 6 := Classical.byContradiction (fun t => c918 h t)
  have h2 : p 2 1 := Classical.byContradiction (fun t => c912 h t)
  exact c337 h h1 h2 h0
#print axioms impossible
end A5.Eight
