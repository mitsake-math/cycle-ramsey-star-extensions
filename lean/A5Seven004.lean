import A5Seven003
namespace A5.SevenCert
variable {p : Coloring} (h : Bad p)
include h
theorem c801 (_x30 : p true 1 4) (_x29 : p true 1 3) (_x33 : p true 2 3) (_x36 : p true 2 6) (_x42 : p true 5 6) (_x40 : p true 4 5) : False := by
  exact h.cycle true 1 3 2 6 5 4 (by decide) _x30 _x29 _x33 _x36 _x42 _x40
theorem c802 (_x11 : p false 1 6) (_x8 : p false 1 3) (_x16 : p false 3 4) (_x13 : p false 2 4) (_x14 : p false 2 5) (_x21 : p false 5 6) : False := by
  exact h.cycle false 1 3 4 2 5 6 (by decide) _x11 _x8 _x16 _x13 _x14 _x21
theorem c803 (_x32 : p true 1 6) (_x29 : p true 1 3) (_x37 : p true 3 4) (_x34 : p true 2 4) (_x35 : p true 2 5) (_x42 : p true 5 6) : False := by
  exact h.cycle true 1 3 4 2 5 6 (by decide) _x32 _x29 _x37 _x34 _x35 _x42
theorem c804 (_x10 : p false 1 5) (_x8 : p false 1 3) (_x16 : p false 3 4) (_x13 : p false 2 4) (_x15 : p false 2 6) (_x21 : p false 5 6) : False := by
  exact h.cycle false 1 3 4 2 6 5 (by decide) _x10 _x8 _x16 _x13 _x15 _x21
theorem c805 (_x31 : p true 1 5) (_x29 : p true 1 3) (_x37 : p true 3 4) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x42 : p true 5 6) : False := by
  exact h.cycle true 1 3 4 2 6 5 (by decide) _x31 _x29 _x37 _x34 _x36 _x42
theorem c806 (_x11 : p false 1 6) (_x8 : p false 1 3) (_x16 : p false 3 4) (_x19 : p false 4 5) (_x14 : p false 2 5) (_x15 : p false 2 6) : False := by
  exact h.cycle false 1 3 4 5 2 6 (by decide) _x11 _x8 _x16 _x19 _x14 _x15
theorem c807 (_x32 : p true 1 6) (_x29 : p true 1 3) (_x37 : p true 3 4) (_x40 : p true 4 5) (_x35 : p true 2 5) (_x36 : p true 2 6) : False := by
  exact h.cycle true 1 3 4 5 2 6 (by decide) _x32 _x29 _x37 _x40 _x35 _x36
theorem c808 (_x10 : p false 1 5) (_x8 : p false 1 3) (_x16 : p false 3 4) (_x20 : p false 4 6) (_x15 : p false 2 6) (_x14 : p false 2 5) : False := by
  exact h.cycle false 1 3 4 6 2 5 (by decide) _x10 _x8 _x16 _x20 _x15 _x14
theorem c809 (_x31 : p true 1 5) (_x29 : p true 1 3) (_x37 : p true 3 4) (_x41 : p true 4 6) (_x36 : p true 2 6) (_x35 : p true 2 5) : False := by
  exact h.cycle true 1 3 4 6 2 5 (by decide) _x31 _x29 _x37 _x41 _x36 _x35
theorem c810 (_x11 : p false 1 6) (_x8 : p false 1 3) (_x17 : p false 3 5) (_x14 : p false 2 5) (_x13 : p false 2 4) (_x20 : p false 4 6) : False := by
  exact h.cycle false 1 3 5 2 4 6 (by decide) _x11 _x8 _x17 _x14 _x13 _x20
theorem c811 (_x32 : p true 1 6) (_x29 : p true 1 3) (_x38 : p true 3 5) (_x35 : p true 2 5) (_x34 : p true 2 4) (_x41 : p true 4 6) : False := by
  exact h.cycle true 1 3 5 2 4 6 (by decide) _x32 _x29 _x38 _x35 _x34 _x41
theorem c812 (_x9 : p false 1 4) (_x8 : p false 1 3) (_x17 : p false 3 5) (_x14 : p false 2 5) (_x15 : p false 2 6) (_x20 : p false 4 6) : False := by
  exact h.cycle false 1 3 5 2 6 4 (by decide) _x9 _x8 _x17 _x14 _x15 _x20
theorem c813 (_x30 : p true 1 4) (_x29 : p true 1 3) (_x38 : p true 3 5) (_x35 : p true 2 5) (_x36 : p true 2 6) (_x41 : p true 4 6) : False := by
  exact h.cycle true 1 3 5 2 6 4 (by decide) _x30 _x29 _x38 _x35 _x36 _x41
theorem c814 (_x11 : p false 1 6) (_x8 : p false 1 3) (_x17 : p false 3 5) (_x19 : p false 4 5) (_x13 : p false 2 4) (_x15 : p false 2 6) : False := by
  exact h.cycle false 1 3 5 4 2 6 (by decide) _x11 _x8 _x17 _x19 _x13 _x15
theorem c815 (_x32 : p true 1 6) (_x29 : p true 1 3) (_x38 : p true 3 5) (_x40 : p true 4 5) (_x34 : p true 2 4) (_x36 : p true 2 6) : False := by
  exact h.cycle true 1 3 5 4 2 6 (by decide) _x32 _x29 _x38 _x40 _x34 _x36
theorem c816 (_x9 : p false 1 4) (_x8 : p false 1 3) (_x17 : p false 3 5) (_x21 : p false 5 6) (_x15 : p false 2 6) (_x13 : p false 2 4) : False := by
  exact h.cycle false 1 3 5 6 2 4 (by decide) _x9 _x8 _x17 _x21 _x15 _x13
theorem c817 (_x30 : p true 1 4) (_x29 : p true 1 3) (_x38 : p true 3 5) (_x42 : p true 5 6) (_x36 : p true 2 6) (_x34 : p true 2 4) : False := by
  exact h.cycle true 1 3 5 6 2 4 (by decide) _x30 _x29 _x38 _x42 _x36 _x34
theorem c818 (_x10 : p false 1 5) (_x8 : p false 1 3) (_x18 : p false 3 6) (_x15 : p false 2 6) (_x13 : p false 2 4) (_x19 : p false 4 5) : False := by
  exact h.cycle false 1 3 6 2 4 5 (by decide) _x10 _x8 _x18 _x15 _x13 _x19
theorem c819 (_x31 : p true 1 5) (_x29 : p true 1 3) (_x39 : p true 3 6) (_x36 : p true 2 6) (_x34 : p true 2 4) (_x40 : p true 4 5) : False := by
  exact h.cycle true 1 3 6 2 4 5 (by decide) _x31 _x29 _x39 _x36 _x34 _x40
theorem c820 (_x9 : p false 1 4) (_x8 : p false 1 3) (_x18 : p false 3 6) (_x15 : p false 2 6) (_x14 : p false 2 5) (_x19 : p false 4 5) : False := by
  exact h.cycle false 1 3 6 2 5 4 (by decide) _x9 _x8 _x18 _x15 _x14 _x19
theorem c821 (_x30 : p true 1 4) (_x29 : p true 1 3) (_x39 : p true 3 6) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x40 : p true 4 5) : False := by
  exact h.cycle true 1 3 6 2 5 4 (by decide) _x30 _x29 _x39 _x36 _x35 _x40
theorem c822 (_x10 : p false 1 5) (_x8 : p false 1 3) (_x18 : p false 3 6) (_x20 : p false 4 6) (_x13 : p false 2 4) (_x14 : p false 2 5) : False := by
  exact h.cycle false 1 3 6 4 2 5 (by decide) _x10 _x8 _x18 _x20 _x13 _x14
theorem c823 (_x31 : p true 1 5) (_x29 : p true 1 3) (_x39 : p true 3 6) (_x41 : p true 4 6) (_x34 : p true 2 4) (_x35 : p true 2 5) : False := by
  exact h.cycle true 1 3 6 4 2 5 (by decide) _x31 _x29 _x39 _x41 _x34 _x35
theorem c824 (_x9 : p false 1 4) (_x8 : p false 1 3) (_x18 : p false 3 6) (_x21 : p false 5 6) (_x14 : p false 2 5) (_x13 : p false 2 4) : False := by
  exact h.cycle false 1 3 6 5 2 4 (by decide) _x9 _x8 _x18 _x21 _x14 _x13
theorem c825 (_x30 : p true 1 4) (_x29 : p true 1 3) (_x39 : p true 3 6) (_x42 : p true 5 6) (_x35 : p true 2 5) (_x34 : p true 2 4) : False := by
  exact h.cycle true 1 3 6 5 2 4 (by decide) _x30 _x29 _x39 _x42 _x35 _x34
theorem c826 (_x11 : p false 1 6) (_x9 : p false 1 4) (_x13 : p false 2 4) (_x12 : p false 2 3) (_x17 : p false 3 5) (_x21 : p false 5 6) : False := by
  exact h.cycle false 1 4 2 3 5 6 (by decide) _x11 _x9 _x13 _x12 _x17 _x21
theorem c827 (_x32 : p true 1 6) (_x30 : p true 1 4) (_x34 : p true 2 4) (_x33 : p true 2 3) (_x38 : p true 3 5) (_x42 : p true 5 6) : False := by
  exact h.cycle true 1 4 2 3 5 6 (by decide) _x32 _x30 _x34 _x33 _x38 _x42
theorem c828 (_x10 : p false 1 5) (_x9 : p false 1 4) (_x13 : p false 2 4) (_x12 : p false 2 3) (_x18 : p false 3 6) (_x21 : p false 5 6) : False := by
  exact h.cycle false 1 4 2 3 6 5 (by decide) _x10 _x9 _x13 _x12 _x18 _x21
theorem c829 (_x31 : p true 1 5) (_x30 : p true 1 4) (_x34 : p true 2 4) (_x33 : p true 2 3) (_x39 : p true 3 6) (_x42 : p true 5 6) : False := by
  exact h.cycle true 1 4 2 3 6 5 (by decide) _x31 _x30 _x34 _x33 _x39 _x42
theorem c830 (_x11 : p false 1 6) (_x9 : p false 1 4) (_x13 : p false 2 4) (_x14 : p false 2 5) (_x17 : p false 3 5) (_x18 : p false 3 6) : False := by
  exact h.cycle false 1 4 2 5 3 6 (by decide) _x11 _x9 _x13 _x14 _x17 _x18
theorem c831 (_x32 : p true 1 6) (_x30 : p true 1 4) (_x34 : p true 2 4) (_x35 : p true 2 5) (_x38 : p true 3 5) (_x39 : p true 3 6) : False := by
  exact h.cycle true 1 4 2 5 3 6 (by decide) _x32 _x30 _x34 _x35 _x38 _x39
theorem c832 (_x10 : p false 1 5) (_x9 : p false 1 4) (_x13 : p false 2 4) (_x15 : p false 2 6) (_x18 : p false 3 6) (_x17 : p false 3 5) : False := by
  exact h.cycle false 1 4 2 6 3 5 (by decide) _x10 _x9 _x13 _x15 _x18 _x17
theorem c833 (_x31 : p true 1 5) (_x30 : p true 1 4) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x39 : p true 3 6) (_x38 : p true 3 5) : False := by
  exact h.cycle true 1 4 2 6 3 5 (by decide) _x31 _x30 _x34 _x36 _x39 _x38
theorem c834 (_x11 : p false 1 6) (_x9 : p false 1 4) (_x16 : p false 3 4) (_x12 : p false 2 3) (_x14 : p false 2 5) (_x21 : p false 5 6) : False := by
  exact h.cycle false 1 4 3 2 5 6 (by decide) _x11 _x9 _x16 _x12 _x14 _x21
theorem c835 (_x32 : p true 1 6) (_x30 : p true 1 4) (_x37 : p true 3 4) (_x33 : p true 2 3) (_x35 : p true 2 5) (_x42 : p true 5 6) : False := by
  exact h.cycle true 1 4 3 2 5 6 (by decide) _x32 _x30 _x37 _x33 _x35 _x42
theorem c836 (_x10 : p false 1 5) (_x9 : p false 1 4) (_x16 : p false 3 4) (_x12 : p false 2 3) (_x15 : p false 2 6) (_x21 : p false 5 6) : False := by
  exact h.cycle false 1 4 3 2 6 5 (by decide) _x10 _x9 _x16 _x12 _x15 _x21
theorem c837 (_x31 : p true 1 5) (_x30 : p true 1 4) (_x37 : p true 3 4) (_x33 : p true 2 3) (_x36 : p true 2 6) (_x42 : p true 5 6) : False := by
  exact h.cycle true 1 4 3 2 6 5 (by decide) _x31 _x30 _x37 _x33 _x36 _x42
theorem c838 (_x11 : p false 1 6) (_x9 : p false 1 4) (_x16 : p false 3 4) (_x17 : p false 3 5) (_x14 : p false 2 5) (_x15 : p false 2 6) : False := by
  exact h.cycle false 1 4 3 5 2 6 (by decide) _x11 _x9 _x16 _x17 _x14 _x15
theorem c839 (_x32 : p true 1 6) (_x30 : p true 1 4) (_x37 : p true 3 4) (_x38 : p true 3 5) (_x35 : p true 2 5) (_x36 : p true 2 6) : False := by
  exact h.cycle true 1 4 3 5 2 6 (by decide) _x32 _x30 _x37 _x38 _x35 _x36
theorem c840 (_x10 : p false 1 5) (_x9 : p false 1 4) (_x16 : p false 3 4) (_x18 : p false 3 6) (_x15 : p false 2 6) (_x14 : p false 2 5) : False := by
  exact h.cycle false 1 4 3 6 2 5 (by decide) _x10 _x9 _x16 _x18 _x15 _x14
theorem c841 (_x31 : p true 1 5) (_x30 : p true 1 4) (_x37 : p true 3 4) (_x39 : p true 3 6) (_x36 : p true 2 6) (_x35 : p true 2 5) : False := by
  exact h.cycle true 1 4 3 6 2 5 (by decide) _x31 _x30 _x37 _x39 _x36 _x35
theorem c842 (_x11 : p false 1 6) (_x9 : p false 1 4) (_x19 : p false 4 5) (_x14 : p false 2 5) (_x12 : p false 2 3) (_x18 : p false 3 6) : False := by
  exact h.cycle false 1 4 5 2 3 6 (by decide) _x11 _x9 _x19 _x14 _x12 _x18
theorem c843 (_x32 : p true 1 6) (_x30 : p true 1 4) (_x40 : p true 4 5) (_x35 : p true 2 5) (_x33 : p true 2 3) (_x39 : p true 3 6) : False := by
  exact h.cycle true 1 4 5 2 3 6 (by decide) _x32 _x30 _x40 _x35 _x33 _x39
theorem c844 (_x11 : p false 1 6) (_x9 : p false 1 4) (_x19 : p false 4 5) (_x17 : p false 3 5) (_x12 : p false 2 3) (_x15 : p false 2 6) : False := by
  exact h.cycle false 1 4 5 3 2 6 (by decide) _x11 _x9 _x19 _x17 _x12 _x15
theorem c845 (_x32 : p true 1 6) (_x30 : p true 1 4) (_x40 : p true 4 5) (_x38 : p true 3 5) (_x33 : p true 2 3) (_x36 : p true 2 6) : False := by
  exact h.cycle true 1 4 5 3 2 6 (by decide) _x32 _x30 _x40 _x38 _x33 _x36
theorem c846 (_x10 : p false 1 5) (_x9 : p false 1 4) (_x20 : p false 4 6) (_x15 : p false 2 6) (_x12 : p false 2 3) (_x17 : p false 3 5) : False := by
  exact h.cycle false 1 4 6 2 3 5 (by decide) _x10 _x9 _x20 _x15 _x12 _x17
theorem c847 (_x31 : p true 1 5) (_x30 : p true 1 4) (_x41 : p true 4 6) (_x36 : p true 2 6) (_x33 : p true 2 3) (_x38 : p true 3 5) : False := by
  exact h.cycle true 1 4 6 2 3 5 (by decide) _x31 _x30 _x41 _x36 _x33 _x38
theorem c848 (_x10 : p false 1 5) (_x9 : p false 1 4) (_x20 : p false 4 6) (_x18 : p false 3 6) (_x12 : p false 2 3) (_x14 : p false 2 5) : False := by
  exact h.cycle false 1 4 6 3 2 5 (by decide) _x10 _x9 _x20 _x18 _x12 _x14
theorem c849 (_x31 : p true 1 5) (_x30 : p true 1 4) (_x41 : p true 4 6) (_x39 : p true 3 6) (_x33 : p true 2 3) (_x35 : p true 2 5) : False := by
  exact h.cycle true 1 4 6 3 2 5 (by decide) _x31 _x30 _x41 _x39 _x33 _x35
theorem c850 (_x11 : p false 1 6) (_x10 : p false 1 5) (_x14 : p false 2 5) (_x12 : p false 2 3) (_x16 : p false 3 4) (_x20 : p false 4 6) : False := by
  exact h.cycle false 1 5 2 3 4 6 (by decide) _x11 _x10 _x14 _x12 _x16 _x20
theorem c851 (_x32 : p true 1 6) (_x31 : p true 1 5) (_x35 : p true 2 5) (_x33 : p true 2 3) (_x37 : p true 3 4) (_x41 : p true 4 6) : False := by
  exact h.cycle true 1 5 2 3 4 6 (by decide) _x32 _x31 _x35 _x33 _x37 _x41
theorem c852 (_x11 : p false 1 6) (_x10 : p false 1 5) (_x14 : p false 2 5) (_x13 : p false 2 4) (_x16 : p false 3 4) (_x18 : p false 3 6) : False := by
  exact h.cycle false 1 5 2 4 3 6 (by decide) _x11 _x10 _x14 _x13 _x16 _x18
theorem c853 (_x32 : p true 1 6) (_x31 : p true 1 5) (_x35 : p true 2 5) (_x34 : p true 2 4) (_x37 : p true 3 4) (_x39 : p true 3 6) : False := by
  exact h.cycle true 1 5 2 4 3 6 (by decide) _x32 _x31 _x35 _x34 _x37 _x39
theorem c854 (_x11 : p false 1 6) (_x10 : p false 1 5) (_x17 : p false 3 5) (_x12 : p false 2 3) (_x13 : p false 2 4) (_x20 : p false 4 6) : False := by
  exact h.cycle false 1 5 3 2 4 6 (by decide) _x11 _x10 _x17 _x12 _x13 _x20
theorem c855 (_x32 : p true 1 6) (_x31 : p true 1 5) (_x38 : p true 3 5) (_x33 : p true 2 3) (_x34 : p true 2 4) (_x41 : p true 4 6) : False := by
  exact h.cycle true 1 5 3 2 4 6 (by decide) _x32 _x31 _x38 _x33 _x34 _x41
theorem c856 (_x11 : p false 1 6) (_x10 : p false 1 5) (_x17 : p false 3 5) (_x16 : p false 3 4) (_x13 : p false 2 4) (_x15 : p false 2 6) : False := by
  exact h.cycle false 1 5 3 4 2 6 (by decide) _x11 _x10 _x17 _x16 _x13 _x15
theorem c857 (_x32 : p true 1 6) (_x31 : p true 1 5) (_x38 : p true 3 5) (_x37 : p true 3 4) (_x34 : p true 2 4) (_x36 : p true 2 6) : False := by
  exact h.cycle true 1 5 3 4 2 6 (by decide) _x32 _x31 _x38 _x37 _x34 _x36
theorem c858 (_x11 : p false 1 6) (_x10 : p false 1 5) (_x19 : p false 4 5) (_x13 : p false 2 4) (_x12 : p false 2 3) (_x18 : p false 3 6) : False := by
  exact h.cycle false 1 5 4 2 3 6 (by decide) _x11 _x10 _x19 _x13 _x12 _x18
theorem c859 (_x32 : p true 1 6) (_x31 : p true 1 5) (_x40 : p true 4 5) (_x34 : p true 2 4) (_x33 : p true 2 3) (_x39 : p true 3 6) : False := by
  exact h.cycle true 1 5 4 2 3 6 (by decide) _x32 _x31 _x40 _x34 _x33 _x39
theorem c860 (_x11 : p false 1 6) (_x10 : p false 1 5) (_x19 : p false 4 5) (_x16 : p false 3 4) (_x12 : p false 2 3) (_x15 : p false 2 6) : False := by
  exact h.cycle false 1 5 4 3 2 6 (by decide) _x11 _x10 _x19 _x16 _x12 _x15
theorem c861 (_x32 : p true 1 6) (_x31 : p true 1 5) (_x40 : p true 4 5) (_x37 : p true 3 4) (_x33 : p true 2 3) (_x36 : p true 2 6) : False := by
  exact h.cycle true 1 5 4 3 2 6 (by decide) _x32 _x31 _x40 _x37 _x33 _x36
theorem c862 (_x3 : ¬ p false 0 3) (_x4 : ¬ p false 0 4) (_x5 : ¬ p false 0 5) (_x6 : ¬ p false 0 6) (_x8 : ¬ p false 1 3) (_x9 : ¬ p false 1 4) (_x10 : ¬ p false 1 5) (_x11 : ¬ p false 1 6) : False := by
  apply h.fail false 0 1 2 2 2 3 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x3 | exact _x4 | exact _x5 | exact _x6
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x8 | exact _x9 | exact _x10 | exact _x11
theorem c863 (_x3 : ¬ p false 0 3) (_x4 : ¬ p false 0 4) (_x5 : ¬ p false 0 5) (_x6 : ¬ p false 0 6) (_x7 : ¬ p false 1 2) (_x9 : ¬ p false 1 4) (_x10 : ¬ p false 1 5) (_x11 : ¬ p false 1 6) : False := by
  apply h.fail false 0 1 2 3 2 3 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x3 | exact _x4 | exact _x5 | exact _x6
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x7 | exact _x9 | exact _x10 | exact _x11
theorem c864 (_x3 : ¬ p false 0 3) (_x4 : ¬ p false 0 4) (_x5 : ¬ p false 0 5) (_x6 : ¬ p false 0 6) (_x7 : ¬ p false 1 2) (_x8 : ¬ p false 1 3) (_x10 : ¬ p false 1 5) (_x11 : ¬ p false 1 6) : False := by
  apply h.fail false 0 1 2 4 2 3 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x3 | exact _x4 | exact _x5 | exact _x6
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x7 | exact _x8 | exact _x10 | exact _x11
theorem c865 (_x3 : ¬ p false 0 3) (_x4 : ¬ p false 0 4) (_x5 : ¬ p false 0 5) (_x6 : ¬ p false 0 6) (_x7 : ¬ p false 1 2) (_x8 : ¬ p false 1 3) (_x9 : ¬ p false 1 4) (_x11 : ¬ p false 1 6) : False := by
  apply h.fail false 0 1 2 5 2 3 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x3 | exact _x4 | exact _x5 | exact _x6
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x7 | exact _x8 | exact _x9 | exact _x11
theorem c866 (_x3 : ¬ p false 0 3) (_x4 : ¬ p false 0 4) (_x5 : ¬ p false 0 5) (_x6 : ¬ p false 0 6) (_x7 : ¬ p false 1 2) (_x8 : ¬ p false 1 3) (_x9 : ¬ p false 1 4) (_x10 : ¬ p false 1 5) : False := by
  apply h.fail false 0 1 2 6 2 3 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x3 | exact _x4 | exact _x5 | exact _x6
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x7 | exact _x8 | exact _x9 | exact _x10
theorem c867 (_x2 : ¬ p false 0 2) (_x4 : ¬ p false 0 4) (_x5 : ¬ p false 0 5) (_x6 : ¬ p false 0 6) (_x8 : ¬ p false 1 3) (_x9 : ¬ p false 1 4) (_x10 : ¬ p false 1 5) (_x11 : ¬ p false 1 6) : False := by
  apply h.fail false 0 1 3 2 2 3 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x2 | exact _x4 | exact _x5 | exact _x6
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x8 | exact _x9 | exact _x10 | exact _x11
theorem c868 (_x2 : ¬ p false 0 2) (_x4 : ¬ p false 0 4) (_x5 : ¬ p false 0 5) (_x6 : ¬ p false 0 6) (_x7 : ¬ p false 1 2) (_x9 : ¬ p false 1 4) (_x10 : ¬ p false 1 5) (_x11 : ¬ p false 1 6) : False := by
  apply h.fail false 0 1 3 3 2 3 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x2 | exact _x4 | exact _x5 | exact _x6
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x7 | exact _x9 | exact _x10 | exact _x11
theorem c869 (_x2 : ¬ p false 0 2) (_x4 : ¬ p false 0 4) (_x5 : ¬ p false 0 5) (_x6 : ¬ p false 0 6) (_x7 : ¬ p false 1 2) (_x8 : ¬ p false 1 3) (_x10 : ¬ p false 1 5) (_x11 : ¬ p false 1 6) : False := by
  apply h.fail false 0 1 3 4 2 3 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x2 | exact _x4 | exact _x5 | exact _x6
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x7 | exact _x8 | exact _x10 | exact _x11
theorem c870 (_x2 : ¬ p false 0 2) (_x4 : ¬ p false 0 4) (_x5 : ¬ p false 0 5) (_x6 : ¬ p false 0 6) (_x7 : ¬ p false 1 2) (_x8 : ¬ p false 1 3) (_x9 : ¬ p false 1 4) (_x11 : ¬ p false 1 6) : False := by
  apply h.fail false 0 1 3 5 2 3 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x2 | exact _x4 | exact _x5 | exact _x6
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x7 | exact _x8 | exact _x9 | exact _x11
theorem c871 (_x2 : ¬ p false 0 2) (_x4 : ¬ p false 0 4) (_x5 : ¬ p false 0 5) (_x6 : ¬ p false 0 6) (_x7 : ¬ p false 1 2) (_x8 : ¬ p false 1 3) (_x9 : ¬ p false 1 4) (_x10 : ¬ p false 1 5) : False := by
  apply h.fail false 0 1 3 6 2 3 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x2 | exact _x4 | exact _x5 | exact _x6
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x7 | exact _x8 | exact _x9 | exact _x10
theorem c872 (_x2 : ¬ p false 0 2) (_x3 : ¬ p false 0 3) (_x5 : ¬ p false 0 5) (_x6 : ¬ p false 0 6) (_x8 : ¬ p false 1 3) (_x9 : ¬ p false 1 4) (_x10 : ¬ p false 1 5) (_x11 : ¬ p false 1 6) : False := by
  apply h.fail false 0 1 4 2 2 3 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x2 | exact _x3 | exact _x5 | exact _x6
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x8 | exact _x9 | exact _x10 | exact _x11
theorem c873 (_x2 : ¬ p false 0 2) (_x3 : ¬ p false 0 3) (_x5 : ¬ p false 0 5) (_x6 : ¬ p false 0 6) (_x7 : ¬ p false 1 2) (_x9 : ¬ p false 1 4) (_x10 : ¬ p false 1 5) (_x11 : ¬ p false 1 6) : False := by
  apply h.fail false 0 1 4 3 2 3 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x2 | exact _x3 | exact _x5 | exact _x6
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x7 | exact _x9 | exact _x10 | exact _x11
theorem c874 (_x2 : ¬ p false 0 2) (_x3 : ¬ p false 0 3) (_x5 : ¬ p false 0 5) (_x6 : ¬ p false 0 6) (_x7 : ¬ p false 1 2) (_x8 : ¬ p false 1 3) (_x10 : ¬ p false 1 5) (_x11 : ¬ p false 1 6) : False := by
  apply h.fail false 0 1 4 4 2 3 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x2 | exact _x3 | exact _x5 | exact _x6
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x7 | exact _x8 | exact _x10 | exact _x11
theorem c875 (_x2 : ¬ p false 0 2) (_x3 : ¬ p false 0 3) (_x5 : ¬ p false 0 5) (_x6 : ¬ p false 0 6) (_x7 : ¬ p false 1 2) (_x8 : ¬ p false 1 3) (_x9 : ¬ p false 1 4) (_x11 : ¬ p false 1 6) : False := by
  apply h.fail false 0 1 4 5 2 3 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x2 | exact _x3 | exact _x5 | exact _x6
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x7 | exact _x8 | exact _x9 | exact _x11
theorem c876 (_x2 : ¬ p false 0 2) (_x3 : ¬ p false 0 3) (_x5 : ¬ p false 0 5) (_x6 : ¬ p false 0 6) (_x7 : ¬ p false 1 2) (_x8 : ¬ p false 1 3) (_x9 : ¬ p false 1 4) (_x10 : ¬ p false 1 5) : False := by
  apply h.fail false 0 1 4 6 2 3 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x2 | exact _x3 | exact _x5 | exact _x6
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x7 | exact _x8 | exact _x9 | exact _x10
theorem c877 (_x2 : ¬ p false 0 2) (_x3 : ¬ p false 0 3) (_x4 : ¬ p false 0 4) (_x6 : ¬ p false 0 6) (_x8 : ¬ p false 1 3) (_x9 : ¬ p false 1 4) (_x10 : ¬ p false 1 5) (_x11 : ¬ p false 1 6) : False := by
  apply h.fail false 0 1 5 2 2 3 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x2 | exact _x3 | exact _x4 | exact _x6
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x8 | exact _x9 | exact _x10 | exact _x11
theorem c878 (_x2 : ¬ p false 0 2) (_x3 : ¬ p false 0 3) (_x4 : ¬ p false 0 4) (_x6 : ¬ p false 0 6) (_x7 : ¬ p false 1 2) (_x9 : ¬ p false 1 4) (_x10 : ¬ p false 1 5) (_x11 : ¬ p false 1 6) : False := by
  apply h.fail false 0 1 5 3 2 3 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x2 | exact _x3 | exact _x4 | exact _x6
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x7 | exact _x9 | exact _x10 | exact _x11
theorem c879 (_x2 : ¬ p false 0 2) (_x3 : ¬ p false 0 3) (_x4 : ¬ p false 0 4) (_x6 : ¬ p false 0 6) (_x7 : ¬ p false 1 2) (_x8 : ¬ p false 1 3) (_x10 : ¬ p false 1 5) (_x11 : ¬ p false 1 6) : False := by
  apply h.fail false 0 1 5 4 2 3 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x2 | exact _x3 | exact _x4 | exact _x6
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x7 | exact _x8 | exact _x10 | exact _x11
theorem c880 (_x2 : ¬ p false 0 2) (_x3 : ¬ p false 0 3) (_x4 : ¬ p false 0 4) (_x6 : ¬ p false 0 6) (_x7 : ¬ p false 1 2) (_x8 : ¬ p false 1 3) (_x9 : ¬ p false 1 4) (_x11 : ¬ p false 1 6) : False := by
  apply h.fail false 0 1 5 5 2 3 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x2 | exact _x3 | exact _x4 | exact _x6
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x7 | exact _x8 | exact _x9 | exact _x11
theorem c881 (_x2 : ¬ p false 0 2) (_x3 : ¬ p false 0 3) (_x4 : ¬ p false 0 4) (_x6 : ¬ p false 0 6) (_x7 : ¬ p false 1 2) (_x8 : ¬ p false 1 3) (_x9 : ¬ p false 1 4) (_x10 : ¬ p false 1 5) : False := by
  apply h.fail false 0 1 5 6 2 3 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x2 | exact _x3 | exact _x4 | exact _x6
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x7 | exact _x8 | exact _x9 | exact _x10
theorem c882 (_x2 : ¬ p false 0 2) (_x3 : ¬ p false 0 3) (_x4 : ¬ p false 0 4) (_x5 : ¬ p false 0 5) (_x8 : ¬ p false 1 3) (_x9 : ¬ p false 1 4) (_x10 : ¬ p false 1 5) (_x11 : ¬ p false 1 6) : False := by
  apply h.fail false 0 1 6 2 2 3 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x2 | exact _x3 | exact _x4 | exact _x5
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x8 | exact _x9 | exact _x10 | exact _x11
theorem c883 (_x2 : ¬ p false 0 2) (_x3 : ¬ p false 0 3) (_x4 : ¬ p false 0 4) (_x5 : ¬ p false 0 5) (_x7 : ¬ p false 1 2) (_x9 : ¬ p false 1 4) (_x10 : ¬ p false 1 5) (_x11 : ¬ p false 1 6) : False := by
  apply h.fail false 0 1 6 3 2 3 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x2 | exact _x3 | exact _x4 | exact _x5
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x7 | exact _x9 | exact _x10 | exact _x11
theorem c884 (_x2 : ¬ p false 0 2) (_x3 : ¬ p false 0 3) (_x4 : ¬ p false 0 4) (_x5 : ¬ p false 0 5) (_x7 : ¬ p false 1 2) (_x8 : ¬ p false 1 3) (_x10 : ¬ p false 1 5) (_x11 : ¬ p false 1 6) : False := by
  apply h.fail false 0 1 6 4 2 3 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x2 | exact _x3 | exact _x4 | exact _x5
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x7 | exact _x8 | exact _x10 | exact _x11
theorem c885 (_x2 : ¬ p false 0 2) (_x3 : ¬ p false 0 3) (_x4 : ¬ p false 0 4) (_x5 : ¬ p false 0 5) (_x7 : ¬ p false 1 2) (_x8 : ¬ p false 1 3) (_x9 : ¬ p false 1 4) (_x11 : ¬ p false 1 6) : False := by
  apply h.fail false 0 1 6 5 2 3 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x2 | exact _x3 | exact _x4 | exact _x5
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x7 | exact _x8 | exact _x9 | exact _x11
theorem c886 (_x2 : ¬ p false 0 2) (_x3 : ¬ p false 0 3) (_x4 : ¬ p false 0 4) (_x5 : ¬ p false 0 5) (_x7 : ¬ p false 1 2) (_x8 : ¬ p false 1 3) (_x9 : ¬ p false 1 4) (_x10 : ¬ p false 1 5) : False := by
  apply h.fail false 0 1 6 6 2 3 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x2 | exact _x3 | exact _x4 | exact _x5
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x7 | exact _x8 | exact _x9 | exact _x10
theorem c887 (_x24 : ¬ p true 0 3) (_x25 : ¬ p true 0 4) (_x26 : ¬ p true 0 5) (_x27 : ¬ p true 0 6) (_x29 : ¬ p true 1 3) (_x30 : ¬ p true 1 4) (_x31 : ¬ p true 1 5) (_x32 : ¬ p true 1 6) : False := by
  apply h.fail true 0 1 2 2 2 3 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x24 | exact _x25 | exact _x26 | exact _x27
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x29 | exact _x30 | exact _x31 | exact _x32
theorem c888 (_x24 : ¬ p true 0 3) (_x25 : ¬ p true 0 4) (_x26 : ¬ p true 0 5) (_x27 : ¬ p true 0 6) (_x28 : ¬ p true 1 2) (_x30 : ¬ p true 1 4) (_x31 : ¬ p true 1 5) (_x32 : ¬ p true 1 6) : False := by
  apply h.fail true 0 1 2 3 2 3 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x24 | exact _x25 | exact _x26 | exact _x27
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x28 | exact _x30 | exact _x31 | exact _x32
theorem c889 (_x24 : ¬ p true 0 3) (_x25 : ¬ p true 0 4) (_x26 : ¬ p true 0 5) (_x27 : ¬ p true 0 6) (_x28 : ¬ p true 1 2) (_x29 : ¬ p true 1 3) (_x31 : ¬ p true 1 5) (_x32 : ¬ p true 1 6) : False := by
  apply h.fail true 0 1 2 4 2 3 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x24 | exact _x25 | exact _x26 | exact _x27
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x28 | exact _x29 | exact _x31 | exact _x32
theorem c890 (_x24 : ¬ p true 0 3) (_x25 : ¬ p true 0 4) (_x26 : ¬ p true 0 5) (_x27 : ¬ p true 0 6) (_x28 : ¬ p true 1 2) (_x29 : ¬ p true 1 3) (_x30 : ¬ p true 1 4) (_x32 : ¬ p true 1 6) : False := by
  apply h.fail true 0 1 2 5 2 3 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x24 | exact _x25 | exact _x26 | exact _x27
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x28 | exact _x29 | exact _x30 | exact _x32
theorem c891 (_x24 : ¬ p true 0 3) (_x25 : ¬ p true 0 4) (_x26 : ¬ p true 0 5) (_x27 : ¬ p true 0 6) (_x28 : ¬ p true 1 2) (_x29 : ¬ p true 1 3) (_x30 : ¬ p true 1 4) (_x31 : ¬ p true 1 5) : False := by
  apply h.fail true 0 1 2 6 2 3 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x24 | exact _x25 | exact _x26 | exact _x27
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x28 | exact _x29 | exact _x30 | exact _x31
theorem c892 (_x23 : ¬ p true 0 2) (_x25 : ¬ p true 0 4) (_x26 : ¬ p true 0 5) (_x27 : ¬ p true 0 6) (_x29 : ¬ p true 1 3) (_x30 : ¬ p true 1 4) (_x31 : ¬ p true 1 5) (_x32 : ¬ p true 1 6) : False := by
  apply h.fail true 0 1 3 2 2 3 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x23 | exact _x25 | exact _x26 | exact _x27
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x29 | exact _x30 | exact _x31 | exact _x32
theorem c893 (_x23 : ¬ p true 0 2) (_x25 : ¬ p true 0 4) (_x26 : ¬ p true 0 5) (_x27 : ¬ p true 0 6) (_x28 : ¬ p true 1 2) (_x30 : ¬ p true 1 4) (_x31 : ¬ p true 1 5) (_x32 : ¬ p true 1 6) : False := by
  apply h.fail true 0 1 3 3 2 3 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x23 | exact _x25 | exact _x26 | exact _x27
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x28 | exact _x30 | exact _x31 | exact _x32
theorem c894 (_x23 : ¬ p true 0 2) (_x25 : ¬ p true 0 4) (_x26 : ¬ p true 0 5) (_x27 : ¬ p true 0 6) (_x28 : ¬ p true 1 2) (_x29 : ¬ p true 1 3) (_x31 : ¬ p true 1 5) (_x32 : ¬ p true 1 6) : False := by
  apply h.fail true 0 1 3 4 2 3 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x23 | exact _x25 | exact _x26 | exact _x27
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x28 | exact _x29 | exact _x31 | exact _x32
theorem c895 (_x23 : ¬ p true 0 2) (_x25 : ¬ p true 0 4) (_x26 : ¬ p true 0 5) (_x27 : ¬ p true 0 6) (_x28 : ¬ p true 1 2) (_x29 : ¬ p true 1 3) (_x30 : ¬ p true 1 4) (_x32 : ¬ p true 1 6) : False := by
  apply h.fail true 0 1 3 5 2 3 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x23 | exact _x25 | exact _x26 | exact _x27
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x28 | exact _x29 | exact _x30 | exact _x32
theorem c896 (_x23 : ¬ p true 0 2) (_x25 : ¬ p true 0 4) (_x26 : ¬ p true 0 5) (_x27 : ¬ p true 0 6) (_x28 : ¬ p true 1 2) (_x29 : ¬ p true 1 3) (_x30 : ¬ p true 1 4) (_x31 : ¬ p true 1 5) : False := by
  apply h.fail true 0 1 3 6 2 3 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x23 | exact _x25 | exact _x26 | exact _x27
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x28 | exact _x29 | exact _x30 | exact _x31
theorem c897 (_x23 : ¬ p true 0 2) (_x24 : ¬ p true 0 3) (_x26 : ¬ p true 0 5) (_x27 : ¬ p true 0 6) (_x29 : ¬ p true 1 3) (_x30 : ¬ p true 1 4) (_x31 : ¬ p true 1 5) (_x32 : ¬ p true 1 6) : False := by
  apply h.fail true 0 1 4 2 2 3 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x23 | exact _x24 | exact _x26 | exact _x27
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x29 | exact _x30 | exact _x31 | exact _x32
theorem c898 (_x23 : ¬ p true 0 2) (_x24 : ¬ p true 0 3) (_x26 : ¬ p true 0 5) (_x27 : ¬ p true 0 6) (_x28 : ¬ p true 1 2) (_x30 : ¬ p true 1 4) (_x31 : ¬ p true 1 5) (_x32 : ¬ p true 1 6) : False := by
  apply h.fail true 0 1 4 3 2 3 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x23 | exact _x24 | exact _x26 | exact _x27
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x28 | exact _x30 | exact _x31 | exact _x32
theorem c899 (_x23 : ¬ p true 0 2) (_x24 : ¬ p true 0 3) (_x26 : ¬ p true 0 5) (_x27 : ¬ p true 0 6) (_x28 : ¬ p true 1 2) (_x29 : ¬ p true 1 3) (_x31 : ¬ p true 1 5) (_x32 : ¬ p true 1 6) : False := by
  apply h.fail true 0 1 4 4 2 3 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x23 | exact _x24 | exact _x26 | exact _x27
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x28 | exact _x29 | exact _x31 | exact _x32
theorem c900 (_x23 : ¬ p true 0 2) (_x24 : ¬ p true 0 3) (_x26 : ¬ p true 0 5) (_x27 : ¬ p true 0 6) (_x28 : ¬ p true 1 2) (_x29 : ¬ p true 1 3) (_x30 : ¬ p true 1 4) (_x32 : ¬ p true 1 6) : False := by
  apply h.fail true 0 1 4 5 2 3 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x23 | exact _x24 | exact _x26 | exact _x27
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x28 | exact _x29 | exact _x30 | exact _x32
theorem c901 (_x23 : ¬ p true 0 2) (_x24 : ¬ p true 0 3) (_x26 : ¬ p true 0 5) (_x27 : ¬ p true 0 6) (_x28 : ¬ p true 1 2) (_x29 : ¬ p true 1 3) (_x30 : ¬ p true 1 4) (_x31 : ¬ p true 1 5) : False := by
  apply h.fail true 0 1 4 6 2 3 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x23 | exact _x24 | exact _x26 | exact _x27
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x28 | exact _x29 | exact _x30 | exact _x31
theorem c902 (_x23 : ¬ p true 0 2) (_x24 : ¬ p true 0 3) (_x25 : ¬ p true 0 4) (_x27 : ¬ p true 0 6) (_x29 : ¬ p true 1 3) (_x30 : ¬ p true 1 4) (_x31 : ¬ p true 1 5) (_x32 : ¬ p true 1 6) : False := by
  apply h.fail true 0 1 5 2 2 3 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x23 | exact _x24 | exact _x25 | exact _x27
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x29 | exact _x30 | exact _x31 | exact _x32
theorem c903 (_x23 : ¬ p true 0 2) (_x24 : ¬ p true 0 3) (_x25 : ¬ p true 0 4) (_x27 : ¬ p true 0 6) (_x28 : ¬ p true 1 2) (_x30 : ¬ p true 1 4) (_x31 : ¬ p true 1 5) (_x32 : ¬ p true 1 6) : False := by
  apply h.fail true 0 1 5 3 2 3 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x23 | exact _x24 | exact _x25 | exact _x27
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x28 | exact _x30 | exact _x31 | exact _x32
theorem c904 (_x23 : ¬ p true 0 2) (_x24 : ¬ p true 0 3) (_x25 : ¬ p true 0 4) (_x27 : ¬ p true 0 6) (_x28 : ¬ p true 1 2) (_x29 : ¬ p true 1 3) (_x31 : ¬ p true 1 5) (_x32 : ¬ p true 1 6) : False := by
  apply h.fail true 0 1 5 4 2 3 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x23 | exact _x24 | exact _x25 | exact _x27
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x28 | exact _x29 | exact _x31 | exact _x32
theorem c905 (_x23 : ¬ p true 0 2) (_x24 : ¬ p true 0 3) (_x25 : ¬ p true 0 4) (_x27 : ¬ p true 0 6) (_x28 : ¬ p true 1 2) (_x29 : ¬ p true 1 3) (_x30 : ¬ p true 1 4) (_x32 : ¬ p true 1 6) : False := by
  apply h.fail true 0 1 5 5 2 3 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x23 | exact _x24 | exact _x25 | exact _x27
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x28 | exact _x29 | exact _x30 | exact _x32
theorem c906 (_x23 : ¬ p true 0 2) (_x24 : ¬ p true 0 3) (_x25 : ¬ p true 0 4) (_x27 : ¬ p true 0 6) (_x28 : ¬ p true 1 2) (_x29 : ¬ p true 1 3) (_x30 : ¬ p true 1 4) (_x31 : ¬ p true 1 5) : False := by
  apply h.fail true 0 1 5 6 2 3 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x23 | exact _x24 | exact _x25 | exact _x27
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x28 | exact _x29 | exact _x30 | exact _x31
theorem c907 (_x23 : ¬ p true 0 2) (_x24 : ¬ p true 0 3) (_x25 : ¬ p true 0 4) (_x26 : ¬ p true 0 5) (_x29 : ¬ p true 1 3) (_x30 : ¬ p true 1 4) (_x31 : ¬ p true 1 5) (_x32 : ¬ p true 1 6) : False := by
  apply h.fail true 0 1 6 2 2 3 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x23 | exact _x24 | exact _x25 | exact _x26
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x29 | exact _x30 | exact _x31 | exact _x32
theorem c908 (_x23 : ¬ p true 0 2) (_x24 : ¬ p true 0 3) (_x25 : ¬ p true 0 4) (_x26 : ¬ p true 0 5) (_x28 : ¬ p true 1 2) (_x30 : ¬ p true 1 4) (_x31 : ¬ p true 1 5) (_x32 : ¬ p true 1 6) : False := by
  apply h.fail true 0 1 6 3 2 3 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x23 | exact _x24 | exact _x25 | exact _x26
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x28 | exact _x30 | exact _x31 | exact _x32
theorem c909 (_x23 : ¬ p true 0 2) (_x24 : ¬ p true 0 3) (_x25 : ¬ p true 0 4) (_x26 : ¬ p true 0 5) (_x28 : ¬ p true 1 2) (_x29 : ¬ p true 1 3) (_x31 : ¬ p true 1 5) (_x32 : ¬ p true 1 6) : False := by
  apply h.fail true 0 1 6 4 2 3 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x23 | exact _x24 | exact _x25 | exact _x26
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x28 | exact _x29 | exact _x31 | exact _x32
theorem c910 (_x23 : ¬ p true 0 2) (_x24 : ¬ p true 0 3) (_x25 : ¬ p true 0 4) (_x26 : ¬ p true 0 5) (_x28 : ¬ p true 1 2) (_x29 : ¬ p true 1 3) (_x30 : ¬ p true 1 4) (_x32 : ¬ p true 1 6) : False := by
  apply h.fail true 0 1 6 5 2 3 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x23 | exact _x24 | exact _x25 | exact _x26
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x28 | exact _x29 | exact _x30 | exact _x32
theorem c911 (_x23 : ¬ p true 0 2) (_x24 : ¬ p true 0 3) (_x25 : ¬ p true 0 4) (_x26 : ¬ p true 0 5) (_x28 : ¬ p true 1 2) (_x29 : ¬ p true 1 3) (_x30 : ¬ p true 1 4) (_x31 : ¬ p true 1 5) : False := by
  apply h.fail true 0 1 6 6 2 3 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x23 | exact _x24 | exact _x25 | exact _x26
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x28 | exact _x29 | exact _x30 | exact _x31
theorem c912 (_x3 : ¬ p false 0 3) (_x4 : ¬ p false 0 4) (_x5 : ¬ p false 0 5) (_x6 : ¬ p false 0 6) (_x12 : ¬ p false 2 3) (_x13 : ¬ p false 2 4) (_x14 : ¬ p false 2 5) (_x15 : ¬ p false 2 6) : False := by
  apply h.fail false 0 2 1 1 1 3 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x3 | exact _x4 | exact _x5 | exact _x6
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x12 | exact _x13 | exact _x14 | exact _x15
theorem c913 (_x3 : ¬ p false 0 3) (_x4 : ¬ p false 0 4) (_x5 : ¬ p false 0 5) (_x6 : ¬ p false 0 6) (_x7 : ¬ p false 1 2) (_x13 : ¬ p false 2 4) (_x14 : ¬ p false 2 5) (_x15 : ¬ p false 2 6) : False := by
  apply h.fail false 0 2 1 3 1 3 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x3 | exact _x4 | exact _x5 | exact _x6
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x7 | exact _x13 | exact _x14 | exact _x15
theorem c914 (_x3 : ¬ p false 0 3) (_x4 : ¬ p false 0 4) (_x5 : ¬ p false 0 5) (_x6 : ¬ p false 0 6) (_x7 : ¬ p false 1 2) (_x12 : ¬ p false 2 3) (_x14 : ¬ p false 2 5) (_x15 : ¬ p false 2 6) : False := by
  apply h.fail false 0 2 1 4 1 3 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x3 | exact _x4 | exact _x5 | exact _x6
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x7 | exact _x12 | exact _x14 | exact _x15
theorem c915 (_x3 : ¬ p false 0 3) (_x4 : ¬ p false 0 4) (_x5 : ¬ p false 0 5) (_x6 : ¬ p false 0 6) (_x7 : ¬ p false 1 2) (_x12 : ¬ p false 2 3) (_x13 : ¬ p false 2 4) (_x15 : ¬ p false 2 6) : False := by
  apply h.fail false 0 2 1 5 1 3 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x3 | exact _x4 | exact _x5 | exact _x6
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x7 | exact _x12 | exact _x13 | exact _x15
theorem c916 (_x3 : ¬ p false 0 3) (_x4 : ¬ p false 0 4) (_x5 : ¬ p false 0 5) (_x6 : ¬ p false 0 6) (_x7 : ¬ p false 1 2) (_x12 : ¬ p false 2 3) (_x13 : ¬ p false 2 4) (_x14 : ¬ p false 2 5) : False := by
  apply h.fail false 0 2 1 6 1 3 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x3 | exact _x4 | exact _x5 | exact _x6
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x7 | exact _x12 | exact _x13 | exact _x14
theorem c917 (_x1 : ¬ p false 0 1) (_x4 : ¬ p false 0 4) (_x5 : ¬ p false 0 5) (_x6 : ¬ p false 0 6) (_x12 : ¬ p false 2 3) (_x13 : ¬ p false 2 4) (_x14 : ¬ p false 2 5) (_x15 : ¬ p false 2 6) : False := by
  apply h.fail false 0 2 3 1 1 3 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x1 | exact _x4 | exact _x5 | exact _x6
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x12 | exact _x13 | exact _x14 | exact _x15
theorem c918 (_x1 : ¬ p false 0 1) (_x4 : ¬ p false 0 4) (_x5 : ¬ p false 0 5) (_x6 : ¬ p false 0 6) (_x7 : ¬ p false 1 2) (_x13 : ¬ p false 2 4) (_x14 : ¬ p false 2 5) (_x15 : ¬ p false 2 6) : False := by
  apply h.fail false 0 2 3 3 1 3 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x1 | exact _x4 | exact _x5 | exact _x6
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x7 | exact _x13 | exact _x14 | exact _x15
theorem c919 (_x1 : ¬ p false 0 1) (_x4 : ¬ p false 0 4) (_x5 : ¬ p false 0 5) (_x6 : ¬ p false 0 6) (_x7 : ¬ p false 1 2) (_x12 : ¬ p false 2 3) (_x14 : ¬ p false 2 5) (_x15 : ¬ p false 2 6) : False := by
  apply h.fail false 0 2 3 4 1 3 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x1 | exact _x4 | exact _x5 | exact _x6
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x7 | exact _x12 | exact _x14 | exact _x15
theorem c920 (_x1 : ¬ p false 0 1) (_x4 : ¬ p false 0 4) (_x5 : ¬ p false 0 5) (_x6 : ¬ p false 0 6) (_x7 : ¬ p false 1 2) (_x12 : ¬ p false 2 3) (_x13 : ¬ p false 2 4) (_x15 : ¬ p false 2 6) : False := by
  apply h.fail false 0 2 3 5 1 3 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x1 | exact _x4 | exact _x5 | exact _x6
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x7 | exact _x12 | exact _x13 | exact _x15
theorem c921 (_x1 : ¬ p false 0 1) (_x4 : ¬ p false 0 4) (_x5 : ¬ p false 0 5) (_x6 : ¬ p false 0 6) (_x7 : ¬ p false 1 2) (_x12 : ¬ p false 2 3) (_x13 : ¬ p false 2 4) (_x14 : ¬ p false 2 5) : False := by
  apply h.fail false 0 2 3 6 1 3 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x1 | exact _x4 | exact _x5 | exact _x6
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x7 | exact _x12 | exact _x13 | exact _x14
theorem c922 (_x1 : ¬ p false 0 1) (_x3 : ¬ p false 0 3) (_x5 : ¬ p false 0 5) (_x6 : ¬ p false 0 6) (_x12 : ¬ p false 2 3) (_x13 : ¬ p false 2 4) (_x14 : ¬ p false 2 5) (_x15 : ¬ p false 2 6) : False := by
  apply h.fail false 0 2 4 1 1 3 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x1 | exact _x3 | exact _x5 | exact _x6
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x12 | exact _x13 | exact _x14 | exact _x15
theorem c923 (_x1 : ¬ p false 0 1) (_x3 : ¬ p false 0 3) (_x5 : ¬ p false 0 5) (_x6 : ¬ p false 0 6) (_x7 : ¬ p false 1 2) (_x13 : ¬ p false 2 4) (_x14 : ¬ p false 2 5) (_x15 : ¬ p false 2 6) : False := by
  apply h.fail false 0 2 4 3 1 3 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x1 | exact _x3 | exact _x5 | exact _x6
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x7 | exact _x13 | exact _x14 | exact _x15
theorem c924 (_x1 : ¬ p false 0 1) (_x3 : ¬ p false 0 3) (_x5 : ¬ p false 0 5) (_x6 : ¬ p false 0 6) (_x7 : ¬ p false 1 2) (_x12 : ¬ p false 2 3) (_x14 : ¬ p false 2 5) (_x15 : ¬ p false 2 6) : False := by
  apply h.fail false 0 2 4 4 1 3 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x1 | exact _x3 | exact _x5 | exact _x6
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x7 | exact _x12 | exact _x14 | exact _x15
theorem c925 (_x1 : ¬ p false 0 1) (_x3 : ¬ p false 0 3) (_x5 : ¬ p false 0 5) (_x6 : ¬ p false 0 6) (_x7 : ¬ p false 1 2) (_x12 : ¬ p false 2 3) (_x13 : ¬ p false 2 4) (_x15 : ¬ p false 2 6) : False := by
  apply h.fail false 0 2 4 5 1 3 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x1 | exact _x3 | exact _x5 | exact _x6
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x7 | exact _x12 | exact _x13 | exact _x15
theorem c926 (_x1 : ¬ p false 0 1) (_x3 : ¬ p false 0 3) (_x5 : ¬ p false 0 5) (_x6 : ¬ p false 0 6) (_x7 : ¬ p false 1 2) (_x12 : ¬ p false 2 3) (_x13 : ¬ p false 2 4) (_x14 : ¬ p false 2 5) : False := by
  apply h.fail false 0 2 4 6 1 3 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x1 | exact _x3 | exact _x5 | exact _x6
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x7 | exact _x12 | exact _x13 | exact _x14
theorem c927 (_x1 : ¬ p false 0 1) (_x3 : ¬ p false 0 3) (_x4 : ¬ p false 0 4) (_x6 : ¬ p false 0 6) (_x12 : ¬ p false 2 3) (_x13 : ¬ p false 2 4) (_x14 : ¬ p false 2 5) (_x15 : ¬ p false 2 6) : False := by
  apply h.fail false 0 2 5 1 1 3 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x1 | exact _x3 | exact _x4 | exact _x6
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x12 | exact _x13 | exact _x14 | exact _x15
theorem c928 (_x1 : ¬ p false 0 1) (_x3 : ¬ p false 0 3) (_x4 : ¬ p false 0 4) (_x6 : ¬ p false 0 6) (_x7 : ¬ p false 1 2) (_x13 : ¬ p false 2 4) (_x14 : ¬ p false 2 5) (_x15 : ¬ p false 2 6) : False := by
  apply h.fail false 0 2 5 3 1 3 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x1 | exact _x3 | exact _x4 | exact _x6
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x7 | exact _x13 | exact _x14 | exact _x15
theorem c929 (_x1 : ¬ p false 0 1) (_x3 : ¬ p false 0 3) (_x4 : ¬ p false 0 4) (_x6 : ¬ p false 0 6) (_x7 : ¬ p false 1 2) (_x12 : ¬ p false 2 3) (_x14 : ¬ p false 2 5) (_x15 : ¬ p false 2 6) : False := by
  apply h.fail false 0 2 5 4 1 3 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x1 | exact _x3 | exact _x4 | exact _x6
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x7 | exact _x12 | exact _x14 | exact _x15
theorem c930 (_x1 : ¬ p false 0 1) (_x3 : ¬ p false 0 3) (_x4 : ¬ p false 0 4) (_x6 : ¬ p false 0 6) (_x7 : ¬ p false 1 2) (_x12 : ¬ p false 2 3) (_x13 : ¬ p false 2 4) (_x15 : ¬ p false 2 6) : False := by
  apply h.fail false 0 2 5 5 1 3 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x1 | exact _x3 | exact _x4 | exact _x6
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x7 | exact _x12 | exact _x13 | exact _x15
theorem c931 (_x1 : ¬ p false 0 1) (_x3 : ¬ p false 0 3) (_x4 : ¬ p false 0 4) (_x6 : ¬ p false 0 6) (_x7 : ¬ p false 1 2) (_x12 : ¬ p false 2 3) (_x13 : ¬ p false 2 4) (_x14 : ¬ p false 2 5) : False := by
  apply h.fail false 0 2 5 6 1 3 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x1 | exact _x3 | exact _x4 | exact _x6
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x7 | exact _x12 | exact _x13 | exact _x14
theorem c932 (_x1 : ¬ p false 0 1) (_x3 : ¬ p false 0 3) (_x4 : ¬ p false 0 4) (_x5 : ¬ p false 0 5) (_x12 : ¬ p false 2 3) (_x13 : ¬ p false 2 4) (_x14 : ¬ p false 2 5) (_x15 : ¬ p false 2 6) : False := by
  apply h.fail false 0 2 6 1 1 3 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x1 | exact _x3 | exact _x4 | exact _x5
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x12 | exact _x13 | exact _x14 | exact _x15
theorem c933 (_x1 : ¬ p false 0 1) (_x3 : ¬ p false 0 3) (_x4 : ¬ p false 0 4) (_x5 : ¬ p false 0 5) (_x7 : ¬ p false 1 2) (_x13 : ¬ p false 2 4) (_x14 : ¬ p false 2 5) (_x15 : ¬ p false 2 6) : False := by
  apply h.fail false 0 2 6 3 1 3 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x1 | exact _x3 | exact _x4 | exact _x5
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x7 | exact _x13 | exact _x14 | exact _x15
theorem c934 (_x1 : ¬ p false 0 1) (_x3 : ¬ p false 0 3) (_x4 : ¬ p false 0 4) (_x5 : ¬ p false 0 5) (_x7 : ¬ p false 1 2) (_x12 : ¬ p false 2 3) (_x14 : ¬ p false 2 5) (_x15 : ¬ p false 2 6) : False := by
  apply h.fail false 0 2 6 4 1 3 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x1 | exact _x3 | exact _x4 | exact _x5
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x7 | exact _x12 | exact _x14 | exact _x15
theorem c935 (_x1 : ¬ p false 0 1) (_x3 : ¬ p false 0 3) (_x4 : ¬ p false 0 4) (_x5 : ¬ p false 0 5) (_x7 : ¬ p false 1 2) (_x12 : ¬ p false 2 3) (_x13 : ¬ p false 2 4) (_x15 : ¬ p false 2 6) : False := by
  apply h.fail false 0 2 6 5 1 3 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x1 | exact _x3 | exact _x4 | exact _x5
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x7 | exact _x12 | exact _x13 | exact _x15
theorem c936 (_x1 : ¬ p false 0 1) (_x3 : ¬ p false 0 3) (_x4 : ¬ p false 0 4) (_x5 : ¬ p false 0 5) (_x7 : ¬ p false 1 2) (_x12 : ¬ p false 2 3) (_x13 : ¬ p false 2 4) (_x14 : ¬ p false 2 5) : False := by
  apply h.fail false 0 2 6 6 1 3 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x1 | exact _x3 | exact _x4 | exact _x5
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x7 | exact _x12 | exact _x13 | exact _x14
theorem c937 (_x24 : ¬ p true 0 3) (_x25 : ¬ p true 0 4) (_x26 : ¬ p true 0 5) (_x27 : ¬ p true 0 6) (_x33 : ¬ p true 2 3) (_x34 : ¬ p true 2 4) (_x35 : ¬ p true 2 5) (_x36 : ¬ p true 2 6) : False := by
  apply h.fail true 0 2 1 1 1 3 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x24 | exact _x25 | exact _x26 | exact _x27
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x33 | exact _x34 | exact _x35 | exact _x36
theorem c938 (_x24 : ¬ p true 0 3) (_x25 : ¬ p true 0 4) (_x26 : ¬ p true 0 5) (_x27 : ¬ p true 0 6) (_x28 : ¬ p true 1 2) (_x34 : ¬ p true 2 4) (_x35 : ¬ p true 2 5) (_x36 : ¬ p true 2 6) : False := by
  apply h.fail true 0 2 1 3 1 3 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x24 | exact _x25 | exact _x26 | exact _x27
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x28 | exact _x34 | exact _x35 | exact _x36
theorem c939 (_x24 : ¬ p true 0 3) (_x25 : ¬ p true 0 4) (_x26 : ¬ p true 0 5) (_x27 : ¬ p true 0 6) (_x28 : ¬ p true 1 2) (_x33 : ¬ p true 2 3) (_x35 : ¬ p true 2 5) (_x36 : ¬ p true 2 6) : False := by
  apply h.fail true 0 2 1 4 1 3 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x24 | exact _x25 | exact _x26 | exact _x27
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x28 | exact _x33 | exact _x35 | exact _x36
theorem c940 (_x24 : ¬ p true 0 3) (_x25 : ¬ p true 0 4) (_x26 : ¬ p true 0 5) (_x27 : ¬ p true 0 6) (_x28 : ¬ p true 1 2) (_x33 : ¬ p true 2 3) (_x34 : ¬ p true 2 4) (_x36 : ¬ p true 2 6) : False := by
  apply h.fail true 0 2 1 5 1 3 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x24 | exact _x25 | exact _x26 | exact _x27
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x28 | exact _x33 | exact _x34 | exact _x36
theorem c941 (_x24 : ¬ p true 0 3) (_x25 : ¬ p true 0 4) (_x26 : ¬ p true 0 5) (_x27 : ¬ p true 0 6) (_x28 : ¬ p true 1 2) (_x33 : ¬ p true 2 3) (_x34 : ¬ p true 2 4) (_x35 : ¬ p true 2 5) : False := by
  apply h.fail true 0 2 1 6 1 3 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x24 | exact _x25 | exact _x26 | exact _x27
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x28 | exact _x33 | exact _x34 | exact _x35
theorem c942 (_x22 : ¬ p true 0 1) (_x25 : ¬ p true 0 4) (_x26 : ¬ p true 0 5) (_x27 : ¬ p true 0 6) (_x33 : ¬ p true 2 3) (_x34 : ¬ p true 2 4) (_x35 : ¬ p true 2 5) (_x36 : ¬ p true 2 6) : False := by
  apply h.fail true 0 2 3 1 1 3 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x22 | exact _x25 | exact _x26 | exact _x27
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x33 | exact _x34 | exact _x35 | exact _x36
theorem c943 (_x22 : ¬ p true 0 1) (_x25 : ¬ p true 0 4) (_x26 : ¬ p true 0 5) (_x27 : ¬ p true 0 6) (_x28 : ¬ p true 1 2) (_x34 : ¬ p true 2 4) (_x35 : ¬ p true 2 5) (_x36 : ¬ p true 2 6) : False := by
  apply h.fail true 0 2 3 3 1 3 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x22 | exact _x25 | exact _x26 | exact _x27
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x28 | exact _x34 | exact _x35 | exact _x36
theorem c944 (_x22 : ¬ p true 0 1) (_x25 : ¬ p true 0 4) (_x26 : ¬ p true 0 5) (_x27 : ¬ p true 0 6) (_x28 : ¬ p true 1 2) (_x33 : ¬ p true 2 3) (_x35 : ¬ p true 2 5) (_x36 : ¬ p true 2 6) : False := by
  apply h.fail true 0 2 3 4 1 3 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x22 | exact _x25 | exact _x26 | exact _x27
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x28 | exact _x33 | exact _x35 | exact _x36
theorem c945 (_x22 : ¬ p true 0 1) (_x25 : ¬ p true 0 4) (_x26 : ¬ p true 0 5) (_x27 : ¬ p true 0 6) (_x28 : ¬ p true 1 2) (_x33 : ¬ p true 2 3) (_x34 : ¬ p true 2 4) (_x36 : ¬ p true 2 6) : False := by
  apply h.fail true 0 2 3 5 1 3 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x22 | exact _x25 | exact _x26 | exact _x27
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x28 | exact _x33 | exact _x34 | exact _x36
theorem c946 (_x22 : ¬ p true 0 1) (_x25 : ¬ p true 0 4) (_x26 : ¬ p true 0 5) (_x27 : ¬ p true 0 6) (_x28 : ¬ p true 1 2) (_x33 : ¬ p true 2 3) (_x34 : ¬ p true 2 4) (_x35 : ¬ p true 2 5) : False := by
  apply h.fail true 0 2 3 6 1 3 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x22 | exact _x25 | exact _x26 | exact _x27
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x28 | exact _x33 | exact _x34 | exact _x35
theorem c947 (_x22 : ¬ p true 0 1) (_x24 : ¬ p true 0 3) (_x26 : ¬ p true 0 5) (_x27 : ¬ p true 0 6) (_x33 : ¬ p true 2 3) (_x34 : ¬ p true 2 4) (_x35 : ¬ p true 2 5) (_x36 : ¬ p true 2 6) : False := by
  apply h.fail true 0 2 4 1 1 3 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x22 | exact _x24 | exact _x26 | exact _x27
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x33 | exact _x34 | exact _x35 | exact _x36
theorem c948 (_x22 : ¬ p true 0 1) (_x24 : ¬ p true 0 3) (_x26 : ¬ p true 0 5) (_x27 : ¬ p true 0 6) (_x28 : ¬ p true 1 2) (_x34 : ¬ p true 2 4) (_x35 : ¬ p true 2 5) (_x36 : ¬ p true 2 6) : False := by
  apply h.fail true 0 2 4 3 1 3 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x22 | exact _x24 | exact _x26 | exact _x27
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x28 | exact _x34 | exact _x35 | exact _x36
theorem c949 (_x22 : ¬ p true 0 1) (_x24 : ¬ p true 0 3) (_x26 : ¬ p true 0 5) (_x27 : ¬ p true 0 6) (_x28 : ¬ p true 1 2) (_x33 : ¬ p true 2 3) (_x35 : ¬ p true 2 5) (_x36 : ¬ p true 2 6) : False := by
  apply h.fail true 0 2 4 4 1 3 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x22 | exact _x24 | exact _x26 | exact _x27
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x28 | exact _x33 | exact _x35 | exact _x36
theorem c950 (_x22 : ¬ p true 0 1) (_x24 : ¬ p true 0 3) (_x26 : ¬ p true 0 5) (_x27 : ¬ p true 0 6) (_x28 : ¬ p true 1 2) (_x33 : ¬ p true 2 3) (_x34 : ¬ p true 2 4) (_x36 : ¬ p true 2 6) : False := by
  apply h.fail true 0 2 4 5 1 3 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x22 | exact _x24 | exact _x26 | exact _x27
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x28 | exact _x33 | exact _x34 | exact _x36
theorem c951 (_x22 : ¬ p true 0 1) (_x24 : ¬ p true 0 3) (_x26 : ¬ p true 0 5) (_x27 : ¬ p true 0 6) (_x28 : ¬ p true 1 2) (_x33 : ¬ p true 2 3) (_x34 : ¬ p true 2 4) (_x35 : ¬ p true 2 5) : False := by
  apply h.fail true 0 2 4 6 1 3 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x22 | exact _x24 | exact _x26 | exact _x27
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x28 | exact _x33 | exact _x34 | exact _x35
theorem c952 (_x22 : ¬ p true 0 1) (_x24 : ¬ p true 0 3) (_x25 : ¬ p true 0 4) (_x27 : ¬ p true 0 6) (_x33 : ¬ p true 2 3) (_x34 : ¬ p true 2 4) (_x35 : ¬ p true 2 5) (_x36 : ¬ p true 2 6) : False := by
  apply h.fail true 0 2 5 1 1 3 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x22 | exact _x24 | exact _x25 | exact _x27
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x33 | exact _x34 | exact _x35 | exact _x36
theorem c953 (_x22 : ¬ p true 0 1) (_x24 : ¬ p true 0 3) (_x25 : ¬ p true 0 4) (_x27 : ¬ p true 0 6) (_x28 : ¬ p true 1 2) (_x34 : ¬ p true 2 4) (_x35 : ¬ p true 2 5) (_x36 : ¬ p true 2 6) : False := by
  apply h.fail true 0 2 5 3 1 3 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x22 | exact _x24 | exact _x25 | exact _x27
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x28 | exact _x34 | exact _x35 | exact _x36
theorem c954 (_x22 : ¬ p true 0 1) (_x24 : ¬ p true 0 3) (_x25 : ¬ p true 0 4) (_x27 : ¬ p true 0 6) (_x28 : ¬ p true 1 2) (_x33 : ¬ p true 2 3) (_x35 : ¬ p true 2 5) (_x36 : ¬ p true 2 6) : False := by
  apply h.fail true 0 2 5 4 1 3 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x22 | exact _x24 | exact _x25 | exact _x27
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x28 | exact _x33 | exact _x35 | exact _x36
theorem c955 (_x22 : ¬ p true 0 1) (_x24 : ¬ p true 0 3) (_x25 : ¬ p true 0 4) (_x27 : ¬ p true 0 6) (_x28 : ¬ p true 1 2) (_x33 : ¬ p true 2 3) (_x34 : ¬ p true 2 4) (_x36 : ¬ p true 2 6) : False := by
  apply h.fail true 0 2 5 5 1 3 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x22 | exact _x24 | exact _x25 | exact _x27
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x28 | exact _x33 | exact _x34 | exact _x36
theorem c956 (_x22 : ¬ p true 0 1) (_x24 : ¬ p true 0 3) (_x25 : ¬ p true 0 4) (_x27 : ¬ p true 0 6) (_x28 : ¬ p true 1 2) (_x33 : ¬ p true 2 3) (_x34 : ¬ p true 2 4) (_x35 : ¬ p true 2 5) : False := by
  apply h.fail true 0 2 5 6 1 3 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x22 | exact _x24 | exact _x25 | exact _x27
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x28 | exact _x33 | exact _x34 | exact _x35
theorem c957 (_x22 : ¬ p true 0 1) (_x24 : ¬ p true 0 3) (_x25 : ¬ p true 0 4) (_x26 : ¬ p true 0 5) (_x33 : ¬ p true 2 3) (_x34 : ¬ p true 2 4) (_x35 : ¬ p true 2 5) (_x36 : ¬ p true 2 6) : False := by
  apply h.fail true 0 2 6 1 1 3 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x22 | exact _x24 | exact _x25 | exact _x26
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x33 | exact _x34 | exact _x35 | exact _x36
theorem c958 (_x22 : ¬ p true 0 1) (_x24 : ¬ p true 0 3) (_x25 : ¬ p true 0 4) (_x26 : ¬ p true 0 5) (_x28 : ¬ p true 1 2) (_x34 : ¬ p true 2 4) (_x35 : ¬ p true 2 5) (_x36 : ¬ p true 2 6) : False := by
  apply h.fail true 0 2 6 3 1 3 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x22 | exact _x24 | exact _x25 | exact _x26
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x28 | exact _x34 | exact _x35 | exact _x36
theorem c959 (_x22 : ¬ p true 0 1) (_x24 : ¬ p true 0 3) (_x25 : ¬ p true 0 4) (_x26 : ¬ p true 0 5) (_x28 : ¬ p true 1 2) (_x33 : ¬ p true 2 3) (_x35 : ¬ p true 2 5) (_x36 : ¬ p true 2 6) : False := by
  apply h.fail true 0 2 6 4 1 3 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x22 | exact _x24 | exact _x25 | exact _x26
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x28 | exact _x33 | exact _x35 | exact _x36
theorem c960 (_x22 : ¬ p true 0 1) (_x24 : ¬ p true 0 3) (_x25 : ¬ p true 0 4) (_x26 : ¬ p true 0 5) (_x28 : ¬ p true 1 2) (_x33 : ¬ p true 2 3) (_x34 : ¬ p true 2 4) (_x36 : ¬ p true 2 6) : False := by
  apply h.fail true 0 2 6 5 1 3 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x22 | exact _x24 | exact _x25 | exact _x26
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x28 | exact _x33 | exact _x34 | exact _x36
theorem c961 (_x22 : ¬ p true 0 1) (_x24 : ¬ p true 0 3) (_x25 : ¬ p true 0 4) (_x26 : ¬ p true 0 5) (_x28 : ¬ p true 1 2) (_x33 : ¬ p true 2 3) (_x34 : ¬ p true 2 4) (_x35 : ¬ p true 2 5) : False := by
  apply h.fail true 0 2 6 6 1 3 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x22 | exact _x24 | exact _x25 | exact _x26
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x28 | exact _x33 | exact _x34 | exact _x35
theorem c962 (_x2 : ¬ p false 0 2) (_x4 : ¬ p false 0 4) (_x5 : ¬ p false 0 5) (_x6 : ¬ p false 0 6) (_x12 : ¬ p false 2 3) (_x16 : ¬ p false 3 4) (_x17 : ¬ p false 3 5) (_x18 : ¬ p false 3 6) : False := by
  apply h.fail false 0 3 1 1 1 2 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x2 | exact _x4 | exact _x5 | exact _x6
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x12 | exact _x16 | exact _x17 | exact _x18
theorem c963 (_x2 : ¬ p false 0 2) (_x4 : ¬ p false 0 4) (_x5 : ¬ p false 0 5) (_x6 : ¬ p false 0 6) (_x8 : ¬ p false 1 3) (_x16 : ¬ p false 3 4) (_x17 : ¬ p false 3 5) (_x18 : ¬ p false 3 6) : False := by
  apply h.fail false 0 3 1 2 1 2 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x2 | exact _x4 | exact _x5 | exact _x6
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x8 | exact _x16 | exact _x17 | exact _x18
theorem c964 (_x2 : ¬ p false 0 2) (_x4 : ¬ p false 0 4) (_x5 : ¬ p false 0 5) (_x6 : ¬ p false 0 6) (_x8 : ¬ p false 1 3) (_x12 : ¬ p false 2 3) (_x17 : ¬ p false 3 5) (_x18 : ¬ p false 3 6) : False := by
  apply h.fail false 0 3 1 4 1 2 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x2 | exact _x4 | exact _x5 | exact _x6
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x8 | exact _x12 | exact _x17 | exact _x18
theorem c965 (_x2 : ¬ p false 0 2) (_x4 : ¬ p false 0 4) (_x5 : ¬ p false 0 5) (_x6 : ¬ p false 0 6) (_x8 : ¬ p false 1 3) (_x12 : ¬ p false 2 3) (_x16 : ¬ p false 3 4) (_x18 : ¬ p false 3 6) : False := by
  apply h.fail false 0 3 1 5 1 2 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x2 | exact _x4 | exact _x5 | exact _x6
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x8 | exact _x12 | exact _x16 | exact _x18
theorem c966 (_x2 : ¬ p false 0 2) (_x4 : ¬ p false 0 4) (_x5 : ¬ p false 0 5) (_x6 : ¬ p false 0 6) (_x8 : ¬ p false 1 3) (_x12 : ¬ p false 2 3) (_x16 : ¬ p false 3 4) (_x17 : ¬ p false 3 5) : False := by
  apply h.fail false 0 3 1 6 1 2 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x2 | exact _x4 | exact _x5 | exact _x6
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x8 | exact _x12 | exact _x16 | exact _x17
theorem c967 (_x1 : ¬ p false 0 1) (_x4 : ¬ p false 0 4) (_x5 : ¬ p false 0 5) (_x6 : ¬ p false 0 6) (_x12 : ¬ p false 2 3) (_x16 : ¬ p false 3 4) (_x17 : ¬ p false 3 5) (_x18 : ¬ p false 3 6) : False := by
  apply h.fail false 0 3 2 1 1 2 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x1 | exact _x4 | exact _x5 | exact _x6
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x12 | exact _x16 | exact _x17 | exact _x18
theorem c968 (_x1 : ¬ p false 0 1) (_x4 : ¬ p false 0 4) (_x5 : ¬ p false 0 5) (_x6 : ¬ p false 0 6) (_x8 : ¬ p false 1 3) (_x16 : ¬ p false 3 4) (_x17 : ¬ p false 3 5) (_x18 : ¬ p false 3 6) : False := by
  apply h.fail false 0 3 2 2 1 2 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x1 | exact _x4 | exact _x5 | exact _x6
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x8 | exact _x16 | exact _x17 | exact _x18
theorem c969 (_x1 : ¬ p false 0 1) (_x4 : ¬ p false 0 4) (_x5 : ¬ p false 0 5) (_x6 : ¬ p false 0 6) (_x8 : ¬ p false 1 3) (_x12 : ¬ p false 2 3) (_x17 : ¬ p false 3 5) (_x18 : ¬ p false 3 6) : False := by
  apply h.fail false 0 3 2 4 1 2 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x1 | exact _x4 | exact _x5 | exact _x6
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x8 | exact _x12 | exact _x17 | exact _x18
theorem c970 (_x1 : ¬ p false 0 1) (_x4 : ¬ p false 0 4) (_x5 : ¬ p false 0 5) (_x6 : ¬ p false 0 6) (_x8 : ¬ p false 1 3) (_x12 : ¬ p false 2 3) (_x16 : ¬ p false 3 4) (_x18 : ¬ p false 3 6) : False := by
  apply h.fail false 0 3 2 5 1 2 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x1 | exact _x4 | exact _x5 | exact _x6
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x8 | exact _x12 | exact _x16 | exact _x18
theorem c971 (_x1 : ¬ p false 0 1) (_x4 : ¬ p false 0 4) (_x5 : ¬ p false 0 5) (_x6 : ¬ p false 0 6) (_x8 : ¬ p false 1 3) (_x12 : ¬ p false 2 3) (_x16 : ¬ p false 3 4) (_x17 : ¬ p false 3 5) : False := by
  apply h.fail false 0 3 2 6 1 2 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x1 | exact _x4 | exact _x5 | exact _x6
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x8 | exact _x12 | exact _x16 | exact _x17
theorem c972 (_x1 : ¬ p false 0 1) (_x2 : ¬ p false 0 2) (_x5 : ¬ p false 0 5) (_x6 : ¬ p false 0 6) (_x12 : ¬ p false 2 3) (_x16 : ¬ p false 3 4) (_x17 : ¬ p false 3 5) (_x18 : ¬ p false 3 6) : False := by
  apply h.fail false 0 3 4 1 1 2 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x1 | exact _x2 | exact _x5 | exact _x6
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x12 | exact _x16 | exact _x17 | exact _x18
theorem c973 (_x1 : ¬ p false 0 1) (_x2 : ¬ p false 0 2) (_x5 : ¬ p false 0 5) (_x6 : ¬ p false 0 6) (_x8 : ¬ p false 1 3) (_x16 : ¬ p false 3 4) (_x17 : ¬ p false 3 5) (_x18 : ¬ p false 3 6) : False := by
  apply h.fail false 0 3 4 2 1 2 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x1 | exact _x2 | exact _x5 | exact _x6
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x8 | exact _x16 | exact _x17 | exact _x18
theorem c974 (_x1 : ¬ p false 0 1) (_x2 : ¬ p false 0 2) (_x5 : ¬ p false 0 5) (_x6 : ¬ p false 0 6) (_x8 : ¬ p false 1 3) (_x12 : ¬ p false 2 3) (_x17 : ¬ p false 3 5) (_x18 : ¬ p false 3 6) : False := by
  apply h.fail false 0 3 4 4 1 2 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x1 | exact _x2 | exact _x5 | exact _x6
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x8 | exact _x12 | exact _x17 | exact _x18
theorem c975 (_x1 : ¬ p false 0 1) (_x2 : ¬ p false 0 2) (_x5 : ¬ p false 0 5) (_x6 : ¬ p false 0 6) (_x8 : ¬ p false 1 3) (_x12 : ¬ p false 2 3) (_x16 : ¬ p false 3 4) (_x18 : ¬ p false 3 6) : False := by
  apply h.fail false 0 3 4 5 1 2 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x1 | exact _x2 | exact _x5 | exact _x6
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x8 | exact _x12 | exact _x16 | exact _x18
theorem c976 (_x1 : ¬ p false 0 1) (_x2 : ¬ p false 0 2) (_x5 : ¬ p false 0 5) (_x6 : ¬ p false 0 6) (_x8 : ¬ p false 1 3) (_x12 : ¬ p false 2 3) (_x16 : ¬ p false 3 4) (_x17 : ¬ p false 3 5) : False := by
  apply h.fail false 0 3 4 6 1 2 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x1 | exact _x2 | exact _x5 | exact _x6
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x8 | exact _x12 | exact _x16 | exact _x17
theorem c977 (_x1 : ¬ p false 0 1) (_x2 : ¬ p false 0 2) (_x4 : ¬ p false 0 4) (_x6 : ¬ p false 0 6) (_x12 : ¬ p false 2 3) (_x16 : ¬ p false 3 4) (_x17 : ¬ p false 3 5) (_x18 : ¬ p false 3 6) : False := by
  apply h.fail false 0 3 5 1 1 2 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x1 | exact _x2 | exact _x4 | exact _x6
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x12 | exact _x16 | exact _x17 | exact _x18
theorem c978 (_x1 : ¬ p false 0 1) (_x2 : ¬ p false 0 2) (_x4 : ¬ p false 0 4) (_x6 : ¬ p false 0 6) (_x8 : ¬ p false 1 3) (_x16 : ¬ p false 3 4) (_x17 : ¬ p false 3 5) (_x18 : ¬ p false 3 6) : False := by
  apply h.fail false 0 3 5 2 1 2 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x1 | exact _x2 | exact _x4 | exact _x6
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x8 | exact _x16 | exact _x17 | exact _x18
theorem c979 (_x1 : ¬ p false 0 1) (_x2 : ¬ p false 0 2) (_x4 : ¬ p false 0 4) (_x6 : ¬ p false 0 6) (_x8 : ¬ p false 1 3) (_x12 : ¬ p false 2 3) (_x17 : ¬ p false 3 5) (_x18 : ¬ p false 3 6) : False := by
  apply h.fail false 0 3 5 4 1 2 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x1 | exact _x2 | exact _x4 | exact _x6
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x8 | exact _x12 | exact _x17 | exact _x18
theorem c980 (_x1 : ¬ p false 0 1) (_x2 : ¬ p false 0 2) (_x4 : ¬ p false 0 4) (_x6 : ¬ p false 0 6) (_x8 : ¬ p false 1 3) (_x12 : ¬ p false 2 3) (_x16 : ¬ p false 3 4) (_x18 : ¬ p false 3 6) : False := by
  apply h.fail false 0 3 5 5 1 2 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x1 | exact _x2 | exact _x4 | exact _x6
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x8 | exact _x12 | exact _x16 | exact _x18
theorem c981 (_x1 : ¬ p false 0 1) (_x2 : ¬ p false 0 2) (_x4 : ¬ p false 0 4) (_x6 : ¬ p false 0 6) (_x8 : ¬ p false 1 3) (_x12 : ¬ p false 2 3) (_x16 : ¬ p false 3 4) (_x17 : ¬ p false 3 5) : False := by
  apply h.fail false 0 3 5 6 1 2 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x1 | exact _x2 | exact _x4 | exact _x6
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x8 | exact _x12 | exact _x16 | exact _x17
theorem c982 (_x1 : ¬ p false 0 1) (_x2 : ¬ p false 0 2) (_x4 : ¬ p false 0 4) (_x5 : ¬ p false 0 5) (_x12 : ¬ p false 2 3) (_x16 : ¬ p false 3 4) (_x17 : ¬ p false 3 5) (_x18 : ¬ p false 3 6) : False := by
  apply h.fail false 0 3 6 1 1 2 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x1 | exact _x2 | exact _x4 | exact _x5
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x12 | exact _x16 | exact _x17 | exact _x18
theorem c983 (_x1 : ¬ p false 0 1) (_x2 : ¬ p false 0 2) (_x4 : ¬ p false 0 4) (_x5 : ¬ p false 0 5) (_x8 : ¬ p false 1 3) (_x16 : ¬ p false 3 4) (_x17 : ¬ p false 3 5) (_x18 : ¬ p false 3 6) : False := by
  apply h.fail false 0 3 6 2 1 2 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x1 | exact _x2 | exact _x4 | exact _x5
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x8 | exact _x16 | exact _x17 | exact _x18
theorem c984 (_x1 : ¬ p false 0 1) (_x2 : ¬ p false 0 2) (_x4 : ¬ p false 0 4) (_x5 : ¬ p false 0 5) (_x8 : ¬ p false 1 3) (_x12 : ¬ p false 2 3) (_x17 : ¬ p false 3 5) (_x18 : ¬ p false 3 6) : False := by
  apply h.fail false 0 3 6 4 1 2 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x1 | exact _x2 | exact _x4 | exact _x5
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x8 | exact _x12 | exact _x17 | exact _x18
theorem c985 (_x1 : ¬ p false 0 1) (_x2 : ¬ p false 0 2) (_x4 : ¬ p false 0 4) (_x5 : ¬ p false 0 5) (_x8 : ¬ p false 1 3) (_x12 : ¬ p false 2 3) (_x16 : ¬ p false 3 4) (_x18 : ¬ p false 3 6) : False := by
  apply h.fail false 0 3 6 5 1 2 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x1 | exact _x2 | exact _x4 | exact _x5
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x8 | exact _x12 | exact _x16 | exact _x18
theorem c986 (_x1 : ¬ p false 0 1) (_x2 : ¬ p false 0 2) (_x4 : ¬ p false 0 4) (_x5 : ¬ p false 0 5) (_x8 : ¬ p false 1 3) (_x12 : ¬ p false 2 3) (_x16 : ¬ p false 3 4) (_x17 : ¬ p false 3 5) : False := by
  apply h.fail false 0 3 6 6 1 2 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x1 | exact _x2 | exact _x4 | exact _x5
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x8 | exact _x12 | exact _x16 | exact _x17
theorem c987 (_x23 : ¬ p true 0 2) (_x25 : ¬ p true 0 4) (_x26 : ¬ p true 0 5) (_x27 : ¬ p true 0 6) (_x33 : ¬ p true 2 3) (_x37 : ¬ p true 3 4) (_x38 : ¬ p true 3 5) (_x39 : ¬ p true 3 6) : False := by
  apply h.fail true 0 3 1 1 1 2 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x23 | exact _x25 | exact _x26 | exact _x27
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x33 | exact _x37 | exact _x38 | exact _x39
theorem c988 (_x23 : ¬ p true 0 2) (_x25 : ¬ p true 0 4) (_x26 : ¬ p true 0 5) (_x27 : ¬ p true 0 6) (_x29 : ¬ p true 1 3) (_x37 : ¬ p true 3 4) (_x38 : ¬ p true 3 5) (_x39 : ¬ p true 3 6) : False := by
  apply h.fail true 0 3 1 2 1 2 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x23 | exact _x25 | exact _x26 | exact _x27
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x29 | exact _x37 | exact _x38 | exact _x39
theorem c989 (_x23 : ¬ p true 0 2) (_x25 : ¬ p true 0 4) (_x26 : ¬ p true 0 5) (_x27 : ¬ p true 0 6) (_x29 : ¬ p true 1 3) (_x33 : ¬ p true 2 3) (_x38 : ¬ p true 3 5) (_x39 : ¬ p true 3 6) : False := by
  apply h.fail true 0 3 1 4 1 2 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x23 | exact _x25 | exact _x26 | exact _x27
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x29 | exact _x33 | exact _x38 | exact _x39
theorem c990 (_x23 : ¬ p true 0 2) (_x25 : ¬ p true 0 4) (_x26 : ¬ p true 0 5) (_x27 : ¬ p true 0 6) (_x29 : ¬ p true 1 3) (_x33 : ¬ p true 2 3) (_x37 : ¬ p true 3 4) (_x39 : ¬ p true 3 6) : False := by
  apply h.fail true 0 3 1 5 1 2 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x23 | exact _x25 | exact _x26 | exact _x27
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x29 | exact _x33 | exact _x37 | exact _x39
theorem c991 (_x23 : ¬ p true 0 2) (_x25 : ¬ p true 0 4) (_x26 : ¬ p true 0 5) (_x27 : ¬ p true 0 6) (_x29 : ¬ p true 1 3) (_x33 : ¬ p true 2 3) (_x37 : ¬ p true 3 4) (_x38 : ¬ p true 3 5) : False := by
  apply h.fail true 0 3 1 6 1 2 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x23 | exact _x25 | exact _x26 | exact _x27
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x29 | exact _x33 | exact _x37 | exact _x38
theorem c992 (_x22 : ¬ p true 0 1) (_x25 : ¬ p true 0 4) (_x26 : ¬ p true 0 5) (_x27 : ¬ p true 0 6) (_x33 : ¬ p true 2 3) (_x37 : ¬ p true 3 4) (_x38 : ¬ p true 3 5) (_x39 : ¬ p true 3 6) : False := by
  apply h.fail true 0 3 2 1 1 2 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x22 | exact _x25 | exact _x26 | exact _x27
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x33 | exact _x37 | exact _x38 | exact _x39
theorem c993 (_x22 : ¬ p true 0 1) (_x25 : ¬ p true 0 4) (_x26 : ¬ p true 0 5) (_x27 : ¬ p true 0 6) (_x29 : ¬ p true 1 3) (_x37 : ¬ p true 3 4) (_x38 : ¬ p true 3 5) (_x39 : ¬ p true 3 6) : False := by
  apply h.fail true 0 3 2 2 1 2 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x22 | exact _x25 | exact _x26 | exact _x27
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x29 | exact _x37 | exact _x38 | exact _x39
theorem c994 (_x22 : ¬ p true 0 1) (_x25 : ¬ p true 0 4) (_x26 : ¬ p true 0 5) (_x27 : ¬ p true 0 6) (_x29 : ¬ p true 1 3) (_x33 : ¬ p true 2 3) (_x38 : ¬ p true 3 5) (_x39 : ¬ p true 3 6) : False := by
  apply h.fail true 0 3 2 4 1 2 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x22 | exact _x25 | exact _x26 | exact _x27
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x29 | exact _x33 | exact _x38 | exact _x39
theorem c995 (_x22 : ¬ p true 0 1) (_x25 : ¬ p true 0 4) (_x26 : ¬ p true 0 5) (_x27 : ¬ p true 0 6) (_x29 : ¬ p true 1 3) (_x33 : ¬ p true 2 3) (_x37 : ¬ p true 3 4) (_x39 : ¬ p true 3 6) : False := by
  apply h.fail true 0 3 2 5 1 2 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x22 | exact _x25 | exact _x26 | exact _x27
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x29 | exact _x33 | exact _x37 | exact _x39
theorem c996 (_x22 : ¬ p true 0 1) (_x25 : ¬ p true 0 4) (_x26 : ¬ p true 0 5) (_x27 : ¬ p true 0 6) (_x29 : ¬ p true 1 3) (_x33 : ¬ p true 2 3) (_x37 : ¬ p true 3 4) (_x38 : ¬ p true 3 5) : False := by
  apply h.fail true 0 3 2 6 1 2 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x22 | exact _x25 | exact _x26 | exact _x27
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x29 | exact _x33 | exact _x37 | exact _x38
theorem c997 (_x22 : ¬ p true 0 1) (_x23 : ¬ p true 0 2) (_x26 : ¬ p true 0 5) (_x27 : ¬ p true 0 6) (_x33 : ¬ p true 2 3) (_x37 : ¬ p true 3 4) (_x38 : ¬ p true 3 5) (_x39 : ¬ p true 3 6) : False := by
  apply h.fail true 0 3 4 1 1 2 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x22 | exact _x23 | exact _x26 | exact _x27
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x33 | exact _x37 | exact _x38 | exact _x39
theorem c998 (_x22 : ¬ p true 0 1) (_x23 : ¬ p true 0 2) (_x26 : ¬ p true 0 5) (_x27 : ¬ p true 0 6) (_x29 : ¬ p true 1 3) (_x37 : ¬ p true 3 4) (_x38 : ¬ p true 3 5) (_x39 : ¬ p true 3 6) : False := by
  apply h.fail true 0 3 4 2 1 2 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x22 | exact _x23 | exact _x26 | exact _x27
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x29 | exact _x37 | exact _x38 | exact _x39
theorem c999 (_x22 : ¬ p true 0 1) (_x23 : ¬ p true 0 2) (_x26 : ¬ p true 0 5) (_x27 : ¬ p true 0 6) (_x29 : ¬ p true 1 3) (_x33 : ¬ p true 2 3) (_x38 : ¬ p true 3 5) (_x39 : ¬ p true 3 6) : False := by
  apply h.fail true 0 3 4 4 1 2 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x22 | exact _x23 | exact _x26 | exact _x27
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x29 | exact _x33 | exact _x38 | exact _x39
theorem c1000 (_x22 : ¬ p true 0 1) (_x23 : ¬ p true 0 2) (_x26 : ¬ p true 0 5) (_x27 : ¬ p true 0 6) (_x29 : ¬ p true 1 3) (_x33 : ¬ p true 2 3) (_x37 : ¬ p true 3 4) (_x39 : ¬ p true 3 6) : False := by
  apply h.fail true 0 3 4 5 1 2 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x22 | exact _x23 | exact _x26 | exact _x27
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x29 | exact _x33 | exact _x37 | exact _x39
end A5.SevenCert
