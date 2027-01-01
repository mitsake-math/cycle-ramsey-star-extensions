import A5Seven008
namespace A5.SevenCert
variable {p : Coloring} (h : Bad p)
include h
theorem c1801 (_x25 : ¬ p true 0 4) (_x30 : ¬ p true 1 4) (_x37 : ¬ p true 3 4) (_x41 : ¬ p true 4 6) (_x26 : ¬ p true 0 5) (_x31 : ¬ p true 1 5) (_x35 : ¬ p true 2 5) (_x38 : ¬ p true 3 5) : False := by
  apply h.fail true 4 5 2 6 0 1 2 3 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x25 | exact _x30 | exact _x37 | exact _x41
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x26 | exact _x31 | exact _x35 | exact _x38
theorem c1802 (_x25 : ¬ p true 0 4) (_x30 : ¬ p true 1 4) (_x34 : ¬ p true 2 4) (_x41 : ¬ p true 4 6) (_x31 : ¬ p true 1 5) (_x35 : ¬ p true 2 5) (_x38 : ¬ p true 3 5) (_x42 : ¬ p true 5 6) : False := by
  apply h.fail true 4 5 3 0 0 1 2 3 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x25 | exact _x30 | exact _x34 | exact _x41
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x31 | exact _x35 | exact _x38 | exact _x42
theorem c1803 (_x25 : ¬ p true 0 4) (_x30 : ¬ p true 1 4) (_x34 : ¬ p true 2 4) (_x41 : ¬ p true 4 6) (_x26 : ¬ p true 0 5) (_x35 : ¬ p true 2 5) (_x38 : ¬ p true 3 5) (_x42 : ¬ p true 5 6) : False := by
  apply h.fail true 4 5 3 1 0 1 2 3 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x25 | exact _x30 | exact _x34 | exact _x41
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x26 | exact _x35 | exact _x38 | exact _x42
theorem c1804 (_x25 : ¬ p true 0 4) (_x30 : ¬ p true 1 4) (_x34 : ¬ p true 2 4) (_x41 : ¬ p true 4 6) (_x26 : ¬ p true 0 5) (_x31 : ¬ p true 1 5) (_x38 : ¬ p true 3 5) (_x42 : ¬ p true 5 6) : False := by
  apply h.fail true 4 5 3 2 0 1 2 3 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x25 | exact _x30 | exact _x34 | exact _x41
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x26 | exact _x31 | exact _x38 | exact _x42
theorem c1805 (_x25 : ¬ p true 0 4) (_x30 : ¬ p true 1 4) (_x34 : ¬ p true 2 4) (_x41 : ¬ p true 4 6) (_x26 : ¬ p true 0 5) (_x31 : ¬ p true 1 5) (_x35 : ¬ p true 2 5) (_x42 : ¬ p true 5 6) : False := by
  apply h.fail true 4 5 3 3 0 1 2 3 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x25 | exact _x30 | exact _x34 | exact _x41
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x26 | exact _x31 | exact _x35 | exact _x42
theorem c1806 (_x25 : ¬ p true 0 4) (_x30 : ¬ p true 1 4) (_x34 : ¬ p true 2 4) (_x41 : ¬ p true 4 6) (_x26 : ¬ p true 0 5) (_x31 : ¬ p true 1 5) (_x35 : ¬ p true 2 5) (_x38 : ¬ p true 3 5) : False := by
  apply h.fail true 4 5 3 6 0 1 2 3 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x25 | exact _x30 | exact _x34 | exact _x41
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x26 | exact _x31 | exact _x35 | exact _x38
theorem c1807 (_x25 : ¬ p true 0 4) (_x30 : ¬ p true 1 4) (_x34 : ¬ p true 2 4) (_x37 : ¬ p true 3 4) (_x31 : ¬ p true 1 5) (_x35 : ¬ p true 2 5) (_x38 : ¬ p true 3 5) (_x42 : ¬ p true 5 6) : False := by
  apply h.fail true 4 5 6 0 0 1 2 3 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x25 | exact _x30 | exact _x34 | exact _x37
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x31 | exact _x35 | exact _x38 | exact _x42
theorem c1808 (_x25 : ¬ p true 0 4) (_x30 : ¬ p true 1 4) (_x34 : ¬ p true 2 4) (_x37 : ¬ p true 3 4) (_x26 : ¬ p true 0 5) (_x35 : ¬ p true 2 5) (_x38 : ¬ p true 3 5) (_x42 : ¬ p true 5 6) : False := by
  apply h.fail true 4 5 6 1 0 1 2 3 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x25 | exact _x30 | exact _x34 | exact _x37
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x26 | exact _x35 | exact _x38 | exact _x42
theorem c1809 (_x25 : ¬ p true 0 4) (_x30 : ¬ p true 1 4) (_x34 : ¬ p true 2 4) (_x37 : ¬ p true 3 4) (_x26 : ¬ p true 0 5) (_x31 : ¬ p true 1 5) (_x38 : ¬ p true 3 5) (_x42 : ¬ p true 5 6) : False := by
  apply h.fail true 4 5 6 2 0 1 2 3 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x25 | exact _x30 | exact _x34 | exact _x37
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x26 | exact _x31 | exact _x38 | exact _x42
theorem c1810 (_x25 : ¬ p true 0 4) (_x30 : ¬ p true 1 4) (_x34 : ¬ p true 2 4) (_x37 : ¬ p true 3 4) (_x26 : ¬ p true 0 5) (_x31 : ¬ p true 1 5) (_x35 : ¬ p true 2 5) (_x42 : ¬ p true 5 6) : False := by
  apply h.fail true 4 5 6 3 0 1 2 3 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x25 | exact _x30 | exact _x34 | exact _x37
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x26 | exact _x31 | exact _x35 | exact _x42
theorem c1811 (_x25 : ¬ p true 0 4) (_x30 : ¬ p true 1 4) (_x34 : ¬ p true 2 4) (_x37 : ¬ p true 3 4) (_x26 : ¬ p true 0 5) (_x31 : ¬ p true 1 5) (_x35 : ¬ p true 2 5) (_x38 : ¬ p true 3 5) : False := by
  apply h.fail true 4 5 6 6 0 1 2 3 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x25 | exact _x30 | exact _x34 | exact _x37
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x26 | exact _x31 | exact _x35 | exact _x38
theorem c1812 (_x9 : ¬ p false 1 4) (_x13 : ¬ p false 2 4) (_x16 : ¬ p false 3 4) (_x19 : ¬ p false 4 5) (_x11 : ¬ p false 1 6) (_x15 : ¬ p false 2 6) (_x18 : ¬ p false 3 6) (_x21 : ¬ p false 5 6) : False := by
  apply h.fail false 4 6 0 0 0 1 2 3 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x9 | exact _x13 | exact _x16 | exact _x19
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x11 | exact _x15 | exact _x18 | exact _x21
theorem c1813 (_x9 : ¬ p false 1 4) (_x13 : ¬ p false 2 4) (_x16 : ¬ p false 3 4) (_x19 : ¬ p false 4 5) (_x6 : ¬ p false 0 6) (_x15 : ¬ p false 2 6) (_x18 : ¬ p false 3 6) (_x21 : ¬ p false 5 6) : False := by
  apply h.fail false 4 6 0 1 0 1 2 3 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x9 | exact _x13 | exact _x16 | exact _x19
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x6 | exact _x15 | exact _x18 | exact _x21
theorem c1814 (_x9 : ¬ p false 1 4) (_x13 : ¬ p false 2 4) (_x16 : ¬ p false 3 4) (_x19 : ¬ p false 4 5) (_x6 : ¬ p false 0 6) (_x11 : ¬ p false 1 6) (_x18 : ¬ p false 3 6) (_x21 : ¬ p false 5 6) : False := by
  apply h.fail false 4 6 0 2 0 1 2 3 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x9 | exact _x13 | exact _x16 | exact _x19
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x6 | exact _x11 | exact _x18 | exact _x21
theorem c1815 (_x9 : ¬ p false 1 4) (_x13 : ¬ p false 2 4) (_x16 : ¬ p false 3 4) (_x19 : ¬ p false 4 5) (_x6 : ¬ p false 0 6) (_x11 : ¬ p false 1 6) (_x15 : ¬ p false 2 6) (_x21 : ¬ p false 5 6) : False := by
  apply h.fail false 4 6 0 3 0 1 2 3 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x9 | exact _x13 | exact _x16 | exact _x19
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x6 | exact _x11 | exact _x15 | exact _x21
theorem c1816 (_x9 : ¬ p false 1 4) (_x13 : ¬ p false 2 4) (_x16 : ¬ p false 3 4) (_x19 : ¬ p false 4 5) (_x6 : ¬ p false 0 6) (_x11 : ¬ p false 1 6) (_x15 : ¬ p false 2 6) (_x18 : ¬ p false 3 6) : False := by
  apply h.fail false 4 6 0 5 0 1 2 3 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x9 | exact _x13 | exact _x16 | exact _x19
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x6 | exact _x11 | exact _x15 | exact _x18
theorem c1817 (_x4 : ¬ p false 0 4) (_x13 : ¬ p false 2 4) (_x16 : ¬ p false 3 4) (_x19 : ¬ p false 4 5) (_x11 : ¬ p false 1 6) (_x15 : ¬ p false 2 6) (_x18 : ¬ p false 3 6) (_x21 : ¬ p false 5 6) : False := by
  apply h.fail false 4 6 1 0 0 1 2 3 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x4 | exact _x13 | exact _x16 | exact _x19
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x11 | exact _x15 | exact _x18 | exact _x21
theorem c1818 (_x4 : ¬ p false 0 4) (_x13 : ¬ p false 2 4) (_x16 : ¬ p false 3 4) (_x19 : ¬ p false 4 5) (_x6 : ¬ p false 0 6) (_x15 : ¬ p false 2 6) (_x18 : ¬ p false 3 6) (_x21 : ¬ p false 5 6) : False := by
  apply h.fail false 4 6 1 1 0 1 2 3 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x4 | exact _x13 | exact _x16 | exact _x19
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x6 | exact _x15 | exact _x18 | exact _x21
theorem c1819 (_x4 : ¬ p false 0 4) (_x13 : ¬ p false 2 4) (_x16 : ¬ p false 3 4) (_x19 : ¬ p false 4 5) (_x6 : ¬ p false 0 6) (_x11 : ¬ p false 1 6) (_x18 : ¬ p false 3 6) (_x21 : ¬ p false 5 6) : False := by
  apply h.fail false 4 6 1 2 0 1 2 3 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x4 | exact _x13 | exact _x16 | exact _x19
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x6 | exact _x11 | exact _x18 | exact _x21
theorem c1820 (_x4 : ¬ p false 0 4) (_x13 : ¬ p false 2 4) (_x16 : ¬ p false 3 4) (_x19 : ¬ p false 4 5) (_x6 : ¬ p false 0 6) (_x11 : ¬ p false 1 6) (_x15 : ¬ p false 2 6) (_x21 : ¬ p false 5 6) : False := by
  apply h.fail false 4 6 1 3 0 1 2 3 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x4 | exact _x13 | exact _x16 | exact _x19
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x6 | exact _x11 | exact _x15 | exact _x21
theorem c1821 (_x4 : ¬ p false 0 4) (_x13 : ¬ p false 2 4) (_x16 : ¬ p false 3 4) (_x19 : ¬ p false 4 5) (_x6 : ¬ p false 0 6) (_x11 : ¬ p false 1 6) (_x15 : ¬ p false 2 6) (_x18 : ¬ p false 3 6) : False := by
  apply h.fail false 4 6 1 5 0 1 2 3 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x4 | exact _x13 | exact _x16 | exact _x19
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x6 | exact _x11 | exact _x15 | exact _x18
theorem c1822 (_x4 : ¬ p false 0 4) (_x9 : ¬ p false 1 4) (_x16 : ¬ p false 3 4) (_x19 : ¬ p false 4 5) (_x11 : ¬ p false 1 6) (_x15 : ¬ p false 2 6) (_x18 : ¬ p false 3 6) (_x21 : ¬ p false 5 6) : False := by
  apply h.fail false 4 6 2 0 0 1 2 3 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x4 | exact _x9 | exact _x16 | exact _x19
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x11 | exact _x15 | exact _x18 | exact _x21
theorem c1823 (_x4 : ¬ p false 0 4) (_x9 : ¬ p false 1 4) (_x16 : ¬ p false 3 4) (_x19 : ¬ p false 4 5) (_x6 : ¬ p false 0 6) (_x15 : ¬ p false 2 6) (_x18 : ¬ p false 3 6) (_x21 : ¬ p false 5 6) : False := by
  apply h.fail false 4 6 2 1 0 1 2 3 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x4 | exact _x9 | exact _x16 | exact _x19
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x6 | exact _x15 | exact _x18 | exact _x21
theorem c1824 (_x4 : ¬ p false 0 4) (_x9 : ¬ p false 1 4) (_x16 : ¬ p false 3 4) (_x19 : ¬ p false 4 5) (_x6 : ¬ p false 0 6) (_x11 : ¬ p false 1 6) (_x18 : ¬ p false 3 6) (_x21 : ¬ p false 5 6) : False := by
  apply h.fail false 4 6 2 2 0 1 2 3 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x4 | exact _x9 | exact _x16 | exact _x19
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x6 | exact _x11 | exact _x18 | exact _x21
theorem c1825 (_x4 : ¬ p false 0 4) (_x9 : ¬ p false 1 4) (_x16 : ¬ p false 3 4) (_x19 : ¬ p false 4 5) (_x6 : ¬ p false 0 6) (_x11 : ¬ p false 1 6) (_x15 : ¬ p false 2 6) (_x21 : ¬ p false 5 6) : False := by
  apply h.fail false 4 6 2 3 0 1 2 3 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x4 | exact _x9 | exact _x16 | exact _x19
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x6 | exact _x11 | exact _x15 | exact _x21
theorem c1826 (_x4 : ¬ p false 0 4) (_x9 : ¬ p false 1 4) (_x16 : ¬ p false 3 4) (_x19 : ¬ p false 4 5) (_x6 : ¬ p false 0 6) (_x11 : ¬ p false 1 6) (_x15 : ¬ p false 2 6) (_x18 : ¬ p false 3 6) : False := by
  apply h.fail false 4 6 2 5 0 1 2 3 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x4 | exact _x9 | exact _x16 | exact _x19
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x6 | exact _x11 | exact _x15 | exact _x18
theorem c1827 (_x4 : ¬ p false 0 4) (_x9 : ¬ p false 1 4) (_x13 : ¬ p false 2 4) (_x19 : ¬ p false 4 5) (_x11 : ¬ p false 1 6) (_x15 : ¬ p false 2 6) (_x18 : ¬ p false 3 6) (_x21 : ¬ p false 5 6) : False := by
  apply h.fail false 4 6 3 0 0 1 2 3 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x4 | exact _x9 | exact _x13 | exact _x19
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x11 | exact _x15 | exact _x18 | exact _x21
theorem c1828 (_x4 : ¬ p false 0 4) (_x9 : ¬ p false 1 4) (_x13 : ¬ p false 2 4) (_x19 : ¬ p false 4 5) (_x6 : ¬ p false 0 6) (_x15 : ¬ p false 2 6) (_x18 : ¬ p false 3 6) (_x21 : ¬ p false 5 6) : False := by
  apply h.fail false 4 6 3 1 0 1 2 3 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x4 | exact _x9 | exact _x13 | exact _x19
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x6 | exact _x15 | exact _x18 | exact _x21
theorem c1829 (_x4 : ¬ p false 0 4) (_x9 : ¬ p false 1 4) (_x13 : ¬ p false 2 4) (_x19 : ¬ p false 4 5) (_x6 : ¬ p false 0 6) (_x11 : ¬ p false 1 6) (_x18 : ¬ p false 3 6) (_x21 : ¬ p false 5 6) : False := by
  apply h.fail false 4 6 3 2 0 1 2 3 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x4 | exact _x9 | exact _x13 | exact _x19
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x6 | exact _x11 | exact _x18 | exact _x21
theorem c1830 (_x4 : ¬ p false 0 4) (_x9 : ¬ p false 1 4) (_x13 : ¬ p false 2 4) (_x19 : ¬ p false 4 5) (_x6 : ¬ p false 0 6) (_x11 : ¬ p false 1 6) (_x15 : ¬ p false 2 6) (_x21 : ¬ p false 5 6) : False := by
  apply h.fail false 4 6 3 3 0 1 2 3 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x4 | exact _x9 | exact _x13 | exact _x19
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x6 | exact _x11 | exact _x15 | exact _x21
theorem c1831 (_x4 : ¬ p false 0 4) (_x9 : ¬ p false 1 4) (_x13 : ¬ p false 2 4) (_x19 : ¬ p false 4 5) (_x6 : ¬ p false 0 6) (_x11 : ¬ p false 1 6) (_x15 : ¬ p false 2 6) (_x18 : ¬ p false 3 6) : False := by
  apply h.fail false 4 6 3 5 0 1 2 3 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x4 | exact _x9 | exact _x13 | exact _x19
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x6 | exact _x11 | exact _x15 | exact _x18
theorem c1832 (_x4 : ¬ p false 0 4) (_x9 : ¬ p false 1 4) (_x13 : ¬ p false 2 4) (_x16 : ¬ p false 3 4) (_x11 : ¬ p false 1 6) (_x15 : ¬ p false 2 6) (_x18 : ¬ p false 3 6) (_x21 : ¬ p false 5 6) : False := by
  apply h.fail false 4 6 5 0 0 1 2 3 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x4 | exact _x9 | exact _x13 | exact _x16
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x11 | exact _x15 | exact _x18 | exact _x21
theorem c1833 (_x4 : ¬ p false 0 4) (_x9 : ¬ p false 1 4) (_x13 : ¬ p false 2 4) (_x16 : ¬ p false 3 4) (_x6 : ¬ p false 0 6) (_x15 : ¬ p false 2 6) (_x18 : ¬ p false 3 6) (_x21 : ¬ p false 5 6) : False := by
  apply h.fail false 4 6 5 1 0 1 2 3 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x4 | exact _x9 | exact _x13 | exact _x16
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x6 | exact _x15 | exact _x18 | exact _x21
theorem c1834 (_x4 : ¬ p false 0 4) (_x9 : ¬ p false 1 4) (_x13 : ¬ p false 2 4) (_x16 : ¬ p false 3 4) (_x6 : ¬ p false 0 6) (_x11 : ¬ p false 1 6) (_x18 : ¬ p false 3 6) (_x21 : ¬ p false 5 6) : False := by
  apply h.fail false 4 6 5 2 0 1 2 3 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x4 | exact _x9 | exact _x13 | exact _x16
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x6 | exact _x11 | exact _x18 | exact _x21
theorem c1835 (_x4 : ¬ p false 0 4) (_x9 : ¬ p false 1 4) (_x13 : ¬ p false 2 4) (_x16 : ¬ p false 3 4) (_x6 : ¬ p false 0 6) (_x11 : ¬ p false 1 6) (_x15 : ¬ p false 2 6) (_x21 : ¬ p false 5 6) : False := by
  apply h.fail false 4 6 5 3 0 1 2 3 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x4 | exact _x9 | exact _x13 | exact _x16
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x6 | exact _x11 | exact _x15 | exact _x21
theorem c1836 (_x4 : ¬ p false 0 4) (_x9 : ¬ p false 1 4) (_x13 : ¬ p false 2 4) (_x16 : ¬ p false 3 4) (_x6 : ¬ p false 0 6) (_x11 : ¬ p false 1 6) (_x15 : ¬ p false 2 6) (_x18 : ¬ p false 3 6) : False := by
  apply h.fail false 4 6 5 5 0 1 2 3 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x4 | exact _x9 | exact _x13 | exact _x16
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x6 | exact _x11 | exact _x15 | exact _x18
theorem c1837 (_x30 : ¬ p true 1 4) (_x34 : ¬ p true 2 4) (_x37 : ¬ p true 3 4) (_x40 : ¬ p true 4 5) (_x32 : ¬ p true 1 6) (_x36 : ¬ p true 2 6) (_x39 : ¬ p true 3 6) (_x42 : ¬ p true 5 6) : False := by
  apply h.fail true 4 6 0 0 0 1 2 3 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x30 | exact _x34 | exact _x37 | exact _x40
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x32 | exact _x36 | exact _x39 | exact _x42
theorem c1838 (_x30 : ¬ p true 1 4) (_x34 : ¬ p true 2 4) (_x37 : ¬ p true 3 4) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x36 : ¬ p true 2 6) (_x39 : ¬ p true 3 6) (_x42 : ¬ p true 5 6) : False := by
  apply h.fail true 4 6 0 1 0 1 2 3 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x30 | exact _x34 | exact _x37 | exact _x40
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x27 | exact _x36 | exact _x39 | exact _x42
theorem c1839 (_x30 : ¬ p true 1 4) (_x34 : ¬ p true 2 4) (_x37 : ¬ p true 3 4) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x32 : ¬ p true 1 6) (_x39 : ¬ p true 3 6) (_x42 : ¬ p true 5 6) : False := by
  apply h.fail true 4 6 0 2 0 1 2 3 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x30 | exact _x34 | exact _x37 | exact _x40
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x27 | exact _x32 | exact _x39 | exact _x42
theorem c1840 (_x30 : ¬ p true 1 4) (_x34 : ¬ p true 2 4) (_x37 : ¬ p true 3 4) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x32 : ¬ p true 1 6) (_x36 : ¬ p true 2 6) (_x42 : ¬ p true 5 6) : False := by
  apply h.fail true 4 6 0 3 0 1 2 3 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x30 | exact _x34 | exact _x37 | exact _x40
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x27 | exact _x32 | exact _x36 | exact _x42
theorem c1841 (_x30 : ¬ p true 1 4) (_x34 : ¬ p true 2 4) (_x37 : ¬ p true 3 4) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x32 : ¬ p true 1 6) (_x36 : ¬ p true 2 6) (_x39 : ¬ p true 3 6) : False := by
  apply h.fail true 4 6 0 5 0 1 2 3 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x30 | exact _x34 | exact _x37 | exact _x40
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x27 | exact _x32 | exact _x36 | exact _x39
theorem c1842 (_x25 : ¬ p true 0 4) (_x34 : ¬ p true 2 4) (_x37 : ¬ p true 3 4) (_x40 : ¬ p true 4 5) (_x32 : ¬ p true 1 6) (_x36 : ¬ p true 2 6) (_x39 : ¬ p true 3 6) (_x42 : ¬ p true 5 6) : False := by
  apply h.fail true 4 6 1 0 0 1 2 3 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x25 | exact _x34 | exact _x37 | exact _x40
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x32 | exact _x36 | exact _x39 | exact _x42
theorem c1843 (_x25 : ¬ p true 0 4) (_x34 : ¬ p true 2 4) (_x37 : ¬ p true 3 4) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x36 : ¬ p true 2 6) (_x39 : ¬ p true 3 6) (_x42 : ¬ p true 5 6) : False := by
  apply h.fail true 4 6 1 1 0 1 2 3 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x25 | exact _x34 | exact _x37 | exact _x40
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x27 | exact _x36 | exact _x39 | exact _x42
theorem c1844 (_x25 : ¬ p true 0 4) (_x34 : ¬ p true 2 4) (_x37 : ¬ p true 3 4) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x32 : ¬ p true 1 6) (_x39 : ¬ p true 3 6) (_x42 : ¬ p true 5 6) : False := by
  apply h.fail true 4 6 1 2 0 1 2 3 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x25 | exact _x34 | exact _x37 | exact _x40
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x27 | exact _x32 | exact _x39 | exact _x42
theorem c1845 (_x25 : ¬ p true 0 4) (_x34 : ¬ p true 2 4) (_x37 : ¬ p true 3 4) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x32 : ¬ p true 1 6) (_x36 : ¬ p true 2 6) (_x42 : ¬ p true 5 6) : False := by
  apply h.fail true 4 6 1 3 0 1 2 3 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x25 | exact _x34 | exact _x37 | exact _x40
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x27 | exact _x32 | exact _x36 | exact _x42
theorem c1846 (_x25 : ¬ p true 0 4) (_x34 : ¬ p true 2 4) (_x37 : ¬ p true 3 4) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x32 : ¬ p true 1 6) (_x36 : ¬ p true 2 6) (_x39 : ¬ p true 3 6) : False := by
  apply h.fail true 4 6 1 5 0 1 2 3 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x25 | exact _x34 | exact _x37 | exact _x40
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x27 | exact _x32 | exact _x36 | exact _x39
theorem c1847 (_x25 : ¬ p true 0 4) (_x30 : ¬ p true 1 4) (_x37 : ¬ p true 3 4) (_x40 : ¬ p true 4 5) (_x32 : ¬ p true 1 6) (_x36 : ¬ p true 2 6) (_x39 : ¬ p true 3 6) (_x42 : ¬ p true 5 6) : False := by
  apply h.fail true 4 6 2 0 0 1 2 3 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x25 | exact _x30 | exact _x37 | exact _x40
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x32 | exact _x36 | exact _x39 | exact _x42
theorem c1848 (_x25 : ¬ p true 0 4) (_x30 : ¬ p true 1 4) (_x37 : ¬ p true 3 4) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x36 : ¬ p true 2 6) (_x39 : ¬ p true 3 6) (_x42 : ¬ p true 5 6) : False := by
  apply h.fail true 4 6 2 1 0 1 2 3 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x25 | exact _x30 | exact _x37 | exact _x40
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x27 | exact _x36 | exact _x39 | exact _x42
theorem c1849 (_x25 : ¬ p true 0 4) (_x30 : ¬ p true 1 4) (_x37 : ¬ p true 3 4) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x32 : ¬ p true 1 6) (_x39 : ¬ p true 3 6) (_x42 : ¬ p true 5 6) : False := by
  apply h.fail true 4 6 2 2 0 1 2 3 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x25 | exact _x30 | exact _x37 | exact _x40
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x27 | exact _x32 | exact _x39 | exact _x42
theorem c1850 (_x25 : ¬ p true 0 4) (_x30 : ¬ p true 1 4) (_x37 : ¬ p true 3 4) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x32 : ¬ p true 1 6) (_x36 : ¬ p true 2 6) (_x42 : ¬ p true 5 6) : False := by
  apply h.fail true 4 6 2 3 0 1 2 3 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x25 | exact _x30 | exact _x37 | exact _x40
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x27 | exact _x32 | exact _x36 | exact _x42
theorem c1851 (_x25 : ¬ p true 0 4) (_x30 : ¬ p true 1 4) (_x37 : ¬ p true 3 4) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x32 : ¬ p true 1 6) (_x36 : ¬ p true 2 6) (_x39 : ¬ p true 3 6) : False := by
  apply h.fail true 4 6 2 5 0 1 2 3 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x25 | exact _x30 | exact _x37 | exact _x40
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x27 | exact _x32 | exact _x36 | exact _x39
theorem c1852 (_x25 : ¬ p true 0 4) (_x30 : ¬ p true 1 4) (_x34 : ¬ p true 2 4) (_x40 : ¬ p true 4 5) (_x32 : ¬ p true 1 6) (_x36 : ¬ p true 2 6) (_x39 : ¬ p true 3 6) (_x42 : ¬ p true 5 6) : False := by
  apply h.fail true 4 6 3 0 0 1 2 3 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x25 | exact _x30 | exact _x34 | exact _x40
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x32 | exact _x36 | exact _x39 | exact _x42
theorem c1853 (_x25 : ¬ p true 0 4) (_x30 : ¬ p true 1 4) (_x34 : ¬ p true 2 4) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x36 : ¬ p true 2 6) (_x39 : ¬ p true 3 6) (_x42 : ¬ p true 5 6) : False := by
  apply h.fail true 4 6 3 1 0 1 2 3 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x25 | exact _x30 | exact _x34 | exact _x40
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x27 | exact _x36 | exact _x39 | exact _x42
theorem c1854 (_x25 : ¬ p true 0 4) (_x30 : ¬ p true 1 4) (_x34 : ¬ p true 2 4) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x32 : ¬ p true 1 6) (_x39 : ¬ p true 3 6) (_x42 : ¬ p true 5 6) : False := by
  apply h.fail true 4 6 3 2 0 1 2 3 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x25 | exact _x30 | exact _x34 | exact _x40
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x27 | exact _x32 | exact _x39 | exact _x42
theorem c1855 (_x25 : ¬ p true 0 4) (_x30 : ¬ p true 1 4) (_x34 : ¬ p true 2 4) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x32 : ¬ p true 1 6) (_x36 : ¬ p true 2 6) (_x42 : ¬ p true 5 6) : False := by
  apply h.fail true 4 6 3 3 0 1 2 3 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x25 | exact _x30 | exact _x34 | exact _x40
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x27 | exact _x32 | exact _x36 | exact _x42
theorem c1856 (_x25 : ¬ p true 0 4) (_x30 : ¬ p true 1 4) (_x34 : ¬ p true 2 4) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x32 : ¬ p true 1 6) (_x36 : ¬ p true 2 6) (_x39 : ¬ p true 3 6) : False := by
  apply h.fail true 4 6 3 5 0 1 2 3 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x25 | exact _x30 | exact _x34 | exact _x40
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x27 | exact _x32 | exact _x36 | exact _x39
theorem c1857 (_x25 : ¬ p true 0 4) (_x30 : ¬ p true 1 4) (_x34 : ¬ p true 2 4) (_x37 : ¬ p true 3 4) (_x32 : ¬ p true 1 6) (_x36 : ¬ p true 2 6) (_x39 : ¬ p true 3 6) (_x42 : ¬ p true 5 6) : False := by
  apply h.fail true 4 6 5 0 0 1 2 3 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x25 | exact _x30 | exact _x34 | exact _x37
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x32 | exact _x36 | exact _x39 | exact _x42
theorem c1858 (_x25 : ¬ p true 0 4) (_x30 : ¬ p true 1 4) (_x34 : ¬ p true 2 4) (_x37 : ¬ p true 3 4) (_x27 : ¬ p true 0 6) (_x36 : ¬ p true 2 6) (_x39 : ¬ p true 3 6) (_x42 : ¬ p true 5 6) : False := by
  apply h.fail true 4 6 5 1 0 1 2 3 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x25 | exact _x30 | exact _x34 | exact _x37
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x27 | exact _x36 | exact _x39 | exact _x42
theorem c1859 (_x25 : ¬ p true 0 4) (_x30 : ¬ p true 1 4) (_x34 : ¬ p true 2 4) (_x37 : ¬ p true 3 4) (_x27 : ¬ p true 0 6) (_x32 : ¬ p true 1 6) (_x39 : ¬ p true 3 6) (_x42 : ¬ p true 5 6) : False := by
  apply h.fail true 4 6 5 2 0 1 2 3 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x25 | exact _x30 | exact _x34 | exact _x37
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x27 | exact _x32 | exact _x39 | exact _x42
theorem c1860 (_x25 : ¬ p true 0 4) (_x30 : ¬ p true 1 4) (_x34 : ¬ p true 2 4) (_x37 : ¬ p true 3 4) (_x27 : ¬ p true 0 6) (_x32 : ¬ p true 1 6) (_x36 : ¬ p true 2 6) (_x42 : ¬ p true 5 6) : False := by
  apply h.fail true 4 6 5 3 0 1 2 3 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x25 | exact _x30 | exact _x34 | exact _x37
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x27 | exact _x32 | exact _x36 | exact _x42
theorem c1861 (_x25 : ¬ p true 0 4) (_x30 : ¬ p true 1 4) (_x34 : ¬ p true 2 4) (_x37 : ¬ p true 3 4) (_x27 : ¬ p true 0 6) (_x32 : ¬ p true 1 6) (_x36 : ¬ p true 2 6) (_x39 : ¬ p true 3 6) : False := by
  apply h.fail true 4 6 5 5 0 1 2 3 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x25 | exact _x30 | exact _x34 | exact _x37
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x27 | exact _x32 | exact _x36 | exact _x39
theorem c1862 (_x10 : ¬ p false 1 5) (_x14 : ¬ p false 2 5) (_x17 : ¬ p false 3 5) (_x19 : ¬ p false 4 5) (_x11 : ¬ p false 1 6) (_x15 : ¬ p false 2 6) (_x18 : ¬ p false 3 6) (_x20 : ¬ p false 4 6) : False := by
  apply h.fail false 5 6 0 0 0 1 2 3 4 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x10 | exact _x14 | exact _x17 | exact _x19
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x11 | exact _x15 | exact _x18 | exact _x20
theorem c1863 (_x10 : ¬ p false 1 5) (_x14 : ¬ p false 2 5) (_x17 : ¬ p false 3 5) (_x19 : ¬ p false 4 5) (_x6 : ¬ p false 0 6) (_x15 : ¬ p false 2 6) (_x18 : ¬ p false 3 6) (_x20 : ¬ p false 4 6) : False := by
  apply h.fail false 5 6 0 1 0 1 2 3 4 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x10 | exact _x14 | exact _x17 | exact _x19
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x6 | exact _x15 | exact _x18 | exact _x20
theorem c1864 (_x10 : ¬ p false 1 5) (_x14 : ¬ p false 2 5) (_x17 : ¬ p false 3 5) (_x19 : ¬ p false 4 5) (_x6 : ¬ p false 0 6) (_x11 : ¬ p false 1 6) (_x18 : ¬ p false 3 6) (_x20 : ¬ p false 4 6) : False := by
  apply h.fail false 5 6 0 2 0 1 2 3 4 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x10 | exact _x14 | exact _x17 | exact _x19
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x6 | exact _x11 | exact _x18 | exact _x20
theorem c1865 (_x10 : ¬ p false 1 5) (_x14 : ¬ p false 2 5) (_x17 : ¬ p false 3 5) (_x19 : ¬ p false 4 5) (_x6 : ¬ p false 0 6) (_x11 : ¬ p false 1 6) (_x15 : ¬ p false 2 6) (_x20 : ¬ p false 4 6) : False := by
  apply h.fail false 5 6 0 3 0 1 2 3 4 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x10 | exact _x14 | exact _x17 | exact _x19
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x6 | exact _x11 | exact _x15 | exact _x20
theorem c1866 (_x10 : ¬ p false 1 5) (_x14 : ¬ p false 2 5) (_x17 : ¬ p false 3 5) (_x19 : ¬ p false 4 5) (_x6 : ¬ p false 0 6) (_x11 : ¬ p false 1 6) (_x15 : ¬ p false 2 6) (_x18 : ¬ p false 3 6) : False := by
  apply h.fail false 5 6 0 4 0 1 2 3 4 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x10 | exact _x14 | exact _x17 | exact _x19
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x6 | exact _x11 | exact _x15 | exact _x18
theorem c1867 (_x5 : ¬ p false 0 5) (_x14 : ¬ p false 2 5) (_x17 : ¬ p false 3 5) (_x19 : ¬ p false 4 5) (_x11 : ¬ p false 1 6) (_x15 : ¬ p false 2 6) (_x18 : ¬ p false 3 6) (_x20 : ¬ p false 4 6) : False := by
  apply h.fail false 5 6 1 0 0 1 2 3 4 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x5 | exact _x14 | exact _x17 | exact _x19
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x11 | exact _x15 | exact _x18 | exact _x20
theorem c1868 (_x5 : ¬ p false 0 5) (_x14 : ¬ p false 2 5) (_x17 : ¬ p false 3 5) (_x19 : ¬ p false 4 5) (_x6 : ¬ p false 0 6) (_x15 : ¬ p false 2 6) (_x18 : ¬ p false 3 6) (_x20 : ¬ p false 4 6) : False := by
  apply h.fail false 5 6 1 1 0 1 2 3 4 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x5 | exact _x14 | exact _x17 | exact _x19
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x6 | exact _x15 | exact _x18 | exact _x20
theorem c1869 (_x5 : ¬ p false 0 5) (_x14 : ¬ p false 2 5) (_x17 : ¬ p false 3 5) (_x19 : ¬ p false 4 5) (_x6 : ¬ p false 0 6) (_x11 : ¬ p false 1 6) (_x18 : ¬ p false 3 6) (_x20 : ¬ p false 4 6) : False := by
  apply h.fail false 5 6 1 2 0 1 2 3 4 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x5 | exact _x14 | exact _x17 | exact _x19
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x6 | exact _x11 | exact _x18 | exact _x20
theorem c1870 (_x5 : ¬ p false 0 5) (_x14 : ¬ p false 2 5) (_x17 : ¬ p false 3 5) (_x19 : ¬ p false 4 5) (_x6 : ¬ p false 0 6) (_x11 : ¬ p false 1 6) (_x15 : ¬ p false 2 6) (_x20 : ¬ p false 4 6) : False := by
  apply h.fail false 5 6 1 3 0 1 2 3 4 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x5 | exact _x14 | exact _x17 | exact _x19
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x6 | exact _x11 | exact _x15 | exact _x20
theorem c1871 (_x5 : ¬ p false 0 5) (_x14 : ¬ p false 2 5) (_x17 : ¬ p false 3 5) (_x19 : ¬ p false 4 5) (_x6 : ¬ p false 0 6) (_x11 : ¬ p false 1 6) (_x15 : ¬ p false 2 6) (_x18 : ¬ p false 3 6) : False := by
  apply h.fail false 5 6 1 4 0 1 2 3 4 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x5 | exact _x14 | exact _x17 | exact _x19
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x6 | exact _x11 | exact _x15 | exact _x18
theorem c1872 (_x5 : ¬ p false 0 5) (_x10 : ¬ p false 1 5) (_x17 : ¬ p false 3 5) (_x19 : ¬ p false 4 5) (_x11 : ¬ p false 1 6) (_x15 : ¬ p false 2 6) (_x18 : ¬ p false 3 6) (_x20 : ¬ p false 4 6) : False := by
  apply h.fail false 5 6 2 0 0 1 2 3 4 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x5 | exact _x10 | exact _x17 | exact _x19
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x11 | exact _x15 | exact _x18 | exact _x20
theorem c1873 (_x5 : ¬ p false 0 5) (_x10 : ¬ p false 1 5) (_x17 : ¬ p false 3 5) (_x19 : ¬ p false 4 5) (_x6 : ¬ p false 0 6) (_x15 : ¬ p false 2 6) (_x18 : ¬ p false 3 6) (_x20 : ¬ p false 4 6) : False := by
  apply h.fail false 5 6 2 1 0 1 2 3 4 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x5 | exact _x10 | exact _x17 | exact _x19
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x6 | exact _x15 | exact _x18 | exact _x20
theorem c1874 (_x5 : ¬ p false 0 5) (_x10 : ¬ p false 1 5) (_x17 : ¬ p false 3 5) (_x19 : ¬ p false 4 5) (_x6 : ¬ p false 0 6) (_x11 : ¬ p false 1 6) (_x18 : ¬ p false 3 6) (_x20 : ¬ p false 4 6) : False := by
  apply h.fail false 5 6 2 2 0 1 2 3 4 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x5 | exact _x10 | exact _x17 | exact _x19
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x6 | exact _x11 | exact _x18 | exact _x20
theorem c1875 (_x5 : ¬ p false 0 5) (_x10 : ¬ p false 1 5) (_x17 : ¬ p false 3 5) (_x19 : ¬ p false 4 5) (_x6 : ¬ p false 0 6) (_x11 : ¬ p false 1 6) (_x15 : ¬ p false 2 6) (_x20 : ¬ p false 4 6) : False := by
  apply h.fail false 5 6 2 3 0 1 2 3 4 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x5 | exact _x10 | exact _x17 | exact _x19
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x6 | exact _x11 | exact _x15 | exact _x20
theorem c1876 (_x5 : ¬ p false 0 5) (_x10 : ¬ p false 1 5) (_x17 : ¬ p false 3 5) (_x19 : ¬ p false 4 5) (_x6 : ¬ p false 0 6) (_x11 : ¬ p false 1 6) (_x15 : ¬ p false 2 6) (_x18 : ¬ p false 3 6) : False := by
  apply h.fail false 5 6 2 4 0 1 2 3 4 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x5 | exact _x10 | exact _x17 | exact _x19
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x6 | exact _x11 | exact _x15 | exact _x18
theorem c1877 (_x5 : ¬ p false 0 5) (_x10 : ¬ p false 1 5) (_x14 : ¬ p false 2 5) (_x19 : ¬ p false 4 5) (_x11 : ¬ p false 1 6) (_x15 : ¬ p false 2 6) (_x18 : ¬ p false 3 6) (_x20 : ¬ p false 4 6) : False := by
  apply h.fail false 5 6 3 0 0 1 2 3 4 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x5 | exact _x10 | exact _x14 | exact _x19
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x11 | exact _x15 | exact _x18 | exact _x20
theorem c1878 (_x5 : ¬ p false 0 5) (_x10 : ¬ p false 1 5) (_x14 : ¬ p false 2 5) (_x19 : ¬ p false 4 5) (_x6 : ¬ p false 0 6) (_x15 : ¬ p false 2 6) (_x18 : ¬ p false 3 6) (_x20 : ¬ p false 4 6) : False := by
  apply h.fail false 5 6 3 1 0 1 2 3 4 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x5 | exact _x10 | exact _x14 | exact _x19
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x6 | exact _x15 | exact _x18 | exact _x20
theorem c1879 (_x5 : ¬ p false 0 5) (_x10 : ¬ p false 1 5) (_x14 : ¬ p false 2 5) (_x19 : ¬ p false 4 5) (_x6 : ¬ p false 0 6) (_x11 : ¬ p false 1 6) (_x18 : ¬ p false 3 6) (_x20 : ¬ p false 4 6) : False := by
  apply h.fail false 5 6 3 2 0 1 2 3 4 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x5 | exact _x10 | exact _x14 | exact _x19
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x6 | exact _x11 | exact _x18 | exact _x20
theorem c1880 (_x5 : ¬ p false 0 5) (_x10 : ¬ p false 1 5) (_x14 : ¬ p false 2 5) (_x19 : ¬ p false 4 5) (_x6 : ¬ p false 0 6) (_x11 : ¬ p false 1 6) (_x15 : ¬ p false 2 6) (_x20 : ¬ p false 4 6) : False := by
  apply h.fail false 5 6 3 3 0 1 2 3 4 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x5 | exact _x10 | exact _x14 | exact _x19
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x6 | exact _x11 | exact _x15 | exact _x20
theorem c1881 (_x5 : ¬ p false 0 5) (_x10 : ¬ p false 1 5) (_x14 : ¬ p false 2 5) (_x19 : ¬ p false 4 5) (_x6 : ¬ p false 0 6) (_x11 : ¬ p false 1 6) (_x15 : ¬ p false 2 6) (_x18 : ¬ p false 3 6) : False := by
  apply h.fail false 5 6 3 4 0 1 2 3 4 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x5 | exact _x10 | exact _x14 | exact _x19
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x6 | exact _x11 | exact _x15 | exact _x18
theorem c1882 (_x5 : ¬ p false 0 5) (_x10 : ¬ p false 1 5) (_x14 : ¬ p false 2 5) (_x17 : ¬ p false 3 5) (_x11 : ¬ p false 1 6) (_x15 : ¬ p false 2 6) (_x18 : ¬ p false 3 6) (_x20 : ¬ p false 4 6) : False := by
  apply h.fail false 5 6 4 0 0 1 2 3 4 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x5 | exact _x10 | exact _x14 | exact _x17
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x11 | exact _x15 | exact _x18 | exact _x20
theorem c1883 (_x5 : ¬ p false 0 5) (_x10 : ¬ p false 1 5) (_x14 : ¬ p false 2 5) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x15 : ¬ p false 2 6) (_x18 : ¬ p false 3 6) (_x20 : ¬ p false 4 6) : False := by
  apply h.fail false 5 6 4 1 0 1 2 3 4 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x5 | exact _x10 | exact _x14 | exact _x17
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x6 | exact _x15 | exact _x18 | exact _x20
theorem c1884 (_x5 : ¬ p false 0 5) (_x10 : ¬ p false 1 5) (_x14 : ¬ p false 2 5) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x11 : ¬ p false 1 6) (_x18 : ¬ p false 3 6) (_x20 : ¬ p false 4 6) : False := by
  apply h.fail false 5 6 4 2 0 1 2 3 4 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x5 | exact _x10 | exact _x14 | exact _x17
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x6 | exact _x11 | exact _x18 | exact _x20
theorem c1885 (_x5 : ¬ p false 0 5) (_x10 : ¬ p false 1 5) (_x14 : ¬ p false 2 5) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x11 : ¬ p false 1 6) (_x15 : ¬ p false 2 6) (_x20 : ¬ p false 4 6) : False := by
  apply h.fail false 5 6 4 3 0 1 2 3 4 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x5 | exact _x10 | exact _x14 | exact _x17
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x6 | exact _x11 | exact _x15 | exact _x20
theorem c1886 (_x5 : ¬ p false 0 5) (_x10 : ¬ p false 1 5) (_x14 : ¬ p false 2 5) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x11 : ¬ p false 1 6) (_x15 : ¬ p false 2 6) (_x18 : ¬ p false 3 6) : False := by
  apply h.fail false 5 6 4 4 0 1 2 3 4 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x5 | exact _x10 | exact _x14 | exact _x17
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x6 | exact _x11 | exact _x15 | exact _x18
theorem c1887 (_x31 : ¬ p true 1 5) (_x35 : ¬ p true 2 5) (_x38 : ¬ p true 3 5) (_x40 : ¬ p true 4 5) (_x32 : ¬ p true 1 6) (_x36 : ¬ p true 2 6) (_x39 : ¬ p true 3 6) (_x41 : ¬ p true 4 6) : False := by
  apply h.fail true 5 6 0 0 0 1 2 3 4 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x31 | exact _x35 | exact _x38 | exact _x40
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x32 | exact _x36 | exact _x39 | exact _x41
theorem c1888 (_x31 : ¬ p true 1 5) (_x35 : ¬ p true 2 5) (_x38 : ¬ p true 3 5) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x36 : ¬ p true 2 6) (_x39 : ¬ p true 3 6) (_x41 : ¬ p true 4 6) : False := by
  apply h.fail true 5 6 0 1 0 1 2 3 4 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x31 | exact _x35 | exact _x38 | exact _x40
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x27 | exact _x36 | exact _x39 | exact _x41
theorem c1889 (_x31 : ¬ p true 1 5) (_x35 : ¬ p true 2 5) (_x38 : ¬ p true 3 5) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x32 : ¬ p true 1 6) (_x39 : ¬ p true 3 6) (_x41 : ¬ p true 4 6) : False := by
  apply h.fail true 5 6 0 2 0 1 2 3 4 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x31 | exact _x35 | exact _x38 | exact _x40
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x27 | exact _x32 | exact _x39 | exact _x41
theorem c1890 (_x31 : ¬ p true 1 5) (_x35 : ¬ p true 2 5) (_x38 : ¬ p true 3 5) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x32 : ¬ p true 1 6) (_x36 : ¬ p true 2 6) (_x41 : ¬ p true 4 6) : False := by
  apply h.fail true 5 6 0 3 0 1 2 3 4 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x31 | exact _x35 | exact _x38 | exact _x40
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x27 | exact _x32 | exact _x36 | exact _x41
theorem c1891 (_x31 : ¬ p true 1 5) (_x35 : ¬ p true 2 5) (_x38 : ¬ p true 3 5) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x32 : ¬ p true 1 6) (_x36 : ¬ p true 2 6) (_x39 : ¬ p true 3 6) : False := by
  apply h.fail true 5 6 0 4 0 1 2 3 4 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x31 | exact _x35 | exact _x38 | exact _x40
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x27 | exact _x32 | exact _x36 | exact _x39
theorem c1892 (_x26 : ¬ p true 0 5) (_x35 : ¬ p true 2 5) (_x38 : ¬ p true 3 5) (_x40 : ¬ p true 4 5) (_x32 : ¬ p true 1 6) (_x36 : ¬ p true 2 6) (_x39 : ¬ p true 3 6) (_x41 : ¬ p true 4 6) : False := by
  apply h.fail true 5 6 1 0 0 1 2 3 4 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x26 | exact _x35 | exact _x38 | exact _x40
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x32 | exact _x36 | exact _x39 | exact _x41
theorem c1893 (_x26 : ¬ p true 0 5) (_x35 : ¬ p true 2 5) (_x38 : ¬ p true 3 5) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x36 : ¬ p true 2 6) (_x39 : ¬ p true 3 6) (_x41 : ¬ p true 4 6) : False := by
  apply h.fail true 5 6 1 1 0 1 2 3 4 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x26 | exact _x35 | exact _x38 | exact _x40
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x27 | exact _x36 | exact _x39 | exact _x41
theorem c1894 (_x26 : ¬ p true 0 5) (_x35 : ¬ p true 2 5) (_x38 : ¬ p true 3 5) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x32 : ¬ p true 1 6) (_x39 : ¬ p true 3 6) (_x41 : ¬ p true 4 6) : False := by
  apply h.fail true 5 6 1 2 0 1 2 3 4 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x26 | exact _x35 | exact _x38 | exact _x40
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x27 | exact _x32 | exact _x39 | exact _x41
theorem c1895 (_x26 : ¬ p true 0 5) (_x35 : ¬ p true 2 5) (_x38 : ¬ p true 3 5) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x32 : ¬ p true 1 6) (_x36 : ¬ p true 2 6) (_x41 : ¬ p true 4 6) : False := by
  apply h.fail true 5 6 1 3 0 1 2 3 4 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x26 | exact _x35 | exact _x38 | exact _x40
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x27 | exact _x32 | exact _x36 | exact _x41
theorem c1896 (_x26 : ¬ p true 0 5) (_x35 : ¬ p true 2 5) (_x38 : ¬ p true 3 5) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x32 : ¬ p true 1 6) (_x36 : ¬ p true 2 6) (_x39 : ¬ p true 3 6) : False := by
  apply h.fail true 5 6 1 4 0 1 2 3 4 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x26 | exact _x35 | exact _x38 | exact _x40
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x27 | exact _x32 | exact _x36 | exact _x39
theorem c1897 (_x26 : ¬ p true 0 5) (_x31 : ¬ p true 1 5) (_x38 : ¬ p true 3 5) (_x40 : ¬ p true 4 5) (_x32 : ¬ p true 1 6) (_x36 : ¬ p true 2 6) (_x39 : ¬ p true 3 6) (_x41 : ¬ p true 4 6) : False := by
  apply h.fail true 5 6 2 0 0 1 2 3 4 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x26 | exact _x31 | exact _x38 | exact _x40
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x32 | exact _x36 | exact _x39 | exact _x41
theorem c1898 (_x26 : ¬ p true 0 5) (_x31 : ¬ p true 1 5) (_x38 : ¬ p true 3 5) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x36 : ¬ p true 2 6) (_x39 : ¬ p true 3 6) (_x41 : ¬ p true 4 6) : False := by
  apply h.fail true 5 6 2 1 0 1 2 3 4 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x26 | exact _x31 | exact _x38 | exact _x40
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x27 | exact _x36 | exact _x39 | exact _x41
theorem c1899 (_x26 : ¬ p true 0 5) (_x31 : ¬ p true 1 5) (_x38 : ¬ p true 3 5) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x32 : ¬ p true 1 6) (_x39 : ¬ p true 3 6) (_x41 : ¬ p true 4 6) : False := by
  apply h.fail true 5 6 2 2 0 1 2 3 4 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x26 | exact _x31 | exact _x38 | exact _x40
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x27 | exact _x32 | exact _x39 | exact _x41
theorem c1900 (_x26 : ¬ p true 0 5) (_x31 : ¬ p true 1 5) (_x38 : ¬ p true 3 5) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x32 : ¬ p true 1 6) (_x36 : ¬ p true 2 6) (_x41 : ¬ p true 4 6) : False := by
  apply h.fail true 5 6 2 3 0 1 2 3 4 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x26 | exact _x31 | exact _x38 | exact _x40
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x27 | exact _x32 | exact _x36 | exact _x41
theorem c1901 (_x26 : ¬ p true 0 5) (_x31 : ¬ p true 1 5) (_x38 : ¬ p true 3 5) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x32 : ¬ p true 1 6) (_x36 : ¬ p true 2 6) (_x39 : ¬ p true 3 6) : False := by
  apply h.fail true 5 6 2 4 0 1 2 3 4 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x26 | exact _x31 | exact _x38 | exact _x40
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x27 | exact _x32 | exact _x36 | exact _x39
theorem c1902 (_x26 : ¬ p true 0 5) (_x31 : ¬ p true 1 5) (_x35 : ¬ p true 2 5) (_x40 : ¬ p true 4 5) (_x32 : ¬ p true 1 6) (_x36 : ¬ p true 2 6) (_x39 : ¬ p true 3 6) (_x41 : ¬ p true 4 6) : False := by
  apply h.fail true 5 6 3 0 0 1 2 3 4 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x26 | exact _x31 | exact _x35 | exact _x40
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x32 | exact _x36 | exact _x39 | exact _x41
theorem c1903 (_x26 : ¬ p true 0 5) (_x31 : ¬ p true 1 5) (_x35 : ¬ p true 2 5) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x36 : ¬ p true 2 6) (_x39 : ¬ p true 3 6) (_x41 : ¬ p true 4 6) : False := by
  apply h.fail true 5 6 3 1 0 1 2 3 4 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x26 | exact _x31 | exact _x35 | exact _x40
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x27 | exact _x36 | exact _x39 | exact _x41
theorem c1904 (_x26 : ¬ p true 0 5) (_x31 : ¬ p true 1 5) (_x35 : ¬ p true 2 5) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x32 : ¬ p true 1 6) (_x39 : ¬ p true 3 6) (_x41 : ¬ p true 4 6) : False := by
  apply h.fail true 5 6 3 2 0 1 2 3 4 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x26 | exact _x31 | exact _x35 | exact _x40
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x27 | exact _x32 | exact _x39 | exact _x41
theorem c1905 (_x26 : ¬ p true 0 5) (_x31 : ¬ p true 1 5) (_x35 : ¬ p true 2 5) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x32 : ¬ p true 1 6) (_x36 : ¬ p true 2 6) (_x41 : ¬ p true 4 6) : False := by
  apply h.fail true 5 6 3 3 0 1 2 3 4 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x26 | exact _x31 | exact _x35 | exact _x40
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x27 | exact _x32 | exact _x36 | exact _x41
theorem c1906 (_x26 : ¬ p true 0 5) (_x31 : ¬ p true 1 5) (_x35 : ¬ p true 2 5) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x32 : ¬ p true 1 6) (_x36 : ¬ p true 2 6) (_x39 : ¬ p true 3 6) : False := by
  apply h.fail true 5 6 3 4 0 1 2 3 4 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x26 | exact _x31 | exact _x35 | exact _x40
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x27 | exact _x32 | exact _x36 | exact _x39
theorem c1907 (_x26 : ¬ p true 0 5) (_x31 : ¬ p true 1 5) (_x35 : ¬ p true 2 5) (_x38 : ¬ p true 3 5) (_x32 : ¬ p true 1 6) (_x36 : ¬ p true 2 6) (_x39 : ¬ p true 3 6) (_x41 : ¬ p true 4 6) : False := by
  apply h.fail true 5 6 4 0 0 1 2 3 4 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x26 | exact _x31 | exact _x35 | exact _x38
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x32 | exact _x36 | exact _x39 | exact _x41
theorem c1908 (_x26 : ¬ p true 0 5) (_x31 : ¬ p true 1 5) (_x35 : ¬ p true 2 5) (_x38 : ¬ p true 3 5) (_x27 : ¬ p true 0 6) (_x36 : ¬ p true 2 6) (_x39 : ¬ p true 3 6) (_x41 : ¬ p true 4 6) : False := by
  apply h.fail true 5 6 4 1 0 1 2 3 4 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x26 | exact _x31 | exact _x35 | exact _x38
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x27 | exact _x36 | exact _x39 | exact _x41
theorem c1909 (_x26 : ¬ p true 0 5) (_x31 : ¬ p true 1 5) (_x35 : ¬ p true 2 5) (_x38 : ¬ p true 3 5) (_x27 : ¬ p true 0 6) (_x32 : ¬ p true 1 6) (_x39 : ¬ p true 3 6) (_x41 : ¬ p true 4 6) : False := by
  apply h.fail true 5 6 4 2 0 1 2 3 4 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x26 | exact _x31 | exact _x35 | exact _x38
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x27 | exact _x32 | exact _x39 | exact _x41
theorem c1910 (_x26 : ¬ p true 0 5) (_x31 : ¬ p true 1 5) (_x35 : ¬ p true 2 5) (_x38 : ¬ p true 3 5) (_x27 : ¬ p true 0 6) (_x32 : ¬ p true 1 6) (_x36 : ¬ p true 2 6) (_x41 : ¬ p true 4 6) : False := by
  apply h.fail true 5 6 4 3 0 1 2 3 4 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x26 | exact _x31 | exact _x35 | exact _x38
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x27 | exact _x32 | exact _x36 | exact _x41
theorem c1911 (_x26 : ¬ p true 0 5) (_x31 : ¬ p true 1 5) (_x35 : ¬ p true 2 5) (_x38 : ¬ p true 3 5) (_x27 : ¬ p true 0 6) (_x32 : ¬ p true 1 6) (_x36 : ¬ p true 2 6) (_x39 : ¬ p true 3 6) : False := by
  apply h.fail true 5 6 4 4 0 1 2 3 4 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x26 | exact _x31 | exact _x35 | exact _x38
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x27 | exact _x32 | exact _x36 | exact _x39
theorem c1913 (_x25 : ¬ p true 0 4) (_x26 : ¬ p true 0 5) (_x27 : ¬ p true 0 6) (_x31 : ¬ p true 1 5) (_x30 : ¬ p true 1 4) (_x29 : ¬ p true 1 3) (_x28 : ¬ p true 1 2) (_x35 : p true 2 5) (_x37 : p true 3 4) (_x41 : p true 4 6) (_x42 : p true 5 6) : False := by
  have h0 : p true 0 3 := Classical.byContradiction (fun t => c891 h t _x25 _x26 _x27 _x28 _x29 _x30 _x31)
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c896 h t _x25 _x26 _x27 _x28 _x29 _x30 _x31)
  exact c657 h h0 h1 _x35 _x42 _x41 _x37
theorem c1914 (_x26 : ¬ p true 0 5) (_x27 : ¬ p true 0 6) (_x31 : ¬ p true 1 5) (_x30 : ¬ p true 1 4) (_x29 : ¬ p true 1 3) (_x28 : ¬ p true 1 2) (_x34 : p true 2 4) (_x35 : p true 2 5) (_x36 : p true 2 6) (_x37 : p true 3 4) (_x38 : p true 3 5) (_x39 : p true 3 6) (_x41 : p true 4 6) (_x42 : p true 5 6) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c1913 h t _x26 _x27 _x31 _x30 _x29 _x28 _x35 _x37 _x41 _x42)
  have h1 : ¬ p true 0 2 := fun t => c655 h h0 t _x35 _x42 _x39 _x37
  have h2 : ¬ p true 0 3 := fun t => c697 h h0 t _x38 _x42 _x36 _x34
  exact c901 h h1 h2 _x26 _x27 _x28 _x29 _x30 _x31
theorem c1918 (_x25 : ¬ p true 0 4) (_x26 : ¬ p true 0 5) (_x27 : ¬ p true 0 6) (_x29 : ¬ p true 1 3) (_x30 : ¬ p true 1 4) (_x31 : ¬ p true 1 5) (_x32 : ¬ p true 1 6) (_x35 : p true 2 5) (_x37 : p true 3 4) (_x41 : p true 4 6) (_x42 : p true 5 6) : False := by
  have h0 : p true 0 3 := Classical.byContradiction (fun t => c887 h t _x25 _x26 _x27 _x29 _x30 _x31 _x32)
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c892 h t _x25 _x26 _x27 _x29 _x30 _x31 _x32)
  exact c657 h h0 h1 _x35 _x42 _x41 _x37
theorem c1922 (_x25 : ¬ p true 0 4) (_x26 : ¬ p true 0 5) (_x27 : ¬ p true 0 6) (_x28 : ¬ p true 1 2) (_x30 : ¬ p true 1 4) (_x31 : ¬ p true 1 5) (_x32 : ¬ p true 1 6) (_x35 : p true 2 5) (_x37 : p true 3 4) (_x41 : p true 4 6) (_x42 : p true 5 6) : False := by
  have h0 : p true 0 3 := Classical.byContradiction (fun t => c888 h t _x25 _x26 _x27 _x28 _x30 _x31 _x32)
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c893 h t _x25 _x26 _x27 _x28 _x30 _x31 _x32)
  exact c657 h h0 h1 _x35 _x42 _x41 _x37
theorem c1923 (_x26 : ¬ p true 0 5) (_x27 : ¬ p true 0 6) (_x28 : ¬ p true 1 2) (_x30 : ¬ p true 1 4) (_x31 : ¬ p true 1 5) (_x32 : ¬ p true 1 6) (_x34 : p true 2 4) (_x35 : p true 2 5) (_x36 : p true 2 6) (_x37 : p true 3 4) (_x38 : p true 3 5) (_x39 : p true 3 6) (_x41 : p true 4 6) (_x42 : p true 5 6) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c1922 h t _x26 _x27 _x28 _x30 _x31 _x32 _x35 _x37 _x41 _x42)
  have h1 : ¬ p true 0 2 := fun t => c655 h h0 t _x35 _x42 _x39 _x37
  have h2 : ¬ p true 0 3 := fun t => c697 h h0 t _x38 _x42 _x36 _x34
  exact c898 h h1 h2 _x26 _x27 _x28 _x30 _x31 _x32
theorem c1926 (_x25 : ¬ p true 0 4) (_x26 : ¬ p true 0 5) (_x27 : ¬ p true 0 6) (_x29 : ¬ p true 1 3) (_x28 : ¬ p true 1 2) (_x31 : ¬ p true 1 5) (_x32 : ¬ p true 1 6) (_x35 : p true 2 5) (_x37 : p true 3 4) (_x41 : p true 4 6) (_x42 : p true 5 6) : False := by
  have h0 : p true 0 3 := Classical.byContradiction (fun t => c889 h t _x25 _x26 _x27 _x28 _x29 _x31 _x32)
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c894 h t _x25 _x26 _x27 _x28 _x29 _x31 _x32)
  exact c657 h h0 h1 _x35 _x42 _x41 _x37
theorem c1930 (_x25 : ¬ p true 0 4) (_x26 : ¬ p true 0 5) (_x27 : ¬ p true 0 6) (_x30 : ¬ p true 1 4) (_x29 : ¬ p true 1 3) (_x28 : ¬ p true 1 2) (_x32 : ¬ p true 1 6) (_x35 : p true 2 5) (_x37 : p true 3 4) (_x41 : p true 4 6) (_x42 : p true 5 6) : False := by
  have h0 : p true 0 3 := Classical.byContradiction (fun t => c890 h t _x25 _x26 _x27 _x28 _x29 _x30 _x32)
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c895 h t _x25 _x26 _x27 _x28 _x29 _x30 _x32)
  exact c657 h h0 h1 _x35 _x42 _x41 _x37
theorem c1931 (_x26 : ¬ p true 0 5) (_x27 : ¬ p true 0 6) (_x30 : ¬ p true 1 4) (_x29 : ¬ p true 1 3) (_x28 : ¬ p true 1 2) (_x32 : ¬ p true 1 6) (_x34 : p true 2 4) (_x35 : p true 2 5) (_x36 : p true 2 6) (_x37 : p true 3 4) (_x38 : p true 3 5) (_x39 : p true 3 6) (_x41 : p true 4 6) (_x42 : p true 5 6) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c1930 h t _x26 _x27 _x30 _x29 _x28 _x32 _x35 _x37 _x41 _x42)
  have h1 : ¬ p true 0 2 := fun t => c655 h h0 t _x35 _x42 _x39 _x37
  have h2 : ¬ p true 0 3 := fun t => c697 h h0 t _x38 _x42 _x36 _x34
  exact c900 h h1 h2 _x26 _x27 _x28 _x29 _x30 _x32
theorem c1933 (_x27 : ¬ p true 0 6) (_x30 : ¬ p true 1 4) (_x42 : p true 5 6) (_x29 : ¬ p true 1 3) (_x28 : ¬ p true 1 2) (_x32 : ¬ p true 1 6) (_x34 : p true 2 4) (_x35 : p true 2 5) (_x36 : p true 2 6) (_x37 : p true 3 4) (_x38 : p true 3 5) (_x39 : p true 3 6) (_x41 : p true 4 6) : False := by
  have h0 : p true 0 5 := Classical.byContradiction (fun t => c1931 h t _x27 _x30 _x29 _x28 _x32 _x34 _x35 _x36 _x37 _x38 _x39 _x41 _x42)
  have h1 : ¬ p true 0 2 := fun t => c643 h h0 t _x34 _x41 _x39 _x38
  have h2 : ¬ p true 0 3 := fun t => c689 h h0 t _x37 _x41 _x36 _x35
  have h3 : ¬ p true 0 4 := fun t => c721 h h0 t _x37 _x39 _x36 _x35
  exact c905 h h1 h2 h3 _x27 _x28 _x29 _x30 _x32
theorem c1934 (_x31 : p true 1 5) (_x32 : ¬ p true 1 6) (_x34 : p true 2 4) (_x35 : p true 2 5) (_x36 : p true 2 6) (_x37 : p true 3 4) (_x38 : p true 3 5) (_x39 : p true 3 6) (_x40 : p true 4 5) (_x41 : p true 4 6) (_x42 : p true 5 6) : False := by
  have h0 : ¬ p true 1 2 := fun t => c757 h _x31 t _x34 _x37 _x39 _x42
  have h1 : ¬ p true 1 3 := fun t => c805 h _x31 t _x37 _x34 _x36 _x42
  have h2 : ¬ p true 1 4 := fun t => c833 h _x31 t _x34 _x36 _x39 _x38
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c1933 h t h2 _x42 h1 h0 _x32 _x34 _x35 _x36 _x37 _x38 _x39 _x41)
  have h4 : ¬ p true 0 2 := fun t => c639 h h3 t _x34 _x40 _x38 _x39
  have h5 : ¬ p true 0 3 := fun t => c687 h h3 t _x37 _x40 _x35 _x36
  have h6 : ¬ p true 0 5 := fun t => c737 h h3 t _x38 _x37 _x34 _x36
  have h7 : ¬ p true 0 4 := fun t => c719 h h3 t _x37 _x38 _x35 _x36
  exact c910 h h4 h5 h7 h6 h0 h1 h2 _x32
theorem c1935 (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x30 : ¬ p true 1 4) (_x31 : ¬ p true 1 5) (_x32 : ¬ p true 1 6) (_x34 : p true 2 4) (_x35 : p true 2 5) (_x36 : p true 2 6) (_x37 : p true 3 4) (_x38 : p true 3 5) (_x39 : p true 3 6) (_x40 : p true 4 5) : False := by
  have h0 : ¬ p true 0 2 := fun t => c639 h _x27 t _x34 _x40 _x38 _x39
  have h1 : ¬ p true 0 3 := fun t => c687 h _x27 t _x37 _x40 _x35 _x36
  have h2 : ¬ p true 0 5 := fun t => c737 h _x27 t _x38 _x37 _x34 _x36
  have h3 : ¬ p true 0 4 := fun t => c719 h _x27 t _x37 _x38 _x35 _x36
  exact c907 h h0 h1 h3 h2 _x29 _x30 _x31 _x32
theorem c1936 (_x26 : ¬ p true 0 5) (_x27 : ¬ p true 0 6) (_x29 : ¬ p true 1 3) (_x30 : ¬ p true 1 4) (_x31 : ¬ p true 1 5) (_x32 : ¬ p true 1 6) (_x34 : p true 2 4) (_x35 : p true 2 5) (_x36 : p true 2 6) (_x37 : p true 3 4) (_x38 : p true 3 5) (_x39 : p true 3 6) (_x41 : p true 4 6) (_x42 : p true 5 6) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c1918 h t _x26 _x27 _x29 _x30 _x31 _x32 _x35 _x37 _x41 _x42)
  have h1 : ¬ p true 0 2 := fun t => c655 h h0 t _x35 _x42 _x39 _x37
  have h2 : ¬ p true 0 3 := fun t => c697 h h0 t _x38 _x42 _x36 _x34
  exact c897 h h1 h2 _x26 _x27 _x29 _x30 _x31 _x32
theorem c1937 (_x27 : ¬ p true 0 6) (_x29 : ¬ p true 1 3) (_x42 : p true 5 6) (_x30 : ¬ p true 1 4) (_x31 : ¬ p true 1 5) (_x32 : ¬ p true 1 6) (_x34 : p true 2 4) (_x35 : p true 2 5) (_x36 : p true 2 6) (_x37 : p true 3 4) (_x38 : p true 3 5) (_x39 : p true 3 6) (_x41 : p true 4 6) : False := by
  have h0 : p true 0 5 := Classical.byContradiction (fun t => c1936 h t _x27 _x29 _x30 _x31 _x32 _x34 _x35 _x36 _x37 _x38 _x39 _x41 _x42)
  have h1 : ¬ p true 0 2 := fun t => c643 h h0 t _x34 _x41 _x39 _x38
  have h2 : ¬ p true 0 3 := fun t => c689 h h0 t _x37 _x41 _x36 _x35
  have h3 : ¬ p true 0 4 := fun t => c721 h h0 t _x37 _x39 _x36 _x35
  exact c902 h h1 h2 h3 _x27 _x29 _x30 _x31 _x32
theorem c1938 (_x29 : ¬ p true 1 3) (_x30 : ¬ p true 1 4) (_x32 : ¬ p true 1 6) (_x34 : p true 2 4) (_x35 : p true 2 5) (_x36 : p true 2 6) (_x37 : p true 3 4) (_x38 : p true 3 5) (_x39 : p true 3 6) (_x40 : p true 4 5) (_x41 : p true 4 6) (_x42 : p true 5 6) : False := by
  have h0 : ¬ p true 1 5 := fun t => c1934 h t _x32 _x34 _x35 _x36 _x37 _x38 _x39 _x40 _x41 _x42
  have h1 : ¬ p true 0 6 := fun t => c1935 h t _x29 _x30 h0 _x32 _x34 _x35 _x36 _x37 _x38 _x39 _x40
  exact c1937 h h1 _x29 _x42 _x30 h0 _x32 _x34 _x35 _x36 _x37 _x38 _x39 _x41
theorem c1939 (_x27 : ¬ p true 0 6) (_x28 : ¬ p true 1 2) (_x42 : p true 5 6) (_x30 : ¬ p true 1 4) (_x31 : ¬ p true 1 5) (_x32 : ¬ p true 1 6) (_x34 : p true 2 4) (_x35 : p true 2 5) (_x36 : p true 2 6) (_x37 : p true 3 4) (_x38 : p true 3 5) (_x39 : p true 3 6) (_x41 : p true 4 6) : False := by
  have h0 : p true 0 5 := Classical.byContradiction (fun t => c1923 h t _x27 _x28 _x30 _x31 _x32 _x34 _x35 _x36 _x37 _x38 _x39 _x41 _x42)
  have h1 : ¬ p true 0 2 := fun t => c643 h h0 t _x34 _x41 _x39 _x38
  have h2 : ¬ p true 0 3 := fun t => c689 h h0 t _x37 _x41 _x36 _x35
  have h3 : ¬ p true 0 4 := fun t => c721 h h0 t _x37 _x39 _x36 _x35
  exact c903 h h1 h2 h3 _x27 _x28 _x30 _x31 _x32
theorem c1940 (_x30 : ¬ p true 1 4) (_x32 : ¬ p true 1 6) (_x34 : p true 2 4) (_x35 : p true 2 5) (_x36 : p true 2 6) (_x37 : p true 3 4) (_x38 : p true 3 5) (_x39 : p true 3 6) (_x40 : p true 4 5) (_x41 : p true 4 6) (_x42 : p true 5 6) : False := by
  have h0 : ¬ p true 1 5 := fun t => c1934 h t _x32 _x34 _x35 _x36 _x37 _x38 _x39 _x40 _x41 _x42
  have h1 : p true 1 3 := Classical.byContradiction (fun t => c1938 h t _x30 _x32 _x34 _x35 _x36 _x37 _x38 _x39 _x40 _x41 _x42)
  have h2 : ¬ p true 1 2 := fun t => c777 h h1 t _x35 _x42 _x41 _x37
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c1939 h t h2 _x42 _x30 h0 _x32 _x34 _x35 _x36 _x37 _x38 _x39 _x41)
  have h4 : ¬ p true 0 2 := fun t => c639 h h3 t _x34 _x40 _x38 _x39
  have h5 : ¬ p true 0 3 := fun t => c687 h h3 t _x37 _x40 _x35 _x36
  have h6 : ¬ p true 0 5 := fun t => c737 h h3 t _x38 _x37 _x34 _x36
  have h7 : ¬ p true 0 4 := fun t => c719 h h3 t _x37 _x38 _x35 _x36
  exact c908 h h4 h5 h7 h6 h2 _x30 h0 _x32
theorem c1941 (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x28 : ¬ p true 1 2) (_x31 : ¬ p true 1 5) (_x32 : ¬ p true 1 6) (_x34 : p true 2 4) (_x35 : p true 2 5) (_x36 : p true 2 6) (_x37 : p true 3 4) (_x38 : p true 3 5) (_x39 : p true 3 6) (_x40 : p true 4 5) : False := by
  have h0 : ¬ p true 0 2 := fun t => c639 h _x27 t _x34 _x40 _x38 _x39
  have h1 : ¬ p true 0 3 := fun t => c687 h _x27 t _x37 _x40 _x35 _x36
  have h2 : ¬ p true 0 5 := fun t => c737 h _x27 t _x38 _x37 _x34 _x36
  have h3 : ¬ p true 0 4 := fun t => c719 h _x27 t _x37 _x38 _x35 _x36
  exact c909 h h0 h1 h3 h2 _x28 _x29 _x31 _x32
theorem c1942 (_x26 : ¬ p true 0 5) (_x27 : ¬ p true 0 6) (_x29 : ¬ p true 1 3) (_x28 : ¬ p true 1 2) (_x31 : ¬ p true 1 5) (_x32 : ¬ p true 1 6) (_x34 : p true 2 4) (_x35 : p true 2 5) (_x36 : p true 2 6) (_x37 : p true 3 4) (_x38 : p true 3 5) (_x39 : p true 3 6) (_x41 : p true 4 6) (_x42 : p true 5 6) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c1926 h t _x26 _x27 _x29 _x28 _x31 _x32 _x35 _x37 _x41 _x42)
  have h1 : ¬ p true 0 2 := fun t => c655 h h0 t _x35 _x42 _x39 _x37
  have h2 : ¬ p true 0 3 := fun t => c697 h h0 t _x38 _x42 _x36 _x34
  exact c899 h h1 h2 _x26 _x27 _x28 _x29 _x31 _x32
theorem c1943 (_x27 : ¬ p true 0 6) (_x29 : ¬ p true 1 3) (_x42 : p true 5 6) (_x28 : ¬ p true 1 2) (_x31 : ¬ p true 1 5) (_x32 : ¬ p true 1 6) (_x34 : p true 2 4) (_x35 : p true 2 5) (_x36 : p true 2 6) (_x37 : p true 3 4) (_x38 : p true 3 5) (_x39 : p true 3 6) (_x41 : p true 4 6) : False := by
  have h0 : p true 0 5 := Classical.byContradiction (fun t => c1942 h t _x27 _x29 _x28 _x31 _x32 _x34 _x35 _x36 _x37 _x38 _x39 _x41 _x42)
  have h1 : ¬ p true 0 2 := fun t => c643 h h0 t _x34 _x41 _x39 _x38
  have h2 : ¬ p true 0 3 := fun t => c689 h h0 t _x37 _x41 _x36 _x35
  have h3 : ¬ p true 0 4 := fun t => c721 h h0 t _x37 _x39 _x36 _x35
  exact c904 h h1 h2 h3 _x27 _x28 _x29 _x31 _x32
theorem c1944 (_x32 : ¬ p true 1 6) (_x34 : p true 2 4) (_x42 : p true 5 6) (_x35 : p true 2 5) (_x36 : p true 2 6) (_x37 : p true 3 4) (_x38 : p true 3 5) (_x39 : p true 3 6) (_x40 : p true 4 5) (_x41 : p true 4 6) : False := by
  have h0 : ¬ p true 1 5 := fun t => c1934 h t _x32 _x34 _x35 _x36 _x37 _x38 _x39 _x40 _x41 _x42
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c1940 h t _x32 _x34 _x35 _x36 _x37 _x38 _x39 _x40 _x41 _x42)
  have h2 : ¬ p true 1 2 := fun t => c775 h h1 t _x35 _x42 _x39 _x37
  have h3 : ¬ p true 1 3 := fun t => c817 h h1 t _x38 _x42 _x36 _x34
  have h4 : ¬ p true 0 6 := fun t => c1941 h t h3 h2 h0 _x32 _x34 _x35 _x36 _x37 _x38 _x39 _x40
  exact c1943 h h4 h3 _x42 h2 h0 _x32 _x34 _x35 _x36 _x37 _x38 _x39 _x41
theorem c1945 (_x27 : ¬ p true 0 6) (_x31 : ¬ p true 1 5) (_x42 : p true 5 6) (_x30 : ¬ p true 1 4) (_x29 : ¬ p true 1 3) (_x28 : ¬ p true 1 2) (_x34 : p true 2 4) (_x35 : p true 2 5) (_x36 : p true 2 6) (_x37 : p true 3 4) (_x38 : p true 3 5) (_x39 : p true 3 6) (_x41 : p true 4 6) : False := by
  have h0 : p true 0 5 := Classical.byContradiction (fun t => c1914 h t _x27 _x31 _x30 _x29 _x28 _x34 _x35 _x36 _x37 _x38 _x39 _x41 _x42)
  have h1 : ¬ p true 0 2 := fun t => c643 h h0 t _x34 _x41 _x39 _x38
  have h2 : ¬ p true 0 3 := fun t => c689 h h0 t _x37 _x41 _x36 _x35
  have h3 : ¬ p true 0 4 := fun t => c721 h h0 t _x37 _x39 _x36 _x35
  exact c906 h h1 h2 h3 _x27 _x28 _x29 _x30 _x31
theorem c1946 (_x34 : p true 2 4) (_x35 : p true 2 5) (_x42 : p true 5 6) (_x41 : p true 4 6) (_x36 : p true 2 6) (_x37 : p true 3 4) (_x38 : p true 3 5) (_x39 : p true 3 6) (_x40 : p true 4 5) : False := by
  have h0 : p true 1 6 := Classical.byContradiction (fun t => c1944 h t _x34 _x42 _x35 _x36 _x37 _x38 _x39 _x40 _x41)
  have h1 : ¬ p true 1 2 := fun t => c755 h h0 t _x34 _x37 _x38 _x42
  have h2 : ¬ p true 1 3 := fun t => c803 h h0 t _x37 _x34 _x35 _x42
  have h3 : ¬ p true 1 4 := fun t => c831 h h0 t _x34 _x35 _x38 _x39
  have h4 : ¬ p true 1 5 := fun t => c853 h h0 t _x35 _x34 _x37 _x39
  have h5 : p true 0 6 := Classical.byContradiction (fun t => c1945 h t h4 _x42 h3 h2 h1 _x34 _x35 _x36 _x37 _x38 _x39 _x41)
  have h6 : ¬ p true 0 2 := fun t => c639 h h5 t _x34 _x40 _x38 _x39
  have h7 : ¬ p true 0 3 := fun t => c687 h h5 t _x37 _x40 _x35 _x36
  have h8 : ¬ p true 0 5 := fun t => c737 h h5 t _x38 _x37 _x34 _x36
  have h9 : ¬ p true 0 4 := fun t => c719 h h5 t _x37 _x38 _x35 _x36
  exact c911 h h6 h7 h9 h8 h1 h2 h3 h4
theorem c1948 (_x15 : ¬ p false 2 6) (_x18 : ¬ p false 3 6) (_x20 : ¬ p false 4 6) (_x5 : ¬ p false 0 5) (_x12 : p false 2 3) (_x19 : ¬ p false 4 5) (_x14 : ¬ p false 2 5) (_x17 : ¬ p false 3 5) (_x3 : p false 0 3) (_x9 : p false 1 4) (_x13 : p false 2 4) : False := by
  have h0 : p false 1 6 := Classical.byContradiction (fun t => c1867 h _x5 _x14 _x17 _x19 t _x15 _x18 _x20)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c1868 h _x5 _x14 _x17 _x19 t _x15 _x18 _x20)
  exact c238 h h1 _x3 _x12 _x13 _x9 h0
theorem c1949 (_x18 : ¬ p false 3 6) (_x20 : ¬ p false 4 6) (_x5 : ¬ p false 0 5) (_x12 : p false 2 3) (_x19 : ¬ p false 4 5) (_x14 : ¬ p false 2 5) (_x17 : ¬ p false 3 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x9 : p false 1 4) (_x8 : p false 1 3) (_x13 : p false 2 4) : False := by
  have h0 : p false 2 6 := Classical.byContradiction (fun t => c1948 h t _x18 _x20 _x5 _x12 _x19 _x14 _x17 _x3 _x9 _x13)
  have h1 : ¬ p false 1 6 := fun t => c232 h _x4 _x3 _x8 t h0 _x13
  have h2 : ¬ p false 0 6 := fun t => c230 h t _x3 _x8 _x9 _x13 h0
  exact c1869 h _x5 _x14 _x17 _x19 h2 h1 _x18 _x20
theorem c1950 (_x20 : ¬ p false 4 6) (_x5 : ¬ p false 0 5) (_x12 : p false 2 3) (_x1 : p false 0 1) (_x19 : ¬ p false 4 5) (_x14 : ¬ p false 2 5) (_x17 : ¬ p false 3 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x9 : p false 1 4) (_x8 : p false 1 3) (_x7 : p false 1 2) (_x13 : p false 2 4) : False := by
  have h0 : p false 3 6 := Classical.byContradiction (fun t => c1949 h t _x20 _x5 _x12 _x19 _x14 _x17 _x4 _x3 _x9 _x8 _x13)
  have h1 : ¬ p false 1 6 := fun t => c182 h _x4 _x1 t h0 _x12 _x13
  have h2 : ¬ p false 2 6 := fun t => c162 h _x4 _x1 _x8 h0 t _x13
  have h3 : ¬ p false 0 6 := fun t => c254 h t _x4 _x13 _x7 _x8 h0
  exact c1870 h _x5 _x14 _x17 _x19 h3 h1 h2 _x20
theorem c1951 (_x5 : ¬ p false 0 5) (_x12 : p false 2 3) (_x13 : p false 2 4) (_x1 : p false 0 1) (_x19 : ¬ p false 4 5) (_x14 : ¬ p false 2 5) (_x17 : ¬ p false 3 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x9 : p false 1 4) (_x8 : p false 1 3) (_x7 : p false 1 2) : False := by
  have h0 : p false 4 6 := Classical.byContradiction (fun t => c1950 h t _x5 _x12 _x1 _x19 _x14 _x17 _x4 _x3 _x9 _x8 _x7 _x13)
  have h1 : ¬ p false 1 6 := fun t => c186 h _x3 _x1 t h0 _x13 _x12
  have h2 : ¬ p false 3 6 := fun t => c148 h _x3 _x1 _x7 _x13 h0 t
  have h3 : ¬ p false 2 6 := fun t => c228 h _x4 _x3 _x8 _x7 t h0
  have h4 : ¬ p false 0 6 := fun t => c226 h t _x3 _x8 _x7 _x13 h0
  exact c1871 h _x5 _x14 _x17 _x19 h4 h1 h3 h2
theorem c1952 (_x27 : p true 0 6) (_x31 : ¬ p true 1 5) (_x32 : p true 1 6) (_x13 : p false 2 4) (_x35 : p true 2 5) (_x36 : p true 2 6) (_x37 : p true 3 4) (_x38 : p true 3 5) (_x39 : p true 3 6) (_x40 : p true 4 5) (_x41 : p true 4 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h1 : ¬ p true 1 4 := fun t => c839 h _x32 t _x37 _x38 _x35 _x36
  have h2 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h1)
  have h3 : ¬ p true 1 3 := fun t => c807 h _x32 t _x37 _x40 _x35 _x36
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h3)
  have h5 : ¬ p true 1 2 := fun t => c767 h _x32 t _x35 _x38 _x37 _x41
  have h6 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h5)
  have h7 : ¬ p true 0 2 := fun t => c651 h _x27 t _x35 _x40 _x37 _x39
  have h8 : ¬ p true 0 3 := fun t => c687 h _x27 t _x37 _x40 _x35 _x36
  have h9 : ¬ p true 0 4 := fun t => c719 h _x27 t _x37 _x38 _x35 _x36
  have h10 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h7)
  have h11 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h8)
  have h12 : p true 0 5 := Classical.byContradiction (fun t => c911 h h7 h8 h9 t h5 h3 h1 _x31)
  have h13 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h9)
  have h14 : ¬ p false 3 5 := fun t => c92 h h11 h10 _x13 h2 h0 t
  have h15 : ¬ p false 2 5 := fun t => c112 h h13 h11 h4 h0 t _x13
  have h16 : ¬ p false 4 5 := fun t => c96 h h11 h10 _x13 t h0 h4
  have h17 : ¬ p true 0 1 := fun t => c543 h h12 t _x32 _x41 _x37 _x38
  have h18 : ¬ p true 2 3 := fun t => c731 h _x27 h12 _x35 t _x37 _x41
  have h19 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h17)
  have h20 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h18)
  have h21 : ¬ p false 0 5 := fun t => c118 h t h11 h20 _x13 h2 h0
  exact c1951 h h21 h20 _x13 h19 h16 h15 h14 h13 h11 h2 h4 h6
theorem c1953 (_x26 : p true 0 5) (_x27 : ¬ p true 0 6) (_x31 : ¬ p true 1 5) (_x30 : ¬ p true 1 4) (_x29 : ¬ p true 1 3) (_x28 : ¬ p true 1 2) (_x35 : p true 2 5) (_x36 : p true 2 6) (_x37 : p true 3 4) (_x38 : p true 3 5) (_x39 : p true 3 6) (_x41 : p true 4 6) : False := by
  have h0 : ¬ p true 0 2 := fun t => c663 h _x26 t _x36 _x41 _x37 _x38
  have h1 : ¬ p true 0 3 := fun t => c689 h _x26 t _x37 _x41 _x36 _x35
  have h2 : ¬ p true 0 4 := fun t => c721 h _x26 t _x37 _x39 _x36 _x35
  exact c906 h h0 h1 h2 _x27 _x28 _x29 _x30 _x31
theorem c1954 (_x31 : ¬ p true 1 5) (_x32 : p true 1 6) (_x35 : p true 2 5) (_x36 : p true 2 6) (_x37 : p true 3 4) (_x38 : p true 3 5) (_x39 : p true 3 6) (_x40 : p true 4 5) (_x41 : p true 4 6) (_x42 : p true 5 6) : False := by
  have h0 : ¬ p true 1 4 := fun t => c839 h _x32 t _x37 _x38 _x35 _x36
  have h1 : ¬ p true 1 3 := fun t => c807 h _x32 t _x37 _x40 _x35 _x36
  have h2 : ¬ p true 1 2 := fun t => c767 h _x32 t _x35 _x38 _x37 _x41
  have h3 : ¬ p true 2 4 := fun t => c1946 h t _x35 _x42 _x41 _x36 _x37 _x38 _x39 _x40
  have h4 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h3)
  have h5 : ¬ p true 0 6 := fun t => c1952 h t _x31 _x32 h4 _x35 _x36 _x37 _x38 _x39 _x40 _x41
  have h6 : ¬ p true 0 5 := fun t => c1953 h t h5 _x31 h0 h1 h2 _x35 _x36 _x37 _x38 _x39 _x41
  have h7 : p true 0 4 := Classical.byContradiction (fun t => c1913 h t h6 h5 _x31 h0 h1 h2 _x35 _x37 _x41 _x42)
  have h8 : ¬ p true 0 2 := fun t => c655 h h7 t _x35 _x42 _x39 _x37
  have h9 : ¬ p true 0 3 := fun t => c701 h h7 t _x39 _x36 _x35 _x40
  exact c901 h h8 h9 h6 h5 h2 h1 h0 _x31
theorem c1955 (_x25 : p true 0 4) (_x3 : p false 0 3) (_x12 : p false 2 3) (_x31 : p true 1 5) (_x9 : p false 1 4) (_x8 : p false 1 3) (_x13 : p false 2 4) (_x35 : p true 2 5) (_x36 : p true 2 6) (_x37 : p true 3 4) (_x38 : p true 3 5) (_x39 : p true 3 6) (_x42 : p true 5 6) : False := by
  have h0 : ¬ p true 0 1 := fun t => c535 h _x25 t _x31 _x42 _x39 _x37
  have h1 : ¬ p true 0 6 := fun t => c719 h t _x25 _x37 _x38 _x35 _x36
  have h2 : ¬ p true 0 5 := fun t => c721 h t _x25 _x37 _x39 _x36 _x35
  have h3 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h0)
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h1)
  have h5 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  have h6 : ¬ p false 3 5 := fun t => c46 h h5 h3 _x9 _x13 _x12 t
  have h7 : ¬ p false 3 6 := fun t => c166 h h4 h3 _x9 _x13 _x12 t
  have h8 : ¬ p false 4 6 := fun t => c154 h h4 h3 _x8 _x12 _x13 t
  have h9 : ¬ p false 4 5 := fun t => c34 h h5 h3 _x8 _x12 _x13 t
  have h10 : ¬ p false 2 6 := fun t => c230 h h4 _x3 _x8 _x9 _x13 t
  have h11 : ¬ p false 1 6 := fun t => c238 h h4 _x3 _x12 _x13 _x9 t
  have h12 : ¬ p false 2 5 := fun t => c110 h h5 _x3 _x8 _x9 _x13 t
  have h13 : ¬ p false 1 5 := fun t => c118 h h5 _x3 _x12 _x13 _x9 t
  exact c1862 h h13 h12 h6 h9 h11 h10 h7 h8
theorem c1956 (_x5 : p false 0 5) (_x6 : p false 0 6) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x12 : p false 2 3) (_x9 : p false 1 4) (_x8 : p false 1 3) (_x7 : p false 1 2) (_x13 : p false 2 4) : False := by
  have h0 : ¬ p false 3 6 := fun t => c250 h _x6 _x4 _x9 _x7 _x12 t
  have h1 : ¬ p false 1 6 := fun t => c238 h _x6 _x3 _x12 _x13 _x9 t
  have h2 : ¬ p false 2 6 := fun t => c230 h _x6 _x3 _x8 _x9 _x13 t
  have h3 : ¬ p false 4 6 := fun t => c234 h _x6 _x3 _x12 _x7 _x9 t
  have h4 : ¬ p false 4 5 := fun t => c114 h _x5 _x3 _x12 _x7 _x9 t
  have h5 : ¬ p false 2 5 := fun t => c110 h _x5 _x3 _x8 _x9 _x13 t
  have h6 : ¬ p false 1 5 := fun t => c118 h _x5 _x3 _x12 _x13 _x9 t
  have h7 : ¬ p false 3 5 := fun t => c130 h _x5 _x4 _x9 _x7 _x12 t
  exact c1862 h h6 h5 h7 h4 h1 h2 h0 h3
theorem c1957 (_x17 : ¬ p false 3 5) (_x19 : ¬ p false 4 5) (_x5 : ¬ p false 0 5) (_x18 : ¬ p false 3 6) (_x11 : ¬ p false 1 6) (_x15 : ¬ p false 2 6) (_x20 : ¬ p false 4 6) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x8 : p false 1 3) (_x13 : p false 2 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c1872 h _x5 t _x17 _x19 _x11 _x15 _x18 _x20)
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c1867 h _x5 t _x17 _x19 _x11 _x15 _x18 _x20)
  exact c112 h _x4 _x3 _x8 h0 h1 _x13
theorem c1958 (_x19 : ¬ p false 4 5) (_x1 : p false 0 1) (_x5 : ¬ p false 0 5) (_x18 : ¬ p false 3 6) (_x11 : ¬ p false 1 6) (_x15 : ¬ p false 2 6) (_x20 : ¬ p false 4 6) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x12 : p false 2 3) (_x8 : p false 1 3) (_x13 : p false 2 4) : False := by
  have h0 : p false 3 5 := Classical.byContradiction (fun t => c1957 h t _x19 _x5 _x18 _x11 _x15 _x20 _x4 _x3 _x8 _x13)
  have h1 : ¬ p false 2 5 := fun t => c42 h _x4 _x1 _x8 h0 t _x13
  have h2 : ¬ p false 1 5 := fun t => c62 h _x4 _x1 t h0 _x12 _x13
  exact c1877 h _x5 h2 h1 _x19 _x11 _x15 _x18 _x20
theorem c1959 (_x6 : p false 0 6) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x12 : p false 2 3) (_x9 : p false 1 4) (_x8 : p false 1 3) (_x7 : p false 1 2) (_x32 : p true 1 6) (_x13 : p false 2 4) (_x37 : p true 3 4) (_x38 : p true 3 5) (_x41 : p true 4 6) : False := by
  have h0 : ¬ p false 4 6 := fun t => c234 h _x6 _x3 _x12 _x7 _x9 t
  have h1 : ¬ p false 2 6 := fun t => c230 h _x6 _x3 _x8 _x9 _x13 t
  have h2 : ¬ p false 1 6 := fun t => c238 h _x6 _x3 _x12 _x13 _x9 t
  have h3 : ¬ p false 3 6 := fun t => c250 h _x6 _x4 _x9 _x7 _x12 t
  have h4 : ¬ p false 0 5 := fun t => c1956 h t _x6 _x4 _x3 _x12 _x9 _x8 _x7 _x13
  have h5 : p true 0 5 := Classical.byContradiction (fun t => c5 h h4 t)
  have h6 : ¬ p true 0 1 := fun t => c543 h h5 t _x32 _x41 _x37 _x38
  have h7 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h6)
  have h8 : p false 4 5 := Classical.byContradiction (fun t => c1958 h t h7 h4 h3 h2 h1 h0 _x4 _x3 _x12 _x8 _x13)
  have h9 : ¬ p false 3 5 := fun t => c28 h _x3 h7 _x7 _x13 h8 t
  have h10 : ¬ p false 2 5 := fun t => c108 h _x4 _x3 _x8 _x7 t h8
  have h11 : ¬ p false 1 5 := fun t => c66 h _x3 h7 t h8 _x13 _x12
  exact c1882 h h4 h11 h10 h9 h2 h1 h3 h0
theorem c1960 (_x18 : ¬ p false 3 6) (_x20 : ¬ p false 4 6) (_x10 : ¬ p false 1 5) (_x14 : ¬ p false 2 5) (_x17 : ¬ p false 3 5) (_x5 : ¬ p false 0 5) (_x6 : ¬ p false 0 6) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x8 : p false 1 3) (_x13 : p false 2 4) : False := by
  have h0 : p false 2 6 := Classical.byContradiction (fun t => c1883 h _x5 _x10 _x14 _x17 _x6 t _x18 _x20)
  have h1 : p false 1 6 := Classical.byContradiction (fun t => c1884 h _x5 _x10 _x14 _x17 _x6 t _x18 _x20)
  exact c232 h _x4 _x3 _x8 h1 h0 _x13
theorem c1961 (_x20 : ¬ p false 4 6) (_x10 : ¬ p false 1 5) (_x14 : ¬ p false 2 5) (_x17 : ¬ p false 3 5) (_x5 : ¬ p false 0 5) (_x1 : p false 0 1) (_x6 : ¬ p false 0 6) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x12 : p false 2 3) (_x8 : p false 1 3) (_x13 : p false 2 4) : False := by
  have h0 : p false 3 6 := Classical.byContradiction (fun t => c1960 h t _x20 _x10 _x14 _x17 _x5 _x6 _x4 _x3 _x8 _x13)
  have h1 : ¬ p false 1 6 := fun t => c182 h _x4 _x1 t h0 _x12 _x13
  have h2 : ¬ p false 2 6 := fun t => c162 h _x4 _x1 _x8 h0 t _x13
  exact c1885 h _x5 _x10 _x14 _x17 _x6 h1 h2 _x20
theorem c1962 (_x19 : p false 4 5) (_x5 : ¬ p false 0 5) (_x1 : p false 0 1) (_x6 : ¬ p false 0 6) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x12 : p false 2 3) (_x8 : p false 1 3) (_x7 : p false 1 2) (_x13 : p false 2 4) : False := by
  have h0 : ¬ p false 3 5 := fun t => c28 h _x3 _x1 _x7 _x13 _x19 t
  have h1 : ¬ p false 2 5 := fun t => c108 h _x4 _x3 _x8 _x7 t _x19
  have h2 : ¬ p false 1 5 := fun t => c66 h _x3 _x1 t _x19 _x13 _x12
  have h3 : p false 4 6 := Classical.byContradiction (fun t => c1961 h t h2 h1 h0 _x5 _x1 _x6 _x4 _x3 _x12 _x8 _x13)
  have h4 : ¬ p false 1 6 := fun t => c186 h _x3 _x1 t h3 _x13 _x12
  have h5 : ¬ p false 3 6 := fun t => c148 h _x3 _x1 _x7 _x13 h3 t
  have h6 : ¬ p false 2 6 := fun t => c228 h _x4 _x3 _x8 _x7 t h3
  exact c1886 h _x5 h2 h1 h0 _x6 h4 h6 h5
theorem c1963 (_x20 : p false 4 6) (_x10 : ¬ p false 1 5) (_x17 : ¬ p false 3 5) (_x5 : ¬ p false 0 5) (_x1 : p false 0 1) (_x6 : ¬ p false 0 6) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x12 : p false 2 3) (_x8 : p false 1 3) (_x7 : p false 1 2) (_x13 : p false 2 4) : False := by
  have h0 : ¬ p false 4 5 := fun t => c1962 h t _x5 _x1 _x6 _x4 _x3 _x12 _x8 _x7 _x13
  have h1 : ¬ p false 1 6 := fun t => c186 h _x3 _x1 t _x20 _x13 _x12
  have h2 : ¬ p false 3 6 := fun t => c148 h _x3 _x1 _x7 _x13 _x20 t
  have h3 : ¬ p false 2 6 := fun t => c228 h _x4 _x3 _x8 _x7 t _x20
  exact c1876 h _x5 _x10 _x17 h0 _x6 h1 h3 h2
theorem c1964 (_x18 : ¬ p false 3 6) (_x20 : ¬ p false 4 6) (_x10 : ¬ p false 1 5) (_x17 : ¬ p false 3 5) (_x19 : ¬ p false 4 5) (_x5 : ¬ p false 0 5) (_x6 : ¬ p false 0 6) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x8 : p false 1 3) (_x13 : p false 2 4) : False := by
  have h0 : p false 2 6 := Classical.byContradiction (fun t => c1873 h _x5 _x10 _x17 _x19 _x6 t _x18 _x20)
  have h1 : p false 1 6 := Classical.byContradiction (fun t => c1874 h _x5 _x10 _x17 _x19 _x6 t _x18 _x20)
  exact c232 h _x4 _x3 _x8 h1 h0 _x13
theorem c1965 (_x17 : ¬ p false 3 5) (_x5 : ¬ p false 0 5) (_x1 : p false 0 1) (_x6 : ¬ p false 0 6) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x12 : p false 2 3) (_x9 : p false 1 4) (_x8 : p false 1 3) (_x7 : p false 1 2) (_x13 : p false 2 4) : False := by
  have h0 : ¬ p false 4 5 := fun t => c1962 h t _x5 _x1 _x6 _x4 _x3 _x12 _x8 _x7 _x13
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c1951 h _x5 _x12 _x13 _x1 h0 t _x17 _x4 _x3 _x9 _x8 _x7)
  have h2 : ¬ p false 1 5 := fun t => c112 h _x4 _x3 _x8 t h1 _x13
  have h3 : ¬ p false 4 6 := fun t => c1963 h t h2 _x17 _x5 _x1 _x6 _x4 _x3 _x12 _x8 _x7 _x13
  have h4 : p false 3 6 := Classical.byContradiction (fun t => c1964 h t h3 h2 _x17 h0 _x5 _x6 _x4 _x3 _x8 _x13)
  have h5 : ¬ p false 1 6 := fun t => c182 h _x4 _x1 t h4 _x12 _x13
  have h6 : ¬ p false 2 6 := fun t => c162 h _x4 _x1 _x8 h4 t _x13
  exact c1875 h _x5 h2 _x17 h0 _x6 h5 h6 h3
theorem c1966 (_x18 : p false 3 6) (_x20 : ¬ p false 4 6) (_x10 : ¬ p false 1 5) (_x14 : ¬ p false 2 5) (_x19 : ¬ p false 4 5) (_x5 : ¬ p false 0 5) (_x1 : p false 0 1) (_x6 : ¬ p false 0 6) (_x4 : p false 0 4) (_x12 : p false 2 3) (_x8 : p false 1 3) (_x13 : p false 2 4) : False := by
  have h0 : ¬ p false 1 6 := fun t => c182 h _x4 _x1 t _x18 _x12 _x13
  have h1 : ¬ p false 2 6 := fun t => c162 h _x4 _x1 _x8 _x18 t _x13
  exact c1880 h _x5 _x10 _x14 _x19 _x6 h0 h1 _x20
theorem c1967 (_x20 : ¬ p false 4 6) (_x10 : ¬ p false 1 5) (_x14 : ¬ p false 2 5) (_x19 : ¬ p false 4 5) (_x5 : ¬ p false 0 5) (_x1 : p false 0 1) (_x6 : ¬ p false 0 6) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x12 : p false 2 3) (_x8 : p false 1 3) (_x13 : p false 2 4) : False := by
  have h0 : ¬ p false 3 6 := fun t => c1966 h t _x20 _x10 _x14 _x19 _x5 _x1 _x6 _x4 _x12 _x8 _x13
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c1878 h _x5 _x10 _x14 _x19 _x6 t h0 _x20)
  have h2 : p false 1 6 := Classical.byContradiction (fun t => c1879 h _x5 _x10 _x14 _x19 _x6 t h0 _x20)
  exact c232 h _x4 _x3 _x8 h2 h1 _x13
theorem c1968 (_x5 : ¬ p false 0 5) (_x1 : p false 0 1) (_x6 : ¬ p false 0 6) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x12 : p false 2 3) (_x9 : p false 1 4) (_x8 : p false 1 3) (_x7 : p false 1 2) (_x13 : p false 2 4) : False := by
  have h0 : ¬ p false 4 5 := fun t => c1962 h t _x5 _x1 _x6 _x4 _x3 _x12 _x8 _x7 _x13
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c1965 h t _x5 _x1 _x6 _x4 _x3 _x12 _x9 _x8 _x7 _x13)
  have h2 : ¬ p false 2 5 := fun t => c42 h _x4 _x1 _x8 h1 t _x13
  have h3 : ¬ p false 1 5 := fun t => c62 h _x4 _x1 t h1 _x12 _x13
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c1967 h t h3 h2 h0 _x5 _x1 _x6 _x4 _x3 _x12 _x8 _x13)
  have h5 : ¬ p false 1 6 := fun t => c186 h _x3 _x1 t h4 _x13 _x12
  have h6 : ¬ p false 3 6 := fun t => c148 h _x3 _x1 _x7 _x13 h4 t
  have h7 : ¬ p false 2 6 := fun t => c228 h _x4 _x3 _x8 _x7 t h4
  exact c1881 h _x5 h3 h2 h0 _x6 h5 h7 h6
theorem c1969 (_x20 : p false 4 6) (_x17 : ¬ p false 3 5) (_x10 : ¬ p false 1 5) (_x14 : ¬ p false 2 5) (_x19 : ¬ p false 4 5) (_x1 : p false 0 1) (_x6 : ¬ p false 0 6) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x12 : p false 2 3) (_x8 : p false 1 3) (_x7 : p false 1 2) (_x13 : p false 2 4) : False := by
  have h0 : ¬ p false 1 6 := fun t => c186 h _x3 _x1 t _x20 _x13 _x12
  have h1 : ¬ p false 3 6 := fun t => c148 h _x3 _x1 _x7 _x13 _x20 t
  have h2 : ¬ p false 2 6 := fun t => c228 h _x4 _x3 _x8 _x7 t _x20
  exact c1866 h _x10 _x14 _x17 _x19 _x6 h0 h2 h1
theorem c1970 (_x18 : ¬ p false 3 6) (_x20 : ¬ p false 4 6) (_x17 : ¬ p false 3 5) (_x10 : ¬ p false 1 5) (_x14 : ¬ p false 2 5) (_x19 : ¬ p false 4 5) (_x6 : ¬ p false 0 6) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x8 : p false 1 3) (_x13 : p false 2 4) : False := by
  have h0 : p false 2 6 := Classical.byContradiction (fun t => c1863 h _x10 _x14 _x17 _x19 _x6 t _x18 _x20)
  have h1 : p false 1 6 := Classical.byContradiction (fun t => c1864 h _x10 _x14 _x17 _x19 _x6 t _x18 _x20)
  exact c232 h _x4 _x3 _x8 h1 h0 _x13
theorem c1971 (_x17 : ¬ p false 3 5) (_x10 : ¬ p false 1 5) (_x13 : p false 2 4) (_x14 : ¬ p false 2 5) (_x19 : ¬ p false 4 5) (_x1 : p false 0 1) (_x6 : ¬ p false 0 6) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x12 : p false 2 3) (_x8 : p false 1 3) (_x7 : p false 1 2) : False := by
  have h0 : ¬ p false 4 6 := fun t => c1969 h t _x17 _x10 _x14 _x19 _x1 _x6 _x4 _x3 _x12 _x8 _x7 _x13
  have h1 : p false 3 6 := Classical.byContradiction (fun t => c1970 h t h0 _x17 _x10 _x14 _x19 _x6 _x4 _x3 _x8 _x13)
  have h2 : ¬ p false 1 6 := fun t => c182 h _x4 _x1 t h1 _x12 _x13
  have h3 : ¬ p false 2 6 := fun t => c162 h _x4 _x1 _x8 h1 t _x13
  exact c1865 h _x10 _x14 _x17 _x19 _x6 h2 h3 h0
theorem c1972 (_x1 : p false 0 1) (_x6 : ¬ p false 0 6) (_x13 : p false 2 4) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x12 : p false 2 3) (_x9 : p false 1 4) (_x8 : p false 1 3) (_x7 : p false 1 2) : False := by
  have h0 : p false 0 5 := Classical.byContradiction (fun t => c1968 h t _x1 _x6 _x4 _x3 _x12 _x9 _x8 _x7 _x13)
  have h1 : ¬ p false 4 5 := fun t => c114 h h0 _x3 _x12 _x7 _x9 t
  have h2 : ¬ p false 2 5 := fun t => c110 h h0 _x3 _x8 _x9 _x13 t
  have h3 : ¬ p false 1 5 := fun t => c118 h h0 _x3 _x12 _x13 _x9 t
  have h4 : ¬ p false 3 5 := fun t => c130 h h0 _x4 _x9 _x7 _x12 t
  exact c1971 h h4 h3 _x13 h2 h1 _x1 _x6 _x4 _x3 _x12 _x8 _x7
theorem c1973 (_x3 : p false 0 3) (_x32 : p true 1 6) (_x35 : p true 2 5) (_x36 : p true 2 6) (_x37 : p true 3 4) (_x38 : p true 3 5) (_x39 : p true 3 6) (_x40 : p true 4 5) (_x41 : p true 4 6) (_x42 : p true 5 6) : False := by
  have h0 : p true 1 5 := Classical.byContradiction (fun t => c1954 h t _x32 _x35 _x36 _x37 _x38 _x39 _x40 _x41 _x42)
  have h1 : ¬ p true 2 3 := fun t => c851 h _x32 h0 _x35 t _x37 _x41
  have h2 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h1)
  have h3 : ¬ p true 1 4 := fun t => c839 h _x32 t _x37 _x38 _x35 _x36
  have h4 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h3)
  have h5 : ¬ p true 1 3 := fun t => c807 h _x32 t _x37 _x40 _x35 _x36
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h5)
  have h7 : ¬ p true 1 2 := fun t => c767 h _x32 t _x35 _x38 _x37 _x41
  have h8 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h7)
  have h9 : ¬ p true 2 4 := fun t => c1946 h t _x35 _x42 _x41 _x36 _x37 _x38 _x39 _x40
  have h10 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h9)
  have h11 : ¬ p true 0 4 := fun t => c1955 h t _x3 h2 h0 h4 h6 h10 _x35 _x36 _x37 _x38 _x39 _x42
  have h12 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h11)
  have h13 : ¬ p false 0 6 := fun t => c1959 h t h12 _x3 h2 h4 h6 h8 _x32 h10 _x37 _x38 _x41
  have h14 : p true 0 6 := Classical.byContradiction (fun t => c6 h h13 t)
  have h15 : ¬ p true 0 1 := fun t => c531 h h14 t h0 _x40 _x37 _x39
  have h16 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h15)
  exact c1972 h h16 h13 h10 h12 _x3 h2 h4 h6 h8
theorem c1974 (_x32 : p true 1 6) (_x35 : p true 2 5) (_x36 : p true 2 6) (_x37 : p true 3 4) (_x38 : p true 3 5) (_x39 : p true 3 6) (_x40 : p true 4 5) (_x41 : p true 4 6) (_x42 : p true 5 6) : False := by
  have h0 : ¬ p true 2 4 := fun t => c1946 h t _x35 _x42 _x41 _x36 _x37 _x38 _x39 _x40
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h0)
  have h2 : ¬ p true 1 2 := fun t => c767 h _x32 t _x35 _x38 _x37 _x41
  have h3 : ¬ p true 1 3 := fun t => c807 h _x32 t _x37 _x40 _x35 _x36
  have h4 : ¬ p true 1 4 := fun t => c839 h _x32 t _x37 _x38 _x35 _x36
  have h5 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h2)
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h3)
  have h7 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h4)
  have h8 : p true 1 5 := Classical.byContradiction (fun t => c1954 h t _x32 _x35 _x36 _x37 _x38 _x39 _x40 _x41 _x42)
  have h9 : ¬ p true 2 3 := fun t => c851 h _x32 h8 _x35 t _x37 _x41
  have h10 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h9)
  have h11 : ¬ p false 0 3 := fun t => c1973 h t _x32 _x35 _x36 _x37 _x38 _x39 _x40 _x41 _x42
  have h12 : p true 0 3 := Classical.byContradiction (fun t => c3 h h11 t)
  have h13 : ¬ p true 0 1 := fun t => c537 h h12 t h8 _x42 _x41 _x37
  have h14 : ¬ p true 0 4 := fun t => c693 h t h12 _x38 _x35 _x36 _x41
  have h15 : ¬ p true 0 6 := fun t => c687 h t h12 _x37 _x40 _x35 _x36
  have h16 : ¬ p true 0 5 := fun t => c689 h t h12 _x37 _x41 _x36 _x35
  have h17 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h13)
  have h18 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h14)
  have h19 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h15)
  have h20 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h16)
  have h21 : ¬ p false 3 6 := fun t => c166 h h19 h17 h7 h1 h10 t
  have h22 : ¬ p false 4 6 := fun t => c154 h h19 h17 h6 h10 h1 t
  have h23 : ¬ p false 2 6 := fun t => c252 h h19 h18 h7 h6 h10 t
  have h24 : ¬ p false 1 6 := fun t => c256 h h19 h18 h1 h10 h6 t
  have h25 : ¬ p false 3 5 := fun t => c130 h h20 h18 h7 h5 h10 t
  have h26 : ¬ p false 2 5 := fun t => c132 h h20 h18 h7 h6 h10 t
  have h27 : ¬ p false 1 5 := fun t => c136 h h20 h18 h1 h10 h6 t
  have h28 : ¬ p false 4 5 := fun t => c34 h h20 h17 h6 h10 h1 t
  exact c1862 h h27 h26 h25 h28 h24 h23 h21 h22
theorem c1975 (_x24 : p true 0 3) (_x8 : p false 1 3) (_x12 : p false 2 3) (_x11 : p false 1 6) (_x13 : p false 2 4) (_x35 : p true 2 5) (_x36 : p true 2 6) (_x37 : p true 3 4) (_x38 : p true 3 5) (_x40 : p true 4 5) (_x41 : p true 4 6) : False := by
  have h0 : ¬ p true 0 4 := fun t => c693 h t _x24 _x38 _x35 _x36 _x41
  have h1 : ¬ p true 0 6 := fun t => c687 h t _x24 _x37 _x40 _x35 _x36
  have h2 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h0)
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h1)
  exact c256 h h3 h2 _x13 _x12 _x8 _x11
theorem c1976 (_x6 : p false 0 6) (_x24 : ¬ p true 0 3) (_x8 : p false 1 3) (_x12 : p false 2 3) (_x32 : ¬ p true 1 6) (_x13 : p false 2 4) (_x35 : p true 2 5) (_x36 : p true 2 6) (_x37 : p true 3 4) (_x38 : p true 3 5) (_x39 : p true 3 6) (_x40 : p true 4 5) (_x42 : p true 5 6) : False := by
  have h0 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h1 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h2 : ¬ p false 1 4 := fun t => c238 h _x6 h0 _x12 _x13 t h1
  have h3 : ¬ p false 0 4 := fun t => c256 h _x6 t _x13 _x12 _x8 h1
  have h4 : p true 1 4 := Classical.byContradiction (fun t => c9 h h2 t)
  have h5 : p true 0 4 := Classical.byContradiction (fun t => c4 h h3 t)
  have h6 : ¬ p true 1 2 := fun t => c775 h h4 t _x35 _x42 _x39 _x37
  have h7 : ¬ p true 1 3 := fun t => c821 h h4 t _x39 _x36 _x35 _x40
  have h8 : ¬ p true 1 5 := fun t => c841 h t h4 _x37 _x39 _x36 _x35
  have h9 : ¬ p true 0 2 := fun t => c655 h h5 t _x35 _x42 _x39 _x37
  have h10 : ¬ p true 0 6 := fun t => c719 h t h5 _x37 _x38 _x35 _x36
  have h11 : ¬ p true 0 5 := fun t => c721 h t h5 _x37 _x39 _x36 _x35
  exact c899 h h9 _x24 h11 h10 h6 h7 h8 _x32
theorem c1977 (_x30 : p true 1 4) (_x4 : p false 0 4) (_x2 : p false 0 2) (_x6 : ¬ p false 0 6) (_x3 : p false 0 3) (_x8 : p false 1 3) (_x12 : p false 2 3) (_x11 : p false 1 6) (_x13 : p false 2 4) (_x35 : p true 2 5) (_x36 : p true 2 6) (_x37 : p true 3 4) (_x39 : p true 3 6) (_x42 : p true 5 6) : False := by
  have h0 : ¬ p false 2 6 := fun t => c232 h _x4 _x3 _x8 _x11 t _x13
  have h1 : ¬ p false 4 6 := fun t => c204 h _x4 _x2 _x12 _x8 _x11 t
  have h2 : ¬ p true 1 2 := fun t => c775 h _x30 t _x35 _x42 _x39 _x37
  have h3 : ¬ p true 1 5 := fun t => c841 h t _x30 _x37 _x39 _x36 _x35
  have h4 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h2)
  have h5 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h3)
  have h6 : ¬ p false 3 6 := fun t => c246 h _x4 _x3 t _x11 h4 _x13
  have h7 : ¬ p false 3 5 := fun t => c126 h _x4 _x3 t h5 h4 _x13
  have h8 : ¬ p false 2 5 := fun t => c112 h _x4 _x3 _x8 h5 t _x13
  have h9 : ¬ p false 4 5 := fun t => c96 h _x3 _x2 _x13 t h5 _x8
  have h10 : ¬ p false 0 5 := fun t => c136 h t _x4 _x13 _x12 _x8 h5
  exact c1868 h h10 h8 h7 h9 _x6 h0 h6 h1
theorem c1978 (_x10 : p false 1 5) (_x18 : ¬ p false 3 6) (_x9 : p false 1 4) (_x20 : ¬ p false 4 6) (_x4 : p false 0 4) (_x2 : p false 0 2) (_x3 : p false 0 3) (_x8 : p false 1 3) (_x12 : p false 2 3) (_x13 : p false 2 4) : False := by
  have h0 : ¬ p false 2 5 := fun t => c112 h _x4 _x3 _x8 _x10 t _x13
  have h1 : ¬ p false 4 5 := fun t => c96 h _x3 _x2 _x13 t _x10 _x8
  have h2 : ¬ p false 0 5 := fun t => c118 h t _x3 _x12 _x13 _x9 _x10
  have h3 : ¬ p false 3 5 := fun t => c88 h _x4 _x2 _x12 t _x10 _x9
  exact c1949 h _x18 _x20 h2 _x12 h1 h0 h3 _x4 _x3 _x9 _x8 _x13
theorem c1979 (_x8 : p false 1 3) (_x12 : p false 2 3) (_x35 : p true 2 5) (_x36 : p true 2 6) (_x37 : p true 3 4) (_x38 : p true 3 5) (_x39 : p true 3 6) (_x40 : p true 4 5) (_x41 : p true 4 6) (_x42 : p true 5 6) : False := by
  have h0 : ¬ p true 1 6 := fun t => c1974 h t _x35 _x36 _x37 _x38 _x39 _x40 _x41 _x42
  have h1 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h0)
  have h2 : ¬ p true 2 4 := fun t => c1946 h t _x35 _x42 _x41 _x36 _x37 _x38 _x39 _x40
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h2)
  have h4 : ¬ p true 0 3 := fun t => c1975 h t _x8 _x12 h1 h3 _x35 _x36 _x37 _x38 _x40 _x41
  have h5 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h4)
  have h6 : ¬ p false 0 6 := fun t => c1976 h t h4 _x8 _x12 h0 h3 _x35 _x36 _x37 _x38 _x39 _x40 _x42
  have h7 : p true 0 6 := Classical.byContradiction (fun t => c6 h h6 t)
  have h8 : ¬ p true 0 2 := fun t => c651 h h7 t _x35 _x40 _x37 _x39
  have h9 : ¬ p true 0 4 := fun t => c719 h h7 t _x37 _x38 _x35 _x36
  have h10 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h8)
  have h11 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h9)
  have h12 : ¬ p false 4 6 := fun t => c204 h h11 h10 _x12 _x8 h1 t
  have h13 : ¬ p true 1 4 := fun t => c1977 h t h11 h10 h6 h5 _x8 _x12 h1 h3 _x35 _x36 _x37 _x39 _x42
  have h14 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h13)
  have h15 : ¬ p false 3 6 := fun t => c208 h h11 h10 _x12 t h1 h14
  have h16 : ¬ p false 1 5 := fun t => c1978 h t h15 h14 h12 h11 h10 h5 _x8 _x12 h3
  have h17 : p true 1 5 := Classical.byContradiction (fun t => c10 h h16 t)
  have h18 : ¬ p true 1 2 := fun t => c779 h h17 t _x36 _x39 _x37 _x40
  have h19 : ¬ p true 0 1 := fun t => c531 h h7 t h17 _x40 _x37 _x39
  have h20 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h18)
  have h21 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h19)
  exact c1972 h h21 h6 h3 h11 h5 _x12 h14 _x8 h20
theorem c1980 (_x3 : p false 0 3) (_x9 : p false 1 4) (_x10 : p false 1 5) (_x7 : p false 1 2) (_x12 : p false 2 3) (_x11 : p false 1 6) (_x13 : p false 2 4) (_x35 : p true 2 5) (_x36 : p true 2 6) (_x37 : p true 3 4) (_x38 : p true 3 5) (_x39 : p true 3 6) (_x41 : p true 4 6) : False := by
  have h0 : ¬ p false 0 5 := fun t => c118 h t _x3 _x12 _x13 _x9 _x10
  have h1 : ¬ p false 0 6 := fun t => c238 h t _x3 _x12 _x13 _x9 _x11
  have h2 : p true 0 5 := Classical.byContradiction (fun t => c5 h h0 t)
  have h3 : ¬ p true 0 2 := fun t => c663 h h2 t _x36 _x41 _x37 _x38
  have h4 : ¬ p true 0 4 := fun t => c721 h h2 t _x37 _x39 _x36 _x35
  have h5 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h3)
  have h6 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h4)
  have h7 : ¬ p false 3 5 := fun t => c92 h _x3 h5 _x13 _x9 _x10 t
  have h8 : ¬ p false 3 6 := fun t => c212 h _x3 h5 _x13 _x9 _x11 t
  have h9 : ¬ p false 4 6 := fun t => c236 h h6 _x3 _x12 _x7 _x11 t
  have h10 : ¬ p false 2 5 := fun t => c120 h h6 _x3 _x12 t _x10 _x9
  have h11 : ¬ p false 2 6 := fun t => c240 h h6 _x3 _x12 t _x11 _x9
  have h12 : ¬ p false 4 5 := fun t => c116 h h6 _x3 _x12 _x7 _x10 t
  exact c1868 h h0 h10 h7 h12 h1 h11 h8 h9
theorem c1981 (_x12 : p false 2 3) (_x35 : p true 2 5) (_x36 : p true 2 6) (_x37 : p true 3 4) (_x38 : p true 3 5) (_x39 : p true 3 6) (_x40 : p true 4 5) (_x41 : p true 4 6) (_x42 : p true 5 6) : False := by
  have h0 : ¬ p true 1 6 := fun t => c1974 h t _x35 _x36 _x37 _x38 _x39 _x40 _x41 _x42
  have h1 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h0)
  have h2 : ¬ p true 2 4 := fun t => c1946 h t _x35 _x42 _x41 _x36 _x37 _x38 _x39 _x40
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h2)
  have h4 : ¬ p false 1 3 := fun t => c1979 h t _x12 _x35 _x36 _x37 _x38 _x39 _x40 _x41 _x42
  have h5 : p true 1 3 := Classical.byContradiction (fun t => c8 h h4 t)
  have h6 : ¬ p true 1 2 := fun t => c777 h h5 t _x35 _x42 _x41 _x37
  have h7 : ¬ p true 1 5 := fun t => c809 h t h5 _x37 _x41 _x36 _x35
  have h8 : ¬ p true 1 4 := fun t => c813 h t h5 _x38 _x35 _x36 _x41
  have h9 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h6)
  have h10 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h7)
  have h11 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h8)
  have h12 : ¬ p false 0 3 := fun t => c1980 h t h11 h10 h9 _x12 h1 h3 _x35 _x36 _x37 _x38 _x39 _x41
  have h13 : p true 0 3 := Classical.byContradiction (fun t => c3 h h12 t)
  have h14 : ¬ p true 0 2 := fun t => c657 h h13 t _x35 _x42 _x41 _x37
  have h15 : ¬ p true 0 4 := fun t => c693 h t h13 _x38 _x35 _x36 _x41
  have h16 : ¬ p true 0 6 := fun t => c687 h t h13 _x37 _x40 _x35 _x36
  have h17 : ¬ p true 0 5 := fun t => c689 h t h13 _x37 _x41 _x36 _x35
  exact c893 h h14 h15 h17 h16 h6 h8 h7 h0
theorem c1982 (_x30 : ¬ p true 1 4) (_x31 : ¬ p true 1 5) (_x24 : p true 0 3) (_x32 : ¬ p true 1 6) (_x35 : p true 2 5) (_x36 : p true 2 6) (_x37 : p true 3 4) (_x38 : p true 3 5) (_x40 : p true 4 5) (_x41 : p true 4 6) (_x42 : p true 5 6) : False := by
  have h0 : ¬ p true 0 5 := fun t => c689 h t _x24 _x37 _x41 _x36 _x35
  have h1 : ¬ p true 0 6 := fun t => c687 h t _x24 _x37 _x40 _x35 _x36
  have h2 : ¬ p true 0 4 := fun t => c693 h t _x24 _x38 _x35 _x36 _x41
  have h3 : ¬ p true 0 2 := fun t => c657 h _x24 t _x35 _x42 _x41 _x37
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c893 h h3 h2 h0 h1 t _x30 _x31 _x32)
  have h5 : p true 1 3 := Classical.byContradiction (fun t => c1918 h h2 h0 h1 t _x30 _x31 _x32 _x35 _x37 _x41 _x42)
  exact c785 h h5 h4 _x36 _x41 _x40 _x38
theorem c1983 (_x31 : ¬ p true 1 5) (_x24 : p true 0 3) (_x35 : p true 2 5) (_x36 : p true 2 6) (_x37 : p true 3 4) (_x38 : p true 3 5) (_x39 : p true 3 6) (_x40 : p true 4 5) (_x41 : p true 4 6) (_x42 : p true 5 6) : False := by
  have h0 : ¬ p true 0 5 := fun t => c689 h t _x24 _x37 _x41 _x36 _x35
  have h1 : ¬ p true 0 6 := fun t => c687 h t _x24 _x37 _x40 _x35 _x36
  have h2 : ¬ p true 0 4 := fun t => c693 h t _x24 _x38 _x35 _x36 _x41
  have h3 : ¬ p true 0 2 := fun t => c657 h _x24 t _x35 _x42 _x41 _x37
  have h4 : ¬ p true 1 6 := fun t => c1974 h t _x35 _x36 _x37 _x38 _x39 _x40 _x41 _x42
  have h5 : p true 1 4 := Classical.byContradiction (fun t => c1982 h t _x31 _x24 h4 _x35 _x36 _x37 _x38 _x40 _x41 _x42)
  have h6 : ¬ p true 1 2 := fun t => c775 h h5 t _x35 _x42 _x39 _x37
  have h7 : ¬ p true 1 3 := fun t => c821 h h5 t _x39 _x36 _x35 _x40
  exact c894 h h3 h2 h0 h1 h6 h7 _x31 h4
theorem c1984 (_x24 : p true 0 3) (_x35 : p true 2 5) (_x36 : p true 2 6) (_x37 : p true 3 4) (_x38 : p true 3 5) (_x39 : p true 3 6) (_x40 : p true 4 5) (_x41 : p true 4 6) (_x42 : p true 5 6) : False := by
  have h0 : ¬ p false 2 3 := fun t => c1981 h t _x35 _x36 _x37 _x38 _x39 _x40 _x41 _x42
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c12 h h0 t)
  have h2 : ¬ p true 1 6 := fun t => c1974 h t _x35 _x36 _x37 _x38 _x39 _x40 _x41 _x42
  have h3 : ¬ p true 0 2 := fun t => c657 h _x24 t _x35 _x42 _x41 _x37
  have h4 : ¬ p true 0 4 := fun t => c693 h t _x24 _x38 _x35 _x36 _x41
  have h5 : ¬ p true 0 6 := fun t => c687 h t _x24 _x37 _x40 _x35 _x36
  have h6 : ¬ p true 0 5 := fun t => c689 h t _x24 _x37 _x41 _x36 _x35
  have h7 : p true 1 5 := Classical.byContradiction (fun t => c1983 h t _x24 _x35 _x36 _x37 _x38 _x39 _x40 _x41 _x42)
  have h8 : ¬ p true 1 2 := fun t => c779 h h7 t _x36 _x39 _x37 _x40
  have h9 : ¬ p true 1 3 := fun t => c809 h h7 t _x37 _x41 _x36 _x35
  have h10 : ¬ p true 1 4 := fun t => c837 h h7 t _x37 h1 _x36 _x42
  exact c895 h h3 h4 h6 h5 h8 h9 h10 h2
theorem c1985 (_x23 : ¬ p true 0 2) (_x30 : ¬ p true 1 4) (_x29 : ¬ p true 1 3) (_x28 : ¬ p true 1 2) (_x25 : ¬ p true 0 4) (_x24 : ¬ p true 0 3) (_x33 : p true 2 3) (_x32 : ¬ p true 1 6) (_x35 : p true 2 5) (_x37 : p true 3 4) (_x41 : p true 4 6) : False := by
  have h0 : p true 0 5 := Classical.byContradiction (fun t => c910 h _x23 _x24 _x25 t _x28 _x29 _x30 _x32)
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c905 h _x23 _x24 _x25 t _x28 _x29 _x30 _x32)
  exact c731 h h1 h0 _x35 _x33 _x37 _x41
theorem c1986 (_x31 : p true 1 5) (_x25 : ¬ p true 0 4) (_x35 : p true 2 5) (_x36 : p true 2 6) (_x37 : p true 3 4) (_x38 : p true 3 5) (_x39 : p true 3 6) (_x40 : p true 4 5) (_x41 : p true 4 6) (_x42 : p true 5 6) : False := by
  have h0 : ¬ p true 0 3 := fun t => c1984 h t _x35 _x36 _x37 _x38 _x39 _x40 _x41 _x42
  have h1 : ¬ p false 2 3 := fun t => c1981 h t _x35 _x36 _x37 _x38 _x39 _x40 _x41 _x42
  have h2 : p true 2 3 := Classical.byContradiction (fun t => c12 h h1 t)
  have h3 : ¬ p true 1 6 := fun t => c1974 h t _x35 _x36 _x37 _x38 _x39 _x40 _x41 _x42
  have h4 : ¬ p true 1 2 := fun t => c779 h _x31 t _x36 _x39 _x37 _x40
  have h5 : ¬ p true 1 3 := fun t => c809 h _x31 t _x37 _x41 _x36 _x35
  have h6 : ¬ p true 1 4 := fun t => c837 h _x31 t _x37 h2 _x36 _x42
  have h7 : p true 0 2 := Classical.byContradiction (fun t => c1985 h t h6 h5 h4 _x25 h0 h2 h3 _x35 _x37 _x41)
  have h8 : ¬ p true 0 5 := fun t => c631 h t h7 h2 _x39 _x41 _x40
  have h9 : ¬ p true 0 6 := fun t => c627 h t h7 h2 _x38 _x40 _x41
  exact c890 h h0 _x25 h8 h9 h4 h5 h6 h3
theorem c1987 (_x23 : p true 0 2) (_x30 : ¬ p true 1 4) (_x31 : ¬ p true 1 5) (_x25 : ¬ p true 0 4) (_x24 : ¬ p true 0 3) (_x33 : p true 2 3) (_x32 : ¬ p true 1 6) (_x35 : p true 2 5) (_x37 : p true 3 4) (_x38 : p true 3 5) (_x39 : p true 3 6) (_x40 : p true 4 5) (_x41 : p true 4 6) (_x42 : p true 5 6) : False := by
  have h0 : ¬ p true 0 5 := fun t => c631 h t _x23 _x33 _x39 _x41 _x40
  have h1 : ¬ p true 0 6 := fun t => c627 h t _x23 _x33 _x38 _x40 _x41
  have h2 : p true 1 3 := Classical.byContradiction (fun t => c887 h _x24 _x25 h0 h1 t _x30 _x31 _x32)
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c888 h _x24 _x25 h0 h1 t _x30 _x31 _x32)
  exact c777 h h2 h3 _x35 _x42 _x41 _x37
theorem c1988 (_x29 : ¬ p true 1 3) (_x23 : ¬ p true 0 2) (_x30 : ¬ p true 1 4) (_x31 : ¬ p true 1 5) (_x25 : ¬ p true 0 4) (_x24 : ¬ p true 0 3) (_x33 : p true 2 3) (_x32 : ¬ p true 1 6) (_x35 : p true 2 5) (_x37 : p true 3 4) (_x41 : p true 4 6) : False := by
  have h0 : p true 0 5 := Classical.byContradiction (fun t => c907 h _x23 _x24 _x25 t _x29 _x30 _x31 _x32)
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c902 h _x23 _x24 _x25 t _x29 _x30 _x31 _x32)
  exact c731 h h1 h0 _x35 _x33 _x37 _x41
theorem c1989 (_x30 : ¬ p true 1 4) (_x25 : ¬ p true 0 4) (_x35 : p true 2 5) (_x36 : p true 2 6) (_x37 : p true 3 4) (_x38 : p true 3 5) (_x39 : p true 3 6) (_x40 : p true 4 5) (_x41 : p true 4 6) (_x42 : p true 5 6) : False := by
  have h0 : ¬ p true 1 5 := fun t => c1986 h t _x25 _x35 _x36 _x37 _x38 _x39 _x40 _x41 _x42
  have h1 : ¬ p true 0 3 := fun t => c1984 h t _x35 _x36 _x37 _x38 _x39 _x40 _x41 _x42
  have h2 : ¬ p false 2 3 := fun t => c1981 h t _x35 _x36 _x37 _x38 _x39 _x40 _x41 _x42
  have h3 : p true 2 3 := Classical.byContradiction (fun t => c12 h h2 t)
  have h4 : ¬ p true 1 6 := fun t => c1974 h t _x35 _x36 _x37 _x38 _x39 _x40 _x41 _x42
  have h5 : ¬ p true 0 2 := fun t => c1987 h t _x30 h0 _x25 h1 h3 h4 _x35 _x37 _x38 _x39 _x40 _x41 _x42
  have h6 : p true 1 3 := Classical.byContradiction (fun t => c1988 h t h5 _x30 h0 _x25 h1 h3 h4 _x35 _x37 _x41)
  have h7 : ¬ p true 1 2 := fun t => c777 h h6 t _x35 _x42 _x41 _x37
  have h8 : p true 0 6 := Classical.byContradiction (fun t => c903 h h5 h1 _x25 t h7 _x30 h0 h4)
  have h9 : p true 0 5 := Classical.byContradiction (fun t => c908 h h5 h1 _x25 t h7 _x30 h0 h4)
  exact c741 h h8 h9 _x40 _x37 h3 _x36
theorem c1990 (_x23 : ¬ p true 0 2) (_x29 : ¬ p true 1 3) (_x28 : ¬ p true 1 2) (_x31 : ¬ p true 1 5) (_x25 : ¬ p true 0 4) (_x24 : ¬ p true 0 3) (_x33 : p true 2 3) (_x32 : ¬ p true 1 6) (_x35 : p true 2 5) (_x37 : p true 3 4) (_x41 : p true 4 6) : False := by
  have h0 : p true 0 5 := Classical.byContradiction (fun t => c909 h _x23 _x24 _x25 t _x28 _x29 _x31 _x32)
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c904 h _x23 _x24 _x25 t _x28 _x29 _x31 _x32)
  exact c731 h h1 h0 _x35 _x33 _x37 _x41
theorem c1991 (_x25 : ¬ p true 0 4) (_x35 : p true 2 5) (_x36 : p true 2 6) (_x37 : p true 3 4) (_x38 : p true 3 5) (_x39 : p true 3 6) (_x40 : p true 4 5) (_x41 : p true 4 6) (_x42 : p true 5 6) : False := by
  have h0 : ¬ p true 0 3 := fun t => c1984 h t _x35 _x36 _x37 _x38 _x39 _x40 _x41 _x42
  have h1 : ¬ p false 2 3 := fun t => c1981 h t _x35 _x36 _x37 _x38 _x39 _x40 _x41 _x42
  have h2 : p true 2 3 := Classical.byContradiction (fun t => c12 h h1 t)
  have h3 : ¬ p true 1 6 := fun t => c1974 h t _x35 _x36 _x37 _x38 _x39 _x40 _x41 _x42
  have h4 : ¬ p true 1 5 := fun t => c1986 h t _x25 _x35 _x36 _x37 _x38 _x39 _x40 _x41 _x42
  have h5 : p true 1 4 := Classical.byContradiction (fun t => c1989 h t _x25 _x35 _x36 _x37 _x38 _x39 _x40 _x41 _x42)
  have h6 : ¬ p true 1 2 := fun t => c775 h h5 t _x35 _x42 _x39 _x37
  have h7 : ¬ p true 1 3 := fun t => c821 h h5 t _x39 _x36 _x35 _x40
  have h8 : p true 0 2 := Classical.byContradiction (fun t => c1990 h t h7 h6 h4 _x25 h0 h2 h3 _x35 _x37 _x41)
  have h9 : ¬ p true 0 5 := fun t => c631 h t h8 h2 _x39 _x41 _x40
  have h10 : ¬ p true 0 6 := fun t => c627 h t h8 h2 _x38 _x40 _x41
  exact c889 h h0 _x25 h9 h10 h6 h7 h4 h3
theorem c1992 (_x30 : p true 1 4) (_x31 : ¬ p true 1 5) (_x26 : ¬ p true 0 5) (_x27 : ¬ p true 0 6) (_x23 : ¬ p true 0 2) (_x24 : ¬ p true 0 3) (_x32 : ¬ p true 1 6) (_x35 : p true 2 5) (_x36 : p true 2 6) (_x37 : p true 3 4) (_x39 : p true 3 6) (_x40 : p true 4 5) (_x42 : p true 5 6) : False := by
  have h0 : ¬ p true 1 2 := fun t => c775 h _x30 t _x35 _x42 _x39 _x37
  have h1 : ¬ p true 1 3 := fun t => c821 h _x30 t _x39 _x36 _x35 _x40
  exact c899 h _x23 _x24 _x26 _x27 h0 h1 _x31 _x32
theorem c1993 (_x31 : ¬ p true 1 5) (_x26 : ¬ p true 0 5) (_x27 : ¬ p true 0 6) (_x23 : ¬ p true 0 2) (_x24 : ¬ p true 0 3) (_x32 : ¬ p true 1 6) (_x35 : p true 2 5) (_x36 : p true 2 6) (_x37 : p true 3 4) (_x39 : p true 3 6) (_x40 : p true 4 5) (_x41 : p true 4 6) (_x42 : p true 5 6) : False := by
  have h0 : ¬ p true 1 4 := fun t => c1992 h t _x31 _x26 _x27 _x23 _x24 _x32 _x35 _x36 _x37 _x39 _x40 _x42
  have h1 : p true 1 3 := Classical.byContradiction (fun t => c897 h _x23 _x24 _x26 _x27 t h0 _x31 _x32)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c898 h _x23 _x24 _x26 _x27 t h0 _x31 _x32)
  exact c777 h h1 h2 _x35 _x42 _x41 _x37
theorem c1994 (_x35 : p true 2 5) (_x36 : p true 2 6) (_x42 : p true 5 6) (_x37 : p true 3 4) (_x38 : p true 3 5) (_x39 : p true 3 6) (_x40 : p true 4 5) (_x41 : p true 4 6) : False := by
  have h0 : ¬ p true 1 6 := fun t => c1974 h t _x35 _x36 _x37 _x38 _x39 _x40 _x41 _x42
  have h1 : ¬ p false 2 3 := fun t => c1981 h t _x35 _x36 _x37 _x38 _x39 _x40 _x41 _x42
  have h2 : p true 2 3 := Classical.byContradiction (fun t => c12 h h1 t)
  have h3 : ¬ p true 0 3 := fun t => c1984 h t _x35 _x36 _x37 _x38 _x39 _x40 _x41 _x42
  have h4 : p true 0 4 := Classical.byContradiction (fun t => c1991 h t _x35 _x36 _x37 _x38 _x39 _x40 _x41 _x42)
  have h5 : ¬ p true 0 2 := fun t => c655 h h4 t _x35 _x42 _x39 _x37
  have h6 : ¬ p true 0 6 := fun t => c719 h t h4 _x37 _x38 _x35 _x36
  have h7 : ¬ p true 0 5 := fun t => c721 h t h4 _x37 _x39 _x36 _x35
  have h8 : p true 1 5 := Classical.byContradiction (fun t => c1993 h t h7 h6 h5 h3 h0 _x35 _x36 _x37 _x39 _x40 _x41 _x42)
  have h9 : ¬ p true 1 2 := fun t => c779 h h8 t _x36 _x39 _x37 _x40
  have h10 : ¬ p true 1 3 := fun t => c809 h h8 t _x37 _x41 _x36 _x35
  have h11 : ¬ p true 1 4 := fun t => c837 h h8 t _x37 h2 _x36 _x42
  exact c900 h h5 h3 h7 h6 h9 h10 h11 h0
theorem c1995 (_x27 : ¬ p true 0 6) (_x24 : ¬ p true 0 3) (_x26 : ¬ p true 0 5) (_x32 : ¬ p true 1 6) (_x30 : ¬ p true 1 4) (_x28 : ¬ p true 1 2) (_x31 : p true 1 5) (_x23 : ¬ p true 0 2) (_x14 : p false 2 5) (_x36 : p true 2 6) (_x39 : p true 3 6) (_x40 : p true 4 5) : False := by
  have h0 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h1 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h2 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h4 : p true 1 3 := Classical.byContradiction (fun t => c900 h _x23 _x24 _x26 _x27 _x28 t _x30 _x32)
  have h5 : ¬ p false 2 4 := fun t => c496 h h3 h0 _x14 t h2 h1
  have h6 : ¬ p true 2 4 := fun t => c819 h _x31 h4 _x39 _x36 t _x40
  exact c13 h h5 h6
theorem c1996 (_x24 : ¬ p true 0 3) (_x26 : ¬ p true 0 5) (_x32 : ¬ p true 1 6) (_x30 : ¬ p true 1 4) (_x1 : p false 0 1) (_x28 : ¬ p true 1 2) (_x31 : p true 1 5) (_x23 : ¬ p true 0 2) (_x25 : p true 0 4) (_x14 : p false 2 5) (_x36 : p true 2 6) (_x38 : p true 3 5) (_x39 : p true 3 6) (_x40 : p true 4 5) : False := by
  have h0 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h1 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h2 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h3 : p false 1 2 := Classical.byContradiction (fun t => c7 h t _x28)
  have h4 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h5 : ¬ p false 3 6 := fun t => c366 h h0 h4 t h1 h3 _x14
  have h6 : ¬ p false 3 4 := fun t => c122 h h0 h4 t h2 h3 _x14
  have h7 : p true 0 6 := Classical.byContradiction (fun t => c1995 h t _x24 _x26 _x32 _x30 _x28 _x31 _x23 _x14 _x36 _x39 _x40)
  have h8 : ¬ p true 2 3 := fun t => c725 h h7 _x25 _x40 _x38 t _x36
  have h9 : ¬ p true 1 3 := fun t => c603 h h7 _x25 _x40 _x31 t _x39
  have h10 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h8)
  have h11 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h9)
  have h12 : ¬ p false 4 5 := fun t => c54 h h4 _x1 h2 t _x14 h10
  have h13 : ¬ p false 5 6 := fun t => c356 h h0 h4 h10 h3 h1 t
  have h14 : ¬ p false 2 4 := fun t => c110 h h0 h4 h11 h2 t _x14
  have h15 : ¬ p false 0 4 := fun t => c132 h h0 t h2 h11 h10 _x14
  have h16 : ¬ p false 0 6 := fun t => c376 h t h0 _x14 h10 h11 h1
  have h17 : ¬ p false 2 6 := fun t => c352 h h0 h4 h11 h1 t _x14
  exact c1818 h h15 h14 h6 h12 h16 h17 h5 h13
theorem c1997 (_x24 : p true 0 3) (_x32 : ¬ p true 1 6) (_x30 : ¬ p true 1 4) (_x22 : ¬ p true 0 1) (_x31 : p true 1 5) (_x23 : ¬ p true 0 2) (_x25 : p true 0 4) (_x35 : ¬ p true 2 5) (_x36 : p true 2 6) (_x38 : p true 3 5) (_x40 : p true 4 5) (_x41 : p true 4 6) (_x42 : p true 5 6) : False := by
  have h0 : ¬ p true 2 4 := fun t => c697 h _x25 _x24 _x38 _x42 _x36 t
  have h1 : ¬ p true 2 3 := fun t => c681 h _x25 _x24 t _x36 _x42 _x40
  have h2 : ¬ p true 1 3 := fun t => c557 h _x25 _x24 t _x31 _x42 _x41
  exact c1206 h _x22 h2 _x30 _x32 _x23 h1 h0 _x35
theorem c1998 (_x32 : ¬ p true 1 6) (_x30 : ¬ p true 1 4) (_x31 : p true 1 5) (_x25 : p true 0 4) (_x36 : p true 2 6) (_x37 : p true 3 4) (_x38 : p true 3 5) (_x39 : p true 3 6) (_x40 : p true 4 5) (_x41 : p true 4 6) (_x42 : p true 5 6) : False := by
  have h0 : ¬ p true 0 1 := fun t => c535 h _x25 t _x31 _x42 _x39 _x37
  have h1 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h0)
  have h2 : ¬ p true 1 2 := fun t => c779 h _x31 t _x36 _x39 _x37 _x40
  have h3 : ¬ p true 0 2 := fun t => c667 h _x25 t _x36 _x42 _x38 _x37
  have h4 : ¬ p true 2 5 := fun t => c1994 h t _x36 _x42 _x37 _x38 _x39 _x40 _x41
  have h5 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h4)
  have h6 : ¬ p true 0 3 := fun t => c1997 h t _x32 _x30 h0 _x31 h3 _x25 h4 _x36 _x38 _x40 _x41 _x42
  have h7 : p true 0 5 := Classical.byContradiction (fun t => c1996 h h6 t _x32 _x30 h1 h2 _x31 h3 _x25 h5 _x36 _x38 _x39 _x40)
  have h8 : ¬ p true 1 3 := fun t => c609 h h7 _x25 _x41 _x39 t _x31
  have h9 : ¬ p true 2 4 := fun t => c713 h h7 _x25 t _x36 _x39 _x38
  have h10 : ¬ p true 2 3 := fun t => c717 h h7 _x25 _x37 t _x36 _x42
  exact c1206 h h0 h8 _x30 _x32 h3 h10 h9 h4
theorem c1999 (_x32 : p true 1 6) (_x22 : ¬ p true 0 1) (_x31 : p true 1 5) (_x25 : p true 0 4) (_x35 : ¬ p true 2 5) (_x36 : p true 2 6) (_x37 : p true 3 4) (_x38 : p true 3 5) (_x39 : p true 3 6) (_x40 : p true 4 5) : False := by
  have h0 : ¬ p true 1 2 := fun t => c779 h _x31 t _x36 _x39 _x37 _x40
  have h1 : ¬ p true 2 4 := fun t => c857 h _x32 _x31 _x38 _x37 t _x36
  have h2 : ¬ p true 2 3 := fun t => c861 h _x32 _x31 _x40 _x37 t _x36
  have h3 : ¬ p true 0 6 := fun t => c599 h t _x25 _x37 _x38 _x31 _x32
  have h4 : ¬ p true 0 3 := fun t => c581 h _x25 t _x39 _x32 _x31 _x40
  have h5 : ¬ p true 0 5 := fun t => c601 h t _x25 _x37 _x39 _x32 _x31
  exact c951 h _x22 h4 h5 h3 h0 h2 h1 _x35
theorem c2000 (_x31 : p true 1 5) (_x25 : p true 0 4) (_x36 : p true 2 6) (_x37 : p true 3 4) (_x38 : p true 3 5) (_x39 : p true 3 6) (_x40 : p true 4 5) (_x41 : p true 4 6) (_x42 : p true 5 6) : False := by
  have h0 : ¬ p true 2 5 := fun t => c1994 h t _x36 _x42 _x37 _x38 _x39 _x40 _x41
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h0)
  have h2 : ¬ p true 1 2 := fun t => c779 h _x31 t _x36 _x39 _x37 _x40
  have h3 : ¬ p true 0 1 := fun t => c535 h _x25 t _x31 _x42 _x39 _x37
  have h4 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h2)
  have h5 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h3)
  have h6 : ¬ p true 1 6 := fun t => c1999 h t h3 _x31 _x25 h0 _x36 _x37 _x38 _x39 _x40
  have h7 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h6)
  have h8 : p true 1 4 := Classical.byContradiction (fun t => c1998 h h6 t _x31 _x25 _x36 _x37 _x38 _x39 _x40 _x41 _x42)
  have h9 : ¬ p true 2 4 := fun t => c833 h _x31 h8 t _x36 _x39 _x38
  have h10 : ¬ p true 0 6 := fun t => c591 h t _x25 h8 _x31 _x38 _x39
  have h11 : ¬ p true 2 3 := fun t => c847 h _x31 h8 _x41 _x36 t _x38
  have h12 : ¬ p true 0 3 := fun t => c585 h _x25 t _x39 _x42 _x31 h8
  have h13 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h9)
  have h14 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h10)
  have h15 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h11)
  have h16 : p true 0 5 := Classical.byContradiction (fun t => c951 h h3 h12 t h10 h2 h11 h9 h0)
  have h17 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h12)
  have h18 : ¬ p false 4 6 := fun t => c186 h h17 h5 h7 t h13 h15
  have h19 : ¬ p false 3 4 := fun t => c244 h h14 h17 t h13 h4 h7
  have h20 : ¬ p false 3 5 := fun t => c364 h h14 h17 t h1 h4 h7
  have h21 : ¬ p false 1 5 := fun t => c358 h h14 h17 h15 h1 t h7
  have h22 : ¬ p false 1 4 := fun t => c238 h h14 h17 h15 h13 t h7
  have h23 : ¬ p false 5 6 := fun t => c306 h h17 h5 h7 t h1 h15
  have h24 : ¬ p true 1 3 := fun t => c609 h h16 _x25 _x41 _x39 t _x31
  have h25 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h24)
  have h26 : ¬ p false 0 5 := fun t => c376 h h14 t h1 h15 h25 h7
  have h27 : ¬ p false 0 4 := fun t => c256 h h14 t h13 h15 h25 h7
  exact c1774 h h27 h22 h19 h18 h26 h21 h20 h23
theorem c2001 (_x26 : p true 0 5) (_x32 : ¬ p true 1 6) (_x30 : p true 1 4) (_x31 : ¬ p true 1 5) (_x25 : p true 0 4) (_x35 : ¬ p true 2 5) (_x36 : p true 2 6) (_x37 : p true 3 4) (_x38 : p true 3 5) (_x39 : p true 3 6) (_x41 : p true 4 6) (_x42 : p true 5 6) : False := by
  have h0 : ¬ p true 0 2 := fun t => c667 h _x25 t _x36 _x42 _x38 _x37
  have h1 : ¬ p true 2 4 := fun t => c713 h _x26 _x25 t _x36 _x39 _x38
  have h2 : ¬ p true 2 3 := fun t => c717 h _x26 _x25 _x37 t _x36 _x42
  have h3 : ¬ p true 1 3 := fun t => c589 h _x26 _x25 _x30 t _x39 _x42
  have h4 : ¬ p true 0 1 := fun t => c523 h _x26 t _x30 _x41 _x39 _x38
  exact c1201 h h4 h3 _x31 _x32 h0 h2 h1 _x35
theorem c2002 (_x34 : ¬ p true 2 4) (_x22 : ¬ p true 0 1) (_x33 : ¬ p true 2 3) (_x5 : p false 0 5) (_x32 : ¬ p true 1 6) (_x7 : p false 1 2) (_x30 : p true 1 4) (_x31 : ¬ p true 1 5) (_x23 : ¬ p true 0 2) (_x25 : p true 0 4) (_x35 : ¬ p true 2 5) (_x38 : p true 3 5) (_x42 : p true 5 6) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h1 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h3 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h4 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h5 : ¬ p false 3 6 := fun t => c328 h _x5 h3 h4 t h1 h2
  have h6 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h7 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h8 : p true 1 3 := Classical.byContradiction (fun t => c1201 h _x22 t _x31 _x32 _x23 _x33 _x34 _x35)
  have h9 : ¬ p false 4 6 := fun t => c422 h _x5 h0 h1 t h7 h6
  have h10 : ¬ p true 0 6 := fun t => c587 h t _x25 _x30 h8 _x38 _x42
  have h11 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h10)
  have h12 : ¬ p false 3 5 := fun t => c380 h h11 _x5 t h4 _x7 h1
  have h13 : ¬ p false 0 3 := fun t => c358 h h11 t h4 h6 h2 h1
  have h14 : ¬ p false 4 5 := fun t => c446 h h11 h3 h7 t h2 h1
  have h15 : ¬ p false 1 4 := fun t => c496 h h11 _x5 h6 h7 t h1
  have h16 : ¬ p false 1 3 := fun t => c376 h h11 _x5 h6 h4 t h1
  have h17 : ¬ p false 0 4 := fun t => c478 h h11 t h7 h6 h2 h1
  exact c1624 h h13 h16 h12 h5 h17 h15 h14 h9
theorem c2003 (_x13 : p false 2 4) (_x15 : ¬ p false 2 6) (_x6 : ¬ p false 0 6) (_x21 : ¬ p false 5 6) (_x8 : p false 1 3) (_x3 : p false 0 3) (_x1 : p false 0 1) (_x18 : ¬ p false 3 6) (_x12 : p false 2 3) (_x5 : p false 0 5) (_x7 : p false 1 2) (_x10 : p false 1 5) : False := by
  have h0 : ¬ p false 3 4 := fun t => c124 h _x5 _x3 t _x13 _x7 _x10
  have h1 : ¬ p false 4 5 := fun t => c66 h _x3 _x1 _x10 t _x13 _x12
  have h2 : ¬ p false 1 4 := fun t => c118 h _x5 _x3 _x12 _x13 t _x10
  have h3 : ¬ p false 0 4 := fun t => c136 h _x5 t _x13 _x12 _x8 _x10
  exact c1823 h h3 h2 h0 h1 _x6 _x15 _x18 _x21
theorem c2004 (_x4 : ¬ p false 0 4) (_x9 : ¬ p false 1 4) (_x13 : ¬ p false 2 4) (_x15 : ¬ p false 2 6) (_x6 : ¬ p false 0 6) (_x21 : ¬ p false 5 6) (_x8 : p false 1 3) (_x18 : ¬ p false 3 6) (_x5 : p false 0 5) (_x7 : p false 1 2) (_x2 : p false 0 2) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c1833 h _x4 _x9 _x13 t _x6 _x15 _x18 _x21)
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c1828 h _x4 _x9 _x13 t _x6 _x15 _x18 _x21)
  exact c70 h _x5 _x2 _x7 _x8 h0 h1
theorem c2005 (_x9 : ¬ p false 1 4) (_x13 : ¬ p false 2 4) (_x15 : ¬ p false 2 6) (_x6 : ¬ p false 0 6) (_x21 : ¬ p false 5 6) (_x8 : p false 1 3) (_x1 : p false 0 1) (_x18 : ¬ p false 3 6) (_x12 : p false 2 3) (_x5 : p false 0 5) (_x7 : p false 1 2) (_x10 : p false 1 5) (_x2 : p false 0 2) (_x14 : p false 2 5) : False := by
  have h0 : p false 0 4 := Classical.byContradiction (fun t => c2004 h t _x9 _x13 _x15 _x6 _x21 _x8 _x18 _x5 _x7 _x2)
  have h1 : ¬ p false 4 5 := fun t => c36 h h0 _x1 _x8 _x12 _x14 t
  have h2 : ¬ p false 3 4 := fun t => c98 h h0 _x2 _x14 _x10 _x8 t
  exact c1813 h _x9 _x13 h2 h1 _x6 _x15 _x18 _x21
theorem c2006 (_x22 : ¬ p true 0 1) (_x33 : ¬ p true 2 3) (_x5 : p false 0 5) (_x32 : ¬ p true 1 6) (_x7 : p false 1 2) (_x30 : p true 1 4) (_x31 : ¬ p true 1 5) (_x23 : ¬ p true 0 2) (_x25 : p true 0 4) (_x35 : ¬ p true 2 5) (_x36 : p true 2 6) (_x38 : p true 3 5) (_x42 : p true 5 6) : False := by
  have h0 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h3 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h4 : ¬ p false 3 6 := fun t => c328 h _x5 h2 h3 t h0 h1
  have h5 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h6 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h7 : p true 2 4 := Classical.byContradiction (fun t => c2002 h t _x22 _x33 _x5 _x32 _x7 _x30 _x31 _x23 _x25 _x35 _x38 _x42)
  have h8 : ¬ p true 0 3 := fun t => c697 h _x25 t _x38 _x42 _x36 h7
  have h9 : ¬ p true 1 3 := fun t => c817 h _x30 t _x38 _x42 _x36 h7
  have h10 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h8)
  have h11 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h9)
  have h12 : ¬ p false 5 6 := fun t => c306 h h10 h6 h0 t h5 h3
  have h13 : ¬ p false 0 6 := fun t => c358 h t h10 h3 h5 h1 h0
  have h14 : ¬ p false 2 6 := fun t => c360 h _x5 h10 h3 t h0 h1
  have h15 : ¬ p false 2 4 := fun t => c2003 h t h14 h13 h12 h11 h10 h6 h4 h3 _x5 _x7 h1
  have h16 : p false 1 4 := Classical.byContradiction (fun t => c2005 h t h15 h14 h13 h12 h11 h6 h4 h3 _x5 _x7 h1 h2 h5)
  have h17 : ¬ p false 4 5 := fun t => c54 h h10 h6 h16 t h5 h3
  have h18 : ¬ p false 3 4 := fun t => c50 h _x5 h6 h16 t h3 h5
  have h19 : ¬ p false 0 4 := fun t => c120 h t h10 h3 h5 h1 h16
  exact c1818 h h19 h15 h18 h17 h13 h14 h4 h12
theorem c2007 (_x22 : p true 0 1) (_x26 : ¬ p true 0 5) (_x32 : ¬ p true 1 6) (_x28 : ¬ p true 1 2) (_x30 : p true 1 4) (_x31 : ¬ p true 1 5) (_x23 : ¬ p true 0 2) (_x25 : p true 0 4) (_x38 : p true 3 5) (_x39 : p true 3 6) (_x40 : p true 4 5) (_x42 : p true 5 6) : False := by
  have h0 : ¬ p true 1 3 := fun t => c513 h _x25 _x22 t _x39 _x42 _x40
  have h1 : ¬ p true 0 3 := fun t => c521 h t _x22 _x30 _x40 _x42 _x39
  have h2 : ¬ p true 0 6 := fun t => c519 h t _x22 _x30 _x40 _x38 _x39
  exact c899 h _x23 h1 _x26 h2 _x28 h0 _x31 _x32
theorem c2008 (_x32 : ¬ p true 1 6) (_x30 : p true 1 4) (_x25 : p true 0 4) (_x36 : p true 2 6) (_x37 : p true 3 4) (_x38 : p true 3 5) (_x39 : p true 3 6) (_x40 : p true 4 5) (_x41 : p true 4 6) (_x42 : p true 5 6) : False := by
  have h0 : ¬ p true 1 2 := fun t => c787 h _x30 t _x36 _x42 _x38 _x37
  have h1 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h0)
  have h2 : ¬ p true 1 5 := fun t => c2000 h t _x25 _x36 _x37 _x38 _x39 _x40 _x41 _x42
  have h3 : ¬ p true 0 2 := fun t => c667 h _x25 t _x36 _x42 _x38 _x37
  have h4 : ¬ p true 2 5 := fun t => c1994 h t _x36 _x42 _x37 _x38 _x39 _x40 _x41
  have h5 : ¬ p true 0 5 := fun t => c2001 h t _x32 _x30 h2 _x25 h4 _x36 _x37 _x38 _x39 _x41 _x42
  have h6 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h5)
  have h7 : ¬ p true 0 1 := fun t => c2007 h t h5 _x32 h0 _x30 h2 h3 _x25 _x38 _x39 _x40 _x42
  have h8 : p true 2 3 := Classical.byContradiction (fun t => c2006 h h7 t h6 _x32 h1 _x30 h2 h3 _x25 h4 _x36 _x38 _x42)
  have h9 : ¬ p true 0 3 := fun t => c681 h _x25 t h8 _x36 _x42 _x40
  have h10 : ¬ p true 0 6 := fun t => c725 h t _x25 _x40 _x38 h8 _x36
  have h11 : ¬ p true 1 3 := fun t => c801 h _x30 t h8 _x36 _x42 _x40
  exact c899 h h3 h9 h5 h10 h0 h11 h2 _x32
theorem c2009 (_x9 : p false 1 4) (_x13 : ¬ p false 2 4) (_x15 : ¬ p false 2 6) (_x21 : ¬ p false 5 6) (_x18 : ¬ p false 3 6) (_x11 : ¬ p false 1 6) (_x1 : p false 0 1) (_x3 : p false 0 3) (_x5 : p false 0 5) (_x12 : p false 2 3) (_x10 : p false 1 5) (_x14 : p false 2 5) : False := by
  have h0 : ¬ p false 4 5 := fun t => c54 h _x3 _x1 _x9 t _x14 _x12
  have h1 : ¬ p false 3 4 := fun t => c50 h _x5 _x1 _x9 t _x12 _x14
  have h2 : ¬ p false 0 4 := fun t => c120 h t _x3 _x12 _x14 _x10 _x9
  exact c1817 h h2 _x13 h1 h0 _x11 _x15 _x18 _x21
theorem c2010 (_x4 : ¬ p false 0 4) (_x9 : ¬ p false 1 4) (_x13 : ¬ p false 2 4) (_x15 : ¬ p false 2 6) (_x21 : ¬ p false 5 6) (_x18 : ¬ p false 3 6) (_x11 : ¬ p false 1 6) (_x8 : p false 1 3) (_x5 : p false 0 5) (_x7 : p false 1 2) (_x2 : p false 0 2) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c1832 h _x4 _x9 _x13 t _x11 _x15 _x18 _x21)
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c1827 h _x4 _x9 _x13 t _x11 _x15 _x18 _x21)
  exact c70 h _x5 _x2 _x7 _x8 h0 h1
theorem c2011 (_x13 : ¬ p false 2 4) (_x6 : p false 0 6) (_x8 : p false 1 3) (_x1 : p false 0 1) (_x3 : p false 0 3) (_x5 : p false 0 5) (_x12 : p false 2 3) (_x7 : p false 1 2) (_x10 : p false 1 5) (_x2 : p false 0 2) (_x14 : p false 2 5) : False := by
  have h0 : ¬ p false 2 6 := fun t => c350 h _x6 _x3 _x8 _x10 _x14 t
  have h1 : ¬ p false 5 6 := fun t => c354 h _x6 _x3 _x12 _x7 _x10 t
  have h2 : ¬ p false 3 6 := fun t => c330 h _x6 _x2 _x14 _x10 _x8 t
  have h3 : ¬ p false 1 6 := fun t => c358 h _x6 _x3 _x12 _x14 _x10 t
  have h4 : ¬ p false 1 4 := fun t => c2009 h t _x13 h0 h1 h2 h3 _x1 _x3 _x5 _x12 _x10 _x14
  have h5 : p false 0 4 := Classical.byContradiction (fun t => c2010 h t h4 _x13 h0 h1 h2 h3 _x8 _x5 _x7 _x2)
  have h6 : ¬ p false 4 5 := fun t => c36 h h5 _x1 _x8 _x12 _x14 t
  have h7 : ¬ p false 3 4 := fun t => c98 h h5 _x2 _x14 _x10 _x8 t
  exact c1812 h h4 _x13 h7 h6 h3 h0 h2 h1
theorem c2012 (_x6 : p false 0 6) (_x8 : p false 1 3) (_x1 : p false 0 1) (_x3 : p false 0 3) (_x5 : p false 0 5) (_x12 : p false 2 3) (_x7 : p false 1 2) (_x10 : p false 1 5) (_x2 : p false 0 2) (_x14 : p false 2 5) : False := by
  have h0 : ¬ p false 1 6 := fun t => c358 h _x6 _x3 _x12 _x14 _x10 t
  have h1 : ¬ p false 3 6 := fun t => c330 h _x6 _x2 _x14 _x10 _x8 t
  have h2 : ¬ p false 5 6 := fun t => c354 h _x6 _x3 _x12 _x7 _x10 t
  have h3 : ¬ p false 2 6 := fun t => c350 h _x6 _x3 _x8 _x10 _x14 t
  have h4 : p false 2 4 := Classical.byContradiction (fun t => c2011 h t _x6 _x8 _x1 _x3 _x5 _x12 _x7 _x10 _x2 _x14)
  have h5 : ¬ p false 3 4 := fun t => c124 h _x5 _x3 t h4 _x7 _x10
  have h6 : ¬ p false 4 5 := fun t => c66 h _x3 _x1 _x10 t h4 _x12
  have h7 : ¬ p false 1 4 := fun t => c118 h _x5 _x3 _x12 h4 t _x10
  have h8 : ¬ p false 0 4 := fun t => c136 h _x5 t h4 _x12 _x8 _x10
  exact c1822 h h8 h7 h5 h6 h0 h3 h1 h2
theorem c2013 (_x18 : ¬ p false 3 6) (_x11 : ¬ p false 1 6) (_x4 : ¬ p false 0 4) (_x9 : ¬ p false 1 4) (_x19 : ¬ p false 4 5) (_x16 : ¬ p false 3 4) (_x6 : ¬ p false 0 6) (_x8 : p false 1 3) (_x3 : p false 0 3) (_x5 : p false 0 5) (_x7 : p false 1 2) : False := by
  have h0 : p false 5 6 := Classical.byContradiction (fun t => c1824 h _x4 _x9 _x16 _x19 _x6 _x11 _x18 t)
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c1826 h _x4 _x9 _x16 _x19 _x6 _x11 t _x18)
  exact c348 h _x5 _x3 _x8 _x7 h1 h0
theorem c2014 (_x11 : ¬ p false 1 6) (_x4 : ¬ p false 0 4) (_x9 : ¬ p false 1 4) (_x19 : ¬ p false 4 5) (_x16 : ¬ p false 3 4) (_x6 : ¬ p false 0 6) (_x8 : p false 1 3) (_x1 : p false 0 1) (_x3 : p false 0 3) (_x5 : p false 0 5) (_x7 : p false 1 2) (_x2 : p false 0 2) (_x14 : p false 2 5) : False := by
  have h0 : p false 3 6 := Classical.byContradiction (fun t => c2013 h t _x11 _x4 _x9 _x19 _x16 _x6 _x8 _x3 _x5 _x7)
  have h1 : ¬ p false 5 6 := fun t => c312 h _x5 _x2 _x7 _x8 h0 t
  have h2 : ¬ p false 2 6 := fun t => c282 h _x5 _x1 _x8 h0 t _x14
  exact c1825 h _x4 _x9 _x16 _x19 _x6 _x11 h2 h1
end A5.SevenCert
