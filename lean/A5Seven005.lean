import A5Seven004
namespace A5.SevenCert
variable {p : Coloring} (h : Bad p)
include h
theorem c1001 (_x22 : ¬ p true 0 1) (_x23 : ¬ p true 0 2) (_x26 : ¬ p true 0 5) (_x27 : ¬ p true 0 6) (_x29 : ¬ p true 1 3) (_x33 : ¬ p true 2 3) (_x37 : ¬ p true 3 4) (_x38 : ¬ p true 3 5) : False := by
  apply h.fail true 0 3 4 6 1 2 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x22 | exact _x23 | exact _x26 | exact _x27
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x29 | exact _x33 | exact _x37 | exact _x38
theorem c1002 (_x22 : ¬ p true 0 1) (_x23 : ¬ p true 0 2) (_x25 : ¬ p true 0 4) (_x27 : ¬ p true 0 6) (_x33 : ¬ p true 2 3) (_x37 : ¬ p true 3 4) (_x38 : ¬ p true 3 5) (_x39 : ¬ p true 3 6) : False := by
  apply h.fail true 0 3 5 1 1 2 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x22 | exact _x23 | exact _x25 | exact _x27
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x33 | exact _x37 | exact _x38 | exact _x39
theorem c1003 (_x22 : ¬ p true 0 1) (_x23 : ¬ p true 0 2) (_x25 : ¬ p true 0 4) (_x27 : ¬ p true 0 6) (_x29 : ¬ p true 1 3) (_x37 : ¬ p true 3 4) (_x38 : ¬ p true 3 5) (_x39 : ¬ p true 3 6) : False := by
  apply h.fail true 0 3 5 2 1 2 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x22 | exact _x23 | exact _x25 | exact _x27
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x29 | exact _x37 | exact _x38 | exact _x39
theorem c1004 (_x22 : ¬ p true 0 1) (_x23 : ¬ p true 0 2) (_x25 : ¬ p true 0 4) (_x27 : ¬ p true 0 6) (_x29 : ¬ p true 1 3) (_x33 : ¬ p true 2 3) (_x38 : ¬ p true 3 5) (_x39 : ¬ p true 3 6) : False := by
  apply h.fail true 0 3 5 4 1 2 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x22 | exact _x23 | exact _x25 | exact _x27
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x29 | exact _x33 | exact _x38 | exact _x39
theorem c1005 (_x22 : ¬ p true 0 1) (_x23 : ¬ p true 0 2) (_x25 : ¬ p true 0 4) (_x27 : ¬ p true 0 6) (_x29 : ¬ p true 1 3) (_x33 : ¬ p true 2 3) (_x37 : ¬ p true 3 4) (_x39 : ¬ p true 3 6) : False := by
  apply h.fail true 0 3 5 5 1 2 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x22 | exact _x23 | exact _x25 | exact _x27
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x29 | exact _x33 | exact _x37 | exact _x39
theorem c1006 (_x22 : ¬ p true 0 1) (_x23 : ¬ p true 0 2) (_x25 : ¬ p true 0 4) (_x27 : ¬ p true 0 6) (_x29 : ¬ p true 1 3) (_x33 : ¬ p true 2 3) (_x37 : ¬ p true 3 4) (_x38 : ¬ p true 3 5) : False := by
  apply h.fail true 0 3 5 6 1 2 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x22 | exact _x23 | exact _x25 | exact _x27
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x29 | exact _x33 | exact _x37 | exact _x38
theorem c1007 (_x22 : ¬ p true 0 1) (_x23 : ¬ p true 0 2) (_x25 : ¬ p true 0 4) (_x26 : ¬ p true 0 5) (_x33 : ¬ p true 2 3) (_x37 : ¬ p true 3 4) (_x38 : ¬ p true 3 5) (_x39 : ¬ p true 3 6) : False := by
  apply h.fail true 0 3 6 1 1 2 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x22 | exact _x23 | exact _x25 | exact _x26
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x33 | exact _x37 | exact _x38 | exact _x39
theorem c1008 (_x22 : ¬ p true 0 1) (_x23 : ¬ p true 0 2) (_x25 : ¬ p true 0 4) (_x26 : ¬ p true 0 5) (_x29 : ¬ p true 1 3) (_x37 : ¬ p true 3 4) (_x38 : ¬ p true 3 5) (_x39 : ¬ p true 3 6) : False := by
  apply h.fail true 0 3 6 2 1 2 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x22 | exact _x23 | exact _x25 | exact _x26
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x29 | exact _x37 | exact _x38 | exact _x39
theorem c1009 (_x22 : ¬ p true 0 1) (_x23 : ¬ p true 0 2) (_x25 : ¬ p true 0 4) (_x26 : ¬ p true 0 5) (_x29 : ¬ p true 1 3) (_x33 : ¬ p true 2 3) (_x38 : ¬ p true 3 5) (_x39 : ¬ p true 3 6) : False := by
  apply h.fail true 0 3 6 4 1 2 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x22 | exact _x23 | exact _x25 | exact _x26
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x29 | exact _x33 | exact _x38 | exact _x39
theorem c1010 (_x22 : ¬ p true 0 1) (_x23 : ¬ p true 0 2) (_x25 : ¬ p true 0 4) (_x26 : ¬ p true 0 5) (_x29 : ¬ p true 1 3) (_x33 : ¬ p true 2 3) (_x37 : ¬ p true 3 4) (_x39 : ¬ p true 3 6) : False := by
  apply h.fail true 0 3 6 5 1 2 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x22 | exact _x23 | exact _x25 | exact _x26
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x29 | exact _x33 | exact _x37 | exact _x39
theorem c1011 (_x22 : ¬ p true 0 1) (_x23 : ¬ p true 0 2) (_x25 : ¬ p true 0 4) (_x26 : ¬ p true 0 5) (_x29 : ¬ p true 1 3) (_x33 : ¬ p true 2 3) (_x37 : ¬ p true 3 4) (_x38 : ¬ p true 3 5) : False := by
  apply h.fail true 0 3 6 6 1 2 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x22 | exact _x23 | exact _x25 | exact _x26
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x29 | exact _x33 | exact _x37 | exact _x38
theorem c1012 (_x2 : ¬ p false 0 2) (_x3 : ¬ p false 0 3) (_x5 : ¬ p false 0 5) (_x6 : ¬ p false 0 6) (_x13 : ¬ p false 2 4) (_x16 : ¬ p false 3 4) (_x19 : ¬ p false 4 5) (_x20 : ¬ p false 4 6) : False := by
  apply h.fail false 0 4 1 1 1 2 3 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x2 | exact _x3 | exact _x5 | exact _x6
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x13 | exact _x16 | exact _x19 | exact _x20
theorem c1013 (_x2 : ¬ p false 0 2) (_x3 : ¬ p false 0 3) (_x5 : ¬ p false 0 5) (_x6 : ¬ p false 0 6) (_x9 : ¬ p false 1 4) (_x16 : ¬ p false 3 4) (_x19 : ¬ p false 4 5) (_x20 : ¬ p false 4 6) : False := by
  apply h.fail false 0 4 1 2 1 2 3 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x2 | exact _x3 | exact _x5 | exact _x6
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x9 | exact _x16 | exact _x19 | exact _x20
theorem c1014 (_x2 : ¬ p false 0 2) (_x3 : ¬ p false 0 3) (_x5 : ¬ p false 0 5) (_x6 : ¬ p false 0 6) (_x9 : ¬ p false 1 4) (_x13 : ¬ p false 2 4) (_x19 : ¬ p false 4 5) (_x20 : ¬ p false 4 6) : False := by
  apply h.fail false 0 4 1 3 1 2 3 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x2 | exact _x3 | exact _x5 | exact _x6
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x9 | exact _x13 | exact _x19 | exact _x20
theorem c1015 (_x2 : ¬ p false 0 2) (_x3 : ¬ p false 0 3) (_x5 : ¬ p false 0 5) (_x6 : ¬ p false 0 6) (_x9 : ¬ p false 1 4) (_x13 : ¬ p false 2 4) (_x16 : ¬ p false 3 4) (_x20 : ¬ p false 4 6) : False := by
  apply h.fail false 0 4 1 5 1 2 3 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x2 | exact _x3 | exact _x5 | exact _x6
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x9 | exact _x13 | exact _x16 | exact _x20
theorem c1016 (_x2 : ¬ p false 0 2) (_x3 : ¬ p false 0 3) (_x5 : ¬ p false 0 5) (_x6 : ¬ p false 0 6) (_x9 : ¬ p false 1 4) (_x13 : ¬ p false 2 4) (_x16 : ¬ p false 3 4) (_x19 : ¬ p false 4 5) : False := by
  apply h.fail false 0 4 1 6 1 2 3 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x2 | exact _x3 | exact _x5 | exact _x6
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x9 | exact _x13 | exact _x16 | exact _x19
theorem c1017 (_x1 : ¬ p false 0 1) (_x3 : ¬ p false 0 3) (_x5 : ¬ p false 0 5) (_x6 : ¬ p false 0 6) (_x13 : ¬ p false 2 4) (_x16 : ¬ p false 3 4) (_x19 : ¬ p false 4 5) (_x20 : ¬ p false 4 6) : False := by
  apply h.fail false 0 4 2 1 1 2 3 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x1 | exact _x3 | exact _x5 | exact _x6
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x13 | exact _x16 | exact _x19 | exact _x20
theorem c1018 (_x1 : ¬ p false 0 1) (_x3 : ¬ p false 0 3) (_x5 : ¬ p false 0 5) (_x6 : ¬ p false 0 6) (_x9 : ¬ p false 1 4) (_x16 : ¬ p false 3 4) (_x19 : ¬ p false 4 5) (_x20 : ¬ p false 4 6) : False := by
  apply h.fail false 0 4 2 2 1 2 3 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x1 | exact _x3 | exact _x5 | exact _x6
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x9 | exact _x16 | exact _x19 | exact _x20
theorem c1019 (_x1 : ¬ p false 0 1) (_x3 : ¬ p false 0 3) (_x5 : ¬ p false 0 5) (_x6 : ¬ p false 0 6) (_x9 : ¬ p false 1 4) (_x13 : ¬ p false 2 4) (_x19 : ¬ p false 4 5) (_x20 : ¬ p false 4 6) : False := by
  apply h.fail false 0 4 2 3 1 2 3 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x1 | exact _x3 | exact _x5 | exact _x6
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x9 | exact _x13 | exact _x19 | exact _x20
theorem c1020 (_x1 : ¬ p false 0 1) (_x3 : ¬ p false 0 3) (_x5 : ¬ p false 0 5) (_x6 : ¬ p false 0 6) (_x9 : ¬ p false 1 4) (_x13 : ¬ p false 2 4) (_x16 : ¬ p false 3 4) (_x20 : ¬ p false 4 6) : False := by
  apply h.fail false 0 4 2 5 1 2 3 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x1 | exact _x3 | exact _x5 | exact _x6
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x9 | exact _x13 | exact _x16 | exact _x20
theorem c1021 (_x1 : ¬ p false 0 1) (_x3 : ¬ p false 0 3) (_x5 : ¬ p false 0 5) (_x6 : ¬ p false 0 6) (_x9 : ¬ p false 1 4) (_x13 : ¬ p false 2 4) (_x16 : ¬ p false 3 4) (_x19 : ¬ p false 4 5) : False := by
  apply h.fail false 0 4 2 6 1 2 3 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x1 | exact _x3 | exact _x5 | exact _x6
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x9 | exact _x13 | exact _x16 | exact _x19
theorem c1022 (_x1 : ¬ p false 0 1) (_x2 : ¬ p false 0 2) (_x5 : ¬ p false 0 5) (_x6 : ¬ p false 0 6) (_x13 : ¬ p false 2 4) (_x16 : ¬ p false 3 4) (_x19 : ¬ p false 4 5) (_x20 : ¬ p false 4 6) : False := by
  apply h.fail false 0 4 3 1 1 2 3 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x1 | exact _x2 | exact _x5 | exact _x6
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x13 | exact _x16 | exact _x19 | exact _x20
theorem c1023 (_x1 : ¬ p false 0 1) (_x2 : ¬ p false 0 2) (_x5 : ¬ p false 0 5) (_x6 : ¬ p false 0 6) (_x9 : ¬ p false 1 4) (_x16 : ¬ p false 3 4) (_x19 : ¬ p false 4 5) (_x20 : ¬ p false 4 6) : False := by
  apply h.fail false 0 4 3 2 1 2 3 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x1 | exact _x2 | exact _x5 | exact _x6
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x9 | exact _x16 | exact _x19 | exact _x20
theorem c1024 (_x1 : ¬ p false 0 1) (_x2 : ¬ p false 0 2) (_x5 : ¬ p false 0 5) (_x6 : ¬ p false 0 6) (_x9 : ¬ p false 1 4) (_x13 : ¬ p false 2 4) (_x19 : ¬ p false 4 5) (_x20 : ¬ p false 4 6) : False := by
  apply h.fail false 0 4 3 3 1 2 3 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x1 | exact _x2 | exact _x5 | exact _x6
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x9 | exact _x13 | exact _x19 | exact _x20
theorem c1025 (_x1 : ¬ p false 0 1) (_x2 : ¬ p false 0 2) (_x5 : ¬ p false 0 5) (_x6 : ¬ p false 0 6) (_x9 : ¬ p false 1 4) (_x13 : ¬ p false 2 4) (_x16 : ¬ p false 3 4) (_x20 : ¬ p false 4 6) : False := by
  apply h.fail false 0 4 3 5 1 2 3 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x1 | exact _x2 | exact _x5 | exact _x6
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x9 | exact _x13 | exact _x16 | exact _x20
theorem c1026 (_x1 : ¬ p false 0 1) (_x2 : ¬ p false 0 2) (_x5 : ¬ p false 0 5) (_x6 : ¬ p false 0 6) (_x9 : ¬ p false 1 4) (_x13 : ¬ p false 2 4) (_x16 : ¬ p false 3 4) (_x19 : ¬ p false 4 5) : False := by
  apply h.fail false 0 4 3 6 1 2 3 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x1 | exact _x2 | exact _x5 | exact _x6
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x9 | exact _x13 | exact _x16 | exact _x19
theorem c1027 (_x1 : ¬ p false 0 1) (_x2 : ¬ p false 0 2) (_x3 : ¬ p false 0 3) (_x6 : ¬ p false 0 6) (_x13 : ¬ p false 2 4) (_x16 : ¬ p false 3 4) (_x19 : ¬ p false 4 5) (_x20 : ¬ p false 4 6) : False := by
  apply h.fail false 0 4 5 1 1 2 3 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x1 | exact _x2 | exact _x3 | exact _x6
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x13 | exact _x16 | exact _x19 | exact _x20
theorem c1028 (_x1 : ¬ p false 0 1) (_x2 : ¬ p false 0 2) (_x3 : ¬ p false 0 3) (_x6 : ¬ p false 0 6) (_x9 : ¬ p false 1 4) (_x16 : ¬ p false 3 4) (_x19 : ¬ p false 4 5) (_x20 : ¬ p false 4 6) : False := by
  apply h.fail false 0 4 5 2 1 2 3 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x1 | exact _x2 | exact _x3 | exact _x6
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x9 | exact _x16 | exact _x19 | exact _x20
theorem c1029 (_x1 : ¬ p false 0 1) (_x2 : ¬ p false 0 2) (_x3 : ¬ p false 0 3) (_x6 : ¬ p false 0 6) (_x9 : ¬ p false 1 4) (_x13 : ¬ p false 2 4) (_x19 : ¬ p false 4 5) (_x20 : ¬ p false 4 6) : False := by
  apply h.fail false 0 4 5 3 1 2 3 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x1 | exact _x2 | exact _x3 | exact _x6
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x9 | exact _x13 | exact _x19 | exact _x20
theorem c1030 (_x1 : ¬ p false 0 1) (_x2 : ¬ p false 0 2) (_x3 : ¬ p false 0 3) (_x6 : ¬ p false 0 6) (_x9 : ¬ p false 1 4) (_x13 : ¬ p false 2 4) (_x16 : ¬ p false 3 4) (_x20 : ¬ p false 4 6) : False := by
  apply h.fail false 0 4 5 5 1 2 3 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x1 | exact _x2 | exact _x3 | exact _x6
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x9 | exact _x13 | exact _x16 | exact _x20
theorem c1031 (_x1 : ¬ p false 0 1) (_x2 : ¬ p false 0 2) (_x3 : ¬ p false 0 3) (_x6 : ¬ p false 0 6) (_x9 : ¬ p false 1 4) (_x13 : ¬ p false 2 4) (_x16 : ¬ p false 3 4) (_x19 : ¬ p false 4 5) : False := by
  apply h.fail false 0 4 5 6 1 2 3 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x1 | exact _x2 | exact _x3 | exact _x6
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x9 | exact _x13 | exact _x16 | exact _x19
theorem c1032 (_x1 : ¬ p false 0 1) (_x2 : ¬ p false 0 2) (_x3 : ¬ p false 0 3) (_x5 : ¬ p false 0 5) (_x13 : ¬ p false 2 4) (_x16 : ¬ p false 3 4) (_x19 : ¬ p false 4 5) (_x20 : ¬ p false 4 6) : False := by
  apply h.fail false 0 4 6 1 1 2 3 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x1 | exact _x2 | exact _x3 | exact _x5
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x13 | exact _x16 | exact _x19 | exact _x20
theorem c1033 (_x1 : ¬ p false 0 1) (_x2 : ¬ p false 0 2) (_x3 : ¬ p false 0 3) (_x5 : ¬ p false 0 5) (_x9 : ¬ p false 1 4) (_x16 : ¬ p false 3 4) (_x19 : ¬ p false 4 5) (_x20 : ¬ p false 4 6) : False := by
  apply h.fail false 0 4 6 2 1 2 3 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x1 | exact _x2 | exact _x3 | exact _x5
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x9 | exact _x16 | exact _x19 | exact _x20
theorem c1034 (_x1 : ¬ p false 0 1) (_x2 : ¬ p false 0 2) (_x3 : ¬ p false 0 3) (_x5 : ¬ p false 0 5) (_x9 : ¬ p false 1 4) (_x13 : ¬ p false 2 4) (_x19 : ¬ p false 4 5) (_x20 : ¬ p false 4 6) : False := by
  apply h.fail false 0 4 6 3 1 2 3 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x1 | exact _x2 | exact _x3 | exact _x5
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x9 | exact _x13 | exact _x19 | exact _x20
theorem c1035 (_x1 : ¬ p false 0 1) (_x2 : ¬ p false 0 2) (_x3 : ¬ p false 0 3) (_x5 : ¬ p false 0 5) (_x9 : ¬ p false 1 4) (_x13 : ¬ p false 2 4) (_x16 : ¬ p false 3 4) (_x20 : ¬ p false 4 6) : False := by
  apply h.fail false 0 4 6 5 1 2 3 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x1 | exact _x2 | exact _x3 | exact _x5
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x9 | exact _x13 | exact _x16 | exact _x20
theorem c1036 (_x1 : ¬ p false 0 1) (_x2 : ¬ p false 0 2) (_x3 : ¬ p false 0 3) (_x5 : ¬ p false 0 5) (_x9 : ¬ p false 1 4) (_x13 : ¬ p false 2 4) (_x16 : ¬ p false 3 4) (_x19 : ¬ p false 4 5) : False := by
  apply h.fail false 0 4 6 6 1 2 3 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x1 | exact _x2 | exact _x3 | exact _x5
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x9 | exact _x13 | exact _x16 | exact _x19
theorem c1037 (_x23 : ¬ p true 0 2) (_x24 : ¬ p true 0 3) (_x26 : ¬ p true 0 5) (_x27 : ¬ p true 0 6) (_x34 : ¬ p true 2 4) (_x37 : ¬ p true 3 4) (_x40 : ¬ p true 4 5) (_x41 : ¬ p true 4 6) : False := by
  apply h.fail true 0 4 1 1 1 2 3 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x23 | exact _x24 | exact _x26 | exact _x27
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x34 | exact _x37 | exact _x40 | exact _x41
theorem c1038 (_x23 : ¬ p true 0 2) (_x24 : ¬ p true 0 3) (_x26 : ¬ p true 0 5) (_x27 : ¬ p true 0 6) (_x30 : ¬ p true 1 4) (_x37 : ¬ p true 3 4) (_x40 : ¬ p true 4 5) (_x41 : ¬ p true 4 6) : False := by
  apply h.fail true 0 4 1 2 1 2 3 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x23 | exact _x24 | exact _x26 | exact _x27
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x30 | exact _x37 | exact _x40 | exact _x41
theorem c1039 (_x23 : ¬ p true 0 2) (_x24 : ¬ p true 0 3) (_x26 : ¬ p true 0 5) (_x27 : ¬ p true 0 6) (_x30 : ¬ p true 1 4) (_x34 : ¬ p true 2 4) (_x40 : ¬ p true 4 5) (_x41 : ¬ p true 4 6) : False := by
  apply h.fail true 0 4 1 3 1 2 3 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x23 | exact _x24 | exact _x26 | exact _x27
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x30 | exact _x34 | exact _x40 | exact _x41
theorem c1040 (_x23 : ¬ p true 0 2) (_x24 : ¬ p true 0 3) (_x26 : ¬ p true 0 5) (_x27 : ¬ p true 0 6) (_x30 : ¬ p true 1 4) (_x34 : ¬ p true 2 4) (_x37 : ¬ p true 3 4) (_x41 : ¬ p true 4 6) : False := by
  apply h.fail true 0 4 1 5 1 2 3 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x23 | exact _x24 | exact _x26 | exact _x27
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x30 | exact _x34 | exact _x37 | exact _x41
theorem c1041 (_x23 : ¬ p true 0 2) (_x24 : ¬ p true 0 3) (_x26 : ¬ p true 0 5) (_x27 : ¬ p true 0 6) (_x30 : ¬ p true 1 4) (_x34 : ¬ p true 2 4) (_x37 : ¬ p true 3 4) (_x40 : ¬ p true 4 5) : False := by
  apply h.fail true 0 4 1 6 1 2 3 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x23 | exact _x24 | exact _x26 | exact _x27
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x30 | exact _x34 | exact _x37 | exact _x40
theorem c1042 (_x22 : ¬ p true 0 1) (_x24 : ¬ p true 0 3) (_x26 : ¬ p true 0 5) (_x27 : ¬ p true 0 6) (_x34 : ¬ p true 2 4) (_x37 : ¬ p true 3 4) (_x40 : ¬ p true 4 5) (_x41 : ¬ p true 4 6) : False := by
  apply h.fail true 0 4 2 1 1 2 3 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x22 | exact _x24 | exact _x26 | exact _x27
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x34 | exact _x37 | exact _x40 | exact _x41
theorem c1043 (_x22 : ¬ p true 0 1) (_x24 : ¬ p true 0 3) (_x26 : ¬ p true 0 5) (_x27 : ¬ p true 0 6) (_x30 : ¬ p true 1 4) (_x37 : ¬ p true 3 4) (_x40 : ¬ p true 4 5) (_x41 : ¬ p true 4 6) : False := by
  apply h.fail true 0 4 2 2 1 2 3 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x22 | exact _x24 | exact _x26 | exact _x27
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x30 | exact _x37 | exact _x40 | exact _x41
theorem c1044 (_x22 : ¬ p true 0 1) (_x24 : ¬ p true 0 3) (_x26 : ¬ p true 0 5) (_x27 : ¬ p true 0 6) (_x30 : ¬ p true 1 4) (_x34 : ¬ p true 2 4) (_x40 : ¬ p true 4 5) (_x41 : ¬ p true 4 6) : False := by
  apply h.fail true 0 4 2 3 1 2 3 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x22 | exact _x24 | exact _x26 | exact _x27
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x30 | exact _x34 | exact _x40 | exact _x41
theorem c1045 (_x22 : ¬ p true 0 1) (_x24 : ¬ p true 0 3) (_x26 : ¬ p true 0 5) (_x27 : ¬ p true 0 6) (_x30 : ¬ p true 1 4) (_x34 : ¬ p true 2 4) (_x37 : ¬ p true 3 4) (_x41 : ¬ p true 4 6) : False := by
  apply h.fail true 0 4 2 5 1 2 3 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x22 | exact _x24 | exact _x26 | exact _x27
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x30 | exact _x34 | exact _x37 | exact _x41
theorem c1046 (_x22 : ¬ p true 0 1) (_x24 : ¬ p true 0 3) (_x26 : ¬ p true 0 5) (_x27 : ¬ p true 0 6) (_x30 : ¬ p true 1 4) (_x34 : ¬ p true 2 4) (_x37 : ¬ p true 3 4) (_x40 : ¬ p true 4 5) : False := by
  apply h.fail true 0 4 2 6 1 2 3 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x22 | exact _x24 | exact _x26 | exact _x27
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x30 | exact _x34 | exact _x37 | exact _x40
theorem c1047 (_x22 : ¬ p true 0 1) (_x23 : ¬ p true 0 2) (_x26 : ¬ p true 0 5) (_x27 : ¬ p true 0 6) (_x34 : ¬ p true 2 4) (_x37 : ¬ p true 3 4) (_x40 : ¬ p true 4 5) (_x41 : ¬ p true 4 6) : False := by
  apply h.fail true 0 4 3 1 1 2 3 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x22 | exact _x23 | exact _x26 | exact _x27
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x34 | exact _x37 | exact _x40 | exact _x41
theorem c1048 (_x22 : ¬ p true 0 1) (_x23 : ¬ p true 0 2) (_x26 : ¬ p true 0 5) (_x27 : ¬ p true 0 6) (_x30 : ¬ p true 1 4) (_x37 : ¬ p true 3 4) (_x40 : ¬ p true 4 5) (_x41 : ¬ p true 4 6) : False := by
  apply h.fail true 0 4 3 2 1 2 3 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x22 | exact _x23 | exact _x26 | exact _x27
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x30 | exact _x37 | exact _x40 | exact _x41
theorem c1049 (_x22 : ¬ p true 0 1) (_x23 : ¬ p true 0 2) (_x26 : ¬ p true 0 5) (_x27 : ¬ p true 0 6) (_x30 : ¬ p true 1 4) (_x34 : ¬ p true 2 4) (_x40 : ¬ p true 4 5) (_x41 : ¬ p true 4 6) : False := by
  apply h.fail true 0 4 3 3 1 2 3 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x22 | exact _x23 | exact _x26 | exact _x27
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x30 | exact _x34 | exact _x40 | exact _x41
theorem c1050 (_x22 : ¬ p true 0 1) (_x23 : ¬ p true 0 2) (_x26 : ¬ p true 0 5) (_x27 : ¬ p true 0 6) (_x30 : ¬ p true 1 4) (_x34 : ¬ p true 2 4) (_x37 : ¬ p true 3 4) (_x41 : ¬ p true 4 6) : False := by
  apply h.fail true 0 4 3 5 1 2 3 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x22 | exact _x23 | exact _x26 | exact _x27
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x30 | exact _x34 | exact _x37 | exact _x41
theorem c1051 (_x22 : ¬ p true 0 1) (_x23 : ¬ p true 0 2) (_x26 : ¬ p true 0 5) (_x27 : ¬ p true 0 6) (_x30 : ¬ p true 1 4) (_x34 : ¬ p true 2 4) (_x37 : ¬ p true 3 4) (_x40 : ¬ p true 4 5) : False := by
  apply h.fail true 0 4 3 6 1 2 3 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x22 | exact _x23 | exact _x26 | exact _x27
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x30 | exact _x34 | exact _x37 | exact _x40
theorem c1052 (_x22 : ¬ p true 0 1) (_x23 : ¬ p true 0 2) (_x24 : ¬ p true 0 3) (_x27 : ¬ p true 0 6) (_x34 : ¬ p true 2 4) (_x37 : ¬ p true 3 4) (_x40 : ¬ p true 4 5) (_x41 : ¬ p true 4 6) : False := by
  apply h.fail true 0 4 5 1 1 2 3 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x22 | exact _x23 | exact _x24 | exact _x27
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x34 | exact _x37 | exact _x40 | exact _x41
theorem c1053 (_x22 : ¬ p true 0 1) (_x23 : ¬ p true 0 2) (_x24 : ¬ p true 0 3) (_x27 : ¬ p true 0 6) (_x30 : ¬ p true 1 4) (_x37 : ¬ p true 3 4) (_x40 : ¬ p true 4 5) (_x41 : ¬ p true 4 6) : False := by
  apply h.fail true 0 4 5 2 1 2 3 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x22 | exact _x23 | exact _x24 | exact _x27
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x30 | exact _x37 | exact _x40 | exact _x41
theorem c1054 (_x22 : ¬ p true 0 1) (_x23 : ¬ p true 0 2) (_x24 : ¬ p true 0 3) (_x27 : ¬ p true 0 6) (_x30 : ¬ p true 1 4) (_x34 : ¬ p true 2 4) (_x40 : ¬ p true 4 5) (_x41 : ¬ p true 4 6) : False := by
  apply h.fail true 0 4 5 3 1 2 3 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x22 | exact _x23 | exact _x24 | exact _x27
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x30 | exact _x34 | exact _x40 | exact _x41
theorem c1055 (_x22 : ¬ p true 0 1) (_x23 : ¬ p true 0 2) (_x24 : ¬ p true 0 3) (_x27 : ¬ p true 0 6) (_x30 : ¬ p true 1 4) (_x34 : ¬ p true 2 4) (_x37 : ¬ p true 3 4) (_x41 : ¬ p true 4 6) : False := by
  apply h.fail true 0 4 5 5 1 2 3 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x22 | exact _x23 | exact _x24 | exact _x27
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x30 | exact _x34 | exact _x37 | exact _x41
theorem c1056 (_x22 : ¬ p true 0 1) (_x23 : ¬ p true 0 2) (_x24 : ¬ p true 0 3) (_x27 : ¬ p true 0 6) (_x30 : ¬ p true 1 4) (_x34 : ¬ p true 2 4) (_x37 : ¬ p true 3 4) (_x40 : ¬ p true 4 5) : False := by
  apply h.fail true 0 4 5 6 1 2 3 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x22 | exact _x23 | exact _x24 | exact _x27
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x30 | exact _x34 | exact _x37 | exact _x40
theorem c1057 (_x22 : ¬ p true 0 1) (_x23 : ¬ p true 0 2) (_x24 : ¬ p true 0 3) (_x26 : ¬ p true 0 5) (_x34 : ¬ p true 2 4) (_x37 : ¬ p true 3 4) (_x40 : ¬ p true 4 5) (_x41 : ¬ p true 4 6) : False := by
  apply h.fail true 0 4 6 1 1 2 3 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x22 | exact _x23 | exact _x24 | exact _x26
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x34 | exact _x37 | exact _x40 | exact _x41
theorem c1058 (_x22 : ¬ p true 0 1) (_x23 : ¬ p true 0 2) (_x24 : ¬ p true 0 3) (_x26 : ¬ p true 0 5) (_x30 : ¬ p true 1 4) (_x37 : ¬ p true 3 4) (_x40 : ¬ p true 4 5) (_x41 : ¬ p true 4 6) : False := by
  apply h.fail true 0 4 6 2 1 2 3 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x22 | exact _x23 | exact _x24 | exact _x26
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x30 | exact _x37 | exact _x40 | exact _x41
theorem c1059 (_x22 : ¬ p true 0 1) (_x23 : ¬ p true 0 2) (_x24 : ¬ p true 0 3) (_x26 : ¬ p true 0 5) (_x30 : ¬ p true 1 4) (_x34 : ¬ p true 2 4) (_x40 : ¬ p true 4 5) (_x41 : ¬ p true 4 6) : False := by
  apply h.fail true 0 4 6 3 1 2 3 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x22 | exact _x23 | exact _x24 | exact _x26
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x30 | exact _x34 | exact _x40 | exact _x41
theorem c1060 (_x22 : ¬ p true 0 1) (_x23 : ¬ p true 0 2) (_x24 : ¬ p true 0 3) (_x26 : ¬ p true 0 5) (_x30 : ¬ p true 1 4) (_x34 : ¬ p true 2 4) (_x37 : ¬ p true 3 4) (_x41 : ¬ p true 4 6) : False := by
  apply h.fail true 0 4 6 5 1 2 3 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x22 | exact _x23 | exact _x24 | exact _x26
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x30 | exact _x34 | exact _x37 | exact _x41
theorem c1061 (_x22 : ¬ p true 0 1) (_x23 : ¬ p true 0 2) (_x24 : ¬ p true 0 3) (_x26 : ¬ p true 0 5) (_x30 : ¬ p true 1 4) (_x34 : ¬ p true 2 4) (_x37 : ¬ p true 3 4) (_x40 : ¬ p true 4 5) : False := by
  apply h.fail true 0 4 6 6 1 2 3 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x22 | exact _x23 | exact _x24 | exact _x26
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x30 | exact _x34 | exact _x37 | exact _x40
theorem c1062 (_x2 : ¬ p false 0 2) (_x3 : ¬ p false 0 3) (_x4 : ¬ p false 0 4) (_x6 : ¬ p false 0 6) (_x14 : ¬ p false 2 5) (_x17 : ¬ p false 3 5) (_x19 : ¬ p false 4 5) (_x21 : ¬ p false 5 6) : False := by
  apply h.fail false 0 5 1 1 1 2 3 4 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x2 | exact _x3 | exact _x4 | exact _x6
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x14 | exact _x17 | exact _x19 | exact _x21
theorem c1063 (_x2 : ¬ p false 0 2) (_x3 : ¬ p false 0 3) (_x4 : ¬ p false 0 4) (_x6 : ¬ p false 0 6) (_x10 : ¬ p false 1 5) (_x17 : ¬ p false 3 5) (_x19 : ¬ p false 4 5) (_x21 : ¬ p false 5 6) : False := by
  apply h.fail false 0 5 1 2 1 2 3 4 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x2 | exact _x3 | exact _x4 | exact _x6
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x10 | exact _x17 | exact _x19 | exact _x21
theorem c1064 (_x2 : ¬ p false 0 2) (_x3 : ¬ p false 0 3) (_x4 : ¬ p false 0 4) (_x6 : ¬ p false 0 6) (_x10 : ¬ p false 1 5) (_x14 : ¬ p false 2 5) (_x19 : ¬ p false 4 5) (_x21 : ¬ p false 5 6) : False := by
  apply h.fail false 0 5 1 3 1 2 3 4 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x2 | exact _x3 | exact _x4 | exact _x6
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x10 | exact _x14 | exact _x19 | exact _x21
theorem c1065 (_x2 : ¬ p false 0 2) (_x3 : ¬ p false 0 3) (_x4 : ¬ p false 0 4) (_x6 : ¬ p false 0 6) (_x10 : ¬ p false 1 5) (_x14 : ¬ p false 2 5) (_x17 : ¬ p false 3 5) (_x21 : ¬ p false 5 6) : False := by
  apply h.fail false 0 5 1 4 1 2 3 4 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x2 | exact _x3 | exact _x4 | exact _x6
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x10 | exact _x14 | exact _x17 | exact _x21
theorem c1066 (_x2 : ¬ p false 0 2) (_x3 : ¬ p false 0 3) (_x4 : ¬ p false 0 4) (_x6 : ¬ p false 0 6) (_x10 : ¬ p false 1 5) (_x14 : ¬ p false 2 5) (_x17 : ¬ p false 3 5) (_x19 : ¬ p false 4 5) : False := by
  apply h.fail false 0 5 1 6 1 2 3 4 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x2 | exact _x3 | exact _x4 | exact _x6
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x10 | exact _x14 | exact _x17 | exact _x19
theorem c1067 (_x1 : ¬ p false 0 1) (_x3 : ¬ p false 0 3) (_x4 : ¬ p false 0 4) (_x6 : ¬ p false 0 6) (_x14 : ¬ p false 2 5) (_x17 : ¬ p false 3 5) (_x19 : ¬ p false 4 5) (_x21 : ¬ p false 5 6) : False := by
  apply h.fail false 0 5 2 1 1 2 3 4 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x1 | exact _x3 | exact _x4 | exact _x6
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x14 | exact _x17 | exact _x19 | exact _x21
theorem c1068 (_x1 : ¬ p false 0 1) (_x3 : ¬ p false 0 3) (_x4 : ¬ p false 0 4) (_x6 : ¬ p false 0 6) (_x10 : ¬ p false 1 5) (_x17 : ¬ p false 3 5) (_x19 : ¬ p false 4 5) (_x21 : ¬ p false 5 6) : False := by
  apply h.fail false 0 5 2 2 1 2 3 4 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x1 | exact _x3 | exact _x4 | exact _x6
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x10 | exact _x17 | exact _x19 | exact _x21
theorem c1069 (_x1 : ¬ p false 0 1) (_x3 : ¬ p false 0 3) (_x4 : ¬ p false 0 4) (_x6 : ¬ p false 0 6) (_x10 : ¬ p false 1 5) (_x14 : ¬ p false 2 5) (_x19 : ¬ p false 4 5) (_x21 : ¬ p false 5 6) : False := by
  apply h.fail false 0 5 2 3 1 2 3 4 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x1 | exact _x3 | exact _x4 | exact _x6
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x10 | exact _x14 | exact _x19 | exact _x21
theorem c1070 (_x1 : ¬ p false 0 1) (_x3 : ¬ p false 0 3) (_x4 : ¬ p false 0 4) (_x6 : ¬ p false 0 6) (_x10 : ¬ p false 1 5) (_x14 : ¬ p false 2 5) (_x17 : ¬ p false 3 5) (_x21 : ¬ p false 5 6) : False := by
  apply h.fail false 0 5 2 4 1 2 3 4 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x1 | exact _x3 | exact _x4 | exact _x6
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x10 | exact _x14 | exact _x17 | exact _x21
theorem c1071 (_x1 : ¬ p false 0 1) (_x3 : ¬ p false 0 3) (_x4 : ¬ p false 0 4) (_x6 : ¬ p false 0 6) (_x10 : ¬ p false 1 5) (_x14 : ¬ p false 2 5) (_x17 : ¬ p false 3 5) (_x19 : ¬ p false 4 5) : False := by
  apply h.fail false 0 5 2 6 1 2 3 4 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x1 | exact _x3 | exact _x4 | exact _x6
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x10 | exact _x14 | exact _x17 | exact _x19
theorem c1072 (_x1 : ¬ p false 0 1) (_x2 : ¬ p false 0 2) (_x4 : ¬ p false 0 4) (_x6 : ¬ p false 0 6) (_x14 : ¬ p false 2 5) (_x17 : ¬ p false 3 5) (_x19 : ¬ p false 4 5) (_x21 : ¬ p false 5 6) : False := by
  apply h.fail false 0 5 3 1 1 2 3 4 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x1 | exact _x2 | exact _x4 | exact _x6
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x14 | exact _x17 | exact _x19 | exact _x21
theorem c1073 (_x1 : ¬ p false 0 1) (_x2 : ¬ p false 0 2) (_x4 : ¬ p false 0 4) (_x6 : ¬ p false 0 6) (_x10 : ¬ p false 1 5) (_x17 : ¬ p false 3 5) (_x19 : ¬ p false 4 5) (_x21 : ¬ p false 5 6) : False := by
  apply h.fail false 0 5 3 2 1 2 3 4 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x1 | exact _x2 | exact _x4 | exact _x6
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x10 | exact _x17 | exact _x19 | exact _x21
theorem c1074 (_x1 : ¬ p false 0 1) (_x2 : ¬ p false 0 2) (_x4 : ¬ p false 0 4) (_x6 : ¬ p false 0 6) (_x10 : ¬ p false 1 5) (_x14 : ¬ p false 2 5) (_x19 : ¬ p false 4 5) (_x21 : ¬ p false 5 6) : False := by
  apply h.fail false 0 5 3 3 1 2 3 4 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x1 | exact _x2 | exact _x4 | exact _x6
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x10 | exact _x14 | exact _x19 | exact _x21
theorem c1075 (_x1 : ¬ p false 0 1) (_x2 : ¬ p false 0 2) (_x4 : ¬ p false 0 4) (_x6 : ¬ p false 0 6) (_x10 : ¬ p false 1 5) (_x14 : ¬ p false 2 5) (_x17 : ¬ p false 3 5) (_x21 : ¬ p false 5 6) : False := by
  apply h.fail false 0 5 3 4 1 2 3 4 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x1 | exact _x2 | exact _x4 | exact _x6
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x10 | exact _x14 | exact _x17 | exact _x21
theorem c1076 (_x1 : ¬ p false 0 1) (_x2 : ¬ p false 0 2) (_x4 : ¬ p false 0 4) (_x6 : ¬ p false 0 6) (_x10 : ¬ p false 1 5) (_x14 : ¬ p false 2 5) (_x17 : ¬ p false 3 5) (_x19 : ¬ p false 4 5) : False := by
  apply h.fail false 0 5 3 6 1 2 3 4 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x1 | exact _x2 | exact _x4 | exact _x6
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x10 | exact _x14 | exact _x17 | exact _x19
theorem c1077 (_x1 : ¬ p false 0 1) (_x2 : ¬ p false 0 2) (_x3 : ¬ p false 0 3) (_x6 : ¬ p false 0 6) (_x14 : ¬ p false 2 5) (_x17 : ¬ p false 3 5) (_x19 : ¬ p false 4 5) (_x21 : ¬ p false 5 6) : False := by
  apply h.fail false 0 5 4 1 1 2 3 4 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x1 | exact _x2 | exact _x3 | exact _x6
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x14 | exact _x17 | exact _x19 | exact _x21
theorem c1078 (_x1 : ¬ p false 0 1) (_x2 : ¬ p false 0 2) (_x3 : ¬ p false 0 3) (_x6 : ¬ p false 0 6) (_x10 : ¬ p false 1 5) (_x17 : ¬ p false 3 5) (_x19 : ¬ p false 4 5) (_x21 : ¬ p false 5 6) : False := by
  apply h.fail false 0 5 4 2 1 2 3 4 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x1 | exact _x2 | exact _x3 | exact _x6
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x10 | exact _x17 | exact _x19 | exact _x21
theorem c1079 (_x1 : ¬ p false 0 1) (_x2 : ¬ p false 0 2) (_x3 : ¬ p false 0 3) (_x6 : ¬ p false 0 6) (_x10 : ¬ p false 1 5) (_x14 : ¬ p false 2 5) (_x19 : ¬ p false 4 5) (_x21 : ¬ p false 5 6) : False := by
  apply h.fail false 0 5 4 3 1 2 3 4 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x1 | exact _x2 | exact _x3 | exact _x6
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x10 | exact _x14 | exact _x19 | exact _x21
theorem c1080 (_x1 : ¬ p false 0 1) (_x2 : ¬ p false 0 2) (_x3 : ¬ p false 0 3) (_x6 : ¬ p false 0 6) (_x10 : ¬ p false 1 5) (_x14 : ¬ p false 2 5) (_x17 : ¬ p false 3 5) (_x21 : ¬ p false 5 6) : False := by
  apply h.fail false 0 5 4 4 1 2 3 4 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x1 | exact _x2 | exact _x3 | exact _x6
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x10 | exact _x14 | exact _x17 | exact _x21
theorem c1081 (_x1 : ¬ p false 0 1) (_x2 : ¬ p false 0 2) (_x3 : ¬ p false 0 3) (_x6 : ¬ p false 0 6) (_x10 : ¬ p false 1 5) (_x14 : ¬ p false 2 5) (_x17 : ¬ p false 3 5) (_x19 : ¬ p false 4 5) : False := by
  apply h.fail false 0 5 4 6 1 2 3 4 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x1 | exact _x2 | exact _x3 | exact _x6
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x10 | exact _x14 | exact _x17 | exact _x19
theorem c1082 (_x1 : ¬ p false 0 1) (_x2 : ¬ p false 0 2) (_x3 : ¬ p false 0 3) (_x4 : ¬ p false 0 4) (_x14 : ¬ p false 2 5) (_x17 : ¬ p false 3 5) (_x19 : ¬ p false 4 5) (_x21 : ¬ p false 5 6) : False := by
  apply h.fail false 0 5 6 1 1 2 3 4 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x1 | exact _x2 | exact _x3 | exact _x4
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x14 | exact _x17 | exact _x19 | exact _x21
theorem c1083 (_x1 : ¬ p false 0 1) (_x2 : ¬ p false 0 2) (_x3 : ¬ p false 0 3) (_x4 : ¬ p false 0 4) (_x10 : ¬ p false 1 5) (_x17 : ¬ p false 3 5) (_x19 : ¬ p false 4 5) (_x21 : ¬ p false 5 6) : False := by
  apply h.fail false 0 5 6 2 1 2 3 4 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x1 | exact _x2 | exact _x3 | exact _x4
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x10 | exact _x17 | exact _x19 | exact _x21
theorem c1084 (_x1 : ¬ p false 0 1) (_x2 : ¬ p false 0 2) (_x3 : ¬ p false 0 3) (_x4 : ¬ p false 0 4) (_x10 : ¬ p false 1 5) (_x14 : ¬ p false 2 5) (_x19 : ¬ p false 4 5) (_x21 : ¬ p false 5 6) : False := by
  apply h.fail false 0 5 6 3 1 2 3 4 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x1 | exact _x2 | exact _x3 | exact _x4
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x10 | exact _x14 | exact _x19 | exact _x21
theorem c1085 (_x1 : ¬ p false 0 1) (_x2 : ¬ p false 0 2) (_x3 : ¬ p false 0 3) (_x4 : ¬ p false 0 4) (_x10 : ¬ p false 1 5) (_x14 : ¬ p false 2 5) (_x17 : ¬ p false 3 5) (_x21 : ¬ p false 5 6) : False := by
  apply h.fail false 0 5 6 4 1 2 3 4 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x1 | exact _x2 | exact _x3 | exact _x4
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x10 | exact _x14 | exact _x17 | exact _x21
theorem c1086 (_x1 : ¬ p false 0 1) (_x2 : ¬ p false 0 2) (_x3 : ¬ p false 0 3) (_x4 : ¬ p false 0 4) (_x10 : ¬ p false 1 5) (_x14 : ¬ p false 2 5) (_x17 : ¬ p false 3 5) (_x19 : ¬ p false 4 5) : False := by
  apply h.fail false 0 5 6 6 1 2 3 4 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x1 | exact _x2 | exact _x3 | exact _x4
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x10 | exact _x14 | exact _x17 | exact _x19
theorem c1087 (_x23 : ¬ p true 0 2) (_x24 : ¬ p true 0 3) (_x25 : ¬ p true 0 4) (_x27 : ¬ p true 0 6) (_x35 : ¬ p true 2 5) (_x38 : ¬ p true 3 5) (_x40 : ¬ p true 4 5) (_x42 : ¬ p true 5 6) : False := by
  apply h.fail true 0 5 1 1 1 2 3 4 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x23 | exact _x24 | exact _x25 | exact _x27
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x35 | exact _x38 | exact _x40 | exact _x42
theorem c1088 (_x23 : ¬ p true 0 2) (_x24 : ¬ p true 0 3) (_x25 : ¬ p true 0 4) (_x27 : ¬ p true 0 6) (_x31 : ¬ p true 1 5) (_x38 : ¬ p true 3 5) (_x40 : ¬ p true 4 5) (_x42 : ¬ p true 5 6) : False := by
  apply h.fail true 0 5 1 2 1 2 3 4 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x23 | exact _x24 | exact _x25 | exact _x27
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x31 | exact _x38 | exact _x40 | exact _x42
theorem c1089 (_x23 : ¬ p true 0 2) (_x24 : ¬ p true 0 3) (_x25 : ¬ p true 0 4) (_x27 : ¬ p true 0 6) (_x31 : ¬ p true 1 5) (_x35 : ¬ p true 2 5) (_x40 : ¬ p true 4 5) (_x42 : ¬ p true 5 6) : False := by
  apply h.fail true 0 5 1 3 1 2 3 4 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x23 | exact _x24 | exact _x25 | exact _x27
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x31 | exact _x35 | exact _x40 | exact _x42
theorem c1090 (_x23 : ¬ p true 0 2) (_x24 : ¬ p true 0 3) (_x25 : ¬ p true 0 4) (_x27 : ¬ p true 0 6) (_x31 : ¬ p true 1 5) (_x35 : ¬ p true 2 5) (_x38 : ¬ p true 3 5) (_x42 : ¬ p true 5 6) : False := by
  apply h.fail true 0 5 1 4 1 2 3 4 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x23 | exact _x24 | exact _x25 | exact _x27
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x31 | exact _x35 | exact _x38 | exact _x42
theorem c1091 (_x23 : ¬ p true 0 2) (_x24 : ¬ p true 0 3) (_x25 : ¬ p true 0 4) (_x27 : ¬ p true 0 6) (_x31 : ¬ p true 1 5) (_x35 : ¬ p true 2 5) (_x38 : ¬ p true 3 5) (_x40 : ¬ p true 4 5) : False := by
  apply h.fail true 0 5 1 6 1 2 3 4 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x23 | exact _x24 | exact _x25 | exact _x27
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x31 | exact _x35 | exact _x38 | exact _x40
theorem c1092 (_x22 : ¬ p true 0 1) (_x24 : ¬ p true 0 3) (_x25 : ¬ p true 0 4) (_x27 : ¬ p true 0 6) (_x35 : ¬ p true 2 5) (_x38 : ¬ p true 3 5) (_x40 : ¬ p true 4 5) (_x42 : ¬ p true 5 6) : False := by
  apply h.fail true 0 5 2 1 1 2 3 4 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x22 | exact _x24 | exact _x25 | exact _x27
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x35 | exact _x38 | exact _x40 | exact _x42
theorem c1093 (_x22 : ¬ p true 0 1) (_x24 : ¬ p true 0 3) (_x25 : ¬ p true 0 4) (_x27 : ¬ p true 0 6) (_x31 : ¬ p true 1 5) (_x38 : ¬ p true 3 5) (_x40 : ¬ p true 4 5) (_x42 : ¬ p true 5 6) : False := by
  apply h.fail true 0 5 2 2 1 2 3 4 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x22 | exact _x24 | exact _x25 | exact _x27
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x31 | exact _x38 | exact _x40 | exact _x42
theorem c1094 (_x22 : ¬ p true 0 1) (_x24 : ¬ p true 0 3) (_x25 : ¬ p true 0 4) (_x27 : ¬ p true 0 6) (_x31 : ¬ p true 1 5) (_x35 : ¬ p true 2 5) (_x40 : ¬ p true 4 5) (_x42 : ¬ p true 5 6) : False := by
  apply h.fail true 0 5 2 3 1 2 3 4 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x22 | exact _x24 | exact _x25 | exact _x27
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x31 | exact _x35 | exact _x40 | exact _x42
theorem c1095 (_x22 : ¬ p true 0 1) (_x24 : ¬ p true 0 3) (_x25 : ¬ p true 0 4) (_x27 : ¬ p true 0 6) (_x31 : ¬ p true 1 5) (_x35 : ¬ p true 2 5) (_x38 : ¬ p true 3 5) (_x42 : ¬ p true 5 6) : False := by
  apply h.fail true 0 5 2 4 1 2 3 4 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x22 | exact _x24 | exact _x25 | exact _x27
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x31 | exact _x35 | exact _x38 | exact _x42
theorem c1096 (_x22 : ¬ p true 0 1) (_x24 : ¬ p true 0 3) (_x25 : ¬ p true 0 4) (_x27 : ¬ p true 0 6) (_x31 : ¬ p true 1 5) (_x35 : ¬ p true 2 5) (_x38 : ¬ p true 3 5) (_x40 : ¬ p true 4 5) : False := by
  apply h.fail true 0 5 2 6 1 2 3 4 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x22 | exact _x24 | exact _x25 | exact _x27
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x31 | exact _x35 | exact _x38 | exact _x40
theorem c1097 (_x22 : ¬ p true 0 1) (_x23 : ¬ p true 0 2) (_x25 : ¬ p true 0 4) (_x27 : ¬ p true 0 6) (_x35 : ¬ p true 2 5) (_x38 : ¬ p true 3 5) (_x40 : ¬ p true 4 5) (_x42 : ¬ p true 5 6) : False := by
  apply h.fail true 0 5 3 1 1 2 3 4 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x22 | exact _x23 | exact _x25 | exact _x27
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x35 | exact _x38 | exact _x40 | exact _x42
theorem c1098 (_x22 : ¬ p true 0 1) (_x23 : ¬ p true 0 2) (_x25 : ¬ p true 0 4) (_x27 : ¬ p true 0 6) (_x31 : ¬ p true 1 5) (_x38 : ¬ p true 3 5) (_x40 : ¬ p true 4 5) (_x42 : ¬ p true 5 6) : False := by
  apply h.fail true 0 5 3 2 1 2 3 4 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x22 | exact _x23 | exact _x25 | exact _x27
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x31 | exact _x38 | exact _x40 | exact _x42
theorem c1099 (_x22 : ¬ p true 0 1) (_x23 : ¬ p true 0 2) (_x25 : ¬ p true 0 4) (_x27 : ¬ p true 0 6) (_x31 : ¬ p true 1 5) (_x35 : ¬ p true 2 5) (_x40 : ¬ p true 4 5) (_x42 : ¬ p true 5 6) : False := by
  apply h.fail true 0 5 3 3 1 2 3 4 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x22 | exact _x23 | exact _x25 | exact _x27
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x31 | exact _x35 | exact _x40 | exact _x42
theorem c1100 (_x22 : ¬ p true 0 1) (_x23 : ¬ p true 0 2) (_x25 : ¬ p true 0 4) (_x27 : ¬ p true 0 6) (_x31 : ¬ p true 1 5) (_x35 : ¬ p true 2 5) (_x38 : ¬ p true 3 5) (_x42 : ¬ p true 5 6) : False := by
  apply h.fail true 0 5 3 4 1 2 3 4 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x22 | exact _x23 | exact _x25 | exact _x27
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x31 | exact _x35 | exact _x38 | exact _x42
theorem c1101 (_x22 : ¬ p true 0 1) (_x23 : ¬ p true 0 2) (_x25 : ¬ p true 0 4) (_x27 : ¬ p true 0 6) (_x31 : ¬ p true 1 5) (_x35 : ¬ p true 2 5) (_x38 : ¬ p true 3 5) (_x40 : ¬ p true 4 5) : False := by
  apply h.fail true 0 5 3 6 1 2 3 4 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x22 | exact _x23 | exact _x25 | exact _x27
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x31 | exact _x35 | exact _x38 | exact _x40
theorem c1102 (_x22 : ¬ p true 0 1) (_x23 : ¬ p true 0 2) (_x24 : ¬ p true 0 3) (_x27 : ¬ p true 0 6) (_x35 : ¬ p true 2 5) (_x38 : ¬ p true 3 5) (_x40 : ¬ p true 4 5) (_x42 : ¬ p true 5 6) : False := by
  apply h.fail true 0 5 4 1 1 2 3 4 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x22 | exact _x23 | exact _x24 | exact _x27
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x35 | exact _x38 | exact _x40 | exact _x42
theorem c1103 (_x22 : ¬ p true 0 1) (_x23 : ¬ p true 0 2) (_x24 : ¬ p true 0 3) (_x27 : ¬ p true 0 6) (_x31 : ¬ p true 1 5) (_x38 : ¬ p true 3 5) (_x40 : ¬ p true 4 5) (_x42 : ¬ p true 5 6) : False := by
  apply h.fail true 0 5 4 2 1 2 3 4 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x22 | exact _x23 | exact _x24 | exact _x27
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x31 | exact _x38 | exact _x40 | exact _x42
theorem c1104 (_x22 : ¬ p true 0 1) (_x23 : ¬ p true 0 2) (_x24 : ¬ p true 0 3) (_x27 : ¬ p true 0 6) (_x31 : ¬ p true 1 5) (_x35 : ¬ p true 2 5) (_x40 : ¬ p true 4 5) (_x42 : ¬ p true 5 6) : False := by
  apply h.fail true 0 5 4 3 1 2 3 4 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x22 | exact _x23 | exact _x24 | exact _x27
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x31 | exact _x35 | exact _x40 | exact _x42
theorem c1105 (_x22 : ¬ p true 0 1) (_x23 : ¬ p true 0 2) (_x24 : ¬ p true 0 3) (_x27 : ¬ p true 0 6) (_x31 : ¬ p true 1 5) (_x35 : ¬ p true 2 5) (_x38 : ¬ p true 3 5) (_x42 : ¬ p true 5 6) : False := by
  apply h.fail true 0 5 4 4 1 2 3 4 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x22 | exact _x23 | exact _x24 | exact _x27
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x31 | exact _x35 | exact _x38 | exact _x42
theorem c1106 (_x22 : ¬ p true 0 1) (_x23 : ¬ p true 0 2) (_x24 : ¬ p true 0 3) (_x27 : ¬ p true 0 6) (_x31 : ¬ p true 1 5) (_x35 : ¬ p true 2 5) (_x38 : ¬ p true 3 5) (_x40 : ¬ p true 4 5) : False := by
  apply h.fail true 0 5 4 6 1 2 3 4 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x22 | exact _x23 | exact _x24 | exact _x27
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x31 | exact _x35 | exact _x38 | exact _x40
theorem c1107 (_x22 : ¬ p true 0 1) (_x23 : ¬ p true 0 2) (_x24 : ¬ p true 0 3) (_x25 : ¬ p true 0 4) (_x35 : ¬ p true 2 5) (_x38 : ¬ p true 3 5) (_x40 : ¬ p true 4 5) (_x42 : ¬ p true 5 6) : False := by
  apply h.fail true 0 5 6 1 1 2 3 4 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x22 | exact _x23 | exact _x24 | exact _x25
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x35 | exact _x38 | exact _x40 | exact _x42
theorem c1108 (_x22 : ¬ p true 0 1) (_x23 : ¬ p true 0 2) (_x24 : ¬ p true 0 3) (_x25 : ¬ p true 0 4) (_x31 : ¬ p true 1 5) (_x38 : ¬ p true 3 5) (_x40 : ¬ p true 4 5) (_x42 : ¬ p true 5 6) : False := by
  apply h.fail true 0 5 6 2 1 2 3 4 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x22 | exact _x23 | exact _x24 | exact _x25
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x31 | exact _x38 | exact _x40 | exact _x42
theorem c1109 (_x22 : ¬ p true 0 1) (_x23 : ¬ p true 0 2) (_x24 : ¬ p true 0 3) (_x25 : ¬ p true 0 4) (_x31 : ¬ p true 1 5) (_x35 : ¬ p true 2 5) (_x40 : ¬ p true 4 5) (_x42 : ¬ p true 5 6) : False := by
  apply h.fail true 0 5 6 3 1 2 3 4 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x22 | exact _x23 | exact _x24 | exact _x25
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x31 | exact _x35 | exact _x40 | exact _x42
theorem c1110 (_x22 : ¬ p true 0 1) (_x23 : ¬ p true 0 2) (_x24 : ¬ p true 0 3) (_x25 : ¬ p true 0 4) (_x31 : ¬ p true 1 5) (_x35 : ¬ p true 2 5) (_x38 : ¬ p true 3 5) (_x42 : ¬ p true 5 6) : False := by
  apply h.fail true 0 5 6 4 1 2 3 4 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x22 | exact _x23 | exact _x24 | exact _x25
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x31 | exact _x35 | exact _x38 | exact _x42
theorem c1111 (_x22 : ¬ p true 0 1) (_x23 : ¬ p true 0 2) (_x24 : ¬ p true 0 3) (_x25 : ¬ p true 0 4) (_x31 : ¬ p true 1 5) (_x35 : ¬ p true 2 5) (_x38 : ¬ p true 3 5) (_x40 : ¬ p true 4 5) : False := by
  apply h.fail true 0 5 6 6 1 2 3 4 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x22 | exact _x23 | exact _x24 | exact _x25
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x31 | exact _x35 | exact _x38 | exact _x40
theorem c1112 (_x2 : ¬ p false 0 2) (_x3 : ¬ p false 0 3) (_x4 : ¬ p false 0 4) (_x5 : ¬ p false 0 5) (_x15 : ¬ p false 2 6) (_x18 : ¬ p false 3 6) (_x20 : ¬ p false 4 6) (_x21 : ¬ p false 5 6) : False := by
  apply h.fail false 0 6 1 1 1 2 3 4 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x2 | exact _x3 | exact _x4 | exact _x5
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x15 | exact _x18 | exact _x20 | exact _x21
theorem c1113 (_x2 : ¬ p false 0 2) (_x3 : ¬ p false 0 3) (_x4 : ¬ p false 0 4) (_x5 : ¬ p false 0 5) (_x11 : ¬ p false 1 6) (_x18 : ¬ p false 3 6) (_x20 : ¬ p false 4 6) (_x21 : ¬ p false 5 6) : False := by
  apply h.fail false 0 6 1 2 1 2 3 4 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x2 | exact _x3 | exact _x4 | exact _x5
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x11 | exact _x18 | exact _x20 | exact _x21
theorem c1114 (_x2 : ¬ p false 0 2) (_x3 : ¬ p false 0 3) (_x4 : ¬ p false 0 4) (_x5 : ¬ p false 0 5) (_x11 : ¬ p false 1 6) (_x15 : ¬ p false 2 6) (_x20 : ¬ p false 4 6) (_x21 : ¬ p false 5 6) : False := by
  apply h.fail false 0 6 1 3 1 2 3 4 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x2 | exact _x3 | exact _x4 | exact _x5
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x11 | exact _x15 | exact _x20 | exact _x21
theorem c1115 (_x2 : ¬ p false 0 2) (_x3 : ¬ p false 0 3) (_x4 : ¬ p false 0 4) (_x5 : ¬ p false 0 5) (_x11 : ¬ p false 1 6) (_x15 : ¬ p false 2 6) (_x18 : ¬ p false 3 6) (_x21 : ¬ p false 5 6) : False := by
  apply h.fail false 0 6 1 4 1 2 3 4 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x2 | exact _x3 | exact _x4 | exact _x5
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x11 | exact _x15 | exact _x18 | exact _x21
theorem c1116 (_x2 : ¬ p false 0 2) (_x3 : ¬ p false 0 3) (_x4 : ¬ p false 0 4) (_x5 : ¬ p false 0 5) (_x11 : ¬ p false 1 6) (_x15 : ¬ p false 2 6) (_x18 : ¬ p false 3 6) (_x20 : ¬ p false 4 6) : False := by
  apply h.fail false 0 6 1 5 1 2 3 4 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x2 | exact _x3 | exact _x4 | exact _x5
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x11 | exact _x15 | exact _x18 | exact _x20
theorem c1117 (_x1 : ¬ p false 0 1) (_x3 : ¬ p false 0 3) (_x4 : ¬ p false 0 4) (_x5 : ¬ p false 0 5) (_x15 : ¬ p false 2 6) (_x18 : ¬ p false 3 6) (_x20 : ¬ p false 4 6) (_x21 : ¬ p false 5 6) : False := by
  apply h.fail false 0 6 2 1 1 2 3 4 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x1 | exact _x3 | exact _x4 | exact _x5
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x15 | exact _x18 | exact _x20 | exact _x21
theorem c1118 (_x1 : ¬ p false 0 1) (_x3 : ¬ p false 0 3) (_x4 : ¬ p false 0 4) (_x5 : ¬ p false 0 5) (_x11 : ¬ p false 1 6) (_x18 : ¬ p false 3 6) (_x20 : ¬ p false 4 6) (_x21 : ¬ p false 5 6) : False := by
  apply h.fail false 0 6 2 2 1 2 3 4 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x1 | exact _x3 | exact _x4 | exact _x5
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x11 | exact _x18 | exact _x20 | exact _x21
theorem c1119 (_x1 : ¬ p false 0 1) (_x3 : ¬ p false 0 3) (_x4 : ¬ p false 0 4) (_x5 : ¬ p false 0 5) (_x11 : ¬ p false 1 6) (_x15 : ¬ p false 2 6) (_x20 : ¬ p false 4 6) (_x21 : ¬ p false 5 6) : False := by
  apply h.fail false 0 6 2 3 1 2 3 4 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x1 | exact _x3 | exact _x4 | exact _x5
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x11 | exact _x15 | exact _x20 | exact _x21
theorem c1120 (_x1 : ¬ p false 0 1) (_x3 : ¬ p false 0 3) (_x4 : ¬ p false 0 4) (_x5 : ¬ p false 0 5) (_x11 : ¬ p false 1 6) (_x15 : ¬ p false 2 6) (_x18 : ¬ p false 3 6) (_x21 : ¬ p false 5 6) : False := by
  apply h.fail false 0 6 2 4 1 2 3 4 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x1 | exact _x3 | exact _x4 | exact _x5
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x11 | exact _x15 | exact _x18 | exact _x21
theorem c1121 (_x1 : ¬ p false 0 1) (_x3 : ¬ p false 0 3) (_x4 : ¬ p false 0 4) (_x5 : ¬ p false 0 5) (_x11 : ¬ p false 1 6) (_x15 : ¬ p false 2 6) (_x18 : ¬ p false 3 6) (_x20 : ¬ p false 4 6) : False := by
  apply h.fail false 0 6 2 5 1 2 3 4 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x1 | exact _x3 | exact _x4 | exact _x5
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x11 | exact _x15 | exact _x18 | exact _x20
theorem c1122 (_x1 : ¬ p false 0 1) (_x2 : ¬ p false 0 2) (_x4 : ¬ p false 0 4) (_x5 : ¬ p false 0 5) (_x15 : ¬ p false 2 6) (_x18 : ¬ p false 3 6) (_x20 : ¬ p false 4 6) (_x21 : ¬ p false 5 6) : False := by
  apply h.fail false 0 6 3 1 1 2 3 4 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x1 | exact _x2 | exact _x4 | exact _x5
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x15 | exact _x18 | exact _x20 | exact _x21
theorem c1123 (_x1 : ¬ p false 0 1) (_x2 : ¬ p false 0 2) (_x4 : ¬ p false 0 4) (_x5 : ¬ p false 0 5) (_x11 : ¬ p false 1 6) (_x18 : ¬ p false 3 6) (_x20 : ¬ p false 4 6) (_x21 : ¬ p false 5 6) : False := by
  apply h.fail false 0 6 3 2 1 2 3 4 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x1 | exact _x2 | exact _x4 | exact _x5
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x11 | exact _x18 | exact _x20 | exact _x21
theorem c1124 (_x1 : ¬ p false 0 1) (_x2 : ¬ p false 0 2) (_x4 : ¬ p false 0 4) (_x5 : ¬ p false 0 5) (_x11 : ¬ p false 1 6) (_x15 : ¬ p false 2 6) (_x20 : ¬ p false 4 6) (_x21 : ¬ p false 5 6) : False := by
  apply h.fail false 0 6 3 3 1 2 3 4 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x1 | exact _x2 | exact _x4 | exact _x5
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x11 | exact _x15 | exact _x20 | exact _x21
theorem c1125 (_x1 : ¬ p false 0 1) (_x2 : ¬ p false 0 2) (_x4 : ¬ p false 0 4) (_x5 : ¬ p false 0 5) (_x11 : ¬ p false 1 6) (_x15 : ¬ p false 2 6) (_x18 : ¬ p false 3 6) (_x21 : ¬ p false 5 6) : False := by
  apply h.fail false 0 6 3 4 1 2 3 4 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x1 | exact _x2 | exact _x4 | exact _x5
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x11 | exact _x15 | exact _x18 | exact _x21
theorem c1126 (_x1 : ¬ p false 0 1) (_x2 : ¬ p false 0 2) (_x4 : ¬ p false 0 4) (_x5 : ¬ p false 0 5) (_x11 : ¬ p false 1 6) (_x15 : ¬ p false 2 6) (_x18 : ¬ p false 3 6) (_x20 : ¬ p false 4 6) : False := by
  apply h.fail false 0 6 3 5 1 2 3 4 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x1 | exact _x2 | exact _x4 | exact _x5
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x11 | exact _x15 | exact _x18 | exact _x20
theorem c1127 (_x1 : ¬ p false 0 1) (_x2 : ¬ p false 0 2) (_x3 : ¬ p false 0 3) (_x5 : ¬ p false 0 5) (_x15 : ¬ p false 2 6) (_x18 : ¬ p false 3 6) (_x20 : ¬ p false 4 6) (_x21 : ¬ p false 5 6) : False := by
  apply h.fail false 0 6 4 1 1 2 3 4 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x1 | exact _x2 | exact _x3 | exact _x5
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x15 | exact _x18 | exact _x20 | exact _x21
theorem c1128 (_x1 : ¬ p false 0 1) (_x2 : ¬ p false 0 2) (_x3 : ¬ p false 0 3) (_x5 : ¬ p false 0 5) (_x11 : ¬ p false 1 6) (_x18 : ¬ p false 3 6) (_x20 : ¬ p false 4 6) (_x21 : ¬ p false 5 6) : False := by
  apply h.fail false 0 6 4 2 1 2 3 4 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x1 | exact _x2 | exact _x3 | exact _x5
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x11 | exact _x18 | exact _x20 | exact _x21
theorem c1129 (_x1 : ¬ p false 0 1) (_x2 : ¬ p false 0 2) (_x3 : ¬ p false 0 3) (_x5 : ¬ p false 0 5) (_x11 : ¬ p false 1 6) (_x15 : ¬ p false 2 6) (_x20 : ¬ p false 4 6) (_x21 : ¬ p false 5 6) : False := by
  apply h.fail false 0 6 4 3 1 2 3 4 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x1 | exact _x2 | exact _x3 | exact _x5
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x11 | exact _x15 | exact _x20 | exact _x21
theorem c1130 (_x1 : ¬ p false 0 1) (_x2 : ¬ p false 0 2) (_x3 : ¬ p false 0 3) (_x5 : ¬ p false 0 5) (_x11 : ¬ p false 1 6) (_x15 : ¬ p false 2 6) (_x18 : ¬ p false 3 6) (_x21 : ¬ p false 5 6) : False := by
  apply h.fail false 0 6 4 4 1 2 3 4 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x1 | exact _x2 | exact _x3 | exact _x5
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x11 | exact _x15 | exact _x18 | exact _x21
theorem c1131 (_x1 : ¬ p false 0 1) (_x2 : ¬ p false 0 2) (_x3 : ¬ p false 0 3) (_x5 : ¬ p false 0 5) (_x11 : ¬ p false 1 6) (_x15 : ¬ p false 2 6) (_x18 : ¬ p false 3 6) (_x20 : ¬ p false 4 6) : False := by
  apply h.fail false 0 6 4 5 1 2 3 4 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x1 | exact _x2 | exact _x3 | exact _x5
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x11 | exact _x15 | exact _x18 | exact _x20
theorem c1132 (_x1 : ¬ p false 0 1) (_x2 : ¬ p false 0 2) (_x3 : ¬ p false 0 3) (_x4 : ¬ p false 0 4) (_x15 : ¬ p false 2 6) (_x18 : ¬ p false 3 6) (_x20 : ¬ p false 4 6) (_x21 : ¬ p false 5 6) : False := by
  apply h.fail false 0 6 5 1 1 2 3 4 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x1 | exact _x2 | exact _x3 | exact _x4
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x15 | exact _x18 | exact _x20 | exact _x21
theorem c1133 (_x1 : ¬ p false 0 1) (_x2 : ¬ p false 0 2) (_x3 : ¬ p false 0 3) (_x4 : ¬ p false 0 4) (_x11 : ¬ p false 1 6) (_x18 : ¬ p false 3 6) (_x20 : ¬ p false 4 6) (_x21 : ¬ p false 5 6) : False := by
  apply h.fail false 0 6 5 2 1 2 3 4 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x1 | exact _x2 | exact _x3 | exact _x4
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x11 | exact _x18 | exact _x20 | exact _x21
theorem c1134 (_x1 : ¬ p false 0 1) (_x2 : ¬ p false 0 2) (_x3 : ¬ p false 0 3) (_x4 : ¬ p false 0 4) (_x11 : ¬ p false 1 6) (_x15 : ¬ p false 2 6) (_x20 : ¬ p false 4 6) (_x21 : ¬ p false 5 6) : False := by
  apply h.fail false 0 6 5 3 1 2 3 4 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x1 | exact _x2 | exact _x3 | exact _x4
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x11 | exact _x15 | exact _x20 | exact _x21
theorem c1135 (_x1 : ¬ p false 0 1) (_x2 : ¬ p false 0 2) (_x3 : ¬ p false 0 3) (_x4 : ¬ p false 0 4) (_x11 : ¬ p false 1 6) (_x15 : ¬ p false 2 6) (_x18 : ¬ p false 3 6) (_x21 : ¬ p false 5 6) : False := by
  apply h.fail false 0 6 5 4 1 2 3 4 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x1 | exact _x2 | exact _x3 | exact _x4
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x11 | exact _x15 | exact _x18 | exact _x21
theorem c1136 (_x1 : ¬ p false 0 1) (_x2 : ¬ p false 0 2) (_x3 : ¬ p false 0 3) (_x4 : ¬ p false 0 4) (_x11 : ¬ p false 1 6) (_x15 : ¬ p false 2 6) (_x18 : ¬ p false 3 6) (_x20 : ¬ p false 4 6) : False := by
  apply h.fail false 0 6 5 5 1 2 3 4 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x1 | exact _x2 | exact _x3 | exact _x4
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x11 | exact _x15 | exact _x18 | exact _x20
theorem c1137 (_x23 : ¬ p true 0 2) (_x24 : ¬ p true 0 3) (_x25 : ¬ p true 0 4) (_x26 : ¬ p true 0 5) (_x36 : ¬ p true 2 6) (_x39 : ¬ p true 3 6) (_x41 : ¬ p true 4 6) (_x42 : ¬ p true 5 6) : False := by
  apply h.fail true 0 6 1 1 1 2 3 4 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x23 | exact _x24 | exact _x25 | exact _x26
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x36 | exact _x39 | exact _x41 | exact _x42
theorem c1138 (_x23 : ¬ p true 0 2) (_x24 : ¬ p true 0 3) (_x25 : ¬ p true 0 4) (_x26 : ¬ p true 0 5) (_x32 : ¬ p true 1 6) (_x39 : ¬ p true 3 6) (_x41 : ¬ p true 4 6) (_x42 : ¬ p true 5 6) : False := by
  apply h.fail true 0 6 1 2 1 2 3 4 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x23 | exact _x24 | exact _x25 | exact _x26
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x32 | exact _x39 | exact _x41 | exact _x42
theorem c1139 (_x23 : ¬ p true 0 2) (_x24 : ¬ p true 0 3) (_x25 : ¬ p true 0 4) (_x26 : ¬ p true 0 5) (_x32 : ¬ p true 1 6) (_x36 : ¬ p true 2 6) (_x41 : ¬ p true 4 6) (_x42 : ¬ p true 5 6) : False := by
  apply h.fail true 0 6 1 3 1 2 3 4 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x23 | exact _x24 | exact _x25 | exact _x26
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x32 | exact _x36 | exact _x41 | exact _x42
theorem c1140 (_x23 : ¬ p true 0 2) (_x24 : ¬ p true 0 3) (_x25 : ¬ p true 0 4) (_x26 : ¬ p true 0 5) (_x32 : ¬ p true 1 6) (_x36 : ¬ p true 2 6) (_x39 : ¬ p true 3 6) (_x42 : ¬ p true 5 6) : False := by
  apply h.fail true 0 6 1 4 1 2 3 4 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x23 | exact _x24 | exact _x25 | exact _x26
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x32 | exact _x36 | exact _x39 | exact _x42
theorem c1141 (_x23 : ¬ p true 0 2) (_x24 : ¬ p true 0 3) (_x25 : ¬ p true 0 4) (_x26 : ¬ p true 0 5) (_x32 : ¬ p true 1 6) (_x36 : ¬ p true 2 6) (_x39 : ¬ p true 3 6) (_x41 : ¬ p true 4 6) : False := by
  apply h.fail true 0 6 1 5 1 2 3 4 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x23 | exact _x24 | exact _x25 | exact _x26
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x32 | exact _x36 | exact _x39 | exact _x41
theorem c1142 (_x22 : ¬ p true 0 1) (_x24 : ¬ p true 0 3) (_x25 : ¬ p true 0 4) (_x26 : ¬ p true 0 5) (_x36 : ¬ p true 2 6) (_x39 : ¬ p true 3 6) (_x41 : ¬ p true 4 6) (_x42 : ¬ p true 5 6) : False := by
  apply h.fail true 0 6 2 1 1 2 3 4 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x22 | exact _x24 | exact _x25 | exact _x26
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x36 | exact _x39 | exact _x41 | exact _x42
theorem c1143 (_x22 : ¬ p true 0 1) (_x24 : ¬ p true 0 3) (_x25 : ¬ p true 0 4) (_x26 : ¬ p true 0 5) (_x32 : ¬ p true 1 6) (_x39 : ¬ p true 3 6) (_x41 : ¬ p true 4 6) (_x42 : ¬ p true 5 6) : False := by
  apply h.fail true 0 6 2 2 1 2 3 4 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x22 | exact _x24 | exact _x25 | exact _x26
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x32 | exact _x39 | exact _x41 | exact _x42
theorem c1144 (_x22 : ¬ p true 0 1) (_x24 : ¬ p true 0 3) (_x25 : ¬ p true 0 4) (_x26 : ¬ p true 0 5) (_x32 : ¬ p true 1 6) (_x36 : ¬ p true 2 6) (_x41 : ¬ p true 4 6) (_x42 : ¬ p true 5 6) : False := by
  apply h.fail true 0 6 2 3 1 2 3 4 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x22 | exact _x24 | exact _x25 | exact _x26
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x32 | exact _x36 | exact _x41 | exact _x42
theorem c1145 (_x22 : ¬ p true 0 1) (_x24 : ¬ p true 0 3) (_x25 : ¬ p true 0 4) (_x26 : ¬ p true 0 5) (_x32 : ¬ p true 1 6) (_x36 : ¬ p true 2 6) (_x39 : ¬ p true 3 6) (_x42 : ¬ p true 5 6) : False := by
  apply h.fail true 0 6 2 4 1 2 3 4 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x22 | exact _x24 | exact _x25 | exact _x26
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x32 | exact _x36 | exact _x39 | exact _x42
theorem c1146 (_x22 : ¬ p true 0 1) (_x24 : ¬ p true 0 3) (_x25 : ¬ p true 0 4) (_x26 : ¬ p true 0 5) (_x32 : ¬ p true 1 6) (_x36 : ¬ p true 2 6) (_x39 : ¬ p true 3 6) (_x41 : ¬ p true 4 6) : False := by
  apply h.fail true 0 6 2 5 1 2 3 4 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x22 | exact _x24 | exact _x25 | exact _x26
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x32 | exact _x36 | exact _x39 | exact _x41
theorem c1147 (_x22 : ¬ p true 0 1) (_x23 : ¬ p true 0 2) (_x25 : ¬ p true 0 4) (_x26 : ¬ p true 0 5) (_x36 : ¬ p true 2 6) (_x39 : ¬ p true 3 6) (_x41 : ¬ p true 4 6) (_x42 : ¬ p true 5 6) : False := by
  apply h.fail true 0 6 3 1 1 2 3 4 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x22 | exact _x23 | exact _x25 | exact _x26
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x36 | exact _x39 | exact _x41 | exact _x42
theorem c1148 (_x22 : ¬ p true 0 1) (_x23 : ¬ p true 0 2) (_x25 : ¬ p true 0 4) (_x26 : ¬ p true 0 5) (_x32 : ¬ p true 1 6) (_x39 : ¬ p true 3 6) (_x41 : ¬ p true 4 6) (_x42 : ¬ p true 5 6) : False := by
  apply h.fail true 0 6 3 2 1 2 3 4 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x22 | exact _x23 | exact _x25 | exact _x26
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x32 | exact _x39 | exact _x41 | exact _x42
theorem c1149 (_x22 : ¬ p true 0 1) (_x23 : ¬ p true 0 2) (_x25 : ¬ p true 0 4) (_x26 : ¬ p true 0 5) (_x32 : ¬ p true 1 6) (_x36 : ¬ p true 2 6) (_x41 : ¬ p true 4 6) (_x42 : ¬ p true 5 6) : False := by
  apply h.fail true 0 6 3 3 1 2 3 4 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x22 | exact _x23 | exact _x25 | exact _x26
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x32 | exact _x36 | exact _x41 | exact _x42
theorem c1150 (_x22 : ¬ p true 0 1) (_x23 : ¬ p true 0 2) (_x25 : ¬ p true 0 4) (_x26 : ¬ p true 0 5) (_x32 : ¬ p true 1 6) (_x36 : ¬ p true 2 6) (_x39 : ¬ p true 3 6) (_x42 : ¬ p true 5 6) : False := by
  apply h.fail true 0 6 3 4 1 2 3 4 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x22 | exact _x23 | exact _x25 | exact _x26
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x32 | exact _x36 | exact _x39 | exact _x42
theorem c1151 (_x22 : ¬ p true 0 1) (_x23 : ¬ p true 0 2) (_x25 : ¬ p true 0 4) (_x26 : ¬ p true 0 5) (_x32 : ¬ p true 1 6) (_x36 : ¬ p true 2 6) (_x39 : ¬ p true 3 6) (_x41 : ¬ p true 4 6) : False := by
  apply h.fail true 0 6 3 5 1 2 3 4 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x22 | exact _x23 | exact _x25 | exact _x26
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x32 | exact _x36 | exact _x39 | exact _x41
theorem c1152 (_x22 : ¬ p true 0 1) (_x23 : ¬ p true 0 2) (_x24 : ¬ p true 0 3) (_x26 : ¬ p true 0 5) (_x36 : ¬ p true 2 6) (_x39 : ¬ p true 3 6) (_x41 : ¬ p true 4 6) (_x42 : ¬ p true 5 6) : False := by
  apply h.fail true 0 6 4 1 1 2 3 4 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x22 | exact _x23 | exact _x24 | exact _x26
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x36 | exact _x39 | exact _x41 | exact _x42
theorem c1153 (_x22 : ¬ p true 0 1) (_x23 : ¬ p true 0 2) (_x24 : ¬ p true 0 3) (_x26 : ¬ p true 0 5) (_x32 : ¬ p true 1 6) (_x39 : ¬ p true 3 6) (_x41 : ¬ p true 4 6) (_x42 : ¬ p true 5 6) : False := by
  apply h.fail true 0 6 4 2 1 2 3 4 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x22 | exact _x23 | exact _x24 | exact _x26
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x32 | exact _x39 | exact _x41 | exact _x42
theorem c1154 (_x22 : ¬ p true 0 1) (_x23 : ¬ p true 0 2) (_x24 : ¬ p true 0 3) (_x26 : ¬ p true 0 5) (_x32 : ¬ p true 1 6) (_x36 : ¬ p true 2 6) (_x41 : ¬ p true 4 6) (_x42 : ¬ p true 5 6) : False := by
  apply h.fail true 0 6 4 3 1 2 3 4 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x22 | exact _x23 | exact _x24 | exact _x26
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x32 | exact _x36 | exact _x41 | exact _x42
theorem c1155 (_x22 : ¬ p true 0 1) (_x23 : ¬ p true 0 2) (_x24 : ¬ p true 0 3) (_x26 : ¬ p true 0 5) (_x32 : ¬ p true 1 6) (_x36 : ¬ p true 2 6) (_x39 : ¬ p true 3 6) (_x42 : ¬ p true 5 6) : False := by
  apply h.fail true 0 6 4 4 1 2 3 4 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x22 | exact _x23 | exact _x24 | exact _x26
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x32 | exact _x36 | exact _x39 | exact _x42
theorem c1156 (_x22 : ¬ p true 0 1) (_x23 : ¬ p true 0 2) (_x24 : ¬ p true 0 3) (_x26 : ¬ p true 0 5) (_x32 : ¬ p true 1 6) (_x36 : ¬ p true 2 6) (_x39 : ¬ p true 3 6) (_x41 : ¬ p true 4 6) : False := by
  apply h.fail true 0 6 4 5 1 2 3 4 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x22 | exact _x23 | exact _x24 | exact _x26
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x32 | exact _x36 | exact _x39 | exact _x41
theorem c1157 (_x22 : ¬ p true 0 1) (_x23 : ¬ p true 0 2) (_x24 : ¬ p true 0 3) (_x25 : ¬ p true 0 4) (_x36 : ¬ p true 2 6) (_x39 : ¬ p true 3 6) (_x41 : ¬ p true 4 6) (_x42 : ¬ p true 5 6) : False := by
  apply h.fail true 0 6 5 1 1 2 3 4 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x22 | exact _x23 | exact _x24 | exact _x25
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x36 | exact _x39 | exact _x41 | exact _x42
theorem c1158 (_x22 : ¬ p true 0 1) (_x23 : ¬ p true 0 2) (_x24 : ¬ p true 0 3) (_x25 : ¬ p true 0 4) (_x32 : ¬ p true 1 6) (_x39 : ¬ p true 3 6) (_x41 : ¬ p true 4 6) (_x42 : ¬ p true 5 6) : False := by
  apply h.fail true 0 6 5 2 1 2 3 4 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x22 | exact _x23 | exact _x24 | exact _x25
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x32 | exact _x39 | exact _x41 | exact _x42
theorem c1159 (_x22 : ¬ p true 0 1) (_x23 : ¬ p true 0 2) (_x24 : ¬ p true 0 3) (_x25 : ¬ p true 0 4) (_x32 : ¬ p true 1 6) (_x36 : ¬ p true 2 6) (_x41 : ¬ p true 4 6) (_x42 : ¬ p true 5 6) : False := by
  apply h.fail true 0 6 5 3 1 2 3 4 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x22 | exact _x23 | exact _x24 | exact _x25
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x32 | exact _x36 | exact _x41 | exact _x42
theorem c1160 (_x22 : ¬ p true 0 1) (_x23 : ¬ p true 0 2) (_x24 : ¬ p true 0 3) (_x25 : ¬ p true 0 4) (_x32 : ¬ p true 1 6) (_x36 : ¬ p true 2 6) (_x39 : ¬ p true 3 6) (_x42 : ¬ p true 5 6) : False := by
  apply h.fail true 0 6 5 4 1 2 3 4 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x22 | exact _x23 | exact _x24 | exact _x25
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x32 | exact _x36 | exact _x39 | exact _x42
theorem c1161 (_x22 : ¬ p true 0 1) (_x23 : ¬ p true 0 2) (_x24 : ¬ p true 0 3) (_x25 : ¬ p true 0 4) (_x32 : ¬ p true 1 6) (_x36 : ¬ p true 2 6) (_x39 : ¬ p true 3 6) (_x41 : ¬ p true 4 6) : False := by
  apply h.fail true 0 6 5 5 1 2 3 4 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x22 | exact _x23 | exact _x24 | exact _x25
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x32 | exact _x36 | exact _x39 | exact _x41
theorem c1162 (_x8 : ¬ p false 1 3) (_x9 : ¬ p false 1 4) (_x10 : ¬ p false 1 5) (_x11 : ¬ p false 1 6) (_x12 : ¬ p false 2 3) (_x13 : ¬ p false 2 4) (_x14 : ¬ p false 2 5) (_x15 : ¬ p false 2 6) : False := by
  apply h.fail false 1 2 0 0 0 3 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x8 | exact _x9 | exact _x10 | exact _x11
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x12 | exact _x13 | exact _x14 | exact _x15
theorem c1163 (_x8 : ¬ p false 1 3) (_x9 : ¬ p false 1 4) (_x10 : ¬ p false 1 5) (_x11 : ¬ p false 1 6) (_x2 : ¬ p false 0 2) (_x13 : ¬ p false 2 4) (_x14 : ¬ p false 2 5) (_x15 : ¬ p false 2 6) : False := by
  apply h.fail false 1 2 0 3 0 3 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x8 | exact _x9 | exact _x10 | exact _x11
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x2 | exact _x13 | exact _x14 | exact _x15
theorem c1164 (_x8 : ¬ p false 1 3) (_x9 : ¬ p false 1 4) (_x10 : ¬ p false 1 5) (_x11 : ¬ p false 1 6) (_x2 : ¬ p false 0 2) (_x12 : ¬ p false 2 3) (_x14 : ¬ p false 2 5) (_x15 : ¬ p false 2 6) : False := by
  apply h.fail false 1 2 0 4 0 3 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x8 | exact _x9 | exact _x10 | exact _x11
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x2 | exact _x12 | exact _x14 | exact _x15
theorem c1165 (_x8 : ¬ p false 1 3) (_x9 : ¬ p false 1 4) (_x10 : ¬ p false 1 5) (_x11 : ¬ p false 1 6) (_x2 : ¬ p false 0 2) (_x12 : ¬ p false 2 3) (_x13 : ¬ p false 2 4) (_x15 : ¬ p false 2 6) : False := by
  apply h.fail false 1 2 0 5 0 3 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x8 | exact _x9 | exact _x10 | exact _x11
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x2 | exact _x12 | exact _x13 | exact _x15
theorem c1166 (_x8 : ¬ p false 1 3) (_x9 : ¬ p false 1 4) (_x10 : ¬ p false 1 5) (_x11 : ¬ p false 1 6) (_x2 : ¬ p false 0 2) (_x12 : ¬ p false 2 3) (_x13 : ¬ p false 2 4) (_x14 : ¬ p false 2 5) : False := by
  apply h.fail false 1 2 0 6 0 3 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x8 | exact _x9 | exact _x10 | exact _x11
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x2 | exact _x12 | exact _x13 | exact _x14
theorem c1167 (_x1 : ¬ p false 0 1) (_x9 : ¬ p false 1 4) (_x10 : ¬ p false 1 5) (_x11 : ¬ p false 1 6) (_x12 : ¬ p false 2 3) (_x13 : ¬ p false 2 4) (_x14 : ¬ p false 2 5) (_x15 : ¬ p false 2 6) : False := by
  apply h.fail false 1 2 3 0 0 3 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x1 | exact _x9 | exact _x10 | exact _x11
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x12 | exact _x13 | exact _x14 | exact _x15
theorem c1168 (_x1 : ¬ p false 0 1) (_x9 : ¬ p false 1 4) (_x10 : ¬ p false 1 5) (_x11 : ¬ p false 1 6) (_x2 : ¬ p false 0 2) (_x13 : ¬ p false 2 4) (_x14 : ¬ p false 2 5) (_x15 : ¬ p false 2 6) : False := by
  apply h.fail false 1 2 3 3 0 3 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x1 | exact _x9 | exact _x10 | exact _x11
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x2 | exact _x13 | exact _x14 | exact _x15
theorem c1169 (_x1 : ¬ p false 0 1) (_x9 : ¬ p false 1 4) (_x10 : ¬ p false 1 5) (_x11 : ¬ p false 1 6) (_x2 : ¬ p false 0 2) (_x12 : ¬ p false 2 3) (_x14 : ¬ p false 2 5) (_x15 : ¬ p false 2 6) : False := by
  apply h.fail false 1 2 3 4 0 3 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x1 | exact _x9 | exact _x10 | exact _x11
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x2 | exact _x12 | exact _x14 | exact _x15
theorem c1170 (_x1 : ¬ p false 0 1) (_x9 : ¬ p false 1 4) (_x10 : ¬ p false 1 5) (_x11 : ¬ p false 1 6) (_x2 : ¬ p false 0 2) (_x12 : ¬ p false 2 3) (_x13 : ¬ p false 2 4) (_x15 : ¬ p false 2 6) : False := by
  apply h.fail false 1 2 3 5 0 3 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x1 | exact _x9 | exact _x10 | exact _x11
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x2 | exact _x12 | exact _x13 | exact _x15
theorem c1171 (_x1 : ¬ p false 0 1) (_x9 : ¬ p false 1 4) (_x10 : ¬ p false 1 5) (_x11 : ¬ p false 1 6) (_x2 : ¬ p false 0 2) (_x12 : ¬ p false 2 3) (_x13 : ¬ p false 2 4) (_x14 : ¬ p false 2 5) : False := by
  apply h.fail false 1 2 3 6 0 3 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x1 | exact _x9 | exact _x10 | exact _x11
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x2 | exact _x12 | exact _x13 | exact _x14
theorem c1172 (_x1 : ¬ p false 0 1) (_x8 : ¬ p false 1 3) (_x10 : ¬ p false 1 5) (_x11 : ¬ p false 1 6) (_x12 : ¬ p false 2 3) (_x13 : ¬ p false 2 4) (_x14 : ¬ p false 2 5) (_x15 : ¬ p false 2 6) : False := by
  apply h.fail false 1 2 4 0 0 3 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x1 | exact _x8 | exact _x10 | exact _x11
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x12 | exact _x13 | exact _x14 | exact _x15
theorem c1173 (_x1 : ¬ p false 0 1) (_x8 : ¬ p false 1 3) (_x10 : ¬ p false 1 5) (_x11 : ¬ p false 1 6) (_x2 : ¬ p false 0 2) (_x13 : ¬ p false 2 4) (_x14 : ¬ p false 2 5) (_x15 : ¬ p false 2 6) : False := by
  apply h.fail false 1 2 4 3 0 3 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x1 | exact _x8 | exact _x10 | exact _x11
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x2 | exact _x13 | exact _x14 | exact _x15
theorem c1174 (_x1 : ¬ p false 0 1) (_x8 : ¬ p false 1 3) (_x10 : ¬ p false 1 5) (_x11 : ¬ p false 1 6) (_x2 : ¬ p false 0 2) (_x12 : ¬ p false 2 3) (_x14 : ¬ p false 2 5) (_x15 : ¬ p false 2 6) : False := by
  apply h.fail false 1 2 4 4 0 3 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x1 | exact _x8 | exact _x10 | exact _x11
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x2 | exact _x12 | exact _x14 | exact _x15
theorem c1175 (_x1 : ¬ p false 0 1) (_x8 : ¬ p false 1 3) (_x10 : ¬ p false 1 5) (_x11 : ¬ p false 1 6) (_x2 : ¬ p false 0 2) (_x12 : ¬ p false 2 3) (_x13 : ¬ p false 2 4) (_x15 : ¬ p false 2 6) : False := by
  apply h.fail false 1 2 4 5 0 3 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x1 | exact _x8 | exact _x10 | exact _x11
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x2 | exact _x12 | exact _x13 | exact _x15
theorem c1176 (_x1 : ¬ p false 0 1) (_x8 : ¬ p false 1 3) (_x10 : ¬ p false 1 5) (_x11 : ¬ p false 1 6) (_x2 : ¬ p false 0 2) (_x12 : ¬ p false 2 3) (_x13 : ¬ p false 2 4) (_x14 : ¬ p false 2 5) : False := by
  apply h.fail false 1 2 4 6 0 3 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x1 | exact _x8 | exact _x10 | exact _x11
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x2 | exact _x12 | exact _x13 | exact _x14
theorem c1177 (_x1 : ¬ p false 0 1) (_x8 : ¬ p false 1 3) (_x9 : ¬ p false 1 4) (_x11 : ¬ p false 1 6) (_x12 : ¬ p false 2 3) (_x13 : ¬ p false 2 4) (_x14 : ¬ p false 2 5) (_x15 : ¬ p false 2 6) : False := by
  apply h.fail false 1 2 5 0 0 3 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x1 | exact _x8 | exact _x9 | exact _x11
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x12 | exact _x13 | exact _x14 | exact _x15
theorem c1178 (_x1 : ¬ p false 0 1) (_x8 : ¬ p false 1 3) (_x9 : ¬ p false 1 4) (_x11 : ¬ p false 1 6) (_x2 : ¬ p false 0 2) (_x13 : ¬ p false 2 4) (_x14 : ¬ p false 2 5) (_x15 : ¬ p false 2 6) : False := by
  apply h.fail false 1 2 5 3 0 3 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x1 | exact _x8 | exact _x9 | exact _x11
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x2 | exact _x13 | exact _x14 | exact _x15
theorem c1179 (_x1 : ¬ p false 0 1) (_x8 : ¬ p false 1 3) (_x9 : ¬ p false 1 4) (_x11 : ¬ p false 1 6) (_x2 : ¬ p false 0 2) (_x12 : ¬ p false 2 3) (_x14 : ¬ p false 2 5) (_x15 : ¬ p false 2 6) : False := by
  apply h.fail false 1 2 5 4 0 3 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x1 | exact _x8 | exact _x9 | exact _x11
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x2 | exact _x12 | exact _x14 | exact _x15
theorem c1180 (_x1 : ¬ p false 0 1) (_x8 : ¬ p false 1 3) (_x9 : ¬ p false 1 4) (_x11 : ¬ p false 1 6) (_x2 : ¬ p false 0 2) (_x12 : ¬ p false 2 3) (_x13 : ¬ p false 2 4) (_x15 : ¬ p false 2 6) : False := by
  apply h.fail false 1 2 5 5 0 3 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x1 | exact _x8 | exact _x9 | exact _x11
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x2 | exact _x12 | exact _x13 | exact _x15
theorem c1181 (_x1 : ¬ p false 0 1) (_x8 : ¬ p false 1 3) (_x9 : ¬ p false 1 4) (_x11 : ¬ p false 1 6) (_x2 : ¬ p false 0 2) (_x12 : ¬ p false 2 3) (_x13 : ¬ p false 2 4) (_x14 : ¬ p false 2 5) : False := by
  apply h.fail false 1 2 5 6 0 3 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x1 | exact _x8 | exact _x9 | exact _x11
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x2 | exact _x12 | exact _x13 | exact _x14
theorem c1182 (_x1 : ¬ p false 0 1) (_x8 : ¬ p false 1 3) (_x9 : ¬ p false 1 4) (_x10 : ¬ p false 1 5) (_x12 : ¬ p false 2 3) (_x13 : ¬ p false 2 4) (_x14 : ¬ p false 2 5) (_x15 : ¬ p false 2 6) : False := by
  apply h.fail false 1 2 6 0 0 3 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x1 | exact _x8 | exact _x9 | exact _x10
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x12 | exact _x13 | exact _x14 | exact _x15
theorem c1183 (_x1 : ¬ p false 0 1) (_x8 : ¬ p false 1 3) (_x9 : ¬ p false 1 4) (_x10 : ¬ p false 1 5) (_x2 : ¬ p false 0 2) (_x13 : ¬ p false 2 4) (_x14 : ¬ p false 2 5) (_x15 : ¬ p false 2 6) : False := by
  apply h.fail false 1 2 6 3 0 3 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x1 | exact _x8 | exact _x9 | exact _x10
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x2 | exact _x13 | exact _x14 | exact _x15
theorem c1184 (_x1 : ¬ p false 0 1) (_x8 : ¬ p false 1 3) (_x9 : ¬ p false 1 4) (_x10 : ¬ p false 1 5) (_x2 : ¬ p false 0 2) (_x12 : ¬ p false 2 3) (_x14 : ¬ p false 2 5) (_x15 : ¬ p false 2 6) : False := by
  apply h.fail false 1 2 6 4 0 3 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x1 | exact _x8 | exact _x9 | exact _x10
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x2 | exact _x12 | exact _x14 | exact _x15
theorem c1185 (_x1 : ¬ p false 0 1) (_x8 : ¬ p false 1 3) (_x9 : ¬ p false 1 4) (_x10 : ¬ p false 1 5) (_x2 : ¬ p false 0 2) (_x12 : ¬ p false 2 3) (_x13 : ¬ p false 2 4) (_x15 : ¬ p false 2 6) : False := by
  apply h.fail false 1 2 6 5 0 3 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x1 | exact _x8 | exact _x9 | exact _x10
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x2 | exact _x12 | exact _x13 | exact _x15
theorem c1186 (_x1 : ¬ p false 0 1) (_x8 : ¬ p false 1 3) (_x9 : ¬ p false 1 4) (_x10 : ¬ p false 1 5) (_x2 : ¬ p false 0 2) (_x12 : ¬ p false 2 3) (_x13 : ¬ p false 2 4) (_x14 : ¬ p false 2 5) : False := by
  apply h.fail false 1 2 6 6 0 3 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x1 | exact _x8 | exact _x9 | exact _x10
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x2 | exact _x12 | exact _x13 | exact _x14
theorem c1187 (_x29 : ¬ p true 1 3) (_x30 : ¬ p true 1 4) (_x31 : ¬ p true 1 5) (_x32 : ¬ p true 1 6) (_x33 : ¬ p true 2 3) (_x34 : ¬ p true 2 4) (_x35 : ¬ p true 2 5) (_x36 : ¬ p true 2 6) : False := by
  apply h.fail true 1 2 0 0 0 3 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x29 | exact _x30 | exact _x31 | exact _x32
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x33 | exact _x34 | exact _x35 | exact _x36
theorem c1188 (_x29 : ¬ p true 1 3) (_x30 : ¬ p true 1 4) (_x31 : ¬ p true 1 5) (_x32 : ¬ p true 1 6) (_x23 : ¬ p true 0 2) (_x34 : ¬ p true 2 4) (_x35 : ¬ p true 2 5) (_x36 : ¬ p true 2 6) : False := by
  apply h.fail true 1 2 0 3 0 3 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x29 | exact _x30 | exact _x31 | exact _x32
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x23 | exact _x34 | exact _x35 | exact _x36
theorem c1189 (_x29 : ¬ p true 1 3) (_x30 : ¬ p true 1 4) (_x31 : ¬ p true 1 5) (_x32 : ¬ p true 1 6) (_x23 : ¬ p true 0 2) (_x33 : ¬ p true 2 3) (_x35 : ¬ p true 2 5) (_x36 : ¬ p true 2 6) : False := by
  apply h.fail true 1 2 0 4 0 3 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x29 | exact _x30 | exact _x31 | exact _x32
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x23 | exact _x33 | exact _x35 | exact _x36
theorem c1190 (_x29 : ¬ p true 1 3) (_x30 : ¬ p true 1 4) (_x31 : ¬ p true 1 5) (_x32 : ¬ p true 1 6) (_x23 : ¬ p true 0 2) (_x33 : ¬ p true 2 3) (_x34 : ¬ p true 2 4) (_x36 : ¬ p true 2 6) : False := by
  apply h.fail true 1 2 0 5 0 3 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x29 | exact _x30 | exact _x31 | exact _x32
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x23 | exact _x33 | exact _x34 | exact _x36
theorem c1191 (_x29 : ¬ p true 1 3) (_x30 : ¬ p true 1 4) (_x31 : ¬ p true 1 5) (_x32 : ¬ p true 1 6) (_x23 : ¬ p true 0 2) (_x33 : ¬ p true 2 3) (_x34 : ¬ p true 2 4) (_x35 : ¬ p true 2 5) : False := by
  apply h.fail true 1 2 0 6 0 3 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x29 | exact _x30 | exact _x31 | exact _x32
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x23 | exact _x33 | exact _x34 | exact _x35
theorem c1192 (_x22 : ¬ p true 0 1) (_x30 : ¬ p true 1 4) (_x31 : ¬ p true 1 5) (_x32 : ¬ p true 1 6) (_x33 : ¬ p true 2 3) (_x34 : ¬ p true 2 4) (_x35 : ¬ p true 2 5) (_x36 : ¬ p true 2 6) : False := by
  apply h.fail true 1 2 3 0 0 3 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x22 | exact _x30 | exact _x31 | exact _x32
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x33 | exact _x34 | exact _x35 | exact _x36
theorem c1193 (_x22 : ¬ p true 0 1) (_x30 : ¬ p true 1 4) (_x31 : ¬ p true 1 5) (_x32 : ¬ p true 1 6) (_x23 : ¬ p true 0 2) (_x34 : ¬ p true 2 4) (_x35 : ¬ p true 2 5) (_x36 : ¬ p true 2 6) : False := by
  apply h.fail true 1 2 3 3 0 3 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x22 | exact _x30 | exact _x31 | exact _x32
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x23 | exact _x34 | exact _x35 | exact _x36
theorem c1194 (_x22 : ¬ p true 0 1) (_x30 : ¬ p true 1 4) (_x31 : ¬ p true 1 5) (_x32 : ¬ p true 1 6) (_x23 : ¬ p true 0 2) (_x33 : ¬ p true 2 3) (_x35 : ¬ p true 2 5) (_x36 : ¬ p true 2 6) : False := by
  apply h.fail true 1 2 3 4 0 3 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x22 | exact _x30 | exact _x31 | exact _x32
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x23 | exact _x33 | exact _x35 | exact _x36
theorem c1195 (_x22 : ¬ p true 0 1) (_x30 : ¬ p true 1 4) (_x31 : ¬ p true 1 5) (_x32 : ¬ p true 1 6) (_x23 : ¬ p true 0 2) (_x33 : ¬ p true 2 3) (_x34 : ¬ p true 2 4) (_x36 : ¬ p true 2 6) : False := by
  apply h.fail true 1 2 3 5 0 3 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x22 | exact _x30 | exact _x31 | exact _x32
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x23 | exact _x33 | exact _x34 | exact _x36
theorem c1196 (_x22 : ¬ p true 0 1) (_x30 : ¬ p true 1 4) (_x31 : ¬ p true 1 5) (_x32 : ¬ p true 1 6) (_x23 : ¬ p true 0 2) (_x33 : ¬ p true 2 3) (_x34 : ¬ p true 2 4) (_x35 : ¬ p true 2 5) : False := by
  apply h.fail true 1 2 3 6 0 3 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x22 | exact _x30 | exact _x31 | exact _x32
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x23 | exact _x33 | exact _x34 | exact _x35
theorem c1197 (_x22 : ¬ p true 0 1) (_x29 : ¬ p true 1 3) (_x31 : ¬ p true 1 5) (_x32 : ¬ p true 1 6) (_x33 : ¬ p true 2 3) (_x34 : ¬ p true 2 4) (_x35 : ¬ p true 2 5) (_x36 : ¬ p true 2 6) : False := by
  apply h.fail true 1 2 4 0 0 3 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x22 | exact _x29 | exact _x31 | exact _x32
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x33 | exact _x34 | exact _x35 | exact _x36
theorem c1198 (_x22 : ¬ p true 0 1) (_x29 : ¬ p true 1 3) (_x31 : ¬ p true 1 5) (_x32 : ¬ p true 1 6) (_x23 : ¬ p true 0 2) (_x34 : ¬ p true 2 4) (_x35 : ¬ p true 2 5) (_x36 : ¬ p true 2 6) : False := by
  apply h.fail true 1 2 4 3 0 3 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x22 | exact _x29 | exact _x31 | exact _x32
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x23 | exact _x34 | exact _x35 | exact _x36
theorem c1199 (_x22 : ¬ p true 0 1) (_x29 : ¬ p true 1 3) (_x31 : ¬ p true 1 5) (_x32 : ¬ p true 1 6) (_x23 : ¬ p true 0 2) (_x33 : ¬ p true 2 3) (_x35 : ¬ p true 2 5) (_x36 : ¬ p true 2 6) : False := by
  apply h.fail true 1 2 4 4 0 3 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x22 | exact _x29 | exact _x31 | exact _x32
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x23 | exact _x33 | exact _x35 | exact _x36
theorem c1200 (_x22 : ¬ p true 0 1) (_x29 : ¬ p true 1 3) (_x31 : ¬ p true 1 5) (_x32 : ¬ p true 1 6) (_x23 : ¬ p true 0 2) (_x33 : ¬ p true 2 3) (_x34 : ¬ p true 2 4) (_x36 : ¬ p true 2 6) : False := by
  apply h.fail true 1 2 4 5 0 3 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x22 | exact _x29 | exact _x31 | exact _x32
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x23 | exact _x33 | exact _x34 | exact _x36
end A5.SevenCert
