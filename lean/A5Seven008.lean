import A5Seven007
namespace A5.SevenCert
variable {p : Coloring} (h : Bad p)
include h
theorem c1601 (_x23 : ¬ p true 0 2) (_x28 : ¬ p true 1 2) (_x34 : ¬ p true 2 4) (_x35 : ¬ p true 2 5) (_x27 : ¬ p true 0 6) (_x32 : ¬ p true 1 6) (_x39 : ¬ p true 3 6) (_x41 : ¬ p true 4 6) : False := by
  apply h.fail true 2 6 3 5 0 1 3 4 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x23 | exact _x28 | exact _x34 | exact _x35
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x27 | exact _x32 | exact _x39 | exact _x41
theorem c1602 (_x23 : ¬ p true 0 2) (_x28 : ¬ p true 1 2) (_x33 : ¬ p true 2 3) (_x35 : ¬ p true 2 5) (_x32 : ¬ p true 1 6) (_x39 : ¬ p true 3 6) (_x41 : ¬ p true 4 6) (_x42 : ¬ p true 5 6) : False := by
  apply h.fail true 2 6 4 0 0 1 3 4 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x23 | exact _x28 | exact _x33 | exact _x35
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x32 | exact _x39 | exact _x41 | exact _x42
theorem c1603 (_x23 : ¬ p true 0 2) (_x28 : ¬ p true 1 2) (_x33 : ¬ p true 2 3) (_x35 : ¬ p true 2 5) (_x27 : ¬ p true 0 6) (_x39 : ¬ p true 3 6) (_x41 : ¬ p true 4 6) (_x42 : ¬ p true 5 6) : False := by
  apply h.fail true 2 6 4 1 0 1 3 4 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x23 | exact _x28 | exact _x33 | exact _x35
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x27 | exact _x39 | exact _x41 | exact _x42
theorem c1604 (_x23 : ¬ p true 0 2) (_x28 : ¬ p true 1 2) (_x33 : ¬ p true 2 3) (_x35 : ¬ p true 2 5) (_x27 : ¬ p true 0 6) (_x32 : ¬ p true 1 6) (_x41 : ¬ p true 4 6) (_x42 : ¬ p true 5 6) : False := by
  apply h.fail true 2 6 4 3 0 1 3 4 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x23 | exact _x28 | exact _x33 | exact _x35
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x27 | exact _x32 | exact _x41 | exact _x42
theorem c1605 (_x23 : ¬ p true 0 2) (_x28 : ¬ p true 1 2) (_x33 : ¬ p true 2 3) (_x35 : ¬ p true 2 5) (_x27 : ¬ p true 0 6) (_x32 : ¬ p true 1 6) (_x39 : ¬ p true 3 6) (_x42 : ¬ p true 5 6) : False := by
  apply h.fail true 2 6 4 4 0 1 3 4 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x23 | exact _x28 | exact _x33 | exact _x35
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x27 | exact _x32 | exact _x39 | exact _x42
theorem c1606 (_x23 : ¬ p true 0 2) (_x28 : ¬ p true 1 2) (_x33 : ¬ p true 2 3) (_x35 : ¬ p true 2 5) (_x27 : ¬ p true 0 6) (_x32 : ¬ p true 1 6) (_x39 : ¬ p true 3 6) (_x41 : ¬ p true 4 6) : False := by
  apply h.fail true 2 6 4 5 0 1 3 4 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x23 | exact _x28 | exact _x33 | exact _x35
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x27 | exact _x32 | exact _x39 | exact _x41
theorem c1607 (_x23 : ¬ p true 0 2) (_x28 : ¬ p true 1 2) (_x33 : ¬ p true 2 3) (_x34 : ¬ p true 2 4) (_x32 : ¬ p true 1 6) (_x39 : ¬ p true 3 6) (_x41 : ¬ p true 4 6) (_x42 : ¬ p true 5 6) : False := by
  apply h.fail true 2 6 5 0 0 1 3 4 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x23 | exact _x28 | exact _x33 | exact _x34
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x32 | exact _x39 | exact _x41 | exact _x42
theorem c1608 (_x23 : ¬ p true 0 2) (_x28 : ¬ p true 1 2) (_x33 : ¬ p true 2 3) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x39 : ¬ p true 3 6) (_x41 : ¬ p true 4 6) (_x42 : ¬ p true 5 6) : False := by
  apply h.fail true 2 6 5 1 0 1 3 4 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x23 | exact _x28 | exact _x33 | exact _x34
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x27 | exact _x39 | exact _x41 | exact _x42
theorem c1609 (_x23 : ¬ p true 0 2) (_x28 : ¬ p true 1 2) (_x33 : ¬ p true 2 3) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x32 : ¬ p true 1 6) (_x41 : ¬ p true 4 6) (_x42 : ¬ p true 5 6) : False := by
  apply h.fail true 2 6 5 3 0 1 3 4 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x23 | exact _x28 | exact _x33 | exact _x34
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x27 | exact _x32 | exact _x41 | exact _x42
theorem c1610 (_x23 : ¬ p true 0 2) (_x28 : ¬ p true 1 2) (_x33 : ¬ p true 2 3) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x32 : ¬ p true 1 6) (_x39 : ¬ p true 3 6) (_x42 : ¬ p true 5 6) : False := by
  apply h.fail true 2 6 5 4 0 1 3 4 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x23 | exact _x28 | exact _x33 | exact _x34
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x27 | exact _x32 | exact _x39 | exact _x42
theorem c1611 (_x23 : ¬ p true 0 2) (_x28 : ¬ p true 1 2) (_x33 : ¬ p true 2 3) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x32 : ¬ p true 1 6) (_x39 : ¬ p true 3 6) (_x41 : ¬ p true 4 6) : False := by
  apply h.fail true 2 6 5 5 0 1 3 4 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x23 | exact _x28 | exact _x33 | exact _x34
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x27 | exact _x32 | exact _x39 | exact _x41
theorem c1612 (_x8 : ¬ p false 1 3) (_x12 : ¬ p false 2 3) (_x17 : ¬ p false 3 5) (_x18 : ¬ p false 3 6) (_x9 : ¬ p false 1 4) (_x13 : ¬ p false 2 4) (_x19 : ¬ p false 4 5) (_x20 : ¬ p false 4 6) : False := by
  apply h.fail false 3 4 0 0 0 1 2 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x8 | exact _x12 | exact _x17 | exact _x18
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x9 | exact _x13 | exact _x19 | exact _x20
theorem c1613 (_x8 : ¬ p false 1 3) (_x12 : ¬ p false 2 3) (_x17 : ¬ p false 3 5) (_x18 : ¬ p false 3 6) (_x4 : ¬ p false 0 4) (_x13 : ¬ p false 2 4) (_x19 : ¬ p false 4 5) (_x20 : ¬ p false 4 6) : False := by
  apply h.fail false 3 4 0 1 0 1 2 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x8 | exact _x12 | exact _x17 | exact _x18
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x4 | exact _x13 | exact _x19 | exact _x20
theorem c1614 (_x8 : ¬ p false 1 3) (_x12 : ¬ p false 2 3) (_x17 : ¬ p false 3 5) (_x18 : ¬ p false 3 6) (_x4 : ¬ p false 0 4) (_x9 : ¬ p false 1 4) (_x19 : ¬ p false 4 5) (_x20 : ¬ p false 4 6) : False := by
  apply h.fail false 3 4 0 2 0 1 2 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x8 | exact _x12 | exact _x17 | exact _x18
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x4 | exact _x9 | exact _x19 | exact _x20
theorem c1615 (_x8 : ¬ p false 1 3) (_x12 : ¬ p false 2 3) (_x17 : ¬ p false 3 5) (_x18 : ¬ p false 3 6) (_x4 : ¬ p false 0 4) (_x9 : ¬ p false 1 4) (_x13 : ¬ p false 2 4) (_x20 : ¬ p false 4 6) : False := by
  apply h.fail false 3 4 0 5 0 1 2 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x8 | exact _x12 | exact _x17 | exact _x18
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x4 | exact _x9 | exact _x13 | exact _x20
theorem c1616 (_x8 : ¬ p false 1 3) (_x12 : ¬ p false 2 3) (_x17 : ¬ p false 3 5) (_x18 : ¬ p false 3 6) (_x4 : ¬ p false 0 4) (_x9 : ¬ p false 1 4) (_x13 : ¬ p false 2 4) (_x19 : ¬ p false 4 5) : False := by
  apply h.fail false 3 4 0 6 0 1 2 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x8 | exact _x12 | exact _x17 | exact _x18
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x4 | exact _x9 | exact _x13 | exact _x19
theorem c1617 (_x3 : ¬ p false 0 3) (_x12 : ¬ p false 2 3) (_x17 : ¬ p false 3 5) (_x18 : ¬ p false 3 6) (_x9 : ¬ p false 1 4) (_x13 : ¬ p false 2 4) (_x19 : ¬ p false 4 5) (_x20 : ¬ p false 4 6) : False := by
  apply h.fail false 3 4 1 0 0 1 2 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x3 | exact _x12 | exact _x17 | exact _x18
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x9 | exact _x13 | exact _x19 | exact _x20
theorem c1618 (_x3 : ¬ p false 0 3) (_x12 : ¬ p false 2 3) (_x17 : ¬ p false 3 5) (_x18 : ¬ p false 3 6) (_x4 : ¬ p false 0 4) (_x13 : ¬ p false 2 4) (_x19 : ¬ p false 4 5) (_x20 : ¬ p false 4 6) : False := by
  apply h.fail false 3 4 1 1 0 1 2 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x3 | exact _x12 | exact _x17 | exact _x18
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x4 | exact _x13 | exact _x19 | exact _x20
theorem c1619 (_x3 : ¬ p false 0 3) (_x12 : ¬ p false 2 3) (_x17 : ¬ p false 3 5) (_x18 : ¬ p false 3 6) (_x4 : ¬ p false 0 4) (_x9 : ¬ p false 1 4) (_x19 : ¬ p false 4 5) (_x20 : ¬ p false 4 6) : False := by
  apply h.fail false 3 4 1 2 0 1 2 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x3 | exact _x12 | exact _x17 | exact _x18
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x4 | exact _x9 | exact _x19 | exact _x20
theorem c1620 (_x3 : ¬ p false 0 3) (_x12 : ¬ p false 2 3) (_x17 : ¬ p false 3 5) (_x18 : ¬ p false 3 6) (_x4 : ¬ p false 0 4) (_x9 : ¬ p false 1 4) (_x13 : ¬ p false 2 4) (_x20 : ¬ p false 4 6) : False := by
  apply h.fail false 3 4 1 5 0 1 2 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x3 | exact _x12 | exact _x17 | exact _x18
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x4 | exact _x9 | exact _x13 | exact _x20
theorem c1621 (_x3 : ¬ p false 0 3) (_x12 : ¬ p false 2 3) (_x17 : ¬ p false 3 5) (_x18 : ¬ p false 3 6) (_x4 : ¬ p false 0 4) (_x9 : ¬ p false 1 4) (_x13 : ¬ p false 2 4) (_x19 : ¬ p false 4 5) : False := by
  apply h.fail false 3 4 1 6 0 1 2 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x3 | exact _x12 | exact _x17 | exact _x18
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x4 | exact _x9 | exact _x13 | exact _x19
theorem c1622 (_x3 : ¬ p false 0 3) (_x8 : ¬ p false 1 3) (_x17 : ¬ p false 3 5) (_x18 : ¬ p false 3 6) (_x9 : ¬ p false 1 4) (_x13 : ¬ p false 2 4) (_x19 : ¬ p false 4 5) (_x20 : ¬ p false 4 6) : False := by
  apply h.fail false 3 4 2 0 0 1 2 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x3 | exact _x8 | exact _x17 | exact _x18
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x9 | exact _x13 | exact _x19 | exact _x20
theorem c1623 (_x3 : ¬ p false 0 3) (_x8 : ¬ p false 1 3) (_x17 : ¬ p false 3 5) (_x18 : ¬ p false 3 6) (_x4 : ¬ p false 0 4) (_x13 : ¬ p false 2 4) (_x19 : ¬ p false 4 5) (_x20 : ¬ p false 4 6) : False := by
  apply h.fail false 3 4 2 1 0 1 2 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x3 | exact _x8 | exact _x17 | exact _x18
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x4 | exact _x13 | exact _x19 | exact _x20
theorem c1624 (_x3 : ¬ p false 0 3) (_x8 : ¬ p false 1 3) (_x17 : ¬ p false 3 5) (_x18 : ¬ p false 3 6) (_x4 : ¬ p false 0 4) (_x9 : ¬ p false 1 4) (_x19 : ¬ p false 4 5) (_x20 : ¬ p false 4 6) : False := by
  apply h.fail false 3 4 2 2 0 1 2 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x3 | exact _x8 | exact _x17 | exact _x18
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x4 | exact _x9 | exact _x19 | exact _x20
theorem c1625 (_x3 : ¬ p false 0 3) (_x8 : ¬ p false 1 3) (_x17 : ¬ p false 3 5) (_x18 : ¬ p false 3 6) (_x4 : ¬ p false 0 4) (_x9 : ¬ p false 1 4) (_x13 : ¬ p false 2 4) (_x20 : ¬ p false 4 6) : False := by
  apply h.fail false 3 4 2 5 0 1 2 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x3 | exact _x8 | exact _x17 | exact _x18
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x4 | exact _x9 | exact _x13 | exact _x20
theorem c1626 (_x3 : ¬ p false 0 3) (_x8 : ¬ p false 1 3) (_x17 : ¬ p false 3 5) (_x18 : ¬ p false 3 6) (_x4 : ¬ p false 0 4) (_x9 : ¬ p false 1 4) (_x13 : ¬ p false 2 4) (_x19 : ¬ p false 4 5) : False := by
  apply h.fail false 3 4 2 6 0 1 2 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x3 | exact _x8 | exact _x17 | exact _x18
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x4 | exact _x9 | exact _x13 | exact _x19
theorem c1627 (_x3 : ¬ p false 0 3) (_x8 : ¬ p false 1 3) (_x12 : ¬ p false 2 3) (_x18 : ¬ p false 3 6) (_x9 : ¬ p false 1 4) (_x13 : ¬ p false 2 4) (_x19 : ¬ p false 4 5) (_x20 : ¬ p false 4 6) : False := by
  apply h.fail false 3 4 5 0 0 1 2 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x3 | exact _x8 | exact _x12 | exact _x18
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x9 | exact _x13 | exact _x19 | exact _x20
theorem c1628 (_x3 : ¬ p false 0 3) (_x8 : ¬ p false 1 3) (_x12 : ¬ p false 2 3) (_x18 : ¬ p false 3 6) (_x4 : ¬ p false 0 4) (_x13 : ¬ p false 2 4) (_x19 : ¬ p false 4 5) (_x20 : ¬ p false 4 6) : False := by
  apply h.fail false 3 4 5 1 0 1 2 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x3 | exact _x8 | exact _x12 | exact _x18
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x4 | exact _x13 | exact _x19 | exact _x20
theorem c1629 (_x3 : ¬ p false 0 3) (_x8 : ¬ p false 1 3) (_x12 : ¬ p false 2 3) (_x18 : ¬ p false 3 6) (_x4 : ¬ p false 0 4) (_x9 : ¬ p false 1 4) (_x19 : ¬ p false 4 5) (_x20 : ¬ p false 4 6) : False := by
  apply h.fail false 3 4 5 2 0 1 2 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x3 | exact _x8 | exact _x12 | exact _x18
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x4 | exact _x9 | exact _x19 | exact _x20
theorem c1630 (_x3 : ¬ p false 0 3) (_x8 : ¬ p false 1 3) (_x12 : ¬ p false 2 3) (_x18 : ¬ p false 3 6) (_x4 : ¬ p false 0 4) (_x9 : ¬ p false 1 4) (_x13 : ¬ p false 2 4) (_x20 : ¬ p false 4 6) : False := by
  apply h.fail false 3 4 5 5 0 1 2 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x3 | exact _x8 | exact _x12 | exact _x18
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x4 | exact _x9 | exact _x13 | exact _x20
theorem c1631 (_x3 : ¬ p false 0 3) (_x8 : ¬ p false 1 3) (_x12 : ¬ p false 2 3) (_x18 : ¬ p false 3 6) (_x4 : ¬ p false 0 4) (_x9 : ¬ p false 1 4) (_x13 : ¬ p false 2 4) (_x19 : ¬ p false 4 5) : False := by
  apply h.fail false 3 4 5 6 0 1 2 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x3 | exact _x8 | exact _x12 | exact _x18
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x4 | exact _x9 | exact _x13 | exact _x19
theorem c1632 (_x3 : ¬ p false 0 3) (_x8 : ¬ p false 1 3) (_x12 : ¬ p false 2 3) (_x17 : ¬ p false 3 5) (_x9 : ¬ p false 1 4) (_x13 : ¬ p false 2 4) (_x19 : ¬ p false 4 5) (_x20 : ¬ p false 4 6) : False := by
  apply h.fail false 3 4 6 0 0 1 2 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x3 | exact _x8 | exact _x12 | exact _x17
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x9 | exact _x13 | exact _x19 | exact _x20
theorem c1633 (_x3 : ¬ p false 0 3) (_x8 : ¬ p false 1 3) (_x12 : ¬ p false 2 3) (_x17 : ¬ p false 3 5) (_x4 : ¬ p false 0 4) (_x13 : ¬ p false 2 4) (_x19 : ¬ p false 4 5) (_x20 : ¬ p false 4 6) : False := by
  apply h.fail false 3 4 6 1 0 1 2 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x3 | exact _x8 | exact _x12 | exact _x17
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x4 | exact _x13 | exact _x19 | exact _x20
theorem c1634 (_x3 : ¬ p false 0 3) (_x8 : ¬ p false 1 3) (_x12 : ¬ p false 2 3) (_x17 : ¬ p false 3 5) (_x4 : ¬ p false 0 4) (_x9 : ¬ p false 1 4) (_x19 : ¬ p false 4 5) (_x20 : ¬ p false 4 6) : False := by
  apply h.fail false 3 4 6 2 0 1 2 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x3 | exact _x8 | exact _x12 | exact _x17
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x4 | exact _x9 | exact _x19 | exact _x20
theorem c1635 (_x3 : ¬ p false 0 3) (_x8 : ¬ p false 1 3) (_x12 : ¬ p false 2 3) (_x17 : ¬ p false 3 5) (_x4 : ¬ p false 0 4) (_x9 : ¬ p false 1 4) (_x13 : ¬ p false 2 4) (_x20 : ¬ p false 4 6) : False := by
  apply h.fail false 3 4 6 5 0 1 2 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x3 | exact _x8 | exact _x12 | exact _x17
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x4 | exact _x9 | exact _x13 | exact _x20
theorem c1636 (_x3 : ¬ p false 0 3) (_x8 : ¬ p false 1 3) (_x12 : ¬ p false 2 3) (_x17 : ¬ p false 3 5) (_x4 : ¬ p false 0 4) (_x9 : ¬ p false 1 4) (_x13 : ¬ p false 2 4) (_x19 : ¬ p false 4 5) : False := by
  apply h.fail false 3 4 6 6 0 1 2 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x3 | exact _x8 | exact _x12 | exact _x17
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x4 | exact _x9 | exact _x13 | exact _x19
theorem c1637 (_x29 : ¬ p true 1 3) (_x33 : ¬ p true 2 3) (_x38 : ¬ p true 3 5) (_x39 : ¬ p true 3 6) (_x30 : ¬ p true 1 4) (_x34 : ¬ p true 2 4) (_x40 : ¬ p true 4 5) (_x41 : ¬ p true 4 6) : False := by
  apply h.fail true 3 4 0 0 0 1 2 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x29 | exact _x33 | exact _x38 | exact _x39
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x30 | exact _x34 | exact _x40 | exact _x41
theorem c1638 (_x29 : ¬ p true 1 3) (_x33 : ¬ p true 2 3) (_x38 : ¬ p true 3 5) (_x39 : ¬ p true 3 6) (_x25 : ¬ p true 0 4) (_x34 : ¬ p true 2 4) (_x40 : ¬ p true 4 5) (_x41 : ¬ p true 4 6) : False := by
  apply h.fail true 3 4 0 1 0 1 2 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x29 | exact _x33 | exact _x38 | exact _x39
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x25 | exact _x34 | exact _x40 | exact _x41
theorem c1639 (_x29 : ¬ p true 1 3) (_x33 : ¬ p true 2 3) (_x38 : ¬ p true 3 5) (_x39 : ¬ p true 3 6) (_x25 : ¬ p true 0 4) (_x30 : ¬ p true 1 4) (_x40 : ¬ p true 4 5) (_x41 : ¬ p true 4 6) : False := by
  apply h.fail true 3 4 0 2 0 1 2 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x29 | exact _x33 | exact _x38 | exact _x39
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x25 | exact _x30 | exact _x40 | exact _x41
theorem c1640 (_x29 : ¬ p true 1 3) (_x33 : ¬ p true 2 3) (_x38 : ¬ p true 3 5) (_x39 : ¬ p true 3 6) (_x25 : ¬ p true 0 4) (_x30 : ¬ p true 1 4) (_x34 : ¬ p true 2 4) (_x41 : ¬ p true 4 6) : False := by
  apply h.fail true 3 4 0 5 0 1 2 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x29 | exact _x33 | exact _x38 | exact _x39
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x25 | exact _x30 | exact _x34 | exact _x41
theorem c1641 (_x29 : ¬ p true 1 3) (_x33 : ¬ p true 2 3) (_x38 : ¬ p true 3 5) (_x39 : ¬ p true 3 6) (_x25 : ¬ p true 0 4) (_x30 : ¬ p true 1 4) (_x34 : ¬ p true 2 4) (_x40 : ¬ p true 4 5) : False := by
  apply h.fail true 3 4 0 6 0 1 2 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x29 | exact _x33 | exact _x38 | exact _x39
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x25 | exact _x30 | exact _x34 | exact _x40
theorem c1642 (_x24 : ¬ p true 0 3) (_x33 : ¬ p true 2 3) (_x38 : ¬ p true 3 5) (_x39 : ¬ p true 3 6) (_x30 : ¬ p true 1 4) (_x34 : ¬ p true 2 4) (_x40 : ¬ p true 4 5) (_x41 : ¬ p true 4 6) : False := by
  apply h.fail true 3 4 1 0 0 1 2 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x24 | exact _x33 | exact _x38 | exact _x39
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x30 | exact _x34 | exact _x40 | exact _x41
theorem c1643 (_x24 : ¬ p true 0 3) (_x33 : ¬ p true 2 3) (_x38 : ¬ p true 3 5) (_x39 : ¬ p true 3 6) (_x25 : ¬ p true 0 4) (_x34 : ¬ p true 2 4) (_x40 : ¬ p true 4 5) (_x41 : ¬ p true 4 6) : False := by
  apply h.fail true 3 4 1 1 0 1 2 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x24 | exact _x33 | exact _x38 | exact _x39
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x25 | exact _x34 | exact _x40 | exact _x41
theorem c1644 (_x24 : ¬ p true 0 3) (_x33 : ¬ p true 2 3) (_x38 : ¬ p true 3 5) (_x39 : ¬ p true 3 6) (_x25 : ¬ p true 0 4) (_x30 : ¬ p true 1 4) (_x40 : ¬ p true 4 5) (_x41 : ¬ p true 4 6) : False := by
  apply h.fail true 3 4 1 2 0 1 2 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x24 | exact _x33 | exact _x38 | exact _x39
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x25 | exact _x30 | exact _x40 | exact _x41
theorem c1645 (_x24 : ¬ p true 0 3) (_x33 : ¬ p true 2 3) (_x38 : ¬ p true 3 5) (_x39 : ¬ p true 3 6) (_x25 : ¬ p true 0 4) (_x30 : ¬ p true 1 4) (_x34 : ¬ p true 2 4) (_x41 : ¬ p true 4 6) : False := by
  apply h.fail true 3 4 1 5 0 1 2 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x24 | exact _x33 | exact _x38 | exact _x39
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x25 | exact _x30 | exact _x34 | exact _x41
theorem c1646 (_x24 : ¬ p true 0 3) (_x33 : ¬ p true 2 3) (_x38 : ¬ p true 3 5) (_x39 : ¬ p true 3 6) (_x25 : ¬ p true 0 4) (_x30 : ¬ p true 1 4) (_x34 : ¬ p true 2 4) (_x40 : ¬ p true 4 5) : False := by
  apply h.fail true 3 4 1 6 0 1 2 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x24 | exact _x33 | exact _x38 | exact _x39
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x25 | exact _x30 | exact _x34 | exact _x40
theorem c1647 (_x24 : ¬ p true 0 3) (_x29 : ¬ p true 1 3) (_x38 : ¬ p true 3 5) (_x39 : ¬ p true 3 6) (_x30 : ¬ p true 1 4) (_x34 : ¬ p true 2 4) (_x40 : ¬ p true 4 5) (_x41 : ¬ p true 4 6) : False := by
  apply h.fail true 3 4 2 0 0 1 2 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x24 | exact _x29 | exact _x38 | exact _x39
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x30 | exact _x34 | exact _x40 | exact _x41
theorem c1648 (_x24 : ¬ p true 0 3) (_x29 : ¬ p true 1 3) (_x38 : ¬ p true 3 5) (_x39 : ¬ p true 3 6) (_x25 : ¬ p true 0 4) (_x34 : ¬ p true 2 4) (_x40 : ¬ p true 4 5) (_x41 : ¬ p true 4 6) : False := by
  apply h.fail true 3 4 2 1 0 1 2 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x24 | exact _x29 | exact _x38 | exact _x39
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x25 | exact _x34 | exact _x40 | exact _x41
theorem c1649 (_x24 : ¬ p true 0 3) (_x29 : ¬ p true 1 3) (_x38 : ¬ p true 3 5) (_x39 : ¬ p true 3 6) (_x25 : ¬ p true 0 4) (_x30 : ¬ p true 1 4) (_x40 : ¬ p true 4 5) (_x41 : ¬ p true 4 6) : False := by
  apply h.fail true 3 4 2 2 0 1 2 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x24 | exact _x29 | exact _x38 | exact _x39
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x25 | exact _x30 | exact _x40 | exact _x41
theorem c1650 (_x24 : ¬ p true 0 3) (_x29 : ¬ p true 1 3) (_x38 : ¬ p true 3 5) (_x39 : ¬ p true 3 6) (_x25 : ¬ p true 0 4) (_x30 : ¬ p true 1 4) (_x34 : ¬ p true 2 4) (_x41 : ¬ p true 4 6) : False := by
  apply h.fail true 3 4 2 5 0 1 2 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x24 | exact _x29 | exact _x38 | exact _x39
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x25 | exact _x30 | exact _x34 | exact _x41
theorem c1651 (_x24 : ¬ p true 0 3) (_x29 : ¬ p true 1 3) (_x38 : ¬ p true 3 5) (_x39 : ¬ p true 3 6) (_x25 : ¬ p true 0 4) (_x30 : ¬ p true 1 4) (_x34 : ¬ p true 2 4) (_x40 : ¬ p true 4 5) : False := by
  apply h.fail true 3 4 2 6 0 1 2 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x24 | exact _x29 | exact _x38 | exact _x39
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x25 | exact _x30 | exact _x34 | exact _x40
theorem c1652 (_x24 : ¬ p true 0 3) (_x29 : ¬ p true 1 3) (_x33 : ¬ p true 2 3) (_x39 : ¬ p true 3 6) (_x30 : ¬ p true 1 4) (_x34 : ¬ p true 2 4) (_x40 : ¬ p true 4 5) (_x41 : ¬ p true 4 6) : False := by
  apply h.fail true 3 4 5 0 0 1 2 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x24 | exact _x29 | exact _x33 | exact _x39
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x30 | exact _x34 | exact _x40 | exact _x41
theorem c1653 (_x24 : ¬ p true 0 3) (_x29 : ¬ p true 1 3) (_x33 : ¬ p true 2 3) (_x39 : ¬ p true 3 6) (_x25 : ¬ p true 0 4) (_x34 : ¬ p true 2 4) (_x40 : ¬ p true 4 5) (_x41 : ¬ p true 4 6) : False := by
  apply h.fail true 3 4 5 1 0 1 2 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x24 | exact _x29 | exact _x33 | exact _x39
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x25 | exact _x34 | exact _x40 | exact _x41
theorem c1654 (_x24 : ¬ p true 0 3) (_x29 : ¬ p true 1 3) (_x33 : ¬ p true 2 3) (_x39 : ¬ p true 3 6) (_x25 : ¬ p true 0 4) (_x30 : ¬ p true 1 4) (_x40 : ¬ p true 4 5) (_x41 : ¬ p true 4 6) : False := by
  apply h.fail true 3 4 5 2 0 1 2 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x24 | exact _x29 | exact _x33 | exact _x39
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x25 | exact _x30 | exact _x40 | exact _x41
theorem c1655 (_x24 : ¬ p true 0 3) (_x29 : ¬ p true 1 3) (_x33 : ¬ p true 2 3) (_x39 : ¬ p true 3 6) (_x25 : ¬ p true 0 4) (_x30 : ¬ p true 1 4) (_x34 : ¬ p true 2 4) (_x41 : ¬ p true 4 6) : False := by
  apply h.fail true 3 4 5 5 0 1 2 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x24 | exact _x29 | exact _x33 | exact _x39
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x25 | exact _x30 | exact _x34 | exact _x41
theorem c1656 (_x24 : ¬ p true 0 3) (_x29 : ¬ p true 1 3) (_x33 : ¬ p true 2 3) (_x39 : ¬ p true 3 6) (_x25 : ¬ p true 0 4) (_x30 : ¬ p true 1 4) (_x34 : ¬ p true 2 4) (_x40 : ¬ p true 4 5) : False := by
  apply h.fail true 3 4 5 6 0 1 2 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x24 | exact _x29 | exact _x33 | exact _x39
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x25 | exact _x30 | exact _x34 | exact _x40
theorem c1657 (_x24 : ¬ p true 0 3) (_x29 : ¬ p true 1 3) (_x33 : ¬ p true 2 3) (_x38 : ¬ p true 3 5) (_x30 : ¬ p true 1 4) (_x34 : ¬ p true 2 4) (_x40 : ¬ p true 4 5) (_x41 : ¬ p true 4 6) : False := by
  apply h.fail true 3 4 6 0 0 1 2 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x24 | exact _x29 | exact _x33 | exact _x38
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x30 | exact _x34 | exact _x40 | exact _x41
theorem c1658 (_x24 : ¬ p true 0 3) (_x29 : ¬ p true 1 3) (_x33 : ¬ p true 2 3) (_x38 : ¬ p true 3 5) (_x25 : ¬ p true 0 4) (_x34 : ¬ p true 2 4) (_x40 : ¬ p true 4 5) (_x41 : ¬ p true 4 6) : False := by
  apply h.fail true 3 4 6 1 0 1 2 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x24 | exact _x29 | exact _x33 | exact _x38
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x25 | exact _x34 | exact _x40 | exact _x41
theorem c1659 (_x24 : ¬ p true 0 3) (_x29 : ¬ p true 1 3) (_x33 : ¬ p true 2 3) (_x38 : ¬ p true 3 5) (_x25 : ¬ p true 0 4) (_x30 : ¬ p true 1 4) (_x40 : ¬ p true 4 5) (_x41 : ¬ p true 4 6) : False := by
  apply h.fail true 3 4 6 2 0 1 2 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x24 | exact _x29 | exact _x33 | exact _x38
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x25 | exact _x30 | exact _x40 | exact _x41
theorem c1660 (_x24 : ¬ p true 0 3) (_x29 : ¬ p true 1 3) (_x33 : ¬ p true 2 3) (_x38 : ¬ p true 3 5) (_x25 : ¬ p true 0 4) (_x30 : ¬ p true 1 4) (_x34 : ¬ p true 2 4) (_x41 : ¬ p true 4 6) : False := by
  apply h.fail true 3 4 6 5 0 1 2 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x24 | exact _x29 | exact _x33 | exact _x38
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x25 | exact _x30 | exact _x34 | exact _x41
theorem c1661 (_x24 : ¬ p true 0 3) (_x29 : ¬ p true 1 3) (_x33 : ¬ p true 2 3) (_x38 : ¬ p true 3 5) (_x25 : ¬ p true 0 4) (_x30 : ¬ p true 1 4) (_x34 : ¬ p true 2 4) (_x40 : ¬ p true 4 5) : False := by
  apply h.fail true 3 4 6 6 0 1 2 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x24 | exact _x29 | exact _x33 | exact _x38
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x25 | exact _x30 | exact _x34 | exact _x40
theorem c1662 (_x8 : ¬ p false 1 3) (_x12 : ¬ p false 2 3) (_x16 : ¬ p false 3 4) (_x18 : ¬ p false 3 6) (_x10 : ¬ p false 1 5) (_x14 : ¬ p false 2 5) (_x19 : ¬ p false 4 5) (_x21 : ¬ p false 5 6) : False := by
  apply h.fail false 3 5 0 0 0 1 2 4 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x8 | exact _x12 | exact _x16 | exact _x18
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x10 | exact _x14 | exact _x19 | exact _x21
theorem c1663 (_x8 : ¬ p false 1 3) (_x12 : ¬ p false 2 3) (_x16 : ¬ p false 3 4) (_x18 : ¬ p false 3 6) (_x5 : ¬ p false 0 5) (_x14 : ¬ p false 2 5) (_x19 : ¬ p false 4 5) (_x21 : ¬ p false 5 6) : False := by
  apply h.fail false 3 5 0 1 0 1 2 4 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x8 | exact _x12 | exact _x16 | exact _x18
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x5 | exact _x14 | exact _x19 | exact _x21
theorem c1664 (_x8 : ¬ p false 1 3) (_x12 : ¬ p false 2 3) (_x16 : ¬ p false 3 4) (_x18 : ¬ p false 3 6) (_x5 : ¬ p false 0 5) (_x10 : ¬ p false 1 5) (_x19 : ¬ p false 4 5) (_x21 : ¬ p false 5 6) : False := by
  apply h.fail false 3 5 0 2 0 1 2 4 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x8 | exact _x12 | exact _x16 | exact _x18
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x5 | exact _x10 | exact _x19 | exact _x21
theorem c1665 (_x8 : ¬ p false 1 3) (_x12 : ¬ p false 2 3) (_x16 : ¬ p false 3 4) (_x18 : ¬ p false 3 6) (_x5 : ¬ p false 0 5) (_x10 : ¬ p false 1 5) (_x14 : ¬ p false 2 5) (_x21 : ¬ p false 5 6) : False := by
  apply h.fail false 3 5 0 4 0 1 2 4 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x8 | exact _x12 | exact _x16 | exact _x18
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x5 | exact _x10 | exact _x14 | exact _x21
theorem c1666 (_x8 : ¬ p false 1 3) (_x12 : ¬ p false 2 3) (_x16 : ¬ p false 3 4) (_x18 : ¬ p false 3 6) (_x5 : ¬ p false 0 5) (_x10 : ¬ p false 1 5) (_x14 : ¬ p false 2 5) (_x19 : ¬ p false 4 5) : False := by
  apply h.fail false 3 5 0 6 0 1 2 4 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x8 | exact _x12 | exact _x16 | exact _x18
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x5 | exact _x10 | exact _x14 | exact _x19
theorem c1667 (_x3 : ¬ p false 0 3) (_x12 : ¬ p false 2 3) (_x16 : ¬ p false 3 4) (_x18 : ¬ p false 3 6) (_x10 : ¬ p false 1 5) (_x14 : ¬ p false 2 5) (_x19 : ¬ p false 4 5) (_x21 : ¬ p false 5 6) : False := by
  apply h.fail false 3 5 1 0 0 1 2 4 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x3 | exact _x12 | exact _x16 | exact _x18
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x10 | exact _x14 | exact _x19 | exact _x21
theorem c1668 (_x3 : ¬ p false 0 3) (_x12 : ¬ p false 2 3) (_x16 : ¬ p false 3 4) (_x18 : ¬ p false 3 6) (_x5 : ¬ p false 0 5) (_x14 : ¬ p false 2 5) (_x19 : ¬ p false 4 5) (_x21 : ¬ p false 5 6) : False := by
  apply h.fail false 3 5 1 1 0 1 2 4 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x3 | exact _x12 | exact _x16 | exact _x18
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x5 | exact _x14 | exact _x19 | exact _x21
theorem c1669 (_x3 : ¬ p false 0 3) (_x12 : ¬ p false 2 3) (_x16 : ¬ p false 3 4) (_x18 : ¬ p false 3 6) (_x5 : ¬ p false 0 5) (_x10 : ¬ p false 1 5) (_x19 : ¬ p false 4 5) (_x21 : ¬ p false 5 6) : False := by
  apply h.fail false 3 5 1 2 0 1 2 4 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x3 | exact _x12 | exact _x16 | exact _x18
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x5 | exact _x10 | exact _x19 | exact _x21
theorem c1670 (_x3 : ¬ p false 0 3) (_x12 : ¬ p false 2 3) (_x16 : ¬ p false 3 4) (_x18 : ¬ p false 3 6) (_x5 : ¬ p false 0 5) (_x10 : ¬ p false 1 5) (_x14 : ¬ p false 2 5) (_x21 : ¬ p false 5 6) : False := by
  apply h.fail false 3 5 1 4 0 1 2 4 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x3 | exact _x12 | exact _x16 | exact _x18
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x5 | exact _x10 | exact _x14 | exact _x21
theorem c1671 (_x3 : ¬ p false 0 3) (_x12 : ¬ p false 2 3) (_x16 : ¬ p false 3 4) (_x18 : ¬ p false 3 6) (_x5 : ¬ p false 0 5) (_x10 : ¬ p false 1 5) (_x14 : ¬ p false 2 5) (_x19 : ¬ p false 4 5) : False := by
  apply h.fail false 3 5 1 6 0 1 2 4 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x3 | exact _x12 | exact _x16 | exact _x18
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x5 | exact _x10 | exact _x14 | exact _x19
theorem c1672 (_x3 : ¬ p false 0 3) (_x8 : ¬ p false 1 3) (_x16 : ¬ p false 3 4) (_x18 : ¬ p false 3 6) (_x10 : ¬ p false 1 5) (_x14 : ¬ p false 2 5) (_x19 : ¬ p false 4 5) (_x21 : ¬ p false 5 6) : False := by
  apply h.fail false 3 5 2 0 0 1 2 4 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x3 | exact _x8 | exact _x16 | exact _x18
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x10 | exact _x14 | exact _x19 | exact _x21
theorem c1673 (_x3 : ¬ p false 0 3) (_x8 : ¬ p false 1 3) (_x16 : ¬ p false 3 4) (_x18 : ¬ p false 3 6) (_x5 : ¬ p false 0 5) (_x14 : ¬ p false 2 5) (_x19 : ¬ p false 4 5) (_x21 : ¬ p false 5 6) : False := by
  apply h.fail false 3 5 2 1 0 1 2 4 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x3 | exact _x8 | exact _x16 | exact _x18
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x5 | exact _x14 | exact _x19 | exact _x21
theorem c1674 (_x3 : ¬ p false 0 3) (_x8 : ¬ p false 1 3) (_x16 : ¬ p false 3 4) (_x18 : ¬ p false 3 6) (_x5 : ¬ p false 0 5) (_x10 : ¬ p false 1 5) (_x19 : ¬ p false 4 5) (_x21 : ¬ p false 5 6) : False := by
  apply h.fail false 3 5 2 2 0 1 2 4 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x3 | exact _x8 | exact _x16 | exact _x18
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x5 | exact _x10 | exact _x19 | exact _x21
theorem c1675 (_x3 : ¬ p false 0 3) (_x8 : ¬ p false 1 3) (_x16 : ¬ p false 3 4) (_x18 : ¬ p false 3 6) (_x5 : ¬ p false 0 5) (_x10 : ¬ p false 1 5) (_x14 : ¬ p false 2 5) (_x21 : ¬ p false 5 6) : False := by
  apply h.fail false 3 5 2 4 0 1 2 4 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x3 | exact _x8 | exact _x16 | exact _x18
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x5 | exact _x10 | exact _x14 | exact _x21
theorem c1676 (_x3 : ¬ p false 0 3) (_x8 : ¬ p false 1 3) (_x16 : ¬ p false 3 4) (_x18 : ¬ p false 3 6) (_x5 : ¬ p false 0 5) (_x10 : ¬ p false 1 5) (_x14 : ¬ p false 2 5) (_x19 : ¬ p false 4 5) : False := by
  apply h.fail false 3 5 2 6 0 1 2 4 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x3 | exact _x8 | exact _x16 | exact _x18
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x5 | exact _x10 | exact _x14 | exact _x19
theorem c1677 (_x3 : ¬ p false 0 3) (_x8 : ¬ p false 1 3) (_x12 : ¬ p false 2 3) (_x18 : ¬ p false 3 6) (_x10 : ¬ p false 1 5) (_x14 : ¬ p false 2 5) (_x19 : ¬ p false 4 5) (_x21 : ¬ p false 5 6) : False := by
  apply h.fail false 3 5 4 0 0 1 2 4 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x3 | exact _x8 | exact _x12 | exact _x18
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x10 | exact _x14 | exact _x19 | exact _x21
theorem c1678 (_x3 : ¬ p false 0 3) (_x8 : ¬ p false 1 3) (_x12 : ¬ p false 2 3) (_x18 : ¬ p false 3 6) (_x5 : ¬ p false 0 5) (_x14 : ¬ p false 2 5) (_x19 : ¬ p false 4 5) (_x21 : ¬ p false 5 6) : False := by
  apply h.fail false 3 5 4 1 0 1 2 4 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x3 | exact _x8 | exact _x12 | exact _x18
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x5 | exact _x14 | exact _x19 | exact _x21
theorem c1679 (_x3 : ¬ p false 0 3) (_x8 : ¬ p false 1 3) (_x12 : ¬ p false 2 3) (_x18 : ¬ p false 3 6) (_x5 : ¬ p false 0 5) (_x10 : ¬ p false 1 5) (_x19 : ¬ p false 4 5) (_x21 : ¬ p false 5 6) : False := by
  apply h.fail false 3 5 4 2 0 1 2 4 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x3 | exact _x8 | exact _x12 | exact _x18
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x5 | exact _x10 | exact _x19 | exact _x21
theorem c1680 (_x3 : ¬ p false 0 3) (_x8 : ¬ p false 1 3) (_x12 : ¬ p false 2 3) (_x18 : ¬ p false 3 6) (_x5 : ¬ p false 0 5) (_x10 : ¬ p false 1 5) (_x14 : ¬ p false 2 5) (_x21 : ¬ p false 5 6) : False := by
  apply h.fail false 3 5 4 4 0 1 2 4 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x3 | exact _x8 | exact _x12 | exact _x18
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x5 | exact _x10 | exact _x14 | exact _x21
theorem c1681 (_x3 : ¬ p false 0 3) (_x8 : ¬ p false 1 3) (_x12 : ¬ p false 2 3) (_x18 : ¬ p false 3 6) (_x5 : ¬ p false 0 5) (_x10 : ¬ p false 1 5) (_x14 : ¬ p false 2 5) (_x19 : ¬ p false 4 5) : False := by
  apply h.fail false 3 5 4 6 0 1 2 4 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x3 | exact _x8 | exact _x12 | exact _x18
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x5 | exact _x10 | exact _x14 | exact _x19
theorem c1682 (_x3 : ¬ p false 0 3) (_x8 : ¬ p false 1 3) (_x12 : ¬ p false 2 3) (_x16 : ¬ p false 3 4) (_x10 : ¬ p false 1 5) (_x14 : ¬ p false 2 5) (_x19 : ¬ p false 4 5) (_x21 : ¬ p false 5 6) : False := by
  apply h.fail false 3 5 6 0 0 1 2 4 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x3 | exact _x8 | exact _x12 | exact _x16
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x10 | exact _x14 | exact _x19 | exact _x21
theorem c1683 (_x3 : ¬ p false 0 3) (_x8 : ¬ p false 1 3) (_x12 : ¬ p false 2 3) (_x16 : ¬ p false 3 4) (_x5 : ¬ p false 0 5) (_x14 : ¬ p false 2 5) (_x19 : ¬ p false 4 5) (_x21 : ¬ p false 5 6) : False := by
  apply h.fail false 3 5 6 1 0 1 2 4 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x3 | exact _x8 | exact _x12 | exact _x16
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x5 | exact _x14 | exact _x19 | exact _x21
theorem c1684 (_x3 : ¬ p false 0 3) (_x8 : ¬ p false 1 3) (_x12 : ¬ p false 2 3) (_x16 : ¬ p false 3 4) (_x5 : ¬ p false 0 5) (_x10 : ¬ p false 1 5) (_x19 : ¬ p false 4 5) (_x21 : ¬ p false 5 6) : False := by
  apply h.fail false 3 5 6 2 0 1 2 4 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x3 | exact _x8 | exact _x12 | exact _x16
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x5 | exact _x10 | exact _x19 | exact _x21
theorem c1685 (_x3 : ¬ p false 0 3) (_x8 : ¬ p false 1 3) (_x12 : ¬ p false 2 3) (_x16 : ¬ p false 3 4) (_x5 : ¬ p false 0 5) (_x10 : ¬ p false 1 5) (_x14 : ¬ p false 2 5) (_x21 : ¬ p false 5 6) : False := by
  apply h.fail false 3 5 6 4 0 1 2 4 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x3 | exact _x8 | exact _x12 | exact _x16
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x5 | exact _x10 | exact _x14 | exact _x21
theorem c1686 (_x3 : ¬ p false 0 3) (_x8 : ¬ p false 1 3) (_x12 : ¬ p false 2 3) (_x16 : ¬ p false 3 4) (_x5 : ¬ p false 0 5) (_x10 : ¬ p false 1 5) (_x14 : ¬ p false 2 5) (_x19 : ¬ p false 4 5) : False := by
  apply h.fail false 3 5 6 6 0 1 2 4 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x3 | exact _x8 | exact _x12 | exact _x16
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x5 | exact _x10 | exact _x14 | exact _x19
theorem c1687 (_x29 : ¬ p true 1 3) (_x33 : ¬ p true 2 3) (_x37 : ¬ p true 3 4) (_x39 : ¬ p true 3 6) (_x31 : ¬ p true 1 5) (_x35 : ¬ p true 2 5) (_x40 : ¬ p true 4 5) (_x42 : ¬ p true 5 6) : False := by
  apply h.fail true 3 5 0 0 0 1 2 4 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x29 | exact _x33 | exact _x37 | exact _x39
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x31 | exact _x35 | exact _x40 | exact _x42
theorem c1688 (_x29 : ¬ p true 1 3) (_x33 : ¬ p true 2 3) (_x37 : ¬ p true 3 4) (_x39 : ¬ p true 3 6) (_x26 : ¬ p true 0 5) (_x35 : ¬ p true 2 5) (_x40 : ¬ p true 4 5) (_x42 : ¬ p true 5 6) : False := by
  apply h.fail true 3 5 0 1 0 1 2 4 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x29 | exact _x33 | exact _x37 | exact _x39
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x26 | exact _x35 | exact _x40 | exact _x42
theorem c1689 (_x29 : ¬ p true 1 3) (_x33 : ¬ p true 2 3) (_x37 : ¬ p true 3 4) (_x39 : ¬ p true 3 6) (_x26 : ¬ p true 0 5) (_x31 : ¬ p true 1 5) (_x40 : ¬ p true 4 5) (_x42 : ¬ p true 5 6) : False := by
  apply h.fail true 3 5 0 2 0 1 2 4 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x29 | exact _x33 | exact _x37 | exact _x39
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x26 | exact _x31 | exact _x40 | exact _x42
theorem c1690 (_x29 : ¬ p true 1 3) (_x33 : ¬ p true 2 3) (_x37 : ¬ p true 3 4) (_x39 : ¬ p true 3 6) (_x26 : ¬ p true 0 5) (_x31 : ¬ p true 1 5) (_x35 : ¬ p true 2 5) (_x42 : ¬ p true 5 6) : False := by
  apply h.fail true 3 5 0 4 0 1 2 4 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x29 | exact _x33 | exact _x37 | exact _x39
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x26 | exact _x31 | exact _x35 | exact _x42
theorem c1691 (_x29 : ¬ p true 1 3) (_x33 : ¬ p true 2 3) (_x37 : ¬ p true 3 4) (_x39 : ¬ p true 3 6) (_x26 : ¬ p true 0 5) (_x31 : ¬ p true 1 5) (_x35 : ¬ p true 2 5) (_x40 : ¬ p true 4 5) : False := by
  apply h.fail true 3 5 0 6 0 1 2 4 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x29 | exact _x33 | exact _x37 | exact _x39
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x26 | exact _x31 | exact _x35 | exact _x40
theorem c1692 (_x24 : ¬ p true 0 3) (_x33 : ¬ p true 2 3) (_x37 : ¬ p true 3 4) (_x39 : ¬ p true 3 6) (_x31 : ¬ p true 1 5) (_x35 : ¬ p true 2 5) (_x40 : ¬ p true 4 5) (_x42 : ¬ p true 5 6) : False := by
  apply h.fail true 3 5 1 0 0 1 2 4 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x24 | exact _x33 | exact _x37 | exact _x39
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x31 | exact _x35 | exact _x40 | exact _x42
theorem c1693 (_x24 : ¬ p true 0 3) (_x33 : ¬ p true 2 3) (_x37 : ¬ p true 3 4) (_x39 : ¬ p true 3 6) (_x26 : ¬ p true 0 5) (_x35 : ¬ p true 2 5) (_x40 : ¬ p true 4 5) (_x42 : ¬ p true 5 6) : False := by
  apply h.fail true 3 5 1 1 0 1 2 4 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x24 | exact _x33 | exact _x37 | exact _x39
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x26 | exact _x35 | exact _x40 | exact _x42
theorem c1694 (_x24 : ¬ p true 0 3) (_x33 : ¬ p true 2 3) (_x37 : ¬ p true 3 4) (_x39 : ¬ p true 3 6) (_x26 : ¬ p true 0 5) (_x31 : ¬ p true 1 5) (_x40 : ¬ p true 4 5) (_x42 : ¬ p true 5 6) : False := by
  apply h.fail true 3 5 1 2 0 1 2 4 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x24 | exact _x33 | exact _x37 | exact _x39
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x26 | exact _x31 | exact _x40 | exact _x42
theorem c1695 (_x24 : ¬ p true 0 3) (_x33 : ¬ p true 2 3) (_x37 : ¬ p true 3 4) (_x39 : ¬ p true 3 6) (_x26 : ¬ p true 0 5) (_x31 : ¬ p true 1 5) (_x35 : ¬ p true 2 5) (_x42 : ¬ p true 5 6) : False := by
  apply h.fail true 3 5 1 4 0 1 2 4 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x24 | exact _x33 | exact _x37 | exact _x39
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x26 | exact _x31 | exact _x35 | exact _x42
theorem c1696 (_x24 : ¬ p true 0 3) (_x33 : ¬ p true 2 3) (_x37 : ¬ p true 3 4) (_x39 : ¬ p true 3 6) (_x26 : ¬ p true 0 5) (_x31 : ¬ p true 1 5) (_x35 : ¬ p true 2 5) (_x40 : ¬ p true 4 5) : False := by
  apply h.fail true 3 5 1 6 0 1 2 4 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x24 | exact _x33 | exact _x37 | exact _x39
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x26 | exact _x31 | exact _x35 | exact _x40
theorem c1697 (_x24 : ¬ p true 0 3) (_x29 : ¬ p true 1 3) (_x37 : ¬ p true 3 4) (_x39 : ¬ p true 3 6) (_x31 : ¬ p true 1 5) (_x35 : ¬ p true 2 5) (_x40 : ¬ p true 4 5) (_x42 : ¬ p true 5 6) : False := by
  apply h.fail true 3 5 2 0 0 1 2 4 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x24 | exact _x29 | exact _x37 | exact _x39
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x31 | exact _x35 | exact _x40 | exact _x42
theorem c1698 (_x24 : ¬ p true 0 3) (_x29 : ¬ p true 1 3) (_x37 : ¬ p true 3 4) (_x39 : ¬ p true 3 6) (_x26 : ¬ p true 0 5) (_x35 : ¬ p true 2 5) (_x40 : ¬ p true 4 5) (_x42 : ¬ p true 5 6) : False := by
  apply h.fail true 3 5 2 1 0 1 2 4 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x24 | exact _x29 | exact _x37 | exact _x39
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x26 | exact _x35 | exact _x40 | exact _x42
theorem c1699 (_x24 : ¬ p true 0 3) (_x29 : ¬ p true 1 3) (_x37 : ¬ p true 3 4) (_x39 : ¬ p true 3 6) (_x26 : ¬ p true 0 5) (_x31 : ¬ p true 1 5) (_x40 : ¬ p true 4 5) (_x42 : ¬ p true 5 6) : False := by
  apply h.fail true 3 5 2 2 0 1 2 4 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x24 | exact _x29 | exact _x37 | exact _x39
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x26 | exact _x31 | exact _x40 | exact _x42
theorem c1700 (_x24 : ¬ p true 0 3) (_x29 : ¬ p true 1 3) (_x37 : ¬ p true 3 4) (_x39 : ¬ p true 3 6) (_x26 : ¬ p true 0 5) (_x31 : ¬ p true 1 5) (_x35 : ¬ p true 2 5) (_x42 : ¬ p true 5 6) : False := by
  apply h.fail true 3 5 2 4 0 1 2 4 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x24 | exact _x29 | exact _x37 | exact _x39
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x26 | exact _x31 | exact _x35 | exact _x42
theorem c1701 (_x24 : ¬ p true 0 3) (_x29 : ¬ p true 1 3) (_x37 : ¬ p true 3 4) (_x39 : ¬ p true 3 6) (_x26 : ¬ p true 0 5) (_x31 : ¬ p true 1 5) (_x35 : ¬ p true 2 5) (_x40 : ¬ p true 4 5) : False := by
  apply h.fail true 3 5 2 6 0 1 2 4 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x24 | exact _x29 | exact _x37 | exact _x39
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x26 | exact _x31 | exact _x35 | exact _x40
theorem c1702 (_x24 : ¬ p true 0 3) (_x29 : ¬ p true 1 3) (_x33 : ¬ p true 2 3) (_x39 : ¬ p true 3 6) (_x31 : ¬ p true 1 5) (_x35 : ¬ p true 2 5) (_x40 : ¬ p true 4 5) (_x42 : ¬ p true 5 6) : False := by
  apply h.fail true 3 5 4 0 0 1 2 4 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x24 | exact _x29 | exact _x33 | exact _x39
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x31 | exact _x35 | exact _x40 | exact _x42
theorem c1703 (_x24 : ¬ p true 0 3) (_x29 : ¬ p true 1 3) (_x33 : ¬ p true 2 3) (_x39 : ¬ p true 3 6) (_x26 : ¬ p true 0 5) (_x35 : ¬ p true 2 5) (_x40 : ¬ p true 4 5) (_x42 : ¬ p true 5 6) : False := by
  apply h.fail true 3 5 4 1 0 1 2 4 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x24 | exact _x29 | exact _x33 | exact _x39
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x26 | exact _x35 | exact _x40 | exact _x42
theorem c1704 (_x24 : ¬ p true 0 3) (_x29 : ¬ p true 1 3) (_x33 : ¬ p true 2 3) (_x39 : ¬ p true 3 6) (_x26 : ¬ p true 0 5) (_x31 : ¬ p true 1 5) (_x40 : ¬ p true 4 5) (_x42 : ¬ p true 5 6) : False := by
  apply h.fail true 3 5 4 2 0 1 2 4 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x24 | exact _x29 | exact _x33 | exact _x39
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x26 | exact _x31 | exact _x40 | exact _x42
theorem c1705 (_x24 : ¬ p true 0 3) (_x29 : ¬ p true 1 3) (_x33 : ¬ p true 2 3) (_x39 : ¬ p true 3 6) (_x26 : ¬ p true 0 5) (_x31 : ¬ p true 1 5) (_x35 : ¬ p true 2 5) (_x42 : ¬ p true 5 6) : False := by
  apply h.fail true 3 5 4 4 0 1 2 4 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x24 | exact _x29 | exact _x33 | exact _x39
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x26 | exact _x31 | exact _x35 | exact _x42
theorem c1706 (_x24 : ¬ p true 0 3) (_x29 : ¬ p true 1 3) (_x33 : ¬ p true 2 3) (_x39 : ¬ p true 3 6) (_x26 : ¬ p true 0 5) (_x31 : ¬ p true 1 5) (_x35 : ¬ p true 2 5) (_x40 : ¬ p true 4 5) : False := by
  apply h.fail true 3 5 4 6 0 1 2 4 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x24 | exact _x29 | exact _x33 | exact _x39
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x26 | exact _x31 | exact _x35 | exact _x40
theorem c1707 (_x24 : ¬ p true 0 3) (_x29 : ¬ p true 1 3) (_x33 : ¬ p true 2 3) (_x37 : ¬ p true 3 4) (_x31 : ¬ p true 1 5) (_x35 : ¬ p true 2 5) (_x40 : ¬ p true 4 5) (_x42 : ¬ p true 5 6) : False := by
  apply h.fail true 3 5 6 0 0 1 2 4 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x24 | exact _x29 | exact _x33 | exact _x37
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x31 | exact _x35 | exact _x40 | exact _x42
theorem c1708 (_x24 : ¬ p true 0 3) (_x29 : ¬ p true 1 3) (_x33 : ¬ p true 2 3) (_x37 : ¬ p true 3 4) (_x26 : ¬ p true 0 5) (_x35 : ¬ p true 2 5) (_x40 : ¬ p true 4 5) (_x42 : ¬ p true 5 6) : False := by
  apply h.fail true 3 5 6 1 0 1 2 4 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x24 | exact _x29 | exact _x33 | exact _x37
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x26 | exact _x35 | exact _x40 | exact _x42
theorem c1709 (_x24 : ¬ p true 0 3) (_x29 : ¬ p true 1 3) (_x33 : ¬ p true 2 3) (_x37 : ¬ p true 3 4) (_x26 : ¬ p true 0 5) (_x31 : ¬ p true 1 5) (_x40 : ¬ p true 4 5) (_x42 : ¬ p true 5 6) : False := by
  apply h.fail true 3 5 6 2 0 1 2 4 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x24 | exact _x29 | exact _x33 | exact _x37
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x26 | exact _x31 | exact _x40 | exact _x42
theorem c1710 (_x24 : ¬ p true 0 3) (_x29 : ¬ p true 1 3) (_x33 : ¬ p true 2 3) (_x37 : ¬ p true 3 4) (_x26 : ¬ p true 0 5) (_x31 : ¬ p true 1 5) (_x35 : ¬ p true 2 5) (_x42 : ¬ p true 5 6) : False := by
  apply h.fail true 3 5 6 4 0 1 2 4 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x24 | exact _x29 | exact _x33 | exact _x37
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x26 | exact _x31 | exact _x35 | exact _x42
theorem c1711 (_x24 : ¬ p true 0 3) (_x29 : ¬ p true 1 3) (_x33 : ¬ p true 2 3) (_x37 : ¬ p true 3 4) (_x26 : ¬ p true 0 5) (_x31 : ¬ p true 1 5) (_x35 : ¬ p true 2 5) (_x40 : ¬ p true 4 5) : False := by
  apply h.fail true 3 5 6 6 0 1 2 4 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x24 | exact _x29 | exact _x33 | exact _x37
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x26 | exact _x31 | exact _x35 | exact _x40
theorem c1712 (_x8 : ¬ p false 1 3) (_x12 : ¬ p false 2 3) (_x16 : ¬ p false 3 4) (_x17 : ¬ p false 3 5) (_x11 : ¬ p false 1 6) (_x15 : ¬ p false 2 6) (_x20 : ¬ p false 4 6) (_x21 : ¬ p false 5 6) : False := by
  apply h.fail false 3 6 0 0 0 1 2 4 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x8 | exact _x12 | exact _x16 | exact _x17
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x11 | exact _x15 | exact _x20 | exact _x21
theorem c1713 (_x8 : ¬ p false 1 3) (_x12 : ¬ p false 2 3) (_x16 : ¬ p false 3 4) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x15 : ¬ p false 2 6) (_x20 : ¬ p false 4 6) (_x21 : ¬ p false 5 6) : False := by
  apply h.fail false 3 6 0 1 0 1 2 4 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x8 | exact _x12 | exact _x16 | exact _x17
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x6 | exact _x15 | exact _x20 | exact _x21
theorem c1714 (_x8 : ¬ p false 1 3) (_x12 : ¬ p false 2 3) (_x16 : ¬ p false 3 4) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x11 : ¬ p false 1 6) (_x20 : ¬ p false 4 6) (_x21 : ¬ p false 5 6) : False := by
  apply h.fail false 3 6 0 2 0 1 2 4 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x8 | exact _x12 | exact _x16 | exact _x17
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x6 | exact _x11 | exact _x20 | exact _x21
theorem c1715 (_x8 : ¬ p false 1 3) (_x12 : ¬ p false 2 3) (_x16 : ¬ p false 3 4) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x11 : ¬ p false 1 6) (_x15 : ¬ p false 2 6) (_x21 : ¬ p false 5 6) : False := by
  apply h.fail false 3 6 0 4 0 1 2 4 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x8 | exact _x12 | exact _x16 | exact _x17
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x6 | exact _x11 | exact _x15 | exact _x21
theorem c1716 (_x8 : ¬ p false 1 3) (_x12 : ¬ p false 2 3) (_x16 : ¬ p false 3 4) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x11 : ¬ p false 1 6) (_x15 : ¬ p false 2 6) (_x20 : ¬ p false 4 6) : False := by
  apply h.fail false 3 6 0 5 0 1 2 4 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x8 | exact _x12 | exact _x16 | exact _x17
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x6 | exact _x11 | exact _x15 | exact _x20
theorem c1717 (_x3 : ¬ p false 0 3) (_x12 : ¬ p false 2 3) (_x16 : ¬ p false 3 4) (_x17 : ¬ p false 3 5) (_x11 : ¬ p false 1 6) (_x15 : ¬ p false 2 6) (_x20 : ¬ p false 4 6) (_x21 : ¬ p false 5 6) : False := by
  apply h.fail false 3 6 1 0 0 1 2 4 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x3 | exact _x12 | exact _x16 | exact _x17
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x11 | exact _x15 | exact _x20 | exact _x21
theorem c1718 (_x3 : ¬ p false 0 3) (_x12 : ¬ p false 2 3) (_x16 : ¬ p false 3 4) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x15 : ¬ p false 2 6) (_x20 : ¬ p false 4 6) (_x21 : ¬ p false 5 6) : False := by
  apply h.fail false 3 6 1 1 0 1 2 4 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x3 | exact _x12 | exact _x16 | exact _x17
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x6 | exact _x15 | exact _x20 | exact _x21
theorem c1719 (_x3 : ¬ p false 0 3) (_x12 : ¬ p false 2 3) (_x16 : ¬ p false 3 4) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x11 : ¬ p false 1 6) (_x20 : ¬ p false 4 6) (_x21 : ¬ p false 5 6) : False := by
  apply h.fail false 3 6 1 2 0 1 2 4 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x3 | exact _x12 | exact _x16 | exact _x17
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x6 | exact _x11 | exact _x20 | exact _x21
theorem c1720 (_x3 : ¬ p false 0 3) (_x12 : ¬ p false 2 3) (_x16 : ¬ p false 3 4) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x11 : ¬ p false 1 6) (_x15 : ¬ p false 2 6) (_x21 : ¬ p false 5 6) : False := by
  apply h.fail false 3 6 1 4 0 1 2 4 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x3 | exact _x12 | exact _x16 | exact _x17
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x6 | exact _x11 | exact _x15 | exact _x21
theorem c1721 (_x3 : ¬ p false 0 3) (_x12 : ¬ p false 2 3) (_x16 : ¬ p false 3 4) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x11 : ¬ p false 1 6) (_x15 : ¬ p false 2 6) (_x20 : ¬ p false 4 6) : False := by
  apply h.fail false 3 6 1 5 0 1 2 4 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x3 | exact _x12 | exact _x16 | exact _x17
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x6 | exact _x11 | exact _x15 | exact _x20
theorem c1722 (_x3 : ¬ p false 0 3) (_x8 : ¬ p false 1 3) (_x16 : ¬ p false 3 4) (_x17 : ¬ p false 3 5) (_x11 : ¬ p false 1 6) (_x15 : ¬ p false 2 6) (_x20 : ¬ p false 4 6) (_x21 : ¬ p false 5 6) : False := by
  apply h.fail false 3 6 2 0 0 1 2 4 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x3 | exact _x8 | exact _x16 | exact _x17
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x11 | exact _x15 | exact _x20 | exact _x21
theorem c1723 (_x3 : ¬ p false 0 3) (_x8 : ¬ p false 1 3) (_x16 : ¬ p false 3 4) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x15 : ¬ p false 2 6) (_x20 : ¬ p false 4 6) (_x21 : ¬ p false 5 6) : False := by
  apply h.fail false 3 6 2 1 0 1 2 4 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x3 | exact _x8 | exact _x16 | exact _x17
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x6 | exact _x15 | exact _x20 | exact _x21
theorem c1724 (_x3 : ¬ p false 0 3) (_x8 : ¬ p false 1 3) (_x16 : ¬ p false 3 4) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x11 : ¬ p false 1 6) (_x20 : ¬ p false 4 6) (_x21 : ¬ p false 5 6) : False := by
  apply h.fail false 3 6 2 2 0 1 2 4 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x3 | exact _x8 | exact _x16 | exact _x17
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x6 | exact _x11 | exact _x20 | exact _x21
theorem c1725 (_x3 : ¬ p false 0 3) (_x8 : ¬ p false 1 3) (_x16 : ¬ p false 3 4) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x11 : ¬ p false 1 6) (_x15 : ¬ p false 2 6) (_x21 : ¬ p false 5 6) : False := by
  apply h.fail false 3 6 2 4 0 1 2 4 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x3 | exact _x8 | exact _x16 | exact _x17
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x6 | exact _x11 | exact _x15 | exact _x21
theorem c1726 (_x3 : ¬ p false 0 3) (_x8 : ¬ p false 1 3) (_x16 : ¬ p false 3 4) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x11 : ¬ p false 1 6) (_x15 : ¬ p false 2 6) (_x20 : ¬ p false 4 6) : False := by
  apply h.fail false 3 6 2 5 0 1 2 4 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x3 | exact _x8 | exact _x16 | exact _x17
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x6 | exact _x11 | exact _x15 | exact _x20
theorem c1727 (_x3 : ¬ p false 0 3) (_x8 : ¬ p false 1 3) (_x12 : ¬ p false 2 3) (_x17 : ¬ p false 3 5) (_x11 : ¬ p false 1 6) (_x15 : ¬ p false 2 6) (_x20 : ¬ p false 4 6) (_x21 : ¬ p false 5 6) : False := by
  apply h.fail false 3 6 4 0 0 1 2 4 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x3 | exact _x8 | exact _x12 | exact _x17
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x11 | exact _x15 | exact _x20 | exact _x21
theorem c1728 (_x3 : ¬ p false 0 3) (_x8 : ¬ p false 1 3) (_x12 : ¬ p false 2 3) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x15 : ¬ p false 2 6) (_x20 : ¬ p false 4 6) (_x21 : ¬ p false 5 6) : False := by
  apply h.fail false 3 6 4 1 0 1 2 4 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x3 | exact _x8 | exact _x12 | exact _x17
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x6 | exact _x15 | exact _x20 | exact _x21
theorem c1729 (_x3 : ¬ p false 0 3) (_x8 : ¬ p false 1 3) (_x12 : ¬ p false 2 3) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x11 : ¬ p false 1 6) (_x20 : ¬ p false 4 6) (_x21 : ¬ p false 5 6) : False := by
  apply h.fail false 3 6 4 2 0 1 2 4 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x3 | exact _x8 | exact _x12 | exact _x17
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x6 | exact _x11 | exact _x20 | exact _x21
theorem c1730 (_x3 : ¬ p false 0 3) (_x8 : ¬ p false 1 3) (_x12 : ¬ p false 2 3) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x11 : ¬ p false 1 6) (_x15 : ¬ p false 2 6) (_x21 : ¬ p false 5 6) : False := by
  apply h.fail false 3 6 4 4 0 1 2 4 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x3 | exact _x8 | exact _x12 | exact _x17
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x6 | exact _x11 | exact _x15 | exact _x21
theorem c1731 (_x3 : ¬ p false 0 3) (_x8 : ¬ p false 1 3) (_x12 : ¬ p false 2 3) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x11 : ¬ p false 1 6) (_x15 : ¬ p false 2 6) (_x20 : ¬ p false 4 6) : False := by
  apply h.fail false 3 6 4 5 0 1 2 4 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x3 | exact _x8 | exact _x12 | exact _x17
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x6 | exact _x11 | exact _x15 | exact _x20
theorem c1732 (_x3 : ¬ p false 0 3) (_x8 : ¬ p false 1 3) (_x12 : ¬ p false 2 3) (_x16 : ¬ p false 3 4) (_x11 : ¬ p false 1 6) (_x15 : ¬ p false 2 6) (_x20 : ¬ p false 4 6) (_x21 : ¬ p false 5 6) : False := by
  apply h.fail false 3 6 5 0 0 1 2 4 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x3 | exact _x8 | exact _x12 | exact _x16
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x11 | exact _x15 | exact _x20 | exact _x21
theorem c1733 (_x3 : ¬ p false 0 3) (_x8 : ¬ p false 1 3) (_x12 : ¬ p false 2 3) (_x16 : ¬ p false 3 4) (_x6 : ¬ p false 0 6) (_x15 : ¬ p false 2 6) (_x20 : ¬ p false 4 6) (_x21 : ¬ p false 5 6) : False := by
  apply h.fail false 3 6 5 1 0 1 2 4 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x3 | exact _x8 | exact _x12 | exact _x16
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x6 | exact _x15 | exact _x20 | exact _x21
theorem c1734 (_x3 : ¬ p false 0 3) (_x8 : ¬ p false 1 3) (_x12 : ¬ p false 2 3) (_x16 : ¬ p false 3 4) (_x6 : ¬ p false 0 6) (_x11 : ¬ p false 1 6) (_x20 : ¬ p false 4 6) (_x21 : ¬ p false 5 6) : False := by
  apply h.fail false 3 6 5 2 0 1 2 4 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x3 | exact _x8 | exact _x12 | exact _x16
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x6 | exact _x11 | exact _x20 | exact _x21
theorem c1735 (_x3 : ¬ p false 0 3) (_x8 : ¬ p false 1 3) (_x12 : ¬ p false 2 3) (_x16 : ¬ p false 3 4) (_x6 : ¬ p false 0 6) (_x11 : ¬ p false 1 6) (_x15 : ¬ p false 2 6) (_x21 : ¬ p false 5 6) : False := by
  apply h.fail false 3 6 5 4 0 1 2 4 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x3 | exact _x8 | exact _x12 | exact _x16
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x6 | exact _x11 | exact _x15 | exact _x21
theorem c1736 (_x3 : ¬ p false 0 3) (_x8 : ¬ p false 1 3) (_x12 : ¬ p false 2 3) (_x16 : ¬ p false 3 4) (_x6 : ¬ p false 0 6) (_x11 : ¬ p false 1 6) (_x15 : ¬ p false 2 6) (_x20 : ¬ p false 4 6) : False := by
  apply h.fail false 3 6 5 5 0 1 2 4 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x3 | exact _x8 | exact _x12 | exact _x16
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x6 | exact _x11 | exact _x15 | exact _x20
theorem c1737 (_x29 : ¬ p true 1 3) (_x33 : ¬ p true 2 3) (_x37 : ¬ p true 3 4) (_x38 : ¬ p true 3 5) (_x32 : ¬ p true 1 6) (_x36 : ¬ p true 2 6) (_x41 : ¬ p true 4 6) (_x42 : ¬ p true 5 6) : False := by
  apply h.fail true 3 6 0 0 0 1 2 4 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x29 | exact _x33 | exact _x37 | exact _x38
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x32 | exact _x36 | exact _x41 | exact _x42
theorem c1738 (_x29 : ¬ p true 1 3) (_x33 : ¬ p true 2 3) (_x37 : ¬ p true 3 4) (_x38 : ¬ p true 3 5) (_x27 : ¬ p true 0 6) (_x36 : ¬ p true 2 6) (_x41 : ¬ p true 4 6) (_x42 : ¬ p true 5 6) : False := by
  apply h.fail true 3 6 0 1 0 1 2 4 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x29 | exact _x33 | exact _x37 | exact _x38
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x27 | exact _x36 | exact _x41 | exact _x42
theorem c1739 (_x29 : ¬ p true 1 3) (_x33 : ¬ p true 2 3) (_x37 : ¬ p true 3 4) (_x38 : ¬ p true 3 5) (_x27 : ¬ p true 0 6) (_x32 : ¬ p true 1 6) (_x41 : ¬ p true 4 6) (_x42 : ¬ p true 5 6) : False := by
  apply h.fail true 3 6 0 2 0 1 2 4 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x29 | exact _x33 | exact _x37 | exact _x38
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x27 | exact _x32 | exact _x41 | exact _x42
theorem c1740 (_x29 : ¬ p true 1 3) (_x33 : ¬ p true 2 3) (_x37 : ¬ p true 3 4) (_x38 : ¬ p true 3 5) (_x27 : ¬ p true 0 6) (_x32 : ¬ p true 1 6) (_x36 : ¬ p true 2 6) (_x42 : ¬ p true 5 6) : False := by
  apply h.fail true 3 6 0 4 0 1 2 4 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x29 | exact _x33 | exact _x37 | exact _x38
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x27 | exact _x32 | exact _x36 | exact _x42
theorem c1741 (_x29 : ¬ p true 1 3) (_x33 : ¬ p true 2 3) (_x37 : ¬ p true 3 4) (_x38 : ¬ p true 3 5) (_x27 : ¬ p true 0 6) (_x32 : ¬ p true 1 6) (_x36 : ¬ p true 2 6) (_x41 : ¬ p true 4 6) : False := by
  apply h.fail true 3 6 0 5 0 1 2 4 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x29 | exact _x33 | exact _x37 | exact _x38
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x27 | exact _x32 | exact _x36 | exact _x41
theorem c1742 (_x24 : ¬ p true 0 3) (_x33 : ¬ p true 2 3) (_x37 : ¬ p true 3 4) (_x38 : ¬ p true 3 5) (_x32 : ¬ p true 1 6) (_x36 : ¬ p true 2 6) (_x41 : ¬ p true 4 6) (_x42 : ¬ p true 5 6) : False := by
  apply h.fail true 3 6 1 0 0 1 2 4 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x24 | exact _x33 | exact _x37 | exact _x38
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x32 | exact _x36 | exact _x41 | exact _x42
theorem c1743 (_x24 : ¬ p true 0 3) (_x33 : ¬ p true 2 3) (_x37 : ¬ p true 3 4) (_x38 : ¬ p true 3 5) (_x27 : ¬ p true 0 6) (_x36 : ¬ p true 2 6) (_x41 : ¬ p true 4 6) (_x42 : ¬ p true 5 6) : False := by
  apply h.fail true 3 6 1 1 0 1 2 4 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x24 | exact _x33 | exact _x37 | exact _x38
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x27 | exact _x36 | exact _x41 | exact _x42
theorem c1744 (_x24 : ¬ p true 0 3) (_x33 : ¬ p true 2 3) (_x37 : ¬ p true 3 4) (_x38 : ¬ p true 3 5) (_x27 : ¬ p true 0 6) (_x32 : ¬ p true 1 6) (_x41 : ¬ p true 4 6) (_x42 : ¬ p true 5 6) : False := by
  apply h.fail true 3 6 1 2 0 1 2 4 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x24 | exact _x33 | exact _x37 | exact _x38
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x27 | exact _x32 | exact _x41 | exact _x42
theorem c1745 (_x24 : ¬ p true 0 3) (_x33 : ¬ p true 2 3) (_x37 : ¬ p true 3 4) (_x38 : ¬ p true 3 5) (_x27 : ¬ p true 0 6) (_x32 : ¬ p true 1 6) (_x36 : ¬ p true 2 6) (_x42 : ¬ p true 5 6) : False := by
  apply h.fail true 3 6 1 4 0 1 2 4 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x24 | exact _x33 | exact _x37 | exact _x38
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x27 | exact _x32 | exact _x36 | exact _x42
theorem c1746 (_x24 : ¬ p true 0 3) (_x33 : ¬ p true 2 3) (_x37 : ¬ p true 3 4) (_x38 : ¬ p true 3 5) (_x27 : ¬ p true 0 6) (_x32 : ¬ p true 1 6) (_x36 : ¬ p true 2 6) (_x41 : ¬ p true 4 6) : False := by
  apply h.fail true 3 6 1 5 0 1 2 4 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x24 | exact _x33 | exact _x37 | exact _x38
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x27 | exact _x32 | exact _x36 | exact _x41
theorem c1747 (_x24 : ¬ p true 0 3) (_x29 : ¬ p true 1 3) (_x37 : ¬ p true 3 4) (_x38 : ¬ p true 3 5) (_x32 : ¬ p true 1 6) (_x36 : ¬ p true 2 6) (_x41 : ¬ p true 4 6) (_x42 : ¬ p true 5 6) : False := by
  apply h.fail true 3 6 2 0 0 1 2 4 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x24 | exact _x29 | exact _x37 | exact _x38
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x32 | exact _x36 | exact _x41 | exact _x42
theorem c1748 (_x24 : ¬ p true 0 3) (_x29 : ¬ p true 1 3) (_x37 : ¬ p true 3 4) (_x38 : ¬ p true 3 5) (_x27 : ¬ p true 0 6) (_x36 : ¬ p true 2 6) (_x41 : ¬ p true 4 6) (_x42 : ¬ p true 5 6) : False := by
  apply h.fail true 3 6 2 1 0 1 2 4 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x24 | exact _x29 | exact _x37 | exact _x38
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x27 | exact _x36 | exact _x41 | exact _x42
theorem c1749 (_x24 : ¬ p true 0 3) (_x29 : ¬ p true 1 3) (_x37 : ¬ p true 3 4) (_x38 : ¬ p true 3 5) (_x27 : ¬ p true 0 6) (_x32 : ¬ p true 1 6) (_x41 : ¬ p true 4 6) (_x42 : ¬ p true 5 6) : False := by
  apply h.fail true 3 6 2 2 0 1 2 4 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x24 | exact _x29 | exact _x37 | exact _x38
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x27 | exact _x32 | exact _x41 | exact _x42
theorem c1750 (_x24 : ¬ p true 0 3) (_x29 : ¬ p true 1 3) (_x37 : ¬ p true 3 4) (_x38 : ¬ p true 3 5) (_x27 : ¬ p true 0 6) (_x32 : ¬ p true 1 6) (_x36 : ¬ p true 2 6) (_x42 : ¬ p true 5 6) : False := by
  apply h.fail true 3 6 2 4 0 1 2 4 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x24 | exact _x29 | exact _x37 | exact _x38
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x27 | exact _x32 | exact _x36 | exact _x42
theorem c1751 (_x24 : ¬ p true 0 3) (_x29 : ¬ p true 1 3) (_x37 : ¬ p true 3 4) (_x38 : ¬ p true 3 5) (_x27 : ¬ p true 0 6) (_x32 : ¬ p true 1 6) (_x36 : ¬ p true 2 6) (_x41 : ¬ p true 4 6) : False := by
  apply h.fail true 3 6 2 5 0 1 2 4 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x24 | exact _x29 | exact _x37 | exact _x38
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x27 | exact _x32 | exact _x36 | exact _x41
theorem c1752 (_x24 : ¬ p true 0 3) (_x29 : ¬ p true 1 3) (_x33 : ¬ p true 2 3) (_x38 : ¬ p true 3 5) (_x32 : ¬ p true 1 6) (_x36 : ¬ p true 2 6) (_x41 : ¬ p true 4 6) (_x42 : ¬ p true 5 6) : False := by
  apply h.fail true 3 6 4 0 0 1 2 4 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x24 | exact _x29 | exact _x33 | exact _x38
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x32 | exact _x36 | exact _x41 | exact _x42
theorem c1753 (_x24 : ¬ p true 0 3) (_x29 : ¬ p true 1 3) (_x33 : ¬ p true 2 3) (_x38 : ¬ p true 3 5) (_x27 : ¬ p true 0 6) (_x36 : ¬ p true 2 6) (_x41 : ¬ p true 4 6) (_x42 : ¬ p true 5 6) : False := by
  apply h.fail true 3 6 4 1 0 1 2 4 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x24 | exact _x29 | exact _x33 | exact _x38
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x27 | exact _x36 | exact _x41 | exact _x42
theorem c1754 (_x24 : ¬ p true 0 3) (_x29 : ¬ p true 1 3) (_x33 : ¬ p true 2 3) (_x38 : ¬ p true 3 5) (_x27 : ¬ p true 0 6) (_x32 : ¬ p true 1 6) (_x41 : ¬ p true 4 6) (_x42 : ¬ p true 5 6) : False := by
  apply h.fail true 3 6 4 2 0 1 2 4 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x24 | exact _x29 | exact _x33 | exact _x38
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x27 | exact _x32 | exact _x41 | exact _x42
theorem c1755 (_x24 : ¬ p true 0 3) (_x29 : ¬ p true 1 3) (_x33 : ¬ p true 2 3) (_x38 : ¬ p true 3 5) (_x27 : ¬ p true 0 6) (_x32 : ¬ p true 1 6) (_x36 : ¬ p true 2 6) (_x42 : ¬ p true 5 6) : False := by
  apply h.fail true 3 6 4 4 0 1 2 4 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x24 | exact _x29 | exact _x33 | exact _x38
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x27 | exact _x32 | exact _x36 | exact _x42
theorem c1756 (_x24 : ¬ p true 0 3) (_x29 : ¬ p true 1 3) (_x33 : ¬ p true 2 3) (_x38 : ¬ p true 3 5) (_x27 : ¬ p true 0 6) (_x32 : ¬ p true 1 6) (_x36 : ¬ p true 2 6) (_x41 : ¬ p true 4 6) : False := by
  apply h.fail true 3 6 4 5 0 1 2 4 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x24 | exact _x29 | exact _x33 | exact _x38
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x27 | exact _x32 | exact _x36 | exact _x41
theorem c1757 (_x24 : ¬ p true 0 3) (_x29 : ¬ p true 1 3) (_x33 : ¬ p true 2 3) (_x37 : ¬ p true 3 4) (_x32 : ¬ p true 1 6) (_x36 : ¬ p true 2 6) (_x41 : ¬ p true 4 6) (_x42 : ¬ p true 5 6) : False := by
  apply h.fail true 3 6 5 0 0 1 2 4 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x24 | exact _x29 | exact _x33 | exact _x37
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x32 | exact _x36 | exact _x41 | exact _x42
theorem c1758 (_x24 : ¬ p true 0 3) (_x29 : ¬ p true 1 3) (_x33 : ¬ p true 2 3) (_x37 : ¬ p true 3 4) (_x27 : ¬ p true 0 6) (_x36 : ¬ p true 2 6) (_x41 : ¬ p true 4 6) (_x42 : ¬ p true 5 6) : False := by
  apply h.fail true 3 6 5 1 0 1 2 4 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x24 | exact _x29 | exact _x33 | exact _x37
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x27 | exact _x36 | exact _x41 | exact _x42
theorem c1759 (_x24 : ¬ p true 0 3) (_x29 : ¬ p true 1 3) (_x33 : ¬ p true 2 3) (_x37 : ¬ p true 3 4) (_x27 : ¬ p true 0 6) (_x32 : ¬ p true 1 6) (_x41 : ¬ p true 4 6) (_x42 : ¬ p true 5 6) : False := by
  apply h.fail true 3 6 5 2 0 1 2 4 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x24 | exact _x29 | exact _x33 | exact _x37
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x27 | exact _x32 | exact _x41 | exact _x42
theorem c1760 (_x24 : ¬ p true 0 3) (_x29 : ¬ p true 1 3) (_x33 : ¬ p true 2 3) (_x37 : ¬ p true 3 4) (_x27 : ¬ p true 0 6) (_x32 : ¬ p true 1 6) (_x36 : ¬ p true 2 6) (_x42 : ¬ p true 5 6) : False := by
  apply h.fail true 3 6 5 4 0 1 2 4 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x24 | exact _x29 | exact _x33 | exact _x37
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x27 | exact _x32 | exact _x36 | exact _x42
theorem c1761 (_x24 : ¬ p true 0 3) (_x29 : ¬ p true 1 3) (_x33 : ¬ p true 2 3) (_x37 : ¬ p true 3 4) (_x27 : ¬ p true 0 6) (_x32 : ¬ p true 1 6) (_x36 : ¬ p true 2 6) (_x41 : ¬ p true 4 6) : False := by
  apply h.fail true 3 6 5 5 0 1 2 4 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x24 | exact _x29 | exact _x33 | exact _x37
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x27 | exact _x32 | exact _x36 | exact _x41
theorem c1762 (_x9 : ¬ p false 1 4) (_x13 : ¬ p false 2 4) (_x16 : ¬ p false 3 4) (_x20 : ¬ p false 4 6) (_x10 : ¬ p false 1 5) (_x14 : ¬ p false 2 5) (_x17 : ¬ p false 3 5) (_x21 : ¬ p false 5 6) : False := by
  apply h.fail false 4 5 0 0 0 1 2 3 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x9 | exact _x13 | exact _x16 | exact _x20
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x10 | exact _x14 | exact _x17 | exact _x21
theorem c1763 (_x9 : ¬ p false 1 4) (_x13 : ¬ p false 2 4) (_x16 : ¬ p false 3 4) (_x20 : ¬ p false 4 6) (_x5 : ¬ p false 0 5) (_x14 : ¬ p false 2 5) (_x17 : ¬ p false 3 5) (_x21 : ¬ p false 5 6) : False := by
  apply h.fail false 4 5 0 1 0 1 2 3 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x9 | exact _x13 | exact _x16 | exact _x20
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x5 | exact _x14 | exact _x17 | exact _x21
theorem c1764 (_x9 : ¬ p false 1 4) (_x13 : ¬ p false 2 4) (_x16 : ¬ p false 3 4) (_x20 : ¬ p false 4 6) (_x5 : ¬ p false 0 5) (_x10 : ¬ p false 1 5) (_x17 : ¬ p false 3 5) (_x21 : ¬ p false 5 6) : False := by
  apply h.fail false 4 5 0 2 0 1 2 3 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x9 | exact _x13 | exact _x16 | exact _x20
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x5 | exact _x10 | exact _x17 | exact _x21
theorem c1765 (_x9 : ¬ p false 1 4) (_x13 : ¬ p false 2 4) (_x16 : ¬ p false 3 4) (_x20 : ¬ p false 4 6) (_x5 : ¬ p false 0 5) (_x10 : ¬ p false 1 5) (_x14 : ¬ p false 2 5) (_x21 : ¬ p false 5 6) : False := by
  apply h.fail false 4 5 0 3 0 1 2 3 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x9 | exact _x13 | exact _x16 | exact _x20
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x5 | exact _x10 | exact _x14 | exact _x21
theorem c1766 (_x9 : ¬ p false 1 4) (_x13 : ¬ p false 2 4) (_x16 : ¬ p false 3 4) (_x20 : ¬ p false 4 6) (_x5 : ¬ p false 0 5) (_x10 : ¬ p false 1 5) (_x14 : ¬ p false 2 5) (_x17 : ¬ p false 3 5) : False := by
  apply h.fail false 4 5 0 6 0 1 2 3 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x9 | exact _x13 | exact _x16 | exact _x20
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x5 | exact _x10 | exact _x14 | exact _x17
theorem c1767 (_x4 : ¬ p false 0 4) (_x13 : ¬ p false 2 4) (_x16 : ¬ p false 3 4) (_x20 : ¬ p false 4 6) (_x10 : ¬ p false 1 5) (_x14 : ¬ p false 2 5) (_x17 : ¬ p false 3 5) (_x21 : ¬ p false 5 6) : False := by
  apply h.fail false 4 5 1 0 0 1 2 3 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x4 | exact _x13 | exact _x16 | exact _x20
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x10 | exact _x14 | exact _x17 | exact _x21
theorem c1768 (_x4 : ¬ p false 0 4) (_x13 : ¬ p false 2 4) (_x16 : ¬ p false 3 4) (_x20 : ¬ p false 4 6) (_x5 : ¬ p false 0 5) (_x14 : ¬ p false 2 5) (_x17 : ¬ p false 3 5) (_x21 : ¬ p false 5 6) : False := by
  apply h.fail false 4 5 1 1 0 1 2 3 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x4 | exact _x13 | exact _x16 | exact _x20
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x5 | exact _x14 | exact _x17 | exact _x21
theorem c1769 (_x4 : ¬ p false 0 4) (_x13 : ¬ p false 2 4) (_x16 : ¬ p false 3 4) (_x20 : ¬ p false 4 6) (_x5 : ¬ p false 0 5) (_x10 : ¬ p false 1 5) (_x17 : ¬ p false 3 5) (_x21 : ¬ p false 5 6) : False := by
  apply h.fail false 4 5 1 2 0 1 2 3 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x4 | exact _x13 | exact _x16 | exact _x20
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x5 | exact _x10 | exact _x17 | exact _x21
theorem c1770 (_x4 : ¬ p false 0 4) (_x13 : ¬ p false 2 4) (_x16 : ¬ p false 3 4) (_x20 : ¬ p false 4 6) (_x5 : ¬ p false 0 5) (_x10 : ¬ p false 1 5) (_x14 : ¬ p false 2 5) (_x21 : ¬ p false 5 6) : False := by
  apply h.fail false 4 5 1 3 0 1 2 3 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x4 | exact _x13 | exact _x16 | exact _x20
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x5 | exact _x10 | exact _x14 | exact _x21
theorem c1771 (_x4 : ¬ p false 0 4) (_x13 : ¬ p false 2 4) (_x16 : ¬ p false 3 4) (_x20 : ¬ p false 4 6) (_x5 : ¬ p false 0 5) (_x10 : ¬ p false 1 5) (_x14 : ¬ p false 2 5) (_x17 : ¬ p false 3 5) : False := by
  apply h.fail false 4 5 1 6 0 1 2 3 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x4 | exact _x13 | exact _x16 | exact _x20
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x5 | exact _x10 | exact _x14 | exact _x17
theorem c1772 (_x4 : ¬ p false 0 4) (_x9 : ¬ p false 1 4) (_x16 : ¬ p false 3 4) (_x20 : ¬ p false 4 6) (_x10 : ¬ p false 1 5) (_x14 : ¬ p false 2 5) (_x17 : ¬ p false 3 5) (_x21 : ¬ p false 5 6) : False := by
  apply h.fail false 4 5 2 0 0 1 2 3 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x4 | exact _x9 | exact _x16 | exact _x20
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x10 | exact _x14 | exact _x17 | exact _x21
theorem c1773 (_x4 : ¬ p false 0 4) (_x9 : ¬ p false 1 4) (_x16 : ¬ p false 3 4) (_x20 : ¬ p false 4 6) (_x5 : ¬ p false 0 5) (_x14 : ¬ p false 2 5) (_x17 : ¬ p false 3 5) (_x21 : ¬ p false 5 6) : False := by
  apply h.fail false 4 5 2 1 0 1 2 3 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x4 | exact _x9 | exact _x16 | exact _x20
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x5 | exact _x14 | exact _x17 | exact _x21
theorem c1774 (_x4 : ¬ p false 0 4) (_x9 : ¬ p false 1 4) (_x16 : ¬ p false 3 4) (_x20 : ¬ p false 4 6) (_x5 : ¬ p false 0 5) (_x10 : ¬ p false 1 5) (_x17 : ¬ p false 3 5) (_x21 : ¬ p false 5 6) : False := by
  apply h.fail false 4 5 2 2 0 1 2 3 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x4 | exact _x9 | exact _x16 | exact _x20
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x5 | exact _x10 | exact _x17 | exact _x21
theorem c1775 (_x4 : ¬ p false 0 4) (_x9 : ¬ p false 1 4) (_x16 : ¬ p false 3 4) (_x20 : ¬ p false 4 6) (_x5 : ¬ p false 0 5) (_x10 : ¬ p false 1 5) (_x14 : ¬ p false 2 5) (_x21 : ¬ p false 5 6) : False := by
  apply h.fail false 4 5 2 3 0 1 2 3 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x4 | exact _x9 | exact _x16 | exact _x20
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x5 | exact _x10 | exact _x14 | exact _x21
theorem c1776 (_x4 : ¬ p false 0 4) (_x9 : ¬ p false 1 4) (_x16 : ¬ p false 3 4) (_x20 : ¬ p false 4 6) (_x5 : ¬ p false 0 5) (_x10 : ¬ p false 1 5) (_x14 : ¬ p false 2 5) (_x17 : ¬ p false 3 5) : False := by
  apply h.fail false 4 5 2 6 0 1 2 3 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x4 | exact _x9 | exact _x16 | exact _x20
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x5 | exact _x10 | exact _x14 | exact _x17
theorem c1777 (_x4 : ¬ p false 0 4) (_x9 : ¬ p false 1 4) (_x13 : ¬ p false 2 4) (_x20 : ¬ p false 4 6) (_x10 : ¬ p false 1 5) (_x14 : ¬ p false 2 5) (_x17 : ¬ p false 3 5) (_x21 : ¬ p false 5 6) : False := by
  apply h.fail false 4 5 3 0 0 1 2 3 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x4 | exact _x9 | exact _x13 | exact _x20
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x10 | exact _x14 | exact _x17 | exact _x21
theorem c1778 (_x4 : ¬ p false 0 4) (_x9 : ¬ p false 1 4) (_x13 : ¬ p false 2 4) (_x20 : ¬ p false 4 6) (_x5 : ¬ p false 0 5) (_x14 : ¬ p false 2 5) (_x17 : ¬ p false 3 5) (_x21 : ¬ p false 5 6) : False := by
  apply h.fail false 4 5 3 1 0 1 2 3 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x4 | exact _x9 | exact _x13 | exact _x20
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x5 | exact _x14 | exact _x17 | exact _x21
theorem c1779 (_x4 : ¬ p false 0 4) (_x9 : ¬ p false 1 4) (_x13 : ¬ p false 2 4) (_x20 : ¬ p false 4 6) (_x5 : ¬ p false 0 5) (_x10 : ¬ p false 1 5) (_x17 : ¬ p false 3 5) (_x21 : ¬ p false 5 6) : False := by
  apply h.fail false 4 5 3 2 0 1 2 3 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x4 | exact _x9 | exact _x13 | exact _x20
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x5 | exact _x10 | exact _x17 | exact _x21
theorem c1780 (_x4 : ¬ p false 0 4) (_x9 : ¬ p false 1 4) (_x13 : ¬ p false 2 4) (_x20 : ¬ p false 4 6) (_x5 : ¬ p false 0 5) (_x10 : ¬ p false 1 5) (_x14 : ¬ p false 2 5) (_x21 : ¬ p false 5 6) : False := by
  apply h.fail false 4 5 3 3 0 1 2 3 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x4 | exact _x9 | exact _x13 | exact _x20
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x5 | exact _x10 | exact _x14 | exact _x21
theorem c1781 (_x4 : ¬ p false 0 4) (_x9 : ¬ p false 1 4) (_x13 : ¬ p false 2 4) (_x20 : ¬ p false 4 6) (_x5 : ¬ p false 0 5) (_x10 : ¬ p false 1 5) (_x14 : ¬ p false 2 5) (_x17 : ¬ p false 3 5) : False := by
  apply h.fail false 4 5 3 6 0 1 2 3 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x4 | exact _x9 | exact _x13 | exact _x20
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x5 | exact _x10 | exact _x14 | exact _x17
theorem c1782 (_x4 : ¬ p false 0 4) (_x9 : ¬ p false 1 4) (_x13 : ¬ p false 2 4) (_x16 : ¬ p false 3 4) (_x10 : ¬ p false 1 5) (_x14 : ¬ p false 2 5) (_x17 : ¬ p false 3 5) (_x21 : ¬ p false 5 6) : False := by
  apply h.fail false 4 5 6 0 0 1 2 3 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x4 | exact _x9 | exact _x13 | exact _x16
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x10 | exact _x14 | exact _x17 | exact _x21
theorem c1783 (_x4 : ¬ p false 0 4) (_x9 : ¬ p false 1 4) (_x13 : ¬ p false 2 4) (_x16 : ¬ p false 3 4) (_x5 : ¬ p false 0 5) (_x14 : ¬ p false 2 5) (_x17 : ¬ p false 3 5) (_x21 : ¬ p false 5 6) : False := by
  apply h.fail false 4 5 6 1 0 1 2 3 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x4 | exact _x9 | exact _x13 | exact _x16
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x5 | exact _x14 | exact _x17 | exact _x21
theorem c1784 (_x4 : ¬ p false 0 4) (_x9 : ¬ p false 1 4) (_x13 : ¬ p false 2 4) (_x16 : ¬ p false 3 4) (_x5 : ¬ p false 0 5) (_x10 : ¬ p false 1 5) (_x17 : ¬ p false 3 5) (_x21 : ¬ p false 5 6) : False := by
  apply h.fail false 4 5 6 2 0 1 2 3 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x4 | exact _x9 | exact _x13 | exact _x16
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x5 | exact _x10 | exact _x17 | exact _x21
theorem c1785 (_x4 : ¬ p false 0 4) (_x9 : ¬ p false 1 4) (_x13 : ¬ p false 2 4) (_x16 : ¬ p false 3 4) (_x5 : ¬ p false 0 5) (_x10 : ¬ p false 1 5) (_x14 : ¬ p false 2 5) (_x21 : ¬ p false 5 6) : False := by
  apply h.fail false 4 5 6 3 0 1 2 3 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x4 | exact _x9 | exact _x13 | exact _x16
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x5 | exact _x10 | exact _x14 | exact _x21
theorem c1786 (_x4 : ¬ p false 0 4) (_x9 : ¬ p false 1 4) (_x13 : ¬ p false 2 4) (_x16 : ¬ p false 3 4) (_x5 : ¬ p false 0 5) (_x10 : ¬ p false 1 5) (_x14 : ¬ p false 2 5) (_x17 : ¬ p false 3 5) : False := by
  apply h.fail false 4 5 6 6 0 1 2 3 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x4 | exact _x9 | exact _x13 | exact _x16
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x5 | exact _x10 | exact _x14 | exact _x17
theorem c1787 (_x30 : ¬ p true 1 4) (_x34 : ¬ p true 2 4) (_x37 : ¬ p true 3 4) (_x41 : ¬ p true 4 6) (_x31 : ¬ p true 1 5) (_x35 : ¬ p true 2 5) (_x38 : ¬ p true 3 5) (_x42 : ¬ p true 5 6) : False := by
  apply h.fail true 4 5 0 0 0 1 2 3 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x30 | exact _x34 | exact _x37 | exact _x41
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x31 | exact _x35 | exact _x38 | exact _x42
theorem c1788 (_x30 : ¬ p true 1 4) (_x34 : ¬ p true 2 4) (_x37 : ¬ p true 3 4) (_x41 : ¬ p true 4 6) (_x26 : ¬ p true 0 5) (_x35 : ¬ p true 2 5) (_x38 : ¬ p true 3 5) (_x42 : ¬ p true 5 6) : False := by
  apply h.fail true 4 5 0 1 0 1 2 3 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x30 | exact _x34 | exact _x37 | exact _x41
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x26 | exact _x35 | exact _x38 | exact _x42
theorem c1789 (_x30 : ¬ p true 1 4) (_x34 : ¬ p true 2 4) (_x37 : ¬ p true 3 4) (_x41 : ¬ p true 4 6) (_x26 : ¬ p true 0 5) (_x31 : ¬ p true 1 5) (_x38 : ¬ p true 3 5) (_x42 : ¬ p true 5 6) : False := by
  apply h.fail true 4 5 0 2 0 1 2 3 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x30 | exact _x34 | exact _x37 | exact _x41
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x26 | exact _x31 | exact _x38 | exact _x42
theorem c1790 (_x30 : ¬ p true 1 4) (_x34 : ¬ p true 2 4) (_x37 : ¬ p true 3 4) (_x41 : ¬ p true 4 6) (_x26 : ¬ p true 0 5) (_x31 : ¬ p true 1 5) (_x35 : ¬ p true 2 5) (_x42 : ¬ p true 5 6) : False := by
  apply h.fail true 4 5 0 3 0 1 2 3 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x30 | exact _x34 | exact _x37 | exact _x41
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x26 | exact _x31 | exact _x35 | exact _x42
theorem c1791 (_x30 : ¬ p true 1 4) (_x34 : ¬ p true 2 4) (_x37 : ¬ p true 3 4) (_x41 : ¬ p true 4 6) (_x26 : ¬ p true 0 5) (_x31 : ¬ p true 1 5) (_x35 : ¬ p true 2 5) (_x38 : ¬ p true 3 5) : False := by
  apply h.fail true 4 5 0 6 0 1 2 3 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x30 | exact _x34 | exact _x37 | exact _x41
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x26 | exact _x31 | exact _x35 | exact _x38
theorem c1792 (_x25 : ¬ p true 0 4) (_x34 : ¬ p true 2 4) (_x37 : ¬ p true 3 4) (_x41 : ¬ p true 4 6) (_x31 : ¬ p true 1 5) (_x35 : ¬ p true 2 5) (_x38 : ¬ p true 3 5) (_x42 : ¬ p true 5 6) : False := by
  apply h.fail true 4 5 1 0 0 1 2 3 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x25 | exact _x34 | exact _x37 | exact _x41
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x31 | exact _x35 | exact _x38 | exact _x42
theorem c1793 (_x25 : ¬ p true 0 4) (_x34 : ¬ p true 2 4) (_x37 : ¬ p true 3 4) (_x41 : ¬ p true 4 6) (_x26 : ¬ p true 0 5) (_x35 : ¬ p true 2 5) (_x38 : ¬ p true 3 5) (_x42 : ¬ p true 5 6) : False := by
  apply h.fail true 4 5 1 1 0 1 2 3 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x25 | exact _x34 | exact _x37 | exact _x41
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x26 | exact _x35 | exact _x38 | exact _x42
theorem c1794 (_x25 : ¬ p true 0 4) (_x34 : ¬ p true 2 4) (_x37 : ¬ p true 3 4) (_x41 : ¬ p true 4 6) (_x26 : ¬ p true 0 5) (_x31 : ¬ p true 1 5) (_x38 : ¬ p true 3 5) (_x42 : ¬ p true 5 6) : False := by
  apply h.fail true 4 5 1 2 0 1 2 3 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x25 | exact _x34 | exact _x37 | exact _x41
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x26 | exact _x31 | exact _x38 | exact _x42
theorem c1795 (_x25 : ¬ p true 0 4) (_x34 : ¬ p true 2 4) (_x37 : ¬ p true 3 4) (_x41 : ¬ p true 4 6) (_x26 : ¬ p true 0 5) (_x31 : ¬ p true 1 5) (_x35 : ¬ p true 2 5) (_x42 : ¬ p true 5 6) : False := by
  apply h.fail true 4 5 1 3 0 1 2 3 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x25 | exact _x34 | exact _x37 | exact _x41
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x26 | exact _x31 | exact _x35 | exact _x42
theorem c1796 (_x25 : ¬ p true 0 4) (_x34 : ¬ p true 2 4) (_x37 : ¬ p true 3 4) (_x41 : ¬ p true 4 6) (_x26 : ¬ p true 0 5) (_x31 : ¬ p true 1 5) (_x35 : ¬ p true 2 5) (_x38 : ¬ p true 3 5) : False := by
  apply h.fail true 4 5 1 6 0 1 2 3 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x25 | exact _x34 | exact _x37 | exact _x41
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x26 | exact _x31 | exact _x35 | exact _x38
theorem c1797 (_x25 : ¬ p true 0 4) (_x30 : ¬ p true 1 4) (_x37 : ¬ p true 3 4) (_x41 : ¬ p true 4 6) (_x31 : ¬ p true 1 5) (_x35 : ¬ p true 2 5) (_x38 : ¬ p true 3 5) (_x42 : ¬ p true 5 6) : False := by
  apply h.fail true 4 5 2 0 0 1 2 3 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x25 | exact _x30 | exact _x37 | exact _x41
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x31 | exact _x35 | exact _x38 | exact _x42
theorem c1798 (_x25 : ¬ p true 0 4) (_x30 : ¬ p true 1 4) (_x37 : ¬ p true 3 4) (_x41 : ¬ p true 4 6) (_x26 : ¬ p true 0 5) (_x35 : ¬ p true 2 5) (_x38 : ¬ p true 3 5) (_x42 : ¬ p true 5 6) : False := by
  apply h.fail true 4 5 2 1 0 1 2 3 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x25 | exact _x30 | exact _x37 | exact _x41
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x26 | exact _x35 | exact _x38 | exact _x42
theorem c1799 (_x25 : ¬ p true 0 4) (_x30 : ¬ p true 1 4) (_x37 : ¬ p true 3 4) (_x41 : ¬ p true 4 6) (_x26 : ¬ p true 0 5) (_x31 : ¬ p true 1 5) (_x38 : ¬ p true 3 5) (_x42 : ¬ p true 5 6) : False := by
  apply h.fail true 4 5 2 2 0 1 2 3 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x25 | exact _x30 | exact _x37 | exact _x41
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x26 | exact _x31 | exact _x38 | exact _x42
theorem c1800 (_x25 : ¬ p true 0 4) (_x30 : ¬ p true 1 4) (_x37 : ¬ p true 3 4) (_x41 : ¬ p true 4 6) (_x26 : ¬ p true 0 5) (_x31 : ¬ p true 1 5) (_x35 : ¬ p true 2 5) (_x42 : ¬ p true 5 6) : False := by
  apply h.fail true 4 5 2 3 0 1 2 3 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x25 | exact _x30 | exact _x37 | exact _x41
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x26 | exact _x31 | exact _x35 | exact _x42
end A5.SevenCert
