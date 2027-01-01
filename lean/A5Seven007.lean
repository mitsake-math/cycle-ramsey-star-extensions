import A5Seven006
namespace A5.SevenCert
variable {p : Coloring} (h : Bad p)
include h
theorem c1401 (_x22 : ¬ p true 0 1) (_x28 : ¬ p true 1 2) (_x30 : ¬ p true 1 4) (_x31 : ¬ p true 1 5) (_x27 : ¬ p true 0 6) (_x36 : ¬ p true 2 6) (_x39 : ¬ p true 3 6) (_x41 : ¬ p true 4 6) : False := by
  apply h.fail true 1 6 3 5 0 2 3 4 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x22 | exact _x28 | exact _x30 | exact _x31
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x27 | exact _x36 | exact _x39 | exact _x41
theorem c1402 (_x22 : ¬ p true 0 1) (_x28 : ¬ p true 1 2) (_x29 : ¬ p true 1 3) (_x31 : ¬ p true 1 5) (_x36 : ¬ p true 2 6) (_x39 : ¬ p true 3 6) (_x41 : ¬ p true 4 6) (_x42 : ¬ p true 5 6) : False := by
  apply h.fail true 1 6 4 0 0 2 3 4 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x22 | exact _x28 | exact _x29 | exact _x31
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x36 | exact _x39 | exact _x41 | exact _x42
theorem c1403 (_x22 : ¬ p true 0 1) (_x28 : ¬ p true 1 2) (_x29 : ¬ p true 1 3) (_x31 : ¬ p true 1 5) (_x27 : ¬ p true 0 6) (_x39 : ¬ p true 3 6) (_x41 : ¬ p true 4 6) (_x42 : ¬ p true 5 6) : False := by
  apply h.fail true 1 6 4 2 0 2 3 4 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x22 | exact _x28 | exact _x29 | exact _x31
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x27 | exact _x39 | exact _x41 | exact _x42
theorem c1404 (_x22 : ¬ p true 0 1) (_x28 : ¬ p true 1 2) (_x29 : ¬ p true 1 3) (_x31 : ¬ p true 1 5) (_x27 : ¬ p true 0 6) (_x36 : ¬ p true 2 6) (_x41 : ¬ p true 4 6) (_x42 : ¬ p true 5 6) : False := by
  apply h.fail true 1 6 4 3 0 2 3 4 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x22 | exact _x28 | exact _x29 | exact _x31
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x27 | exact _x36 | exact _x41 | exact _x42
theorem c1405 (_x22 : ¬ p true 0 1) (_x28 : ¬ p true 1 2) (_x29 : ¬ p true 1 3) (_x31 : ¬ p true 1 5) (_x27 : ¬ p true 0 6) (_x36 : ¬ p true 2 6) (_x39 : ¬ p true 3 6) (_x42 : ¬ p true 5 6) : False := by
  apply h.fail true 1 6 4 4 0 2 3 4 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x22 | exact _x28 | exact _x29 | exact _x31
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x27 | exact _x36 | exact _x39 | exact _x42
theorem c1406 (_x22 : ¬ p true 0 1) (_x28 : ¬ p true 1 2) (_x29 : ¬ p true 1 3) (_x31 : ¬ p true 1 5) (_x27 : ¬ p true 0 6) (_x36 : ¬ p true 2 6) (_x39 : ¬ p true 3 6) (_x41 : ¬ p true 4 6) : False := by
  apply h.fail true 1 6 4 5 0 2 3 4 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x22 | exact _x28 | exact _x29 | exact _x31
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x27 | exact _x36 | exact _x39 | exact _x41
theorem c1407 (_x22 : ¬ p true 0 1) (_x28 : ¬ p true 1 2) (_x29 : ¬ p true 1 3) (_x30 : ¬ p true 1 4) (_x36 : ¬ p true 2 6) (_x39 : ¬ p true 3 6) (_x41 : ¬ p true 4 6) (_x42 : ¬ p true 5 6) : False := by
  apply h.fail true 1 6 5 0 0 2 3 4 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x22 | exact _x28 | exact _x29 | exact _x30
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x36 | exact _x39 | exact _x41 | exact _x42
theorem c1408 (_x22 : ¬ p true 0 1) (_x28 : ¬ p true 1 2) (_x29 : ¬ p true 1 3) (_x30 : ¬ p true 1 4) (_x27 : ¬ p true 0 6) (_x39 : ¬ p true 3 6) (_x41 : ¬ p true 4 6) (_x42 : ¬ p true 5 6) : False := by
  apply h.fail true 1 6 5 2 0 2 3 4 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x22 | exact _x28 | exact _x29 | exact _x30
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x27 | exact _x39 | exact _x41 | exact _x42
theorem c1409 (_x22 : ¬ p true 0 1) (_x28 : ¬ p true 1 2) (_x29 : ¬ p true 1 3) (_x30 : ¬ p true 1 4) (_x27 : ¬ p true 0 6) (_x36 : ¬ p true 2 6) (_x41 : ¬ p true 4 6) (_x42 : ¬ p true 5 6) : False := by
  apply h.fail true 1 6 5 3 0 2 3 4 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x22 | exact _x28 | exact _x29 | exact _x30
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x27 | exact _x36 | exact _x41 | exact _x42
theorem c1410 (_x22 : ¬ p true 0 1) (_x28 : ¬ p true 1 2) (_x29 : ¬ p true 1 3) (_x30 : ¬ p true 1 4) (_x27 : ¬ p true 0 6) (_x36 : ¬ p true 2 6) (_x39 : ¬ p true 3 6) (_x42 : ¬ p true 5 6) : False := by
  apply h.fail true 1 6 5 4 0 2 3 4 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x22 | exact _x28 | exact _x29 | exact _x30
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x27 | exact _x36 | exact _x39 | exact _x42
theorem c1411 (_x22 : ¬ p true 0 1) (_x28 : ¬ p true 1 2) (_x29 : ¬ p true 1 3) (_x30 : ¬ p true 1 4) (_x27 : ¬ p true 0 6) (_x36 : ¬ p true 2 6) (_x39 : ¬ p true 3 6) (_x41 : ¬ p true 4 6) : False := by
  apply h.fail true 1 6 5 5 0 2 3 4 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x22 | exact _x28 | exact _x29 | exact _x30
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x27 | exact _x36 | exact _x39 | exact _x41
theorem c1412 (_x7 : ¬ p false 1 2) (_x13 : ¬ p false 2 4) (_x14 : ¬ p false 2 5) (_x15 : ¬ p false 2 6) (_x8 : ¬ p false 1 3) (_x16 : ¬ p false 3 4) (_x17 : ¬ p false 3 5) (_x18 : ¬ p false 3 6) : False := by
  apply h.fail false 2 3 0 0 0 1 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x7 | exact _x13 | exact _x14 | exact _x15
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x8 | exact _x16 | exact _x17 | exact _x18
theorem c1413 (_x7 : ¬ p false 1 2) (_x13 : ¬ p false 2 4) (_x14 : ¬ p false 2 5) (_x15 : ¬ p false 2 6) (_x3 : ¬ p false 0 3) (_x16 : ¬ p false 3 4) (_x17 : ¬ p false 3 5) (_x18 : ¬ p false 3 6) : False := by
  apply h.fail false 2 3 0 1 0 1 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x7 | exact _x13 | exact _x14 | exact _x15
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x3 | exact _x16 | exact _x17 | exact _x18
theorem c1414 (_x7 : ¬ p false 1 2) (_x13 : ¬ p false 2 4) (_x14 : ¬ p false 2 5) (_x15 : ¬ p false 2 6) (_x3 : ¬ p false 0 3) (_x8 : ¬ p false 1 3) (_x17 : ¬ p false 3 5) (_x18 : ¬ p false 3 6) : False := by
  apply h.fail false 2 3 0 4 0 1 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x7 | exact _x13 | exact _x14 | exact _x15
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x3 | exact _x8 | exact _x17 | exact _x18
theorem c1415 (_x7 : ¬ p false 1 2) (_x13 : ¬ p false 2 4) (_x14 : ¬ p false 2 5) (_x15 : ¬ p false 2 6) (_x3 : ¬ p false 0 3) (_x8 : ¬ p false 1 3) (_x16 : ¬ p false 3 4) (_x18 : ¬ p false 3 6) : False := by
  apply h.fail false 2 3 0 5 0 1 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x7 | exact _x13 | exact _x14 | exact _x15
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x3 | exact _x8 | exact _x16 | exact _x18
theorem c1416 (_x7 : ¬ p false 1 2) (_x13 : ¬ p false 2 4) (_x14 : ¬ p false 2 5) (_x15 : ¬ p false 2 6) (_x3 : ¬ p false 0 3) (_x8 : ¬ p false 1 3) (_x16 : ¬ p false 3 4) (_x17 : ¬ p false 3 5) : False := by
  apply h.fail false 2 3 0 6 0 1 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x7 | exact _x13 | exact _x14 | exact _x15
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x3 | exact _x8 | exact _x16 | exact _x17
theorem c1417 (_x2 : ¬ p false 0 2) (_x13 : ¬ p false 2 4) (_x14 : ¬ p false 2 5) (_x15 : ¬ p false 2 6) (_x8 : ¬ p false 1 3) (_x16 : ¬ p false 3 4) (_x17 : ¬ p false 3 5) (_x18 : ¬ p false 3 6) : False := by
  apply h.fail false 2 3 1 0 0 1 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x2 | exact _x13 | exact _x14 | exact _x15
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x8 | exact _x16 | exact _x17 | exact _x18
theorem c1418 (_x2 : ¬ p false 0 2) (_x13 : ¬ p false 2 4) (_x14 : ¬ p false 2 5) (_x15 : ¬ p false 2 6) (_x3 : ¬ p false 0 3) (_x16 : ¬ p false 3 4) (_x17 : ¬ p false 3 5) (_x18 : ¬ p false 3 6) : False := by
  apply h.fail false 2 3 1 1 0 1 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x2 | exact _x13 | exact _x14 | exact _x15
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x3 | exact _x16 | exact _x17 | exact _x18
theorem c1419 (_x2 : ¬ p false 0 2) (_x13 : ¬ p false 2 4) (_x14 : ¬ p false 2 5) (_x15 : ¬ p false 2 6) (_x3 : ¬ p false 0 3) (_x8 : ¬ p false 1 3) (_x17 : ¬ p false 3 5) (_x18 : ¬ p false 3 6) : False := by
  apply h.fail false 2 3 1 4 0 1 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x2 | exact _x13 | exact _x14 | exact _x15
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x3 | exact _x8 | exact _x17 | exact _x18
theorem c1420 (_x2 : ¬ p false 0 2) (_x13 : ¬ p false 2 4) (_x14 : ¬ p false 2 5) (_x15 : ¬ p false 2 6) (_x3 : ¬ p false 0 3) (_x8 : ¬ p false 1 3) (_x16 : ¬ p false 3 4) (_x18 : ¬ p false 3 6) : False := by
  apply h.fail false 2 3 1 5 0 1 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x2 | exact _x13 | exact _x14 | exact _x15
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x3 | exact _x8 | exact _x16 | exact _x18
theorem c1421 (_x2 : ¬ p false 0 2) (_x13 : ¬ p false 2 4) (_x14 : ¬ p false 2 5) (_x15 : ¬ p false 2 6) (_x3 : ¬ p false 0 3) (_x8 : ¬ p false 1 3) (_x16 : ¬ p false 3 4) (_x17 : ¬ p false 3 5) : False := by
  apply h.fail false 2 3 1 6 0 1 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x2 | exact _x13 | exact _x14 | exact _x15
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x3 | exact _x8 | exact _x16 | exact _x17
theorem c1422 (_x2 : ¬ p false 0 2) (_x7 : ¬ p false 1 2) (_x14 : ¬ p false 2 5) (_x15 : ¬ p false 2 6) (_x8 : ¬ p false 1 3) (_x16 : ¬ p false 3 4) (_x17 : ¬ p false 3 5) (_x18 : ¬ p false 3 6) : False := by
  apply h.fail false 2 3 4 0 0 1 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x2 | exact _x7 | exact _x14 | exact _x15
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x8 | exact _x16 | exact _x17 | exact _x18
theorem c1423 (_x2 : ¬ p false 0 2) (_x7 : ¬ p false 1 2) (_x14 : ¬ p false 2 5) (_x15 : ¬ p false 2 6) (_x3 : ¬ p false 0 3) (_x16 : ¬ p false 3 4) (_x17 : ¬ p false 3 5) (_x18 : ¬ p false 3 6) : False := by
  apply h.fail false 2 3 4 1 0 1 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x2 | exact _x7 | exact _x14 | exact _x15
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x3 | exact _x16 | exact _x17 | exact _x18
theorem c1424 (_x2 : ¬ p false 0 2) (_x7 : ¬ p false 1 2) (_x14 : ¬ p false 2 5) (_x15 : ¬ p false 2 6) (_x3 : ¬ p false 0 3) (_x8 : ¬ p false 1 3) (_x17 : ¬ p false 3 5) (_x18 : ¬ p false 3 6) : False := by
  apply h.fail false 2 3 4 4 0 1 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x2 | exact _x7 | exact _x14 | exact _x15
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x3 | exact _x8 | exact _x17 | exact _x18
theorem c1425 (_x2 : ¬ p false 0 2) (_x7 : ¬ p false 1 2) (_x14 : ¬ p false 2 5) (_x15 : ¬ p false 2 6) (_x3 : ¬ p false 0 3) (_x8 : ¬ p false 1 3) (_x16 : ¬ p false 3 4) (_x18 : ¬ p false 3 6) : False := by
  apply h.fail false 2 3 4 5 0 1 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x2 | exact _x7 | exact _x14 | exact _x15
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x3 | exact _x8 | exact _x16 | exact _x18
theorem c1426 (_x2 : ¬ p false 0 2) (_x7 : ¬ p false 1 2) (_x14 : ¬ p false 2 5) (_x15 : ¬ p false 2 6) (_x3 : ¬ p false 0 3) (_x8 : ¬ p false 1 3) (_x16 : ¬ p false 3 4) (_x17 : ¬ p false 3 5) : False := by
  apply h.fail false 2 3 4 6 0 1 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x2 | exact _x7 | exact _x14 | exact _x15
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x3 | exact _x8 | exact _x16 | exact _x17
theorem c1427 (_x2 : ¬ p false 0 2) (_x7 : ¬ p false 1 2) (_x13 : ¬ p false 2 4) (_x15 : ¬ p false 2 6) (_x8 : ¬ p false 1 3) (_x16 : ¬ p false 3 4) (_x17 : ¬ p false 3 5) (_x18 : ¬ p false 3 6) : False := by
  apply h.fail false 2 3 5 0 0 1 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x2 | exact _x7 | exact _x13 | exact _x15
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x8 | exact _x16 | exact _x17 | exact _x18
theorem c1428 (_x2 : ¬ p false 0 2) (_x7 : ¬ p false 1 2) (_x13 : ¬ p false 2 4) (_x15 : ¬ p false 2 6) (_x3 : ¬ p false 0 3) (_x16 : ¬ p false 3 4) (_x17 : ¬ p false 3 5) (_x18 : ¬ p false 3 6) : False := by
  apply h.fail false 2 3 5 1 0 1 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x2 | exact _x7 | exact _x13 | exact _x15
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x3 | exact _x16 | exact _x17 | exact _x18
theorem c1429 (_x2 : ¬ p false 0 2) (_x7 : ¬ p false 1 2) (_x13 : ¬ p false 2 4) (_x15 : ¬ p false 2 6) (_x3 : ¬ p false 0 3) (_x8 : ¬ p false 1 3) (_x17 : ¬ p false 3 5) (_x18 : ¬ p false 3 6) : False := by
  apply h.fail false 2 3 5 4 0 1 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x2 | exact _x7 | exact _x13 | exact _x15
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x3 | exact _x8 | exact _x17 | exact _x18
theorem c1430 (_x2 : ¬ p false 0 2) (_x7 : ¬ p false 1 2) (_x13 : ¬ p false 2 4) (_x15 : ¬ p false 2 6) (_x3 : ¬ p false 0 3) (_x8 : ¬ p false 1 3) (_x16 : ¬ p false 3 4) (_x18 : ¬ p false 3 6) : False := by
  apply h.fail false 2 3 5 5 0 1 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x2 | exact _x7 | exact _x13 | exact _x15
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x3 | exact _x8 | exact _x16 | exact _x18
theorem c1431 (_x2 : ¬ p false 0 2) (_x7 : ¬ p false 1 2) (_x13 : ¬ p false 2 4) (_x15 : ¬ p false 2 6) (_x3 : ¬ p false 0 3) (_x8 : ¬ p false 1 3) (_x16 : ¬ p false 3 4) (_x17 : ¬ p false 3 5) : False := by
  apply h.fail false 2 3 5 6 0 1 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x2 | exact _x7 | exact _x13 | exact _x15
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x3 | exact _x8 | exact _x16 | exact _x17
theorem c1432 (_x2 : ¬ p false 0 2) (_x7 : ¬ p false 1 2) (_x13 : ¬ p false 2 4) (_x14 : ¬ p false 2 5) (_x8 : ¬ p false 1 3) (_x16 : ¬ p false 3 4) (_x17 : ¬ p false 3 5) (_x18 : ¬ p false 3 6) : False := by
  apply h.fail false 2 3 6 0 0 1 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x2 | exact _x7 | exact _x13 | exact _x14
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x8 | exact _x16 | exact _x17 | exact _x18
theorem c1433 (_x2 : ¬ p false 0 2) (_x7 : ¬ p false 1 2) (_x13 : ¬ p false 2 4) (_x14 : ¬ p false 2 5) (_x3 : ¬ p false 0 3) (_x16 : ¬ p false 3 4) (_x17 : ¬ p false 3 5) (_x18 : ¬ p false 3 6) : False := by
  apply h.fail false 2 3 6 1 0 1 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x2 | exact _x7 | exact _x13 | exact _x14
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x3 | exact _x16 | exact _x17 | exact _x18
theorem c1434 (_x2 : ¬ p false 0 2) (_x7 : ¬ p false 1 2) (_x13 : ¬ p false 2 4) (_x14 : ¬ p false 2 5) (_x3 : ¬ p false 0 3) (_x8 : ¬ p false 1 3) (_x17 : ¬ p false 3 5) (_x18 : ¬ p false 3 6) : False := by
  apply h.fail false 2 3 6 4 0 1 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x2 | exact _x7 | exact _x13 | exact _x14
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x3 | exact _x8 | exact _x17 | exact _x18
theorem c1435 (_x2 : ¬ p false 0 2) (_x7 : ¬ p false 1 2) (_x13 : ¬ p false 2 4) (_x14 : ¬ p false 2 5) (_x3 : ¬ p false 0 3) (_x8 : ¬ p false 1 3) (_x16 : ¬ p false 3 4) (_x18 : ¬ p false 3 6) : False := by
  apply h.fail false 2 3 6 5 0 1 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x2 | exact _x7 | exact _x13 | exact _x14
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x3 | exact _x8 | exact _x16 | exact _x18
theorem c1436 (_x2 : ¬ p false 0 2) (_x7 : ¬ p false 1 2) (_x13 : ¬ p false 2 4) (_x14 : ¬ p false 2 5) (_x3 : ¬ p false 0 3) (_x8 : ¬ p false 1 3) (_x16 : ¬ p false 3 4) (_x17 : ¬ p false 3 5) : False := by
  apply h.fail false 2 3 6 6 0 1 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x2 | exact _x7 | exact _x13 | exact _x14
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x3 | exact _x8 | exact _x16 | exact _x17
theorem c1437 (_x28 : ¬ p true 1 2) (_x34 : ¬ p true 2 4) (_x35 : ¬ p true 2 5) (_x36 : ¬ p true 2 6) (_x29 : ¬ p true 1 3) (_x37 : ¬ p true 3 4) (_x38 : ¬ p true 3 5) (_x39 : ¬ p true 3 6) : False := by
  apply h.fail true 2 3 0 0 0 1 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x28 | exact _x34 | exact _x35 | exact _x36
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x29 | exact _x37 | exact _x38 | exact _x39
theorem c1438 (_x28 : ¬ p true 1 2) (_x34 : ¬ p true 2 4) (_x35 : ¬ p true 2 5) (_x36 : ¬ p true 2 6) (_x24 : ¬ p true 0 3) (_x37 : ¬ p true 3 4) (_x38 : ¬ p true 3 5) (_x39 : ¬ p true 3 6) : False := by
  apply h.fail true 2 3 0 1 0 1 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x28 | exact _x34 | exact _x35 | exact _x36
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x24 | exact _x37 | exact _x38 | exact _x39
theorem c1439 (_x28 : ¬ p true 1 2) (_x34 : ¬ p true 2 4) (_x35 : ¬ p true 2 5) (_x36 : ¬ p true 2 6) (_x24 : ¬ p true 0 3) (_x29 : ¬ p true 1 3) (_x38 : ¬ p true 3 5) (_x39 : ¬ p true 3 6) : False := by
  apply h.fail true 2 3 0 4 0 1 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x28 | exact _x34 | exact _x35 | exact _x36
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x24 | exact _x29 | exact _x38 | exact _x39
theorem c1440 (_x28 : ¬ p true 1 2) (_x34 : ¬ p true 2 4) (_x35 : ¬ p true 2 5) (_x36 : ¬ p true 2 6) (_x24 : ¬ p true 0 3) (_x29 : ¬ p true 1 3) (_x37 : ¬ p true 3 4) (_x39 : ¬ p true 3 6) : False := by
  apply h.fail true 2 3 0 5 0 1 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x28 | exact _x34 | exact _x35 | exact _x36
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x24 | exact _x29 | exact _x37 | exact _x39
theorem c1441 (_x28 : ¬ p true 1 2) (_x34 : ¬ p true 2 4) (_x35 : ¬ p true 2 5) (_x36 : ¬ p true 2 6) (_x24 : ¬ p true 0 3) (_x29 : ¬ p true 1 3) (_x37 : ¬ p true 3 4) (_x38 : ¬ p true 3 5) : False := by
  apply h.fail true 2 3 0 6 0 1 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x28 | exact _x34 | exact _x35 | exact _x36
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x24 | exact _x29 | exact _x37 | exact _x38
theorem c1442 (_x23 : ¬ p true 0 2) (_x34 : ¬ p true 2 4) (_x35 : ¬ p true 2 5) (_x36 : ¬ p true 2 6) (_x29 : ¬ p true 1 3) (_x37 : ¬ p true 3 4) (_x38 : ¬ p true 3 5) (_x39 : ¬ p true 3 6) : False := by
  apply h.fail true 2 3 1 0 0 1 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x23 | exact _x34 | exact _x35 | exact _x36
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x29 | exact _x37 | exact _x38 | exact _x39
theorem c1443 (_x23 : ¬ p true 0 2) (_x34 : ¬ p true 2 4) (_x35 : ¬ p true 2 5) (_x36 : ¬ p true 2 6) (_x24 : ¬ p true 0 3) (_x37 : ¬ p true 3 4) (_x38 : ¬ p true 3 5) (_x39 : ¬ p true 3 6) : False := by
  apply h.fail true 2 3 1 1 0 1 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x23 | exact _x34 | exact _x35 | exact _x36
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x24 | exact _x37 | exact _x38 | exact _x39
theorem c1444 (_x23 : ¬ p true 0 2) (_x34 : ¬ p true 2 4) (_x35 : ¬ p true 2 5) (_x36 : ¬ p true 2 6) (_x24 : ¬ p true 0 3) (_x29 : ¬ p true 1 3) (_x38 : ¬ p true 3 5) (_x39 : ¬ p true 3 6) : False := by
  apply h.fail true 2 3 1 4 0 1 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x23 | exact _x34 | exact _x35 | exact _x36
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x24 | exact _x29 | exact _x38 | exact _x39
theorem c1445 (_x23 : ¬ p true 0 2) (_x34 : ¬ p true 2 4) (_x35 : ¬ p true 2 5) (_x36 : ¬ p true 2 6) (_x24 : ¬ p true 0 3) (_x29 : ¬ p true 1 3) (_x37 : ¬ p true 3 4) (_x39 : ¬ p true 3 6) : False := by
  apply h.fail true 2 3 1 5 0 1 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x23 | exact _x34 | exact _x35 | exact _x36
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x24 | exact _x29 | exact _x37 | exact _x39
theorem c1446 (_x23 : ¬ p true 0 2) (_x34 : ¬ p true 2 4) (_x35 : ¬ p true 2 5) (_x36 : ¬ p true 2 6) (_x24 : ¬ p true 0 3) (_x29 : ¬ p true 1 3) (_x37 : ¬ p true 3 4) (_x38 : ¬ p true 3 5) : False := by
  apply h.fail true 2 3 1 6 0 1 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x23 | exact _x34 | exact _x35 | exact _x36
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x24 | exact _x29 | exact _x37 | exact _x38
theorem c1447 (_x23 : ¬ p true 0 2) (_x28 : ¬ p true 1 2) (_x35 : ¬ p true 2 5) (_x36 : ¬ p true 2 6) (_x29 : ¬ p true 1 3) (_x37 : ¬ p true 3 4) (_x38 : ¬ p true 3 5) (_x39 : ¬ p true 3 6) : False := by
  apply h.fail true 2 3 4 0 0 1 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x23 | exact _x28 | exact _x35 | exact _x36
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x29 | exact _x37 | exact _x38 | exact _x39
theorem c1448 (_x23 : ¬ p true 0 2) (_x28 : ¬ p true 1 2) (_x35 : ¬ p true 2 5) (_x36 : ¬ p true 2 6) (_x24 : ¬ p true 0 3) (_x37 : ¬ p true 3 4) (_x38 : ¬ p true 3 5) (_x39 : ¬ p true 3 6) : False := by
  apply h.fail true 2 3 4 1 0 1 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x23 | exact _x28 | exact _x35 | exact _x36
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x24 | exact _x37 | exact _x38 | exact _x39
theorem c1449 (_x23 : ¬ p true 0 2) (_x28 : ¬ p true 1 2) (_x35 : ¬ p true 2 5) (_x36 : ¬ p true 2 6) (_x24 : ¬ p true 0 3) (_x29 : ¬ p true 1 3) (_x38 : ¬ p true 3 5) (_x39 : ¬ p true 3 6) : False := by
  apply h.fail true 2 3 4 4 0 1 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x23 | exact _x28 | exact _x35 | exact _x36
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x24 | exact _x29 | exact _x38 | exact _x39
theorem c1450 (_x23 : ¬ p true 0 2) (_x28 : ¬ p true 1 2) (_x35 : ¬ p true 2 5) (_x36 : ¬ p true 2 6) (_x24 : ¬ p true 0 3) (_x29 : ¬ p true 1 3) (_x37 : ¬ p true 3 4) (_x39 : ¬ p true 3 6) : False := by
  apply h.fail true 2 3 4 5 0 1 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x23 | exact _x28 | exact _x35 | exact _x36
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x24 | exact _x29 | exact _x37 | exact _x39
theorem c1451 (_x23 : ¬ p true 0 2) (_x28 : ¬ p true 1 2) (_x35 : ¬ p true 2 5) (_x36 : ¬ p true 2 6) (_x24 : ¬ p true 0 3) (_x29 : ¬ p true 1 3) (_x37 : ¬ p true 3 4) (_x38 : ¬ p true 3 5) : False := by
  apply h.fail true 2 3 4 6 0 1 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x23 | exact _x28 | exact _x35 | exact _x36
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x24 | exact _x29 | exact _x37 | exact _x38
theorem c1452 (_x23 : ¬ p true 0 2) (_x28 : ¬ p true 1 2) (_x34 : ¬ p true 2 4) (_x36 : ¬ p true 2 6) (_x29 : ¬ p true 1 3) (_x37 : ¬ p true 3 4) (_x38 : ¬ p true 3 5) (_x39 : ¬ p true 3 6) : False := by
  apply h.fail true 2 3 5 0 0 1 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x23 | exact _x28 | exact _x34 | exact _x36
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x29 | exact _x37 | exact _x38 | exact _x39
theorem c1453 (_x23 : ¬ p true 0 2) (_x28 : ¬ p true 1 2) (_x34 : ¬ p true 2 4) (_x36 : ¬ p true 2 6) (_x24 : ¬ p true 0 3) (_x37 : ¬ p true 3 4) (_x38 : ¬ p true 3 5) (_x39 : ¬ p true 3 6) : False := by
  apply h.fail true 2 3 5 1 0 1 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x23 | exact _x28 | exact _x34 | exact _x36
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x24 | exact _x37 | exact _x38 | exact _x39
theorem c1454 (_x23 : ¬ p true 0 2) (_x28 : ¬ p true 1 2) (_x34 : ¬ p true 2 4) (_x36 : ¬ p true 2 6) (_x24 : ¬ p true 0 3) (_x29 : ¬ p true 1 3) (_x38 : ¬ p true 3 5) (_x39 : ¬ p true 3 6) : False := by
  apply h.fail true 2 3 5 4 0 1 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x23 | exact _x28 | exact _x34 | exact _x36
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x24 | exact _x29 | exact _x38 | exact _x39
theorem c1455 (_x23 : ¬ p true 0 2) (_x28 : ¬ p true 1 2) (_x34 : ¬ p true 2 4) (_x36 : ¬ p true 2 6) (_x24 : ¬ p true 0 3) (_x29 : ¬ p true 1 3) (_x37 : ¬ p true 3 4) (_x39 : ¬ p true 3 6) : False := by
  apply h.fail true 2 3 5 5 0 1 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x23 | exact _x28 | exact _x34 | exact _x36
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x24 | exact _x29 | exact _x37 | exact _x39
theorem c1456 (_x23 : ¬ p true 0 2) (_x28 : ¬ p true 1 2) (_x34 : ¬ p true 2 4) (_x36 : ¬ p true 2 6) (_x24 : ¬ p true 0 3) (_x29 : ¬ p true 1 3) (_x37 : ¬ p true 3 4) (_x38 : ¬ p true 3 5) : False := by
  apply h.fail true 2 3 5 6 0 1 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x23 | exact _x28 | exact _x34 | exact _x36
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x24 | exact _x29 | exact _x37 | exact _x38
theorem c1457 (_x23 : ¬ p true 0 2) (_x28 : ¬ p true 1 2) (_x34 : ¬ p true 2 4) (_x35 : ¬ p true 2 5) (_x29 : ¬ p true 1 3) (_x37 : ¬ p true 3 4) (_x38 : ¬ p true 3 5) (_x39 : ¬ p true 3 6) : False := by
  apply h.fail true 2 3 6 0 0 1 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x23 | exact _x28 | exact _x34 | exact _x35
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x29 | exact _x37 | exact _x38 | exact _x39
theorem c1458 (_x23 : ¬ p true 0 2) (_x28 : ¬ p true 1 2) (_x34 : ¬ p true 2 4) (_x35 : ¬ p true 2 5) (_x24 : ¬ p true 0 3) (_x37 : ¬ p true 3 4) (_x38 : ¬ p true 3 5) (_x39 : ¬ p true 3 6) : False := by
  apply h.fail true 2 3 6 1 0 1 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x23 | exact _x28 | exact _x34 | exact _x35
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x24 | exact _x37 | exact _x38 | exact _x39
theorem c1459 (_x23 : ¬ p true 0 2) (_x28 : ¬ p true 1 2) (_x34 : ¬ p true 2 4) (_x35 : ¬ p true 2 5) (_x24 : ¬ p true 0 3) (_x29 : ¬ p true 1 3) (_x38 : ¬ p true 3 5) (_x39 : ¬ p true 3 6) : False := by
  apply h.fail true 2 3 6 4 0 1 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x23 | exact _x28 | exact _x34 | exact _x35
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x24 | exact _x29 | exact _x38 | exact _x39
theorem c1460 (_x23 : ¬ p true 0 2) (_x28 : ¬ p true 1 2) (_x34 : ¬ p true 2 4) (_x35 : ¬ p true 2 5) (_x24 : ¬ p true 0 3) (_x29 : ¬ p true 1 3) (_x37 : ¬ p true 3 4) (_x39 : ¬ p true 3 6) : False := by
  apply h.fail true 2 3 6 5 0 1 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x23 | exact _x28 | exact _x34 | exact _x35
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x24 | exact _x29 | exact _x37 | exact _x39
theorem c1461 (_x23 : ¬ p true 0 2) (_x28 : ¬ p true 1 2) (_x34 : ¬ p true 2 4) (_x35 : ¬ p true 2 5) (_x24 : ¬ p true 0 3) (_x29 : ¬ p true 1 3) (_x37 : ¬ p true 3 4) (_x38 : ¬ p true 3 5) : False := by
  apply h.fail true 2 3 6 6 0 1 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x23 | exact _x28 | exact _x34 | exact _x35
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x24 | exact _x29 | exact _x37 | exact _x38
theorem c1462 (_x7 : ¬ p false 1 2) (_x12 : ¬ p false 2 3) (_x14 : ¬ p false 2 5) (_x15 : ¬ p false 2 6) (_x9 : ¬ p false 1 4) (_x16 : ¬ p false 3 4) (_x19 : ¬ p false 4 5) (_x20 : ¬ p false 4 6) : False := by
  apply h.fail false 2 4 0 0 0 1 3 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x7 | exact _x12 | exact _x14 | exact _x15
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x9 | exact _x16 | exact _x19 | exact _x20
theorem c1463 (_x7 : ¬ p false 1 2) (_x12 : ¬ p false 2 3) (_x14 : ¬ p false 2 5) (_x15 : ¬ p false 2 6) (_x4 : ¬ p false 0 4) (_x16 : ¬ p false 3 4) (_x19 : ¬ p false 4 5) (_x20 : ¬ p false 4 6) : False := by
  apply h.fail false 2 4 0 1 0 1 3 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x7 | exact _x12 | exact _x14 | exact _x15
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x4 | exact _x16 | exact _x19 | exact _x20
theorem c1464 (_x7 : ¬ p false 1 2) (_x12 : ¬ p false 2 3) (_x14 : ¬ p false 2 5) (_x15 : ¬ p false 2 6) (_x4 : ¬ p false 0 4) (_x9 : ¬ p false 1 4) (_x19 : ¬ p false 4 5) (_x20 : ¬ p false 4 6) : False := by
  apply h.fail false 2 4 0 3 0 1 3 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x7 | exact _x12 | exact _x14 | exact _x15
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x4 | exact _x9 | exact _x19 | exact _x20
theorem c1465 (_x7 : ¬ p false 1 2) (_x12 : ¬ p false 2 3) (_x14 : ¬ p false 2 5) (_x15 : ¬ p false 2 6) (_x4 : ¬ p false 0 4) (_x9 : ¬ p false 1 4) (_x16 : ¬ p false 3 4) (_x20 : ¬ p false 4 6) : False := by
  apply h.fail false 2 4 0 5 0 1 3 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x7 | exact _x12 | exact _x14 | exact _x15
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x4 | exact _x9 | exact _x16 | exact _x20
theorem c1466 (_x7 : ¬ p false 1 2) (_x12 : ¬ p false 2 3) (_x14 : ¬ p false 2 5) (_x15 : ¬ p false 2 6) (_x4 : ¬ p false 0 4) (_x9 : ¬ p false 1 4) (_x16 : ¬ p false 3 4) (_x19 : ¬ p false 4 5) : False := by
  apply h.fail false 2 4 0 6 0 1 3 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x7 | exact _x12 | exact _x14 | exact _x15
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x4 | exact _x9 | exact _x16 | exact _x19
theorem c1467 (_x2 : ¬ p false 0 2) (_x12 : ¬ p false 2 3) (_x14 : ¬ p false 2 5) (_x15 : ¬ p false 2 6) (_x9 : ¬ p false 1 4) (_x16 : ¬ p false 3 4) (_x19 : ¬ p false 4 5) (_x20 : ¬ p false 4 6) : False := by
  apply h.fail false 2 4 1 0 0 1 3 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x2 | exact _x12 | exact _x14 | exact _x15
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x9 | exact _x16 | exact _x19 | exact _x20
theorem c1468 (_x2 : ¬ p false 0 2) (_x12 : ¬ p false 2 3) (_x14 : ¬ p false 2 5) (_x15 : ¬ p false 2 6) (_x4 : ¬ p false 0 4) (_x16 : ¬ p false 3 4) (_x19 : ¬ p false 4 5) (_x20 : ¬ p false 4 6) : False := by
  apply h.fail false 2 4 1 1 0 1 3 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x2 | exact _x12 | exact _x14 | exact _x15
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x4 | exact _x16 | exact _x19 | exact _x20
theorem c1469 (_x2 : ¬ p false 0 2) (_x12 : ¬ p false 2 3) (_x14 : ¬ p false 2 5) (_x15 : ¬ p false 2 6) (_x4 : ¬ p false 0 4) (_x9 : ¬ p false 1 4) (_x19 : ¬ p false 4 5) (_x20 : ¬ p false 4 6) : False := by
  apply h.fail false 2 4 1 3 0 1 3 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x2 | exact _x12 | exact _x14 | exact _x15
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x4 | exact _x9 | exact _x19 | exact _x20
theorem c1470 (_x2 : ¬ p false 0 2) (_x12 : ¬ p false 2 3) (_x14 : ¬ p false 2 5) (_x15 : ¬ p false 2 6) (_x4 : ¬ p false 0 4) (_x9 : ¬ p false 1 4) (_x16 : ¬ p false 3 4) (_x20 : ¬ p false 4 6) : False := by
  apply h.fail false 2 4 1 5 0 1 3 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x2 | exact _x12 | exact _x14 | exact _x15
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x4 | exact _x9 | exact _x16 | exact _x20
theorem c1471 (_x2 : ¬ p false 0 2) (_x12 : ¬ p false 2 3) (_x14 : ¬ p false 2 5) (_x15 : ¬ p false 2 6) (_x4 : ¬ p false 0 4) (_x9 : ¬ p false 1 4) (_x16 : ¬ p false 3 4) (_x19 : ¬ p false 4 5) : False := by
  apply h.fail false 2 4 1 6 0 1 3 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x2 | exact _x12 | exact _x14 | exact _x15
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x4 | exact _x9 | exact _x16 | exact _x19
theorem c1472 (_x2 : ¬ p false 0 2) (_x7 : ¬ p false 1 2) (_x14 : ¬ p false 2 5) (_x15 : ¬ p false 2 6) (_x9 : ¬ p false 1 4) (_x16 : ¬ p false 3 4) (_x19 : ¬ p false 4 5) (_x20 : ¬ p false 4 6) : False := by
  apply h.fail false 2 4 3 0 0 1 3 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x2 | exact _x7 | exact _x14 | exact _x15
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x9 | exact _x16 | exact _x19 | exact _x20
theorem c1473 (_x2 : ¬ p false 0 2) (_x7 : ¬ p false 1 2) (_x14 : ¬ p false 2 5) (_x15 : ¬ p false 2 6) (_x4 : ¬ p false 0 4) (_x16 : ¬ p false 3 4) (_x19 : ¬ p false 4 5) (_x20 : ¬ p false 4 6) : False := by
  apply h.fail false 2 4 3 1 0 1 3 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x2 | exact _x7 | exact _x14 | exact _x15
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x4 | exact _x16 | exact _x19 | exact _x20
theorem c1474 (_x2 : ¬ p false 0 2) (_x7 : ¬ p false 1 2) (_x14 : ¬ p false 2 5) (_x15 : ¬ p false 2 6) (_x4 : ¬ p false 0 4) (_x9 : ¬ p false 1 4) (_x19 : ¬ p false 4 5) (_x20 : ¬ p false 4 6) : False := by
  apply h.fail false 2 4 3 3 0 1 3 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x2 | exact _x7 | exact _x14 | exact _x15
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x4 | exact _x9 | exact _x19 | exact _x20
theorem c1475 (_x2 : ¬ p false 0 2) (_x7 : ¬ p false 1 2) (_x14 : ¬ p false 2 5) (_x15 : ¬ p false 2 6) (_x4 : ¬ p false 0 4) (_x9 : ¬ p false 1 4) (_x16 : ¬ p false 3 4) (_x20 : ¬ p false 4 6) : False := by
  apply h.fail false 2 4 3 5 0 1 3 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x2 | exact _x7 | exact _x14 | exact _x15
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x4 | exact _x9 | exact _x16 | exact _x20
theorem c1476 (_x2 : ¬ p false 0 2) (_x7 : ¬ p false 1 2) (_x14 : ¬ p false 2 5) (_x15 : ¬ p false 2 6) (_x4 : ¬ p false 0 4) (_x9 : ¬ p false 1 4) (_x16 : ¬ p false 3 4) (_x19 : ¬ p false 4 5) : False := by
  apply h.fail false 2 4 3 6 0 1 3 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x2 | exact _x7 | exact _x14 | exact _x15
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x4 | exact _x9 | exact _x16 | exact _x19
theorem c1477 (_x2 : ¬ p false 0 2) (_x7 : ¬ p false 1 2) (_x12 : ¬ p false 2 3) (_x15 : ¬ p false 2 6) (_x9 : ¬ p false 1 4) (_x16 : ¬ p false 3 4) (_x19 : ¬ p false 4 5) (_x20 : ¬ p false 4 6) : False := by
  apply h.fail false 2 4 5 0 0 1 3 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x2 | exact _x7 | exact _x12 | exact _x15
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x9 | exact _x16 | exact _x19 | exact _x20
theorem c1478 (_x2 : ¬ p false 0 2) (_x7 : ¬ p false 1 2) (_x12 : ¬ p false 2 3) (_x15 : ¬ p false 2 6) (_x4 : ¬ p false 0 4) (_x16 : ¬ p false 3 4) (_x19 : ¬ p false 4 5) (_x20 : ¬ p false 4 6) : False := by
  apply h.fail false 2 4 5 1 0 1 3 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x2 | exact _x7 | exact _x12 | exact _x15
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x4 | exact _x16 | exact _x19 | exact _x20
theorem c1479 (_x2 : ¬ p false 0 2) (_x7 : ¬ p false 1 2) (_x12 : ¬ p false 2 3) (_x15 : ¬ p false 2 6) (_x4 : ¬ p false 0 4) (_x9 : ¬ p false 1 4) (_x19 : ¬ p false 4 5) (_x20 : ¬ p false 4 6) : False := by
  apply h.fail false 2 4 5 3 0 1 3 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x2 | exact _x7 | exact _x12 | exact _x15
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x4 | exact _x9 | exact _x19 | exact _x20
theorem c1480 (_x2 : ¬ p false 0 2) (_x7 : ¬ p false 1 2) (_x12 : ¬ p false 2 3) (_x15 : ¬ p false 2 6) (_x4 : ¬ p false 0 4) (_x9 : ¬ p false 1 4) (_x16 : ¬ p false 3 4) (_x20 : ¬ p false 4 6) : False := by
  apply h.fail false 2 4 5 5 0 1 3 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x2 | exact _x7 | exact _x12 | exact _x15
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x4 | exact _x9 | exact _x16 | exact _x20
theorem c1481 (_x2 : ¬ p false 0 2) (_x7 : ¬ p false 1 2) (_x12 : ¬ p false 2 3) (_x15 : ¬ p false 2 6) (_x4 : ¬ p false 0 4) (_x9 : ¬ p false 1 4) (_x16 : ¬ p false 3 4) (_x19 : ¬ p false 4 5) : False := by
  apply h.fail false 2 4 5 6 0 1 3 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x2 | exact _x7 | exact _x12 | exact _x15
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x4 | exact _x9 | exact _x16 | exact _x19
theorem c1482 (_x2 : ¬ p false 0 2) (_x7 : ¬ p false 1 2) (_x12 : ¬ p false 2 3) (_x14 : ¬ p false 2 5) (_x9 : ¬ p false 1 4) (_x16 : ¬ p false 3 4) (_x19 : ¬ p false 4 5) (_x20 : ¬ p false 4 6) : False := by
  apply h.fail false 2 4 6 0 0 1 3 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x2 | exact _x7 | exact _x12 | exact _x14
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x9 | exact _x16 | exact _x19 | exact _x20
theorem c1483 (_x2 : ¬ p false 0 2) (_x7 : ¬ p false 1 2) (_x12 : ¬ p false 2 3) (_x14 : ¬ p false 2 5) (_x4 : ¬ p false 0 4) (_x16 : ¬ p false 3 4) (_x19 : ¬ p false 4 5) (_x20 : ¬ p false 4 6) : False := by
  apply h.fail false 2 4 6 1 0 1 3 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x2 | exact _x7 | exact _x12 | exact _x14
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x4 | exact _x16 | exact _x19 | exact _x20
theorem c1484 (_x2 : ¬ p false 0 2) (_x7 : ¬ p false 1 2) (_x12 : ¬ p false 2 3) (_x14 : ¬ p false 2 5) (_x4 : ¬ p false 0 4) (_x9 : ¬ p false 1 4) (_x19 : ¬ p false 4 5) (_x20 : ¬ p false 4 6) : False := by
  apply h.fail false 2 4 6 3 0 1 3 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x2 | exact _x7 | exact _x12 | exact _x14
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x4 | exact _x9 | exact _x19 | exact _x20
theorem c1485 (_x2 : ¬ p false 0 2) (_x7 : ¬ p false 1 2) (_x12 : ¬ p false 2 3) (_x14 : ¬ p false 2 5) (_x4 : ¬ p false 0 4) (_x9 : ¬ p false 1 4) (_x16 : ¬ p false 3 4) (_x20 : ¬ p false 4 6) : False := by
  apply h.fail false 2 4 6 5 0 1 3 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x2 | exact _x7 | exact _x12 | exact _x14
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x4 | exact _x9 | exact _x16 | exact _x20
theorem c1486 (_x2 : ¬ p false 0 2) (_x7 : ¬ p false 1 2) (_x12 : ¬ p false 2 3) (_x14 : ¬ p false 2 5) (_x4 : ¬ p false 0 4) (_x9 : ¬ p false 1 4) (_x16 : ¬ p false 3 4) (_x19 : ¬ p false 4 5) : False := by
  apply h.fail false 2 4 6 6 0 1 3 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x2 | exact _x7 | exact _x12 | exact _x14
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x4 | exact _x9 | exact _x16 | exact _x19
theorem c1487 (_x28 : ¬ p true 1 2) (_x33 : ¬ p true 2 3) (_x35 : ¬ p true 2 5) (_x36 : ¬ p true 2 6) (_x30 : ¬ p true 1 4) (_x37 : ¬ p true 3 4) (_x40 : ¬ p true 4 5) (_x41 : ¬ p true 4 6) : False := by
  apply h.fail true 2 4 0 0 0 1 3 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x28 | exact _x33 | exact _x35 | exact _x36
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x30 | exact _x37 | exact _x40 | exact _x41
theorem c1488 (_x28 : ¬ p true 1 2) (_x33 : ¬ p true 2 3) (_x35 : ¬ p true 2 5) (_x36 : ¬ p true 2 6) (_x25 : ¬ p true 0 4) (_x37 : ¬ p true 3 4) (_x40 : ¬ p true 4 5) (_x41 : ¬ p true 4 6) : False := by
  apply h.fail true 2 4 0 1 0 1 3 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x28 | exact _x33 | exact _x35 | exact _x36
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x25 | exact _x37 | exact _x40 | exact _x41
theorem c1489 (_x28 : ¬ p true 1 2) (_x33 : ¬ p true 2 3) (_x35 : ¬ p true 2 5) (_x36 : ¬ p true 2 6) (_x25 : ¬ p true 0 4) (_x30 : ¬ p true 1 4) (_x40 : ¬ p true 4 5) (_x41 : ¬ p true 4 6) : False := by
  apply h.fail true 2 4 0 3 0 1 3 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x28 | exact _x33 | exact _x35 | exact _x36
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x25 | exact _x30 | exact _x40 | exact _x41
theorem c1490 (_x28 : ¬ p true 1 2) (_x33 : ¬ p true 2 3) (_x35 : ¬ p true 2 5) (_x36 : ¬ p true 2 6) (_x25 : ¬ p true 0 4) (_x30 : ¬ p true 1 4) (_x37 : ¬ p true 3 4) (_x41 : ¬ p true 4 6) : False := by
  apply h.fail true 2 4 0 5 0 1 3 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x28 | exact _x33 | exact _x35 | exact _x36
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x25 | exact _x30 | exact _x37 | exact _x41
theorem c1491 (_x28 : ¬ p true 1 2) (_x33 : ¬ p true 2 3) (_x35 : ¬ p true 2 5) (_x36 : ¬ p true 2 6) (_x25 : ¬ p true 0 4) (_x30 : ¬ p true 1 4) (_x37 : ¬ p true 3 4) (_x40 : ¬ p true 4 5) : False := by
  apply h.fail true 2 4 0 6 0 1 3 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x28 | exact _x33 | exact _x35 | exact _x36
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x25 | exact _x30 | exact _x37 | exact _x40
theorem c1492 (_x23 : ¬ p true 0 2) (_x33 : ¬ p true 2 3) (_x35 : ¬ p true 2 5) (_x36 : ¬ p true 2 6) (_x30 : ¬ p true 1 4) (_x37 : ¬ p true 3 4) (_x40 : ¬ p true 4 5) (_x41 : ¬ p true 4 6) : False := by
  apply h.fail true 2 4 1 0 0 1 3 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x23 | exact _x33 | exact _x35 | exact _x36
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x30 | exact _x37 | exact _x40 | exact _x41
theorem c1493 (_x23 : ¬ p true 0 2) (_x33 : ¬ p true 2 3) (_x35 : ¬ p true 2 5) (_x36 : ¬ p true 2 6) (_x25 : ¬ p true 0 4) (_x37 : ¬ p true 3 4) (_x40 : ¬ p true 4 5) (_x41 : ¬ p true 4 6) : False := by
  apply h.fail true 2 4 1 1 0 1 3 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x23 | exact _x33 | exact _x35 | exact _x36
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x25 | exact _x37 | exact _x40 | exact _x41
theorem c1494 (_x23 : ¬ p true 0 2) (_x33 : ¬ p true 2 3) (_x35 : ¬ p true 2 5) (_x36 : ¬ p true 2 6) (_x25 : ¬ p true 0 4) (_x30 : ¬ p true 1 4) (_x40 : ¬ p true 4 5) (_x41 : ¬ p true 4 6) : False := by
  apply h.fail true 2 4 1 3 0 1 3 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x23 | exact _x33 | exact _x35 | exact _x36
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x25 | exact _x30 | exact _x40 | exact _x41
theorem c1495 (_x23 : ¬ p true 0 2) (_x33 : ¬ p true 2 3) (_x35 : ¬ p true 2 5) (_x36 : ¬ p true 2 6) (_x25 : ¬ p true 0 4) (_x30 : ¬ p true 1 4) (_x37 : ¬ p true 3 4) (_x41 : ¬ p true 4 6) : False := by
  apply h.fail true 2 4 1 5 0 1 3 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x23 | exact _x33 | exact _x35 | exact _x36
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x25 | exact _x30 | exact _x37 | exact _x41
theorem c1496 (_x23 : ¬ p true 0 2) (_x33 : ¬ p true 2 3) (_x35 : ¬ p true 2 5) (_x36 : ¬ p true 2 6) (_x25 : ¬ p true 0 4) (_x30 : ¬ p true 1 4) (_x37 : ¬ p true 3 4) (_x40 : ¬ p true 4 5) : False := by
  apply h.fail true 2 4 1 6 0 1 3 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x23 | exact _x33 | exact _x35 | exact _x36
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x25 | exact _x30 | exact _x37 | exact _x40
theorem c1497 (_x23 : ¬ p true 0 2) (_x28 : ¬ p true 1 2) (_x35 : ¬ p true 2 5) (_x36 : ¬ p true 2 6) (_x30 : ¬ p true 1 4) (_x37 : ¬ p true 3 4) (_x40 : ¬ p true 4 5) (_x41 : ¬ p true 4 6) : False := by
  apply h.fail true 2 4 3 0 0 1 3 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x23 | exact _x28 | exact _x35 | exact _x36
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x30 | exact _x37 | exact _x40 | exact _x41
theorem c1498 (_x23 : ¬ p true 0 2) (_x28 : ¬ p true 1 2) (_x35 : ¬ p true 2 5) (_x36 : ¬ p true 2 6) (_x25 : ¬ p true 0 4) (_x37 : ¬ p true 3 4) (_x40 : ¬ p true 4 5) (_x41 : ¬ p true 4 6) : False := by
  apply h.fail true 2 4 3 1 0 1 3 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x23 | exact _x28 | exact _x35 | exact _x36
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x25 | exact _x37 | exact _x40 | exact _x41
theorem c1499 (_x23 : ¬ p true 0 2) (_x28 : ¬ p true 1 2) (_x35 : ¬ p true 2 5) (_x36 : ¬ p true 2 6) (_x25 : ¬ p true 0 4) (_x30 : ¬ p true 1 4) (_x40 : ¬ p true 4 5) (_x41 : ¬ p true 4 6) : False := by
  apply h.fail true 2 4 3 3 0 1 3 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x23 | exact _x28 | exact _x35 | exact _x36
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x25 | exact _x30 | exact _x40 | exact _x41
theorem c1500 (_x23 : ¬ p true 0 2) (_x28 : ¬ p true 1 2) (_x35 : ¬ p true 2 5) (_x36 : ¬ p true 2 6) (_x25 : ¬ p true 0 4) (_x30 : ¬ p true 1 4) (_x37 : ¬ p true 3 4) (_x41 : ¬ p true 4 6) : False := by
  apply h.fail true 2 4 3 5 0 1 3 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x23 | exact _x28 | exact _x35 | exact _x36
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x25 | exact _x30 | exact _x37 | exact _x41
theorem c1501 (_x23 : ¬ p true 0 2) (_x28 : ¬ p true 1 2) (_x35 : ¬ p true 2 5) (_x36 : ¬ p true 2 6) (_x25 : ¬ p true 0 4) (_x30 : ¬ p true 1 4) (_x37 : ¬ p true 3 4) (_x40 : ¬ p true 4 5) : False := by
  apply h.fail true 2 4 3 6 0 1 3 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x23 | exact _x28 | exact _x35 | exact _x36
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x25 | exact _x30 | exact _x37 | exact _x40
theorem c1502 (_x23 : ¬ p true 0 2) (_x28 : ¬ p true 1 2) (_x33 : ¬ p true 2 3) (_x36 : ¬ p true 2 6) (_x30 : ¬ p true 1 4) (_x37 : ¬ p true 3 4) (_x40 : ¬ p true 4 5) (_x41 : ¬ p true 4 6) : False := by
  apply h.fail true 2 4 5 0 0 1 3 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x23 | exact _x28 | exact _x33 | exact _x36
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x30 | exact _x37 | exact _x40 | exact _x41
theorem c1503 (_x23 : ¬ p true 0 2) (_x28 : ¬ p true 1 2) (_x33 : ¬ p true 2 3) (_x36 : ¬ p true 2 6) (_x25 : ¬ p true 0 4) (_x37 : ¬ p true 3 4) (_x40 : ¬ p true 4 5) (_x41 : ¬ p true 4 6) : False := by
  apply h.fail true 2 4 5 1 0 1 3 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x23 | exact _x28 | exact _x33 | exact _x36
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x25 | exact _x37 | exact _x40 | exact _x41
theorem c1504 (_x23 : ¬ p true 0 2) (_x28 : ¬ p true 1 2) (_x33 : ¬ p true 2 3) (_x36 : ¬ p true 2 6) (_x25 : ¬ p true 0 4) (_x30 : ¬ p true 1 4) (_x40 : ¬ p true 4 5) (_x41 : ¬ p true 4 6) : False := by
  apply h.fail true 2 4 5 3 0 1 3 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x23 | exact _x28 | exact _x33 | exact _x36
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x25 | exact _x30 | exact _x40 | exact _x41
theorem c1505 (_x23 : ¬ p true 0 2) (_x28 : ¬ p true 1 2) (_x33 : ¬ p true 2 3) (_x36 : ¬ p true 2 6) (_x25 : ¬ p true 0 4) (_x30 : ¬ p true 1 4) (_x37 : ¬ p true 3 4) (_x41 : ¬ p true 4 6) : False := by
  apply h.fail true 2 4 5 5 0 1 3 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x23 | exact _x28 | exact _x33 | exact _x36
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x25 | exact _x30 | exact _x37 | exact _x41
theorem c1506 (_x23 : ¬ p true 0 2) (_x28 : ¬ p true 1 2) (_x33 : ¬ p true 2 3) (_x36 : ¬ p true 2 6) (_x25 : ¬ p true 0 4) (_x30 : ¬ p true 1 4) (_x37 : ¬ p true 3 4) (_x40 : ¬ p true 4 5) : False := by
  apply h.fail true 2 4 5 6 0 1 3 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x23 | exact _x28 | exact _x33 | exact _x36
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x25 | exact _x30 | exact _x37 | exact _x40
theorem c1507 (_x23 : ¬ p true 0 2) (_x28 : ¬ p true 1 2) (_x33 : ¬ p true 2 3) (_x35 : ¬ p true 2 5) (_x30 : ¬ p true 1 4) (_x37 : ¬ p true 3 4) (_x40 : ¬ p true 4 5) (_x41 : ¬ p true 4 6) : False := by
  apply h.fail true 2 4 6 0 0 1 3 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x23 | exact _x28 | exact _x33 | exact _x35
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x30 | exact _x37 | exact _x40 | exact _x41
theorem c1508 (_x23 : ¬ p true 0 2) (_x28 : ¬ p true 1 2) (_x33 : ¬ p true 2 3) (_x35 : ¬ p true 2 5) (_x25 : ¬ p true 0 4) (_x37 : ¬ p true 3 4) (_x40 : ¬ p true 4 5) (_x41 : ¬ p true 4 6) : False := by
  apply h.fail true 2 4 6 1 0 1 3 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x23 | exact _x28 | exact _x33 | exact _x35
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x25 | exact _x37 | exact _x40 | exact _x41
theorem c1509 (_x23 : ¬ p true 0 2) (_x28 : ¬ p true 1 2) (_x33 : ¬ p true 2 3) (_x35 : ¬ p true 2 5) (_x25 : ¬ p true 0 4) (_x30 : ¬ p true 1 4) (_x40 : ¬ p true 4 5) (_x41 : ¬ p true 4 6) : False := by
  apply h.fail true 2 4 6 3 0 1 3 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x23 | exact _x28 | exact _x33 | exact _x35
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x25 | exact _x30 | exact _x40 | exact _x41
theorem c1510 (_x23 : ¬ p true 0 2) (_x28 : ¬ p true 1 2) (_x33 : ¬ p true 2 3) (_x35 : ¬ p true 2 5) (_x25 : ¬ p true 0 4) (_x30 : ¬ p true 1 4) (_x37 : ¬ p true 3 4) (_x41 : ¬ p true 4 6) : False := by
  apply h.fail true 2 4 6 5 0 1 3 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x23 | exact _x28 | exact _x33 | exact _x35
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x25 | exact _x30 | exact _x37 | exact _x41
theorem c1511 (_x23 : ¬ p true 0 2) (_x28 : ¬ p true 1 2) (_x33 : ¬ p true 2 3) (_x35 : ¬ p true 2 5) (_x25 : ¬ p true 0 4) (_x30 : ¬ p true 1 4) (_x37 : ¬ p true 3 4) (_x40 : ¬ p true 4 5) : False := by
  apply h.fail true 2 4 6 6 0 1 3 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x23 | exact _x28 | exact _x33 | exact _x35
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x25 | exact _x30 | exact _x37 | exact _x40
theorem c1512 (_x7 : ¬ p false 1 2) (_x12 : ¬ p false 2 3) (_x13 : ¬ p false 2 4) (_x15 : ¬ p false 2 6) (_x10 : ¬ p false 1 5) (_x17 : ¬ p false 3 5) (_x19 : ¬ p false 4 5) (_x21 : ¬ p false 5 6) : False := by
  apply h.fail false 2 5 0 0 0 1 3 4 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x7 | exact _x12 | exact _x13 | exact _x15
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x10 | exact _x17 | exact _x19 | exact _x21
theorem c1513 (_x7 : ¬ p false 1 2) (_x12 : ¬ p false 2 3) (_x13 : ¬ p false 2 4) (_x15 : ¬ p false 2 6) (_x5 : ¬ p false 0 5) (_x17 : ¬ p false 3 5) (_x19 : ¬ p false 4 5) (_x21 : ¬ p false 5 6) : False := by
  apply h.fail false 2 5 0 1 0 1 3 4 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x7 | exact _x12 | exact _x13 | exact _x15
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x5 | exact _x17 | exact _x19 | exact _x21
theorem c1514 (_x7 : ¬ p false 1 2) (_x12 : ¬ p false 2 3) (_x13 : ¬ p false 2 4) (_x15 : ¬ p false 2 6) (_x5 : ¬ p false 0 5) (_x10 : ¬ p false 1 5) (_x19 : ¬ p false 4 5) (_x21 : ¬ p false 5 6) : False := by
  apply h.fail false 2 5 0 3 0 1 3 4 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x7 | exact _x12 | exact _x13 | exact _x15
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x5 | exact _x10 | exact _x19 | exact _x21
theorem c1515 (_x7 : ¬ p false 1 2) (_x12 : ¬ p false 2 3) (_x13 : ¬ p false 2 4) (_x15 : ¬ p false 2 6) (_x5 : ¬ p false 0 5) (_x10 : ¬ p false 1 5) (_x17 : ¬ p false 3 5) (_x21 : ¬ p false 5 6) : False := by
  apply h.fail false 2 5 0 4 0 1 3 4 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x7 | exact _x12 | exact _x13 | exact _x15
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x5 | exact _x10 | exact _x17 | exact _x21
theorem c1516 (_x7 : ¬ p false 1 2) (_x12 : ¬ p false 2 3) (_x13 : ¬ p false 2 4) (_x15 : ¬ p false 2 6) (_x5 : ¬ p false 0 5) (_x10 : ¬ p false 1 5) (_x17 : ¬ p false 3 5) (_x19 : ¬ p false 4 5) : False := by
  apply h.fail false 2 5 0 6 0 1 3 4 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x7 | exact _x12 | exact _x13 | exact _x15
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x5 | exact _x10 | exact _x17 | exact _x19
theorem c1517 (_x2 : ¬ p false 0 2) (_x12 : ¬ p false 2 3) (_x13 : ¬ p false 2 4) (_x15 : ¬ p false 2 6) (_x10 : ¬ p false 1 5) (_x17 : ¬ p false 3 5) (_x19 : ¬ p false 4 5) (_x21 : ¬ p false 5 6) : False := by
  apply h.fail false 2 5 1 0 0 1 3 4 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x2 | exact _x12 | exact _x13 | exact _x15
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x10 | exact _x17 | exact _x19 | exact _x21
theorem c1518 (_x2 : ¬ p false 0 2) (_x12 : ¬ p false 2 3) (_x13 : ¬ p false 2 4) (_x15 : ¬ p false 2 6) (_x5 : ¬ p false 0 5) (_x17 : ¬ p false 3 5) (_x19 : ¬ p false 4 5) (_x21 : ¬ p false 5 6) : False := by
  apply h.fail false 2 5 1 1 0 1 3 4 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x2 | exact _x12 | exact _x13 | exact _x15
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x5 | exact _x17 | exact _x19 | exact _x21
theorem c1519 (_x2 : ¬ p false 0 2) (_x12 : ¬ p false 2 3) (_x13 : ¬ p false 2 4) (_x15 : ¬ p false 2 6) (_x5 : ¬ p false 0 5) (_x10 : ¬ p false 1 5) (_x19 : ¬ p false 4 5) (_x21 : ¬ p false 5 6) : False := by
  apply h.fail false 2 5 1 3 0 1 3 4 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x2 | exact _x12 | exact _x13 | exact _x15
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x5 | exact _x10 | exact _x19 | exact _x21
theorem c1520 (_x2 : ¬ p false 0 2) (_x12 : ¬ p false 2 3) (_x13 : ¬ p false 2 4) (_x15 : ¬ p false 2 6) (_x5 : ¬ p false 0 5) (_x10 : ¬ p false 1 5) (_x17 : ¬ p false 3 5) (_x21 : ¬ p false 5 6) : False := by
  apply h.fail false 2 5 1 4 0 1 3 4 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x2 | exact _x12 | exact _x13 | exact _x15
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x5 | exact _x10 | exact _x17 | exact _x21
theorem c1521 (_x2 : ¬ p false 0 2) (_x12 : ¬ p false 2 3) (_x13 : ¬ p false 2 4) (_x15 : ¬ p false 2 6) (_x5 : ¬ p false 0 5) (_x10 : ¬ p false 1 5) (_x17 : ¬ p false 3 5) (_x19 : ¬ p false 4 5) : False := by
  apply h.fail false 2 5 1 6 0 1 3 4 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x2 | exact _x12 | exact _x13 | exact _x15
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x5 | exact _x10 | exact _x17 | exact _x19
theorem c1522 (_x2 : ¬ p false 0 2) (_x7 : ¬ p false 1 2) (_x13 : ¬ p false 2 4) (_x15 : ¬ p false 2 6) (_x10 : ¬ p false 1 5) (_x17 : ¬ p false 3 5) (_x19 : ¬ p false 4 5) (_x21 : ¬ p false 5 6) : False := by
  apply h.fail false 2 5 3 0 0 1 3 4 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x2 | exact _x7 | exact _x13 | exact _x15
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x10 | exact _x17 | exact _x19 | exact _x21
theorem c1523 (_x2 : ¬ p false 0 2) (_x7 : ¬ p false 1 2) (_x13 : ¬ p false 2 4) (_x15 : ¬ p false 2 6) (_x5 : ¬ p false 0 5) (_x17 : ¬ p false 3 5) (_x19 : ¬ p false 4 5) (_x21 : ¬ p false 5 6) : False := by
  apply h.fail false 2 5 3 1 0 1 3 4 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x2 | exact _x7 | exact _x13 | exact _x15
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x5 | exact _x17 | exact _x19 | exact _x21
theorem c1524 (_x2 : ¬ p false 0 2) (_x7 : ¬ p false 1 2) (_x13 : ¬ p false 2 4) (_x15 : ¬ p false 2 6) (_x5 : ¬ p false 0 5) (_x10 : ¬ p false 1 5) (_x19 : ¬ p false 4 5) (_x21 : ¬ p false 5 6) : False := by
  apply h.fail false 2 5 3 3 0 1 3 4 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x2 | exact _x7 | exact _x13 | exact _x15
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x5 | exact _x10 | exact _x19 | exact _x21
theorem c1525 (_x2 : ¬ p false 0 2) (_x7 : ¬ p false 1 2) (_x13 : ¬ p false 2 4) (_x15 : ¬ p false 2 6) (_x5 : ¬ p false 0 5) (_x10 : ¬ p false 1 5) (_x17 : ¬ p false 3 5) (_x21 : ¬ p false 5 6) : False := by
  apply h.fail false 2 5 3 4 0 1 3 4 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x2 | exact _x7 | exact _x13 | exact _x15
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x5 | exact _x10 | exact _x17 | exact _x21
theorem c1526 (_x2 : ¬ p false 0 2) (_x7 : ¬ p false 1 2) (_x13 : ¬ p false 2 4) (_x15 : ¬ p false 2 6) (_x5 : ¬ p false 0 5) (_x10 : ¬ p false 1 5) (_x17 : ¬ p false 3 5) (_x19 : ¬ p false 4 5) : False := by
  apply h.fail false 2 5 3 6 0 1 3 4 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x2 | exact _x7 | exact _x13 | exact _x15
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x5 | exact _x10 | exact _x17 | exact _x19
theorem c1527 (_x2 : ¬ p false 0 2) (_x7 : ¬ p false 1 2) (_x12 : ¬ p false 2 3) (_x15 : ¬ p false 2 6) (_x10 : ¬ p false 1 5) (_x17 : ¬ p false 3 5) (_x19 : ¬ p false 4 5) (_x21 : ¬ p false 5 6) : False := by
  apply h.fail false 2 5 4 0 0 1 3 4 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x2 | exact _x7 | exact _x12 | exact _x15
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x10 | exact _x17 | exact _x19 | exact _x21
theorem c1528 (_x2 : ¬ p false 0 2) (_x7 : ¬ p false 1 2) (_x12 : ¬ p false 2 3) (_x15 : ¬ p false 2 6) (_x5 : ¬ p false 0 5) (_x17 : ¬ p false 3 5) (_x19 : ¬ p false 4 5) (_x21 : ¬ p false 5 6) : False := by
  apply h.fail false 2 5 4 1 0 1 3 4 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x2 | exact _x7 | exact _x12 | exact _x15
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x5 | exact _x17 | exact _x19 | exact _x21
theorem c1529 (_x2 : ¬ p false 0 2) (_x7 : ¬ p false 1 2) (_x12 : ¬ p false 2 3) (_x15 : ¬ p false 2 6) (_x5 : ¬ p false 0 5) (_x10 : ¬ p false 1 5) (_x19 : ¬ p false 4 5) (_x21 : ¬ p false 5 6) : False := by
  apply h.fail false 2 5 4 3 0 1 3 4 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x2 | exact _x7 | exact _x12 | exact _x15
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x5 | exact _x10 | exact _x19 | exact _x21
theorem c1530 (_x2 : ¬ p false 0 2) (_x7 : ¬ p false 1 2) (_x12 : ¬ p false 2 3) (_x15 : ¬ p false 2 6) (_x5 : ¬ p false 0 5) (_x10 : ¬ p false 1 5) (_x17 : ¬ p false 3 5) (_x21 : ¬ p false 5 6) : False := by
  apply h.fail false 2 5 4 4 0 1 3 4 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x2 | exact _x7 | exact _x12 | exact _x15
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x5 | exact _x10 | exact _x17 | exact _x21
theorem c1531 (_x2 : ¬ p false 0 2) (_x7 : ¬ p false 1 2) (_x12 : ¬ p false 2 3) (_x15 : ¬ p false 2 6) (_x5 : ¬ p false 0 5) (_x10 : ¬ p false 1 5) (_x17 : ¬ p false 3 5) (_x19 : ¬ p false 4 5) : False := by
  apply h.fail false 2 5 4 6 0 1 3 4 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x2 | exact _x7 | exact _x12 | exact _x15
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x5 | exact _x10 | exact _x17 | exact _x19
theorem c1532 (_x2 : ¬ p false 0 2) (_x7 : ¬ p false 1 2) (_x12 : ¬ p false 2 3) (_x13 : ¬ p false 2 4) (_x10 : ¬ p false 1 5) (_x17 : ¬ p false 3 5) (_x19 : ¬ p false 4 5) (_x21 : ¬ p false 5 6) : False := by
  apply h.fail false 2 5 6 0 0 1 3 4 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x2 | exact _x7 | exact _x12 | exact _x13
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x10 | exact _x17 | exact _x19 | exact _x21
theorem c1533 (_x2 : ¬ p false 0 2) (_x7 : ¬ p false 1 2) (_x12 : ¬ p false 2 3) (_x13 : ¬ p false 2 4) (_x5 : ¬ p false 0 5) (_x17 : ¬ p false 3 5) (_x19 : ¬ p false 4 5) (_x21 : ¬ p false 5 6) : False := by
  apply h.fail false 2 5 6 1 0 1 3 4 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x2 | exact _x7 | exact _x12 | exact _x13
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x5 | exact _x17 | exact _x19 | exact _x21
theorem c1534 (_x2 : ¬ p false 0 2) (_x7 : ¬ p false 1 2) (_x12 : ¬ p false 2 3) (_x13 : ¬ p false 2 4) (_x5 : ¬ p false 0 5) (_x10 : ¬ p false 1 5) (_x19 : ¬ p false 4 5) (_x21 : ¬ p false 5 6) : False := by
  apply h.fail false 2 5 6 3 0 1 3 4 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x2 | exact _x7 | exact _x12 | exact _x13
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x5 | exact _x10 | exact _x19 | exact _x21
theorem c1535 (_x2 : ¬ p false 0 2) (_x7 : ¬ p false 1 2) (_x12 : ¬ p false 2 3) (_x13 : ¬ p false 2 4) (_x5 : ¬ p false 0 5) (_x10 : ¬ p false 1 5) (_x17 : ¬ p false 3 5) (_x21 : ¬ p false 5 6) : False := by
  apply h.fail false 2 5 6 4 0 1 3 4 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x2 | exact _x7 | exact _x12 | exact _x13
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x5 | exact _x10 | exact _x17 | exact _x21
theorem c1536 (_x2 : ¬ p false 0 2) (_x7 : ¬ p false 1 2) (_x12 : ¬ p false 2 3) (_x13 : ¬ p false 2 4) (_x5 : ¬ p false 0 5) (_x10 : ¬ p false 1 5) (_x17 : ¬ p false 3 5) (_x19 : ¬ p false 4 5) : False := by
  apply h.fail false 2 5 6 6 0 1 3 4 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x2 | exact _x7 | exact _x12 | exact _x13
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x5 | exact _x10 | exact _x17 | exact _x19
theorem c1537 (_x28 : ¬ p true 1 2) (_x33 : ¬ p true 2 3) (_x34 : ¬ p true 2 4) (_x36 : ¬ p true 2 6) (_x31 : ¬ p true 1 5) (_x38 : ¬ p true 3 5) (_x40 : ¬ p true 4 5) (_x42 : ¬ p true 5 6) : False := by
  apply h.fail true 2 5 0 0 0 1 3 4 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x28 | exact _x33 | exact _x34 | exact _x36
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x31 | exact _x38 | exact _x40 | exact _x42
theorem c1538 (_x28 : ¬ p true 1 2) (_x33 : ¬ p true 2 3) (_x34 : ¬ p true 2 4) (_x36 : ¬ p true 2 6) (_x26 : ¬ p true 0 5) (_x38 : ¬ p true 3 5) (_x40 : ¬ p true 4 5) (_x42 : ¬ p true 5 6) : False := by
  apply h.fail true 2 5 0 1 0 1 3 4 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x28 | exact _x33 | exact _x34 | exact _x36
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x26 | exact _x38 | exact _x40 | exact _x42
theorem c1539 (_x28 : ¬ p true 1 2) (_x33 : ¬ p true 2 3) (_x34 : ¬ p true 2 4) (_x36 : ¬ p true 2 6) (_x26 : ¬ p true 0 5) (_x31 : ¬ p true 1 5) (_x40 : ¬ p true 4 5) (_x42 : ¬ p true 5 6) : False := by
  apply h.fail true 2 5 0 3 0 1 3 4 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x28 | exact _x33 | exact _x34 | exact _x36
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x26 | exact _x31 | exact _x40 | exact _x42
theorem c1540 (_x28 : ¬ p true 1 2) (_x33 : ¬ p true 2 3) (_x34 : ¬ p true 2 4) (_x36 : ¬ p true 2 6) (_x26 : ¬ p true 0 5) (_x31 : ¬ p true 1 5) (_x38 : ¬ p true 3 5) (_x42 : ¬ p true 5 6) : False := by
  apply h.fail true 2 5 0 4 0 1 3 4 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x28 | exact _x33 | exact _x34 | exact _x36
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x26 | exact _x31 | exact _x38 | exact _x42
theorem c1541 (_x28 : ¬ p true 1 2) (_x33 : ¬ p true 2 3) (_x34 : ¬ p true 2 4) (_x36 : ¬ p true 2 6) (_x26 : ¬ p true 0 5) (_x31 : ¬ p true 1 5) (_x38 : ¬ p true 3 5) (_x40 : ¬ p true 4 5) : False := by
  apply h.fail true 2 5 0 6 0 1 3 4 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x28 | exact _x33 | exact _x34 | exact _x36
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x26 | exact _x31 | exact _x38 | exact _x40
theorem c1542 (_x23 : ¬ p true 0 2) (_x33 : ¬ p true 2 3) (_x34 : ¬ p true 2 4) (_x36 : ¬ p true 2 6) (_x31 : ¬ p true 1 5) (_x38 : ¬ p true 3 5) (_x40 : ¬ p true 4 5) (_x42 : ¬ p true 5 6) : False := by
  apply h.fail true 2 5 1 0 0 1 3 4 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x23 | exact _x33 | exact _x34 | exact _x36
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x31 | exact _x38 | exact _x40 | exact _x42
theorem c1543 (_x23 : ¬ p true 0 2) (_x33 : ¬ p true 2 3) (_x34 : ¬ p true 2 4) (_x36 : ¬ p true 2 6) (_x26 : ¬ p true 0 5) (_x38 : ¬ p true 3 5) (_x40 : ¬ p true 4 5) (_x42 : ¬ p true 5 6) : False := by
  apply h.fail true 2 5 1 1 0 1 3 4 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x23 | exact _x33 | exact _x34 | exact _x36
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x26 | exact _x38 | exact _x40 | exact _x42
theorem c1544 (_x23 : ¬ p true 0 2) (_x33 : ¬ p true 2 3) (_x34 : ¬ p true 2 4) (_x36 : ¬ p true 2 6) (_x26 : ¬ p true 0 5) (_x31 : ¬ p true 1 5) (_x40 : ¬ p true 4 5) (_x42 : ¬ p true 5 6) : False := by
  apply h.fail true 2 5 1 3 0 1 3 4 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x23 | exact _x33 | exact _x34 | exact _x36
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x26 | exact _x31 | exact _x40 | exact _x42
theorem c1545 (_x23 : ¬ p true 0 2) (_x33 : ¬ p true 2 3) (_x34 : ¬ p true 2 4) (_x36 : ¬ p true 2 6) (_x26 : ¬ p true 0 5) (_x31 : ¬ p true 1 5) (_x38 : ¬ p true 3 5) (_x42 : ¬ p true 5 6) : False := by
  apply h.fail true 2 5 1 4 0 1 3 4 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x23 | exact _x33 | exact _x34 | exact _x36
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x26 | exact _x31 | exact _x38 | exact _x42
theorem c1546 (_x23 : ¬ p true 0 2) (_x33 : ¬ p true 2 3) (_x34 : ¬ p true 2 4) (_x36 : ¬ p true 2 6) (_x26 : ¬ p true 0 5) (_x31 : ¬ p true 1 5) (_x38 : ¬ p true 3 5) (_x40 : ¬ p true 4 5) : False := by
  apply h.fail true 2 5 1 6 0 1 3 4 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x23 | exact _x33 | exact _x34 | exact _x36
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x26 | exact _x31 | exact _x38 | exact _x40
theorem c1547 (_x23 : ¬ p true 0 2) (_x28 : ¬ p true 1 2) (_x34 : ¬ p true 2 4) (_x36 : ¬ p true 2 6) (_x31 : ¬ p true 1 5) (_x38 : ¬ p true 3 5) (_x40 : ¬ p true 4 5) (_x42 : ¬ p true 5 6) : False := by
  apply h.fail true 2 5 3 0 0 1 3 4 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x23 | exact _x28 | exact _x34 | exact _x36
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x31 | exact _x38 | exact _x40 | exact _x42
theorem c1548 (_x23 : ¬ p true 0 2) (_x28 : ¬ p true 1 2) (_x34 : ¬ p true 2 4) (_x36 : ¬ p true 2 6) (_x26 : ¬ p true 0 5) (_x38 : ¬ p true 3 5) (_x40 : ¬ p true 4 5) (_x42 : ¬ p true 5 6) : False := by
  apply h.fail true 2 5 3 1 0 1 3 4 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x23 | exact _x28 | exact _x34 | exact _x36
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x26 | exact _x38 | exact _x40 | exact _x42
theorem c1549 (_x23 : ¬ p true 0 2) (_x28 : ¬ p true 1 2) (_x34 : ¬ p true 2 4) (_x36 : ¬ p true 2 6) (_x26 : ¬ p true 0 5) (_x31 : ¬ p true 1 5) (_x40 : ¬ p true 4 5) (_x42 : ¬ p true 5 6) : False := by
  apply h.fail true 2 5 3 3 0 1 3 4 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x23 | exact _x28 | exact _x34 | exact _x36
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x26 | exact _x31 | exact _x40 | exact _x42
theorem c1550 (_x23 : ¬ p true 0 2) (_x28 : ¬ p true 1 2) (_x34 : ¬ p true 2 4) (_x36 : ¬ p true 2 6) (_x26 : ¬ p true 0 5) (_x31 : ¬ p true 1 5) (_x38 : ¬ p true 3 5) (_x42 : ¬ p true 5 6) : False := by
  apply h.fail true 2 5 3 4 0 1 3 4 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x23 | exact _x28 | exact _x34 | exact _x36
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x26 | exact _x31 | exact _x38 | exact _x42
theorem c1551 (_x23 : ¬ p true 0 2) (_x28 : ¬ p true 1 2) (_x34 : ¬ p true 2 4) (_x36 : ¬ p true 2 6) (_x26 : ¬ p true 0 5) (_x31 : ¬ p true 1 5) (_x38 : ¬ p true 3 5) (_x40 : ¬ p true 4 5) : False := by
  apply h.fail true 2 5 3 6 0 1 3 4 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x23 | exact _x28 | exact _x34 | exact _x36
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x26 | exact _x31 | exact _x38 | exact _x40
theorem c1552 (_x23 : ¬ p true 0 2) (_x28 : ¬ p true 1 2) (_x33 : ¬ p true 2 3) (_x36 : ¬ p true 2 6) (_x31 : ¬ p true 1 5) (_x38 : ¬ p true 3 5) (_x40 : ¬ p true 4 5) (_x42 : ¬ p true 5 6) : False := by
  apply h.fail true 2 5 4 0 0 1 3 4 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x23 | exact _x28 | exact _x33 | exact _x36
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x31 | exact _x38 | exact _x40 | exact _x42
theorem c1553 (_x23 : ¬ p true 0 2) (_x28 : ¬ p true 1 2) (_x33 : ¬ p true 2 3) (_x36 : ¬ p true 2 6) (_x26 : ¬ p true 0 5) (_x38 : ¬ p true 3 5) (_x40 : ¬ p true 4 5) (_x42 : ¬ p true 5 6) : False := by
  apply h.fail true 2 5 4 1 0 1 3 4 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x23 | exact _x28 | exact _x33 | exact _x36
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x26 | exact _x38 | exact _x40 | exact _x42
theorem c1554 (_x23 : ¬ p true 0 2) (_x28 : ¬ p true 1 2) (_x33 : ¬ p true 2 3) (_x36 : ¬ p true 2 6) (_x26 : ¬ p true 0 5) (_x31 : ¬ p true 1 5) (_x40 : ¬ p true 4 5) (_x42 : ¬ p true 5 6) : False := by
  apply h.fail true 2 5 4 3 0 1 3 4 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x23 | exact _x28 | exact _x33 | exact _x36
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x26 | exact _x31 | exact _x40 | exact _x42
theorem c1555 (_x23 : ¬ p true 0 2) (_x28 : ¬ p true 1 2) (_x33 : ¬ p true 2 3) (_x36 : ¬ p true 2 6) (_x26 : ¬ p true 0 5) (_x31 : ¬ p true 1 5) (_x38 : ¬ p true 3 5) (_x42 : ¬ p true 5 6) : False := by
  apply h.fail true 2 5 4 4 0 1 3 4 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x23 | exact _x28 | exact _x33 | exact _x36
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x26 | exact _x31 | exact _x38 | exact _x42
theorem c1556 (_x23 : ¬ p true 0 2) (_x28 : ¬ p true 1 2) (_x33 : ¬ p true 2 3) (_x36 : ¬ p true 2 6) (_x26 : ¬ p true 0 5) (_x31 : ¬ p true 1 5) (_x38 : ¬ p true 3 5) (_x40 : ¬ p true 4 5) : False := by
  apply h.fail true 2 5 4 6 0 1 3 4 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x23 | exact _x28 | exact _x33 | exact _x36
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x26 | exact _x31 | exact _x38 | exact _x40
theorem c1557 (_x23 : ¬ p true 0 2) (_x28 : ¬ p true 1 2) (_x33 : ¬ p true 2 3) (_x34 : ¬ p true 2 4) (_x31 : ¬ p true 1 5) (_x38 : ¬ p true 3 5) (_x40 : ¬ p true 4 5) (_x42 : ¬ p true 5 6) : False := by
  apply h.fail true 2 5 6 0 0 1 3 4 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x23 | exact _x28 | exact _x33 | exact _x34
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x31 | exact _x38 | exact _x40 | exact _x42
theorem c1558 (_x23 : ¬ p true 0 2) (_x28 : ¬ p true 1 2) (_x33 : ¬ p true 2 3) (_x34 : ¬ p true 2 4) (_x26 : ¬ p true 0 5) (_x38 : ¬ p true 3 5) (_x40 : ¬ p true 4 5) (_x42 : ¬ p true 5 6) : False := by
  apply h.fail true 2 5 6 1 0 1 3 4 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x23 | exact _x28 | exact _x33 | exact _x34
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x26 | exact _x38 | exact _x40 | exact _x42
theorem c1559 (_x23 : ¬ p true 0 2) (_x28 : ¬ p true 1 2) (_x33 : ¬ p true 2 3) (_x34 : ¬ p true 2 4) (_x26 : ¬ p true 0 5) (_x31 : ¬ p true 1 5) (_x40 : ¬ p true 4 5) (_x42 : ¬ p true 5 6) : False := by
  apply h.fail true 2 5 6 3 0 1 3 4 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x23 | exact _x28 | exact _x33 | exact _x34
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x26 | exact _x31 | exact _x40 | exact _x42
theorem c1560 (_x23 : ¬ p true 0 2) (_x28 : ¬ p true 1 2) (_x33 : ¬ p true 2 3) (_x34 : ¬ p true 2 4) (_x26 : ¬ p true 0 5) (_x31 : ¬ p true 1 5) (_x38 : ¬ p true 3 5) (_x42 : ¬ p true 5 6) : False := by
  apply h.fail true 2 5 6 4 0 1 3 4 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x23 | exact _x28 | exact _x33 | exact _x34
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x26 | exact _x31 | exact _x38 | exact _x42
theorem c1561 (_x23 : ¬ p true 0 2) (_x28 : ¬ p true 1 2) (_x33 : ¬ p true 2 3) (_x34 : ¬ p true 2 4) (_x26 : ¬ p true 0 5) (_x31 : ¬ p true 1 5) (_x38 : ¬ p true 3 5) (_x40 : ¬ p true 4 5) : False := by
  apply h.fail true 2 5 6 6 0 1 3 4 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x23 | exact _x28 | exact _x33 | exact _x34
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x26 | exact _x31 | exact _x38 | exact _x40
theorem c1562 (_x7 : ¬ p false 1 2) (_x12 : ¬ p false 2 3) (_x13 : ¬ p false 2 4) (_x14 : ¬ p false 2 5) (_x11 : ¬ p false 1 6) (_x18 : ¬ p false 3 6) (_x20 : ¬ p false 4 6) (_x21 : ¬ p false 5 6) : False := by
  apply h.fail false 2 6 0 0 0 1 3 4 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x7 | exact _x12 | exact _x13 | exact _x14
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x11 | exact _x18 | exact _x20 | exact _x21
theorem c1563 (_x7 : ¬ p false 1 2) (_x12 : ¬ p false 2 3) (_x13 : ¬ p false 2 4) (_x14 : ¬ p false 2 5) (_x6 : ¬ p false 0 6) (_x18 : ¬ p false 3 6) (_x20 : ¬ p false 4 6) (_x21 : ¬ p false 5 6) : False := by
  apply h.fail false 2 6 0 1 0 1 3 4 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x7 | exact _x12 | exact _x13 | exact _x14
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x6 | exact _x18 | exact _x20 | exact _x21
theorem c1564 (_x7 : ¬ p false 1 2) (_x12 : ¬ p false 2 3) (_x13 : ¬ p false 2 4) (_x14 : ¬ p false 2 5) (_x6 : ¬ p false 0 6) (_x11 : ¬ p false 1 6) (_x20 : ¬ p false 4 6) (_x21 : ¬ p false 5 6) : False := by
  apply h.fail false 2 6 0 3 0 1 3 4 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x7 | exact _x12 | exact _x13 | exact _x14
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x6 | exact _x11 | exact _x20 | exact _x21
theorem c1565 (_x7 : ¬ p false 1 2) (_x12 : ¬ p false 2 3) (_x13 : ¬ p false 2 4) (_x14 : ¬ p false 2 5) (_x6 : ¬ p false 0 6) (_x11 : ¬ p false 1 6) (_x18 : ¬ p false 3 6) (_x21 : ¬ p false 5 6) : False := by
  apply h.fail false 2 6 0 4 0 1 3 4 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x7 | exact _x12 | exact _x13 | exact _x14
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x6 | exact _x11 | exact _x18 | exact _x21
theorem c1566 (_x7 : ¬ p false 1 2) (_x12 : ¬ p false 2 3) (_x13 : ¬ p false 2 4) (_x14 : ¬ p false 2 5) (_x6 : ¬ p false 0 6) (_x11 : ¬ p false 1 6) (_x18 : ¬ p false 3 6) (_x20 : ¬ p false 4 6) : False := by
  apply h.fail false 2 6 0 5 0 1 3 4 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x7 | exact _x12 | exact _x13 | exact _x14
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x6 | exact _x11 | exact _x18 | exact _x20
theorem c1567 (_x2 : ¬ p false 0 2) (_x12 : ¬ p false 2 3) (_x13 : ¬ p false 2 4) (_x14 : ¬ p false 2 5) (_x11 : ¬ p false 1 6) (_x18 : ¬ p false 3 6) (_x20 : ¬ p false 4 6) (_x21 : ¬ p false 5 6) : False := by
  apply h.fail false 2 6 1 0 0 1 3 4 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x2 | exact _x12 | exact _x13 | exact _x14
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x11 | exact _x18 | exact _x20 | exact _x21
theorem c1568 (_x2 : ¬ p false 0 2) (_x12 : ¬ p false 2 3) (_x13 : ¬ p false 2 4) (_x14 : ¬ p false 2 5) (_x6 : ¬ p false 0 6) (_x18 : ¬ p false 3 6) (_x20 : ¬ p false 4 6) (_x21 : ¬ p false 5 6) : False := by
  apply h.fail false 2 6 1 1 0 1 3 4 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x2 | exact _x12 | exact _x13 | exact _x14
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x6 | exact _x18 | exact _x20 | exact _x21
theorem c1569 (_x2 : ¬ p false 0 2) (_x12 : ¬ p false 2 3) (_x13 : ¬ p false 2 4) (_x14 : ¬ p false 2 5) (_x6 : ¬ p false 0 6) (_x11 : ¬ p false 1 6) (_x20 : ¬ p false 4 6) (_x21 : ¬ p false 5 6) : False := by
  apply h.fail false 2 6 1 3 0 1 3 4 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x2 | exact _x12 | exact _x13 | exact _x14
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x6 | exact _x11 | exact _x20 | exact _x21
theorem c1570 (_x2 : ¬ p false 0 2) (_x12 : ¬ p false 2 3) (_x13 : ¬ p false 2 4) (_x14 : ¬ p false 2 5) (_x6 : ¬ p false 0 6) (_x11 : ¬ p false 1 6) (_x18 : ¬ p false 3 6) (_x21 : ¬ p false 5 6) : False := by
  apply h.fail false 2 6 1 4 0 1 3 4 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x2 | exact _x12 | exact _x13 | exact _x14
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x6 | exact _x11 | exact _x18 | exact _x21
theorem c1571 (_x2 : ¬ p false 0 2) (_x12 : ¬ p false 2 3) (_x13 : ¬ p false 2 4) (_x14 : ¬ p false 2 5) (_x6 : ¬ p false 0 6) (_x11 : ¬ p false 1 6) (_x18 : ¬ p false 3 6) (_x20 : ¬ p false 4 6) : False := by
  apply h.fail false 2 6 1 5 0 1 3 4 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x2 | exact _x12 | exact _x13 | exact _x14
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x6 | exact _x11 | exact _x18 | exact _x20
theorem c1572 (_x2 : ¬ p false 0 2) (_x7 : ¬ p false 1 2) (_x13 : ¬ p false 2 4) (_x14 : ¬ p false 2 5) (_x11 : ¬ p false 1 6) (_x18 : ¬ p false 3 6) (_x20 : ¬ p false 4 6) (_x21 : ¬ p false 5 6) : False := by
  apply h.fail false 2 6 3 0 0 1 3 4 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x2 | exact _x7 | exact _x13 | exact _x14
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x11 | exact _x18 | exact _x20 | exact _x21
theorem c1573 (_x2 : ¬ p false 0 2) (_x7 : ¬ p false 1 2) (_x13 : ¬ p false 2 4) (_x14 : ¬ p false 2 5) (_x6 : ¬ p false 0 6) (_x18 : ¬ p false 3 6) (_x20 : ¬ p false 4 6) (_x21 : ¬ p false 5 6) : False := by
  apply h.fail false 2 6 3 1 0 1 3 4 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x2 | exact _x7 | exact _x13 | exact _x14
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x6 | exact _x18 | exact _x20 | exact _x21
theorem c1574 (_x2 : ¬ p false 0 2) (_x7 : ¬ p false 1 2) (_x13 : ¬ p false 2 4) (_x14 : ¬ p false 2 5) (_x6 : ¬ p false 0 6) (_x11 : ¬ p false 1 6) (_x20 : ¬ p false 4 6) (_x21 : ¬ p false 5 6) : False := by
  apply h.fail false 2 6 3 3 0 1 3 4 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x2 | exact _x7 | exact _x13 | exact _x14
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x6 | exact _x11 | exact _x20 | exact _x21
theorem c1575 (_x2 : ¬ p false 0 2) (_x7 : ¬ p false 1 2) (_x13 : ¬ p false 2 4) (_x14 : ¬ p false 2 5) (_x6 : ¬ p false 0 6) (_x11 : ¬ p false 1 6) (_x18 : ¬ p false 3 6) (_x21 : ¬ p false 5 6) : False := by
  apply h.fail false 2 6 3 4 0 1 3 4 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x2 | exact _x7 | exact _x13 | exact _x14
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x6 | exact _x11 | exact _x18 | exact _x21
theorem c1576 (_x2 : ¬ p false 0 2) (_x7 : ¬ p false 1 2) (_x13 : ¬ p false 2 4) (_x14 : ¬ p false 2 5) (_x6 : ¬ p false 0 6) (_x11 : ¬ p false 1 6) (_x18 : ¬ p false 3 6) (_x20 : ¬ p false 4 6) : False := by
  apply h.fail false 2 6 3 5 0 1 3 4 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x2 | exact _x7 | exact _x13 | exact _x14
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x6 | exact _x11 | exact _x18 | exact _x20
theorem c1577 (_x2 : ¬ p false 0 2) (_x7 : ¬ p false 1 2) (_x12 : ¬ p false 2 3) (_x14 : ¬ p false 2 5) (_x11 : ¬ p false 1 6) (_x18 : ¬ p false 3 6) (_x20 : ¬ p false 4 6) (_x21 : ¬ p false 5 6) : False := by
  apply h.fail false 2 6 4 0 0 1 3 4 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x2 | exact _x7 | exact _x12 | exact _x14
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x11 | exact _x18 | exact _x20 | exact _x21
theorem c1578 (_x2 : ¬ p false 0 2) (_x7 : ¬ p false 1 2) (_x12 : ¬ p false 2 3) (_x14 : ¬ p false 2 5) (_x6 : ¬ p false 0 6) (_x18 : ¬ p false 3 6) (_x20 : ¬ p false 4 6) (_x21 : ¬ p false 5 6) : False := by
  apply h.fail false 2 6 4 1 0 1 3 4 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x2 | exact _x7 | exact _x12 | exact _x14
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x6 | exact _x18 | exact _x20 | exact _x21
theorem c1579 (_x2 : ¬ p false 0 2) (_x7 : ¬ p false 1 2) (_x12 : ¬ p false 2 3) (_x14 : ¬ p false 2 5) (_x6 : ¬ p false 0 6) (_x11 : ¬ p false 1 6) (_x20 : ¬ p false 4 6) (_x21 : ¬ p false 5 6) : False := by
  apply h.fail false 2 6 4 3 0 1 3 4 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x2 | exact _x7 | exact _x12 | exact _x14
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x6 | exact _x11 | exact _x20 | exact _x21
theorem c1580 (_x2 : ¬ p false 0 2) (_x7 : ¬ p false 1 2) (_x12 : ¬ p false 2 3) (_x14 : ¬ p false 2 5) (_x6 : ¬ p false 0 6) (_x11 : ¬ p false 1 6) (_x18 : ¬ p false 3 6) (_x21 : ¬ p false 5 6) : False := by
  apply h.fail false 2 6 4 4 0 1 3 4 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x2 | exact _x7 | exact _x12 | exact _x14
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x6 | exact _x11 | exact _x18 | exact _x21
theorem c1581 (_x2 : ¬ p false 0 2) (_x7 : ¬ p false 1 2) (_x12 : ¬ p false 2 3) (_x14 : ¬ p false 2 5) (_x6 : ¬ p false 0 6) (_x11 : ¬ p false 1 6) (_x18 : ¬ p false 3 6) (_x20 : ¬ p false 4 6) : False := by
  apply h.fail false 2 6 4 5 0 1 3 4 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x2 | exact _x7 | exact _x12 | exact _x14
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x6 | exact _x11 | exact _x18 | exact _x20
theorem c1582 (_x2 : ¬ p false 0 2) (_x7 : ¬ p false 1 2) (_x12 : ¬ p false 2 3) (_x13 : ¬ p false 2 4) (_x11 : ¬ p false 1 6) (_x18 : ¬ p false 3 6) (_x20 : ¬ p false 4 6) (_x21 : ¬ p false 5 6) : False := by
  apply h.fail false 2 6 5 0 0 1 3 4 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x2 | exact _x7 | exact _x12 | exact _x13
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x11 | exact _x18 | exact _x20 | exact _x21
theorem c1583 (_x2 : ¬ p false 0 2) (_x7 : ¬ p false 1 2) (_x12 : ¬ p false 2 3) (_x13 : ¬ p false 2 4) (_x6 : ¬ p false 0 6) (_x18 : ¬ p false 3 6) (_x20 : ¬ p false 4 6) (_x21 : ¬ p false 5 6) : False := by
  apply h.fail false 2 6 5 1 0 1 3 4 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x2 | exact _x7 | exact _x12 | exact _x13
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x6 | exact _x18 | exact _x20 | exact _x21
theorem c1584 (_x2 : ¬ p false 0 2) (_x7 : ¬ p false 1 2) (_x12 : ¬ p false 2 3) (_x13 : ¬ p false 2 4) (_x6 : ¬ p false 0 6) (_x11 : ¬ p false 1 6) (_x20 : ¬ p false 4 6) (_x21 : ¬ p false 5 6) : False := by
  apply h.fail false 2 6 5 3 0 1 3 4 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x2 | exact _x7 | exact _x12 | exact _x13
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x6 | exact _x11 | exact _x20 | exact _x21
theorem c1585 (_x2 : ¬ p false 0 2) (_x7 : ¬ p false 1 2) (_x12 : ¬ p false 2 3) (_x13 : ¬ p false 2 4) (_x6 : ¬ p false 0 6) (_x11 : ¬ p false 1 6) (_x18 : ¬ p false 3 6) (_x21 : ¬ p false 5 6) : False := by
  apply h.fail false 2 6 5 4 0 1 3 4 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x2 | exact _x7 | exact _x12 | exact _x13
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x6 | exact _x11 | exact _x18 | exact _x21
theorem c1586 (_x2 : ¬ p false 0 2) (_x7 : ¬ p false 1 2) (_x12 : ¬ p false 2 3) (_x13 : ¬ p false 2 4) (_x6 : ¬ p false 0 6) (_x11 : ¬ p false 1 6) (_x18 : ¬ p false 3 6) (_x20 : ¬ p false 4 6) : False := by
  apply h.fail false 2 6 5 5 0 1 3 4 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x2 | exact _x7 | exact _x12 | exact _x13
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x6 | exact _x11 | exact _x18 | exact _x20
theorem c1587 (_x28 : ¬ p true 1 2) (_x33 : ¬ p true 2 3) (_x34 : ¬ p true 2 4) (_x35 : ¬ p true 2 5) (_x32 : ¬ p true 1 6) (_x39 : ¬ p true 3 6) (_x41 : ¬ p true 4 6) (_x42 : ¬ p true 5 6) : False := by
  apply h.fail true 2 6 0 0 0 1 3 4 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x28 | exact _x33 | exact _x34 | exact _x35
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x32 | exact _x39 | exact _x41 | exact _x42
theorem c1588 (_x28 : ¬ p true 1 2) (_x33 : ¬ p true 2 3) (_x34 : ¬ p true 2 4) (_x35 : ¬ p true 2 5) (_x27 : ¬ p true 0 6) (_x39 : ¬ p true 3 6) (_x41 : ¬ p true 4 6) (_x42 : ¬ p true 5 6) : False := by
  apply h.fail true 2 6 0 1 0 1 3 4 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x28 | exact _x33 | exact _x34 | exact _x35
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x27 | exact _x39 | exact _x41 | exact _x42
theorem c1589 (_x28 : ¬ p true 1 2) (_x33 : ¬ p true 2 3) (_x34 : ¬ p true 2 4) (_x35 : ¬ p true 2 5) (_x27 : ¬ p true 0 6) (_x32 : ¬ p true 1 6) (_x41 : ¬ p true 4 6) (_x42 : ¬ p true 5 6) : False := by
  apply h.fail true 2 6 0 3 0 1 3 4 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x28 | exact _x33 | exact _x34 | exact _x35
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x27 | exact _x32 | exact _x41 | exact _x42
theorem c1590 (_x28 : ¬ p true 1 2) (_x33 : ¬ p true 2 3) (_x34 : ¬ p true 2 4) (_x35 : ¬ p true 2 5) (_x27 : ¬ p true 0 6) (_x32 : ¬ p true 1 6) (_x39 : ¬ p true 3 6) (_x42 : ¬ p true 5 6) : False := by
  apply h.fail true 2 6 0 4 0 1 3 4 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x28 | exact _x33 | exact _x34 | exact _x35
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x27 | exact _x32 | exact _x39 | exact _x42
theorem c1591 (_x28 : ¬ p true 1 2) (_x33 : ¬ p true 2 3) (_x34 : ¬ p true 2 4) (_x35 : ¬ p true 2 5) (_x27 : ¬ p true 0 6) (_x32 : ¬ p true 1 6) (_x39 : ¬ p true 3 6) (_x41 : ¬ p true 4 6) : False := by
  apply h.fail true 2 6 0 5 0 1 3 4 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x28 | exact _x33 | exact _x34 | exact _x35
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x27 | exact _x32 | exact _x39 | exact _x41
theorem c1592 (_x23 : ¬ p true 0 2) (_x33 : ¬ p true 2 3) (_x34 : ¬ p true 2 4) (_x35 : ¬ p true 2 5) (_x32 : ¬ p true 1 6) (_x39 : ¬ p true 3 6) (_x41 : ¬ p true 4 6) (_x42 : ¬ p true 5 6) : False := by
  apply h.fail true 2 6 1 0 0 1 3 4 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x23 | exact _x33 | exact _x34 | exact _x35
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x32 | exact _x39 | exact _x41 | exact _x42
theorem c1593 (_x23 : ¬ p true 0 2) (_x33 : ¬ p true 2 3) (_x34 : ¬ p true 2 4) (_x35 : ¬ p true 2 5) (_x27 : ¬ p true 0 6) (_x39 : ¬ p true 3 6) (_x41 : ¬ p true 4 6) (_x42 : ¬ p true 5 6) : False := by
  apply h.fail true 2 6 1 1 0 1 3 4 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x23 | exact _x33 | exact _x34 | exact _x35
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x27 | exact _x39 | exact _x41 | exact _x42
theorem c1594 (_x23 : ¬ p true 0 2) (_x33 : ¬ p true 2 3) (_x34 : ¬ p true 2 4) (_x35 : ¬ p true 2 5) (_x27 : ¬ p true 0 6) (_x32 : ¬ p true 1 6) (_x41 : ¬ p true 4 6) (_x42 : ¬ p true 5 6) : False := by
  apply h.fail true 2 6 1 3 0 1 3 4 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x23 | exact _x33 | exact _x34 | exact _x35
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x27 | exact _x32 | exact _x41 | exact _x42
theorem c1595 (_x23 : ¬ p true 0 2) (_x33 : ¬ p true 2 3) (_x34 : ¬ p true 2 4) (_x35 : ¬ p true 2 5) (_x27 : ¬ p true 0 6) (_x32 : ¬ p true 1 6) (_x39 : ¬ p true 3 6) (_x42 : ¬ p true 5 6) : False := by
  apply h.fail true 2 6 1 4 0 1 3 4 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x23 | exact _x33 | exact _x34 | exact _x35
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x27 | exact _x32 | exact _x39 | exact _x42
theorem c1596 (_x23 : ¬ p true 0 2) (_x33 : ¬ p true 2 3) (_x34 : ¬ p true 2 4) (_x35 : ¬ p true 2 5) (_x27 : ¬ p true 0 6) (_x32 : ¬ p true 1 6) (_x39 : ¬ p true 3 6) (_x41 : ¬ p true 4 6) : False := by
  apply h.fail true 2 6 1 5 0 1 3 4 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x23 | exact _x33 | exact _x34 | exact _x35
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x27 | exact _x32 | exact _x39 | exact _x41
theorem c1597 (_x23 : ¬ p true 0 2) (_x28 : ¬ p true 1 2) (_x34 : ¬ p true 2 4) (_x35 : ¬ p true 2 5) (_x32 : ¬ p true 1 6) (_x39 : ¬ p true 3 6) (_x41 : ¬ p true 4 6) (_x42 : ¬ p true 5 6) : False := by
  apply h.fail true 2 6 3 0 0 1 3 4 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x23 | exact _x28 | exact _x34 | exact _x35
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x32 | exact _x39 | exact _x41 | exact _x42
theorem c1598 (_x23 : ¬ p true 0 2) (_x28 : ¬ p true 1 2) (_x34 : ¬ p true 2 4) (_x35 : ¬ p true 2 5) (_x27 : ¬ p true 0 6) (_x39 : ¬ p true 3 6) (_x41 : ¬ p true 4 6) (_x42 : ¬ p true 5 6) : False := by
  apply h.fail true 2 6 3 1 0 1 3 4 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x23 | exact _x28 | exact _x34 | exact _x35
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x27 | exact _x39 | exact _x41 | exact _x42
theorem c1599 (_x23 : ¬ p true 0 2) (_x28 : ¬ p true 1 2) (_x34 : ¬ p true 2 4) (_x35 : ¬ p true 2 5) (_x27 : ¬ p true 0 6) (_x32 : ¬ p true 1 6) (_x41 : ¬ p true 4 6) (_x42 : ¬ p true 5 6) : False := by
  apply h.fail true 2 6 3 3 0 1 3 4 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x23 | exact _x28 | exact _x34 | exact _x35
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x27 | exact _x32 | exact _x41 | exact _x42
theorem c1600 (_x23 : ¬ p true 0 2) (_x28 : ¬ p true 1 2) (_x34 : ¬ p true 2 4) (_x35 : ¬ p true 2 5) (_x27 : ¬ p true 0 6) (_x32 : ¬ p true 1 6) (_x39 : ¬ p true 3 6) (_x42 : ¬ p true 5 6) : False := by
  apply h.fail true 2 6 3 4 0 1 3 4 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x23 | exact _x28 | exact _x34 | exact _x35
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x27 | exact _x32 | exact _x39 | exact _x42
end A5.SevenCert
