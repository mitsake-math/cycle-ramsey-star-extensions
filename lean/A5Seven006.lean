import A5Seven005
namespace A5.SevenCert
variable {p : Coloring} (h : Bad p)
include h
theorem c1201 (_x22 : ¬ p true 0 1) (_x29 : ¬ p true 1 3) (_x31 : ¬ p true 1 5) (_x32 : ¬ p true 1 6) (_x23 : ¬ p true 0 2) (_x33 : ¬ p true 2 3) (_x34 : ¬ p true 2 4) (_x35 : ¬ p true 2 5) : False := by
  apply h.fail true 1 2 4 6 0 3 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x22 | exact _x29 | exact _x31 | exact _x32
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x23 | exact _x33 | exact _x34 | exact _x35
theorem c1202 (_x22 : ¬ p true 0 1) (_x29 : ¬ p true 1 3) (_x30 : ¬ p true 1 4) (_x32 : ¬ p true 1 6) (_x33 : ¬ p true 2 3) (_x34 : ¬ p true 2 4) (_x35 : ¬ p true 2 5) (_x36 : ¬ p true 2 6) : False := by
  apply h.fail true 1 2 5 0 0 3 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x22 | exact _x29 | exact _x30 | exact _x32
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x33 | exact _x34 | exact _x35 | exact _x36
theorem c1203 (_x22 : ¬ p true 0 1) (_x29 : ¬ p true 1 3) (_x30 : ¬ p true 1 4) (_x32 : ¬ p true 1 6) (_x23 : ¬ p true 0 2) (_x34 : ¬ p true 2 4) (_x35 : ¬ p true 2 5) (_x36 : ¬ p true 2 6) : False := by
  apply h.fail true 1 2 5 3 0 3 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x22 | exact _x29 | exact _x30 | exact _x32
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x23 | exact _x34 | exact _x35 | exact _x36
theorem c1204 (_x22 : ¬ p true 0 1) (_x29 : ¬ p true 1 3) (_x30 : ¬ p true 1 4) (_x32 : ¬ p true 1 6) (_x23 : ¬ p true 0 2) (_x33 : ¬ p true 2 3) (_x35 : ¬ p true 2 5) (_x36 : ¬ p true 2 6) : False := by
  apply h.fail true 1 2 5 4 0 3 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x22 | exact _x29 | exact _x30 | exact _x32
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x23 | exact _x33 | exact _x35 | exact _x36
theorem c1205 (_x22 : ¬ p true 0 1) (_x29 : ¬ p true 1 3) (_x30 : ¬ p true 1 4) (_x32 : ¬ p true 1 6) (_x23 : ¬ p true 0 2) (_x33 : ¬ p true 2 3) (_x34 : ¬ p true 2 4) (_x36 : ¬ p true 2 6) : False := by
  apply h.fail true 1 2 5 5 0 3 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x22 | exact _x29 | exact _x30 | exact _x32
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x23 | exact _x33 | exact _x34 | exact _x36
theorem c1206 (_x22 : ¬ p true 0 1) (_x29 : ¬ p true 1 3) (_x30 : ¬ p true 1 4) (_x32 : ¬ p true 1 6) (_x23 : ¬ p true 0 2) (_x33 : ¬ p true 2 3) (_x34 : ¬ p true 2 4) (_x35 : ¬ p true 2 5) : False := by
  apply h.fail true 1 2 5 6 0 3 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x22 | exact _x29 | exact _x30 | exact _x32
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x23 | exact _x33 | exact _x34 | exact _x35
theorem c1207 (_x22 : ¬ p true 0 1) (_x29 : ¬ p true 1 3) (_x30 : ¬ p true 1 4) (_x31 : ¬ p true 1 5) (_x33 : ¬ p true 2 3) (_x34 : ¬ p true 2 4) (_x35 : ¬ p true 2 5) (_x36 : ¬ p true 2 6) : False := by
  apply h.fail true 1 2 6 0 0 3 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x22 | exact _x29 | exact _x30 | exact _x31
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x33 | exact _x34 | exact _x35 | exact _x36
theorem c1208 (_x22 : ¬ p true 0 1) (_x29 : ¬ p true 1 3) (_x30 : ¬ p true 1 4) (_x31 : ¬ p true 1 5) (_x23 : ¬ p true 0 2) (_x34 : ¬ p true 2 4) (_x35 : ¬ p true 2 5) (_x36 : ¬ p true 2 6) : False := by
  apply h.fail true 1 2 6 3 0 3 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x22 | exact _x29 | exact _x30 | exact _x31
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x23 | exact _x34 | exact _x35 | exact _x36
theorem c1209 (_x22 : ¬ p true 0 1) (_x29 : ¬ p true 1 3) (_x30 : ¬ p true 1 4) (_x31 : ¬ p true 1 5) (_x23 : ¬ p true 0 2) (_x33 : ¬ p true 2 3) (_x35 : ¬ p true 2 5) (_x36 : ¬ p true 2 6) : False := by
  apply h.fail true 1 2 6 4 0 3 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x22 | exact _x29 | exact _x30 | exact _x31
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x23 | exact _x33 | exact _x35 | exact _x36
theorem c1210 (_x22 : ¬ p true 0 1) (_x29 : ¬ p true 1 3) (_x30 : ¬ p true 1 4) (_x31 : ¬ p true 1 5) (_x23 : ¬ p true 0 2) (_x33 : ¬ p true 2 3) (_x34 : ¬ p true 2 4) (_x36 : ¬ p true 2 6) : False := by
  apply h.fail true 1 2 6 5 0 3 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x22 | exact _x29 | exact _x30 | exact _x31
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x23 | exact _x33 | exact _x34 | exact _x36
theorem c1211 (_x22 : ¬ p true 0 1) (_x29 : ¬ p true 1 3) (_x30 : ¬ p true 1 4) (_x31 : ¬ p true 1 5) (_x23 : ¬ p true 0 2) (_x33 : ¬ p true 2 3) (_x34 : ¬ p true 2 4) (_x35 : ¬ p true 2 5) : False := by
  apply h.fail true 1 2 6 6 0 3 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x22 | exact _x29 | exact _x30 | exact _x31
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x23 | exact _x33 | exact _x34 | exact _x35
theorem c1212 (_x7 : ¬ p false 1 2) (_x9 : ¬ p false 1 4) (_x10 : ¬ p false 1 5) (_x11 : ¬ p false 1 6) (_x12 : ¬ p false 2 3) (_x16 : ¬ p false 3 4) (_x17 : ¬ p false 3 5) (_x18 : ¬ p false 3 6) : False := by
  apply h.fail false 1 3 0 0 0 2 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x7 | exact _x9 | exact _x10 | exact _x11
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x12 | exact _x16 | exact _x17 | exact _x18
theorem c1213 (_x7 : ¬ p false 1 2) (_x9 : ¬ p false 1 4) (_x10 : ¬ p false 1 5) (_x11 : ¬ p false 1 6) (_x3 : ¬ p false 0 3) (_x16 : ¬ p false 3 4) (_x17 : ¬ p false 3 5) (_x18 : ¬ p false 3 6) : False := by
  apply h.fail false 1 3 0 2 0 2 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x7 | exact _x9 | exact _x10 | exact _x11
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x3 | exact _x16 | exact _x17 | exact _x18
theorem c1214 (_x7 : ¬ p false 1 2) (_x9 : ¬ p false 1 4) (_x10 : ¬ p false 1 5) (_x11 : ¬ p false 1 6) (_x3 : ¬ p false 0 3) (_x12 : ¬ p false 2 3) (_x17 : ¬ p false 3 5) (_x18 : ¬ p false 3 6) : False := by
  apply h.fail false 1 3 0 4 0 2 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x7 | exact _x9 | exact _x10 | exact _x11
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x3 | exact _x12 | exact _x17 | exact _x18
theorem c1215 (_x7 : ¬ p false 1 2) (_x9 : ¬ p false 1 4) (_x10 : ¬ p false 1 5) (_x11 : ¬ p false 1 6) (_x3 : ¬ p false 0 3) (_x12 : ¬ p false 2 3) (_x16 : ¬ p false 3 4) (_x18 : ¬ p false 3 6) : False := by
  apply h.fail false 1 3 0 5 0 2 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x7 | exact _x9 | exact _x10 | exact _x11
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x3 | exact _x12 | exact _x16 | exact _x18
theorem c1216 (_x7 : ¬ p false 1 2) (_x9 : ¬ p false 1 4) (_x10 : ¬ p false 1 5) (_x11 : ¬ p false 1 6) (_x3 : ¬ p false 0 3) (_x12 : ¬ p false 2 3) (_x16 : ¬ p false 3 4) (_x17 : ¬ p false 3 5) : False := by
  apply h.fail false 1 3 0 6 0 2 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x7 | exact _x9 | exact _x10 | exact _x11
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x3 | exact _x12 | exact _x16 | exact _x17
theorem c1217 (_x1 : ¬ p false 0 1) (_x9 : ¬ p false 1 4) (_x10 : ¬ p false 1 5) (_x11 : ¬ p false 1 6) (_x12 : ¬ p false 2 3) (_x16 : ¬ p false 3 4) (_x17 : ¬ p false 3 5) (_x18 : ¬ p false 3 6) : False := by
  apply h.fail false 1 3 2 0 0 2 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x1 | exact _x9 | exact _x10 | exact _x11
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x12 | exact _x16 | exact _x17 | exact _x18
theorem c1218 (_x1 : ¬ p false 0 1) (_x9 : ¬ p false 1 4) (_x10 : ¬ p false 1 5) (_x11 : ¬ p false 1 6) (_x3 : ¬ p false 0 3) (_x16 : ¬ p false 3 4) (_x17 : ¬ p false 3 5) (_x18 : ¬ p false 3 6) : False := by
  apply h.fail false 1 3 2 2 0 2 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x1 | exact _x9 | exact _x10 | exact _x11
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x3 | exact _x16 | exact _x17 | exact _x18
theorem c1219 (_x1 : ¬ p false 0 1) (_x9 : ¬ p false 1 4) (_x10 : ¬ p false 1 5) (_x11 : ¬ p false 1 6) (_x3 : ¬ p false 0 3) (_x12 : ¬ p false 2 3) (_x17 : ¬ p false 3 5) (_x18 : ¬ p false 3 6) : False := by
  apply h.fail false 1 3 2 4 0 2 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x1 | exact _x9 | exact _x10 | exact _x11
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x3 | exact _x12 | exact _x17 | exact _x18
theorem c1220 (_x1 : ¬ p false 0 1) (_x9 : ¬ p false 1 4) (_x10 : ¬ p false 1 5) (_x11 : ¬ p false 1 6) (_x3 : ¬ p false 0 3) (_x12 : ¬ p false 2 3) (_x16 : ¬ p false 3 4) (_x18 : ¬ p false 3 6) : False := by
  apply h.fail false 1 3 2 5 0 2 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x1 | exact _x9 | exact _x10 | exact _x11
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x3 | exact _x12 | exact _x16 | exact _x18
theorem c1221 (_x1 : ¬ p false 0 1) (_x9 : ¬ p false 1 4) (_x10 : ¬ p false 1 5) (_x11 : ¬ p false 1 6) (_x3 : ¬ p false 0 3) (_x12 : ¬ p false 2 3) (_x16 : ¬ p false 3 4) (_x17 : ¬ p false 3 5) : False := by
  apply h.fail false 1 3 2 6 0 2 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x1 | exact _x9 | exact _x10 | exact _x11
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x3 | exact _x12 | exact _x16 | exact _x17
theorem c1222 (_x1 : ¬ p false 0 1) (_x7 : ¬ p false 1 2) (_x10 : ¬ p false 1 5) (_x11 : ¬ p false 1 6) (_x12 : ¬ p false 2 3) (_x16 : ¬ p false 3 4) (_x17 : ¬ p false 3 5) (_x18 : ¬ p false 3 6) : False := by
  apply h.fail false 1 3 4 0 0 2 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x1 | exact _x7 | exact _x10 | exact _x11
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x12 | exact _x16 | exact _x17 | exact _x18
theorem c1223 (_x1 : ¬ p false 0 1) (_x7 : ¬ p false 1 2) (_x10 : ¬ p false 1 5) (_x11 : ¬ p false 1 6) (_x3 : ¬ p false 0 3) (_x16 : ¬ p false 3 4) (_x17 : ¬ p false 3 5) (_x18 : ¬ p false 3 6) : False := by
  apply h.fail false 1 3 4 2 0 2 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x1 | exact _x7 | exact _x10 | exact _x11
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x3 | exact _x16 | exact _x17 | exact _x18
theorem c1224 (_x1 : ¬ p false 0 1) (_x7 : ¬ p false 1 2) (_x10 : ¬ p false 1 5) (_x11 : ¬ p false 1 6) (_x3 : ¬ p false 0 3) (_x12 : ¬ p false 2 3) (_x17 : ¬ p false 3 5) (_x18 : ¬ p false 3 6) : False := by
  apply h.fail false 1 3 4 4 0 2 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x1 | exact _x7 | exact _x10 | exact _x11
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x3 | exact _x12 | exact _x17 | exact _x18
theorem c1225 (_x1 : ¬ p false 0 1) (_x7 : ¬ p false 1 2) (_x10 : ¬ p false 1 5) (_x11 : ¬ p false 1 6) (_x3 : ¬ p false 0 3) (_x12 : ¬ p false 2 3) (_x16 : ¬ p false 3 4) (_x18 : ¬ p false 3 6) : False := by
  apply h.fail false 1 3 4 5 0 2 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x1 | exact _x7 | exact _x10 | exact _x11
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x3 | exact _x12 | exact _x16 | exact _x18
theorem c1226 (_x1 : ¬ p false 0 1) (_x7 : ¬ p false 1 2) (_x10 : ¬ p false 1 5) (_x11 : ¬ p false 1 6) (_x3 : ¬ p false 0 3) (_x12 : ¬ p false 2 3) (_x16 : ¬ p false 3 4) (_x17 : ¬ p false 3 5) : False := by
  apply h.fail false 1 3 4 6 0 2 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x1 | exact _x7 | exact _x10 | exact _x11
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x3 | exact _x12 | exact _x16 | exact _x17
theorem c1227 (_x1 : ¬ p false 0 1) (_x7 : ¬ p false 1 2) (_x9 : ¬ p false 1 4) (_x11 : ¬ p false 1 6) (_x12 : ¬ p false 2 3) (_x16 : ¬ p false 3 4) (_x17 : ¬ p false 3 5) (_x18 : ¬ p false 3 6) : False := by
  apply h.fail false 1 3 5 0 0 2 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x1 | exact _x7 | exact _x9 | exact _x11
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x12 | exact _x16 | exact _x17 | exact _x18
theorem c1228 (_x1 : ¬ p false 0 1) (_x7 : ¬ p false 1 2) (_x9 : ¬ p false 1 4) (_x11 : ¬ p false 1 6) (_x3 : ¬ p false 0 3) (_x16 : ¬ p false 3 4) (_x17 : ¬ p false 3 5) (_x18 : ¬ p false 3 6) : False := by
  apply h.fail false 1 3 5 2 0 2 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x1 | exact _x7 | exact _x9 | exact _x11
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x3 | exact _x16 | exact _x17 | exact _x18
theorem c1229 (_x1 : ¬ p false 0 1) (_x7 : ¬ p false 1 2) (_x9 : ¬ p false 1 4) (_x11 : ¬ p false 1 6) (_x3 : ¬ p false 0 3) (_x12 : ¬ p false 2 3) (_x17 : ¬ p false 3 5) (_x18 : ¬ p false 3 6) : False := by
  apply h.fail false 1 3 5 4 0 2 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x1 | exact _x7 | exact _x9 | exact _x11
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x3 | exact _x12 | exact _x17 | exact _x18
theorem c1230 (_x1 : ¬ p false 0 1) (_x7 : ¬ p false 1 2) (_x9 : ¬ p false 1 4) (_x11 : ¬ p false 1 6) (_x3 : ¬ p false 0 3) (_x12 : ¬ p false 2 3) (_x16 : ¬ p false 3 4) (_x18 : ¬ p false 3 6) : False := by
  apply h.fail false 1 3 5 5 0 2 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x1 | exact _x7 | exact _x9 | exact _x11
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x3 | exact _x12 | exact _x16 | exact _x18
theorem c1231 (_x1 : ¬ p false 0 1) (_x7 : ¬ p false 1 2) (_x9 : ¬ p false 1 4) (_x11 : ¬ p false 1 6) (_x3 : ¬ p false 0 3) (_x12 : ¬ p false 2 3) (_x16 : ¬ p false 3 4) (_x17 : ¬ p false 3 5) : False := by
  apply h.fail false 1 3 5 6 0 2 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x1 | exact _x7 | exact _x9 | exact _x11
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x3 | exact _x12 | exact _x16 | exact _x17
theorem c1232 (_x1 : ¬ p false 0 1) (_x7 : ¬ p false 1 2) (_x9 : ¬ p false 1 4) (_x10 : ¬ p false 1 5) (_x12 : ¬ p false 2 3) (_x16 : ¬ p false 3 4) (_x17 : ¬ p false 3 5) (_x18 : ¬ p false 3 6) : False := by
  apply h.fail false 1 3 6 0 0 2 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x1 | exact _x7 | exact _x9 | exact _x10
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x12 | exact _x16 | exact _x17 | exact _x18
theorem c1233 (_x1 : ¬ p false 0 1) (_x7 : ¬ p false 1 2) (_x9 : ¬ p false 1 4) (_x10 : ¬ p false 1 5) (_x3 : ¬ p false 0 3) (_x16 : ¬ p false 3 4) (_x17 : ¬ p false 3 5) (_x18 : ¬ p false 3 6) : False := by
  apply h.fail false 1 3 6 2 0 2 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x1 | exact _x7 | exact _x9 | exact _x10
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x3 | exact _x16 | exact _x17 | exact _x18
theorem c1234 (_x1 : ¬ p false 0 1) (_x7 : ¬ p false 1 2) (_x9 : ¬ p false 1 4) (_x10 : ¬ p false 1 5) (_x3 : ¬ p false 0 3) (_x12 : ¬ p false 2 3) (_x17 : ¬ p false 3 5) (_x18 : ¬ p false 3 6) : False := by
  apply h.fail false 1 3 6 4 0 2 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x1 | exact _x7 | exact _x9 | exact _x10
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x3 | exact _x12 | exact _x17 | exact _x18
theorem c1235 (_x1 : ¬ p false 0 1) (_x7 : ¬ p false 1 2) (_x9 : ¬ p false 1 4) (_x10 : ¬ p false 1 5) (_x3 : ¬ p false 0 3) (_x12 : ¬ p false 2 3) (_x16 : ¬ p false 3 4) (_x18 : ¬ p false 3 6) : False := by
  apply h.fail false 1 3 6 5 0 2 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x1 | exact _x7 | exact _x9 | exact _x10
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x3 | exact _x12 | exact _x16 | exact _x18
theorem c1236 (_x1 : ¬ p false 0 1) (_x7 : ¬ p false 1 2) (_x9 : ¬ p false 1 4) (_x10 : ¬ p false 1 5) (_x3 : ¬ p false 0 3) (_x12 : ¬ p false 2 3) (_x16 : ¬ p false 3 4) (_x17 : ¬ p false 3 5) : False := by
  apply h.fail false 1 3 6 6 0 2 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x1 | exact _x7 | exact _x9 | exact _x10
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x3 | exact _x12 | exact _x16 | exact _x17
theorem c1237 (_x28 : ¬ p true 1 2) (_x30 : ¬ p true 1 4) (_x31 : ¬ p true 1 5) (_x32 : ¬ p true 1 6) (_x33 : ¬ p true 2 3) (_x37 : ¬ p true 3 4) (_x38 : ¬ p true 3 5) (_x39 : ¬ p true 3 6) : False := by
  apply h.fail true 1 3 0 0 0 2 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x28 | exact _x30 | exact _x31 | exact _x32
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x33 | exact _x37 | exact _x38 | exact _x39
theorem c1238 (_x28 : ¬ p true 1 2) (_x30 : ¬ p true 1 4) (_x31 : ¬ p true 1 5) (_x32 : ¬ p true 1 6) (_x24 : ¬ p true 0 3) (_x37 : ¬ p true 3 4) (_x38 : ¬ p true 3 5) (_x39 : ¬ p true 3 6) : False := by
  apply h.fail true 1 3 0 2 0 2 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x28 | exact _x30 | exact _x31 | exact _x32
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x24 | exact _x37 | exact _x38 | exact _x39
theorem c1239 (_x28 : ¬ p true 1 2) (_x30 : ¬ p true 1 4) (_x31 : ¬ p true 1 5) (_x32 : ¬ p true 1 6) (_x24 : ¬ p true 0 3) (_x33 : ¬ p true 2 3) (_x38 : ¬ p true 3 5) (_x39 : ¬ p true 3 6) : False := by
  apply h.fail true 1 3 0 4 0 2 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x28 | exact _x30 | exact _x31 | exact _x32
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x24 | exact _x33 | exact _x38 | exact _x39
theorem c1240 (_x28 : ¬ p true 1 2) (_x30 : ¬ p true 1 4) (_x31 : ¬ p true 1 5) (_x32 : ¬ p true 1 6) (_x24 : ¬ p true 0 3) (_x33 : ¬ p true 2 3) (_x37 : ¬ p true 3 4) (_x39 : ¬ p true 3 6) : False := by
  apply h.fail true 1 3 0 5 0 2 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x28 | exact _x30 | exact _x31 | exact _x32
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x24 | exact _x33 | exact _x37 | exact _x39
theorem c1241 (_x28 : ¬ p true 1 2) (_x30 : ¬ p true 1 4) (_x31 : ¬ p true 1 5) (_x32 : ¬ p true 1 6) (_x24 : ¬ p true 0 3) (_x33 : ¬ p true 2 3) (_x37 : ¬ p true 3 4) (_x38 : ¬ p true 3 5) : False := by
  apply h.fail true 1 3 0 6 0 2 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x28 | exact _x30 | exact _x31 | exact _x32
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x24 | exact _x33 | exact _x37 | exact _x38
theorem c1242 (_x22 : ¬ p true 0 1) (_x30 : ¬ p true 1 4) (_x31 : ¬ p true 1 5) (_x32 : ¬ p true 1 6) (_x33 : ¬ p true 2 3) (_x37 : ¬ p true 3 4) (_x38 : ¬ p true 3 5) (_x39 : ¬ p true 3 6) : False := by
  apply h.fail true 1 3 2 0 0 2 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x22 | exact _x30 | exact _x31 | exact _x32
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x33 | exact _x37 | exact _x38 | exact _x39
theorem c1243 (_x22 : ¬ p true 0 1) (_x30 : ¬ p true 1 4) (_x31 : ¬ p true 1 5) (_x32 : ¬ p true 1 6) (_x24 : ¬ p true 0 3) (_x37 : ¬ p true 3 4) (_x38 : ¬ p true 3 5) (_x39 : ¬ p true 3 6) : False := by
  apply h.fail true 1 3 2 2 0 2 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x22 | exact _x30 | exact _x31 | exact _x32
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x24 | exact _x37 | exact _x38 | exact _x39
theorem c1244 (_x22 : ¬ p true 0 1) (_x30 : ¬ p true 1 4) (_x31 : ¬ p true 1 5) (_x32 : ¬ p true 1 6) (_x24 : ¬ p true 0 3) (_x33 : ¬ p true 2 3) (_x38 : ¬ p true 3 5) (_x39 : ¬ p true 3 6) : False := by
  apply h.fail true 1 3 2 4 0 2 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x22 | exact _x30 | exact _x31 | exact _x32
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x24 | exact _x33 | exact _x38 | exact _x39
theorem c1245 (_x22 : ¬ p true 0 1) (_x30 : ¬ p true 1 4) (_x31 : ¬ p true 1 5) (_x32 : ¬ p true 1 6) (_x24 : ¬ p true 0 3) (_x33 : ¬ p true 2 3) (_x37 : ¬ p true 3 4) (_x39 : ¬ p true 3 6) : False := by
  apply h.fail true 1 3 2 5 0 2 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x22 | exact _x30 | exact _x31 | exact _x32
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x24 | exact _x33 | exact _x37 | exact _x39
theorem c1246 (_x22 : ¬ p true 0 1) (_x30 : ¬ p true 1 4) (_x31 : ¬ p true 1 5) (_x32 : ¬ p true 1 6) (_x24 : ¬ p true 0 3) (_x33 : ¬ p true 2 3) (_x37 : ¬ p true 3 4) (_x38 : ¬ p true 3 5) : False := by
  apply h.fail true 1 3 2 6 0 2 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x22 | exact _x30 | exact _x31 | exact _x32
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x24 | exact _x33 | exact _x37 | exact _x38
theorem c1247 (_x22 : ¬ p true 0 1) (_x28 : ¬ p true 1 2) (_x31 : ¬ p true 1 5) (_x32 : ¬ p true 1 6) (_x33 : ¬ p true 2 3) (_x37 : ¬ p true 3 4) (_x38 : ¬ p true 3 5) (_x39 : ¬ p true 3 6) : False := by
  apply h.fail true 1 3 4 0 0 2 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x22 | exact _x28 | exact _x31 | exact _x32
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x33 | exact _x37 | exact _x38 | exact _x39
theorem c1248 (_x22 : ¬ p true 0 1) (_x28 : ¬ p true 1 2) (_x31 : ¬ p true 1 5) (_x32 : ¬ p true 1 6) (_x24 : ¬ p true 0 3) (_x37 : ¬ p true 3 4) (_x38 : ¬ p true 3 5) (_x39 : ¬ p true 3 6) : False := by
  apply h.fail true 1 3 4 2 0 2 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x22 | exact _x28 | exact _x31 | exact _x32
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x24 | exact _x37 | exact _x38 | exact _x39
theorem c1249 (_x22 : ¬ p true 0 1) (_x28 : ¬ p true 1 2) (_x31 : ¬ p true 1 5) (_x32 : ¬ p true 1 6) (_x24 : ¬ p true 0 3) (_x33 : ¬ p true 2 3) (_x38 : ¬ p true 3 5) (_x39 : ¬ p true 3 6) : False := by
  apply h.fail true 1 3 4 4 0 2 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x22 | exact _x28 | exact _x31 | exact _x32
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x24 | exact _x33 | exact _x38 | exact _x39
theorem c1250 (_x22 : ¬ p true 0 1) (_x28 : ¬ p true 1 2) (_x31 : ¬ p true 1 5) (_x32 : ¬ p true 1 6) (_x24 : ¬ p true 0 3) (_x33 : ¬ p true 2 3) (_x37 : ¬ p true 3 4) (_x39 : ¬ p true 3 6) : False := by
  apply h.fail true 1 3 4 5 0 2 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x22 | exact _x28 | exact _x31 | exact _x32
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x24 | exact _x33 | exact _x37 | exact _x39
theorem c1251 (_x22 : ¬ p true 0 1) (_x28 : ¬ p true 1 2) (_x31 : ¬ p true 1 5) (_x32 : ¬ p true 1 6) (_x24 : ¬ p true 0 3) (_x33 : ¬ p true 2 3) (_x37 : ¬ p true 3 4) (_x38 : ¬ p true 3 5) : False := by
  apply h.fail true 1 3 4 6 0 2 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x22 | exact _x28 | exact _x31 | exact _x32
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x24 | exact _x33 | exact _x37 | exact _x38
theorem c1252 (_x22 : ¬ p true 0 1) (_x28 : ¬ p true 1 2) (_x30 : ¬ p true 1 4) (_x32 : ¬ p true 1 6) (_x33 : ¬ p true 2 3) (_x37 : ¬ p true 3 4) (_x38 : ¬ p true 3 5) (_x39 : ¬ p true 3 6) : False := by
  apply h.fail true 1 3 5 0 0 2 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x22 | exact _x28 | exact _x30 | exact _x32
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x33 | exact _x37 | exact _x38 | exact _x39
theorem c1253 (_x22 : ¬ p true 0 1) (_x28 : ¬ p true 1 2) (_x30 : ¬ p true 1 4) (_x32 : ¬ p true 1 6) (_x24 : ¬ p true 0 3) (_x37 : ¬ p true 3 4) (_x38 : ¬ p true 3 5) (_x39 : ¬ p true 3 6) : False := by
  apply h.fail true 1 3 5 2 0 2 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x22 | exact _x28 | exact _x30 | exact _x32
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x24 | exact _x37 | exact _x38 | exact _x39
theorem c1254 (_x22 : ¬ p true 0 1) (_x28 : ¬ p true 1 2) (_x30 : ¬ p true 1 4) (_x32 : ¬ p true 1 6) (_x24 : ¬ p true 0 3) (_x33 : ¬ p true 2 3) (_x38 : ¬ p true 3 5) (_x39 : ¬ p true 3 6) : False := by
  apply h.fail true 1 3 5 4 0 2 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x22 | exact _x28 | exact _x30 | exact _x32
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x24 | exact _x33 | exact _x38 | exact _x39
theorem c1255 (_x22 : ¬ p true 0 1) (_x28 : ¬ p true 1 2) (_x30 : ¬ p true 1 4) (_x32 : ¬ p true 1 6) (_x24 : ¬ p true 0 3) (_x33 : ¬ p true 2 3) (_x37 : ¬ p true 3 4) (_x39 : ¬ p true 3 6) : False := by
  apply h.fail true 1 3 5 5 0 2 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x22 | exact _x28 | exact _x30 | exact _x32
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x24 | exact _x33 | exact _x37 | exact _x39
theorem c1256 (_x22 : ¬ p true 0 1) (_x28 : ¬ p true 1 2) (_x30 : ¬ p true 1 4) (_x32 : ¬ p true 1 6) (_x24 : ¬ p true 0 3) (_x33 : ¬ p true 2 3) (_x37 : ¬ p true 3 4) (_x38 : ¬ p true 3 5) : False := by
  apply h.fail true 1 3 5 6 0 2 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x22 | exact _x28 | exact _x30 | exact _x32
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x24 | exact _x33 | exact _x37 | exact _x38
theorem c1257 (_x22 : ¬ p true 0 1) (_x28 : ¬ p true 1 2) (_x30 : ¬ p true 1 4) (_x31 : ¬ p true 1 5) (_x33 : ¬ p true 2 3) (_x37 : ¬ p true 3 4) (_x38 : ¬ p true 3 5) (_x39 : ¬ p true 3 6) : False := by
  apply h.fail true 1 3 6 0 0 2 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x22 | exact _x28 | exact _x30 | exact _x31
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x33 | exact _x37 | exact _x38 | exact _x39
theorem c1258 (_x22 : ¬ p true 0 1) (_x28 : ¬ p true 1 2) (_x30 : ¬ p true 1 4) (_x31 : ¬ p true 1 5) (_x24 : ¬ p true 0 3) (_x37 : ¬ p true 3 4) (_x38 : ¬ p true 3 5) (_x39 : ¬ p true 3 6) : False := by
  apply h.fail true 1 3 6 2 0 2 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x22 | exact _x28 | exact _x30 | exact _x31
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x24 | exact _x37 | exact _x38 | exact _x39
theorem c1259 (_x22 : ¬ p true 0 1) (_x28 : ¬ p true 1 2) (_x30 : ¬ p true 1 4) (_x31 : ¬ p true 1 5) (_x24 : ¬ p true 0 3) (_x33 : ¬ p true 2 3) (_x38 : ¬ p true 3 5) (_x39 : ¬ p true 3 6) : False := by
  apply h.fail true 1 3 6 4 0 2 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x22 | exact _x28 | exact _x30 | exact _x31
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x24 | exact _x33 | exact _x38 | exact _x39
theorem c1260 (_x22 : ¬ p true 0 1) (_x28 : ¬ p true 1 2) (_x30 : ¬ p true 1 4) (_x31 : ¬ p true 1 5) (_x24 : ¬ p true 0 3) (_x33 : ¬ p true 2 3) (_x37 : ¬ p true 3 4) (_x39 : ¬ p true 3 6) : False := by
  apply h.fail true 1 3 6 5 0 2 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x22 | exact _x28 | exact _x30 | exact _x31
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x24 | exact _x33 | exact _x37 | exact _x39
theorem c1261 (_x22 : ¬ p true 0 1) (_x28 : ¬ p true 1 2) (_x30 : ¬ p true 1 4) (_x31 : ¬ p true 1 5) (_x24 : ¬ p true 0 3) (_x33 : ¬ p true 2 3) (_x37 : ¬ p true 3 4) (_x38 : ¬ p true 3 5) : False := by
  apply h.fail true 1 3 6 6 0 2 4 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x22 | exact _x28 | exact _x30 | exact _x31
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x24 | exact _x33 | exact _x37 | exact _x38
theorem c1262 (_x7 : ¬ p false 1 2) (_x8 : ¬ p false 1 3) (_x10 : ¬ p false 1 5) (_x11 : ¬ p false 1 6) (_x13 : ¬ p false 2 4) (_x16 : ¬ p false 3 4) (_x19 : ¬ p false 4 5) (_x20 : ¬ p false 4 6) : False := by
  apply h.fail false 1 4 0 0 0 2 3 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x7 | exact _x8 | exact _x10 | exact _x11
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x13 | exact _x16 | exact _x19 | exact _x20
theorem c1263 (_x7 : ¬ p false 1 2) (_x8 : ¬ p false 1 3) (_x10 : ¬ p false 1 5) (_x11 : ¬ p false 1 6) (_x4 : ¬ p false 0 4) (_x16 : ¬ p false 3 4) (_x19 : ¬ p false 4 5) (_x20 : ¬ p false 4 6) : False := by
  apply h.fail false 1 4 0 2 0 2 3 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x7 | exact _x8 | exact _x10 | exact _x11
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x4 | exact _x16 | exact _x19 | exact _x20
theorem c1264 (_x7 : ¬ p false 1 2) (_x8 : ¬ p false 1 3) (_x10 : ¬ p false 1 5) (_x11 : ¬ p false 1 6) (_x4 : ¬ p false 0 4) (_x13 : ¬ p false 2 4) (_x19 : ¬ p false 4 5) (_x20 : ¬ p false 4 6) : False := by
  apply h.fail false 1 4 0 3 0 2 3 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x7 | exact _x8 | exact _x10 | exact _x11
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x4 | exact _x13 | exact _x19 | exact _x20
theorem c1265 (_x7 : ¬ p false 1 2) (_x8 : ¬ p false 1 3) (_x10 : ¬ p false 1 5) (_x11 : ¬ p false 1 6) (_x4 : ¬ p false 0 4) (_x13 : ¬ p false 2 4) (_x16 : ¬ p false 3 4) (_x20 : ¬ p false 4 6) : False := by
  apply h.fail false 1 4 0 5 0 2 3 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x7 | exact _x8 | exact _x10 | exact _x11
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x4 | exact _x13 | exact _x16 | exact _x20
theorem c1266 (_x7 : ¬ p false 1 2) (_x8 : ¬ p false 1 3) (_x10 : ¬ p false 1 5) (_x11 : ¬ p false 1 6) (_x4 : ¬ p false 0 4) (_x13 : ¬ p false 2 4) (_x16 : ¬ p false 3 4) (_x19 : ¬ p false 4 5) : False := by
  apply h.fail false 1 4 0 6 0 2 3 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x7 | exact _x8 | exact _x10 | exact _x11
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x4 | exact _x13 | exact _x16 | exact _x19
theorem c1267 (_x1 : ¬ p false 0 1) (_x8 : ¬ p false 1 3) (_x10 : ¬ p false 1 5) (_x11 : ¬ p false 1 6) (_x13 : ¬ p false 2 4) (_x16 : ¬ p false 3 4) (_x19 : ¬ p false 4 5) (_x20 : ¬ p false 4 6) : False := by
  apply h.fail false 1 4 2 0 0 2 3 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x1 | exact _x8 | exact _x10 | exact _x11
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x13 | exact _x16 | exact _x19 | exact _x20
theorem c1268 (_x1 : ¬ p false 0 1) (_x8 : ¬ p false 1 3) (_x10 : ¬ p false 1 5) (_x11 : ¬ p false 1 6) (_x4 : ¬ p false 0 4) (_x16 : ¬ p false 3 4) (_x19 : ¬ p false 4 5) (_x20 : ¬ p false 4 6) : False := by
  apply h.fail false 1 4 2 2 0 2 3 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x1 | exact _x8 | exact _x10 | exact _x11
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x4 | exact _x16 | exact _x19 | exact _x20
theorem c1269 (_x1 : ¬ p false 0 1) (_x8 : ¬ p false 1 3) (_x10 : ¬ p false 1 5) (_x11 : ¬ p false 1 6) (_x4 : ¬ p false 0 4) (_x13 : ¬ p false 2 4) (_x19 : ¬ p false 4 5) (_x20 : ¬ p false 4 6) : False := by
  apply h.fail false 1 4 2 3 0 2 3 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x1 | exact _x8 | exact _x10 | exact _x11
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x4 | exact _x13 | exact _x19 | exact _x20
theorem c1270 (_x1 : ¬ p false 0 1) (_x8 : ¬ p false 1 3) (_x10 : ¬ p false 1 5) (_x11 : ¬ p false 1 6) (_x4 : ¬ p false 0 4) (_x13 : ¬ p false 2 4) (_x16 : ¬ p false 3 4) (_x20 : ¬ p false 4 6) : False := by
  apply h.fail false 1 4 2 5 0 2 3 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x1 | exact _x8 | exact _x10 | exact _x11
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x4 | exact _x13 | exact _x16 | exact _x20
theorem c1271 (_x1 : ¬ p false 0 1) (_x8 : ¬ p false 1 3) (_x10 : ¬ p false 1 5) (_x11 : ¬ p false 1 6) (_x4 : ¬ p false 0 4) (_x13 : ¬ p false 2 4) (_x16 : ¬ p false 3 4) (_x19 : ¬ p false 4 5) : False := by
  apply h.fail false 1 4 2 6 0 2 3 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x1 | exact _x8 | exact _x10 | exact _x11
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x4 | exact _x13 | exact _x16 | exact _x19
theorem c1272 (_x1 : ¬ p false 0 1) (_x7 : ¬ p false 1 2) (_x10 : ¬ p false 1 5) (_x11 : ¬ p false 1 6) (_x13 : ¬ p false 2 4) (_x16 : ¬ p false 3 4) (_x19 : ¬ p false 4 5) (_x20 : ¬ p false 4 6) : False := by
  apply h.fail false 1 4 3 0 0 2 3 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x1 | exact _x7 | exact _x10 | exact _x11
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x13 | exact _x16 | exact _x19 | exact _x20
theorem c1273 (_x1 : ¬ p false 0 1) (_x7 : ¬ p false 1 2) (_x10 : ¬ p false 1 5) (_x11 : ¬ p false 1 6) (_x4 : ¬ p false 0 4) (_x16 : ¬ p false 3 4) (_x19 : ¬ p false 4 5) (_x20 : ¬ p false 4 6) : False := by
  apply h.fail false 1 4 3 2 0 2 3 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x1 | exact _x7 | exact _x10 | exact _x11
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x4 | exact _x16 | exact _x19 | exact _x20
theorem c1274 (_x1 : ¬ p false 0 1) (_x7 : ¬ p false 1 2) (_x10 : ¬ p false 1 5) (_x11 : ¬ p false 1 6) (_x4 : ¬ p false 0 4) (_x13 : ¬ p false 2 4) (_x19 : ¬ p false 4 5) (_x20 : ¬ p false 4 6) : False := by
  apply h.fail false 1 4 3 3 0 2 3 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x1 | exact _x7 | exact _x10 | exact _x11
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x4 | exact _x13 | exact _x19 | exact _x20
theorem c1275 (_x1 : ¬ p false 0 1) (_x7 : ¬ p false 1 2) (_x10 : ¬ p false 1 5) (_x11 : ¬ p false 1 6) (_x4 : ¬ p false 0 4) (_x13 : ¬ p false 2 4) (_x16 : ¬ p false 3 4) (_x20 : ¬ p false 4 6) : False := by
  apply h.fail false 1 4 3 5 0 2 3 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x1 | exact _x7 | exact _x10 | exact _x11
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x4 | exact _x13 | exact _x16 | exact _x20
theorem c1276 (_x1 : ¬ p false 0 1) (_x7 : ¬ p false 1 2) (_x10 : ¬ p false 1 5) (_x11 : ¬ p false 1 6) (_x4 : ¬ p false 0 4) (_x13 : ¬ p false 2 4) (_x16 : ¬ p false 3 4) (_x19 : ¬ p false 4 5) : False := by
  apply h.fail false 1 4 3 6 0 2 3 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x1 | exact _x7 | exact _x10 | exact _x11
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x4 | exact _x13 | exact _x16 | exact _x19
theorem c1277 (_x1 : ¬ p false 0 1) (_x7 : ¬ p false 1 2) (_x8 : ¬ p false 1 3) (_x11 : ¬ p false 1 6) (_x13 : ¬ p false 2 4) (_x16 : ¬ p false 3 4) (_x19 : ¬ p false 4 5) (_x20 : ¬ p false 4 6) : False := by
  apply h.fail false 1 4 5 0 0 2 3 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x1 | exact _x7 | exact _x8 | exact _x11
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x13 | exact _x16 | exact _x19 | exact _x20
theorem c1278 (_x1 : ¬ p false 0 1) (_x7 : ¬ p false 1 2) (_x8 : ¬ p false 1 3) (_x11 : ¬ p false 1 6) (_x4 : ¬ p false 0 4) (_x16 : ¬ p false 3 4) (_x19 : ¬ p false 4 5) (_x20 : ¬ p false 4 6) : False := by
  apply h.fail false 1 4 5 2 0 2 3 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x1 | exact _x7 | exact _x8 | exact _x11
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x4 | exact _x16 | exact _x19 | exact _x20
theorem c1279 (_x1 : ¬ p false 0 1) (_x7 : ¬ p false 1 2) (_x8 : ¬ p false 1 3) (_x11 : ¬ p false 1 6) (_x4 : ¬ p false 0 4) (_x13 : ¬ p false 2 4) (_x19 : ¬ p false 4 5) (_x20 : ¬ p false 4 6) : False := by
  apply h.fail false 1 4 5 3 0 2 3 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x1 | exact _x7 | exact _x8 | exact _x11
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x4 | exact _x13 | exact _x19 | exact _x20
theorem c1280 (_x1 : ¬ p false 0 1) (_x7 : ¬ p false 1 2) (_x8 : ¬ p false 1 3) (_x11 : ¬ p false 1 6) (_x4 : ¬ p false 0 4) (_x13 : ¬ p false 2 4) (_x16 : ¬ p false 3 4) (_x20 : ¬ p false 4 6) : False := by
  apply h.fail false 1 4 5 5 0 2 3 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x1 | exact _x7 | exact _x8 | exact _x11
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x4 | exact _x13 | exact _x16 | exact _x20
theorem c1281 (_x1 : ¬ p false 0 1) (_x7 : ¬ p false 1 2) (_x8 : ¬ p false 1 3) (_x11 : ¬ p false 1 6) (_x4 : ¬ p false 0 4) (_x13 : ¬ p false 2 4) (_x16 : ¬ p false 3 4) (_x19 : ¬ p false 4 5) : False := by
  apply h.fail false 1 4 5 6 0 2 3 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x1 | exact _x7 | exact _x8 | exact _x11
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x4 | exact _x13 | exact _x16 | exact _x19
theorem c1282 (_x1 : ¬ p false 0 1) (_x7 : ¬ p false 1 2) (_x8 : ¬ p false 1 3) (_x10 : ¬ p false 1 5) (_x13 : ¬ p false 2 4) (_x16 : ¬ p false 3 4) (_x19 : ¬ p false 4 5) (_x20 : ¬ p false 4 6) : False := by
  apply h.fail false 1 4 6 0 0 2 3 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x1 | exact _x7 | exact _x8 | exact _x10
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x13 | exact _x16 | exact _x19 | exact _x20
theorem c1283 (_x1 : ¬ p false 0 1) (_x7 : ¬ p false 1 2) (_x8 : ¬ p false 1 3) (_x10 : ¬ p false 1 5) (_x4 : ¬ p false 0 4) (_x16 : ¬ p false 3 4) (_x19 : ¬ p false 4 5) (_x20 : ¬ p false 4 6) : False := by
  apply h.fail false 1 4 6 2 0 2 3 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x1 | exact _x7 | exact _x8 | exact _x10
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x4 | exact _x16 | exact _x19 | exact _x20
theorem c1284 (_x1 : ¬ p false 0 1) (_x7 : ¬ p false 1 2) (_x8 : ¬ p false 1 3) (_x10 : ¬ p false 1 5) (_x4 : ¬ p false 0 4) (_x13 : ¬ p false 2 4) (_x19 : ¬ p false 4 5) (_x20 : ¬ p false 4 6) : False := by
  apply h.fail false 1 4 6 3 0 2 3 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x1 | exact _x7 | exact _x8 | exact _x10
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x4 | exact _x13 | exact _x19 | exact _x20
theorem c1285 (_x1 : ¬ p false 0 1) (_x7 : ¬ p false 1 2) (_x8 : ¬ p false 1 3) (_x10 : ¬ p false 1 5) (_x4 : ¬ p false 0 4) (_x13 : ¬ p false 2 4) (_x16 : ¬ p false 3 4) (_x20 : ¬ p false 4 6) : False := by
  apply h.fail false 1 4 6 5 0 2 3 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x1 | exact _x7 | exact _x8 | exact _x10
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x4 | exact _x13 | exact _x16 | exact _x20
theorem c1286 (_x1 : ¬ p false 0 1) (_x7 : ¬ p false 1 2) (_x8 : ¬ p false 1 3) (_x10 : ¬ p false 1 5) (_x4 : ¬ p false 0 4) (_x13 : ¬ p false 2 4) (_x16 : ¬ p false 3 4) (_x19 : ¬ p false 4 5) : False := by
  apply h.fail false 1 4 6 6 0 2 3 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x1 | exact _x7 | exact _x8 | exact _x10
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x4 | exact _x13 | exact _x16 | exact _x19
theorem c1287 (_x28 : ¬ p true 1 2) (_x29 : ¬ p true 1 3) (_x31 : ¬ p true 1 5) (_x32 : ¬ p true 1 6) (_x34 : ¬ p true 2 4) (_x37 : ¬ p true 3 4) (_x40 : ¬ p true 4 5) (_x41 : ¬ p true 4 6) : False := by
  apply h.fail true 1 4 0 0 0 2 3 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x28 | exact _x29 | exact _x31 | exact _x32
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x34 | exact _x37 | exact _x40 | exact _x41
theorem c1288 (_x28 : ¬ p true 1 2) (_x29 : ¬ p true 1 3) (_x31 : ¬ p true 1 5) (_x32 : ¬ p true 1 6) (_x25 : ¬ p true 0 4) (_x37 : ¬ p true 3 4) (_x40 : ¬ p true 4 5) (_x41 : ¬ p true 4 6) : False := by
  apply h.fail true 1 4 0 2 0 2 3 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x28 | exact _x29 | exact _x31 | exact _x32
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x25 | exact _x37 | exact _x40 | exact _x41
theorem c1289 (_x28 : ¬ p true 1 2) (_x29 : ¬ p true 1 3) (_x31 : ¬ p true 1 5) (_x32 : ¬ p true 1 6) (_x25 : ¬ p true 0 4) (_x34 : ¬ p true 2 4) (_x40 : ¬ p true 4 5) (_x41 : ¬ p true 4 6) : False := by
  apply h.fail true 1 4 0 3 0 2 3 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x28 | exact _x29 | exact _x31 | exact _x32
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x25 | exact _x34 | exact _x40 | exact _x41
theorem c1290 (_x28 : ¬ p true 1 2) (_x29 : ¬ p true 1 3) (_x31 : ¬ p true 1 5) (_x32 : ¬ p true 1 6) (_x25 : ¬ p true 0 4) (_x34 : ¬ p true 2 4) (_x37 : ¬ p true 3 4) (_x41 : ¬ p true 4 6) : False := by
  apply h.fail true 1 4 0 5 0 2 3 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x28 | exact _x29 | exact _x31 | exact _x32
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x25 | exact _x34 | exact _x37 | exact _x41
theorem c1291 (_x28 : ¬ p true 1 2) (_x29 : ¬ p true 1 3) (_x31 : ¬ p true 1 5) (_x32 : ¬ p true 1 6) (_x25 : ¬ p true 0 4) (_x34 : ¬ p true 2 4) (_x37 : ¬ p true 3 4) (_x40 : ¬ p true 4 5) : False := by
  apply h.fail true 1 4 0 6 0 2 3 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x28 | exact _x29 | exact _x31 | exact _x32
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x25 | exact _x34 | exact _x37 | exact _x40
theorem c1292 (_x22 : ¬ p true 0 1) (_x29 : ¬ p true 1 3) (_x31 : ¬ p true 1 5) (_x32 : ¬ p true 1 6) (_x34 : ¬ p true 2 4) (_x37 : ¬ p true 3 4) (_x40 : ¬ p true 4 5) (_x41 : ¬ p true 4 6) : False := by
  apply h.fail true 1 4 2 0 0 2 3 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x22 | exact _x29 | exact _x31 | exact _x32
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x34 | exact _x37 | exact _x40 | exact _x41
theorem c1293 (_x22 : ¬ p true 0 1) (_x29 : ¬ p true 1 3) (_x31 : ¬ p true 1 5) (_x32 : ¬ p true 1 6) (_x25 : ¬ p true 0 4) (_x37 : ¬ p true 3 4) (_x40 : ¬ p true 4 5) (_x41 : ¬ p true 4 6) : False := by
  apply h.fail true 1 4 2 2 0 2 3 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x22 | exact _x29 | exact _x31 | exact _x32
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x25 | exact _x37 | exact _x40 | exact _x41
theorem c1294 (_x22 : ¬ p true 0 1) (_x29 : ¬ p true 1 3) (_x31 : ¬ p true 1 5) (_x32 : ¬ p true 1 6) (_x25 : ¬ p true 0 4) (_x34 : ¬ p true 2 4) (_x40 : ¬ p true 4 5) (_x41 : ¬ p true 4 6) : False := by
  apply h.fail true 1 4 2 3 0 2 3 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x22 | exact _x29 | exact _x31 | exact _x32
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x25 | exact _x34 | exact _x40 | exact _x41
theorem c1295 (_x22 : ¬ p true 0 1) (_x29 : ¬ p true 1 3) (_x31 : ¬ p true 1 5) (_x32 : ¬ p true 1 6) (_x25 : ¬ p true 0 4) (_x34 : ¬ p true 2 4) (_x37 : ¬ p true 3 4) (_x41 : ¬ p true 4 6) : False := by
  apply h.fail true 1 4 2 5 0 2 3 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x22 | exact _x29 | exact _x31 | exact _x32
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x25 | exact _x34 | exact _x37 | exact _x41
theorem c1296 (_x22 : ¬ p true 0 1) (_x29 : ¬ p true 1 3) (_x31 : ¬ p true 1 5) (_x32 : ¬ p true 1 6) (_x25 : ¬ p true 0 4) (_x34 : ¬ p true 2 4) (_x37 : ¬ p true 3 4) (_x40 : ¬ p true 4 5) : False := by
  apply h.fail true 1 4 2 6 0 2 3 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x22 | exact _x29 | exact _x31 | exact _x32
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x25 | exact _x34 | exact _x37 | exact _x40
theorem c1297 (_x22 : ¬ p true 0 1) (_x28 : ¬ p true 1 2) (_x31 : ¬ p true 1 5) (_x32 : ¬ p true 1 6) (_x34 : ¬ p true 2 4) (_x37 : ¬ p true 3 4) (_x40 : ¬ p true 4 5) (_x41 : ¬ p true 4 6) : False := by
  apply h.fail true 1 4 3 0 0 2 3 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x22 | exact _x28 | exact _x31 | exact _x32
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x34 | exact _x37 | exact _x40 | exact _x41
theorem c1298 (_x22 : ¬ p true 0 1) (_x28 : ¬ p true 1 2) (_x31 : ¬ p true 1 5) (_x32 : ¬ p true 1 6) (_x25 : ¬ p true 0 4) (_x37 : ¬ p true 3 4) (_x40 : ¬ p true 4 5) (_x41 : ¬ p true 4 6) : False := by
  apply h.fail true 1 4 3 2 0 2 3 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x22 | exact _x28 | exact _x31 | exact _x32
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x25 | exact _x37 | exact _x40 | exact _x41
theorem c1299 (_x22 : ¬ p true 0 1) (_x28 : ¬ p true 1 2) (_x31 : ¬ p true 1 5) (_x32 : ¬ p true 1 6) (_x25 : ¬ p true 0 4) (_x34 : ¬ p true 2 4) (_x40 : ¬ p true 4 5) (_x41 : ¬ p true 4 6) : False := by
  apply h.fail true 1 4 3 3 0 2 3 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x22 | exact _x28 | exact _x31 | exact _x32
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x25 | exact _x34 | exact _x40 | exact _x41
theorem c1300 (_x22 : ¬ p true 0 1) (_x28 : ¬ p true 1 2) (_x31 : ¬ p true 1 5) (_x32 : ¬ p true 1 6) (_x25 : ¬ p true 0 4) (_x34 : ¬ p true 2 4) (_x37 : ¬ p true 3 4) (_x41 : ¬ p true 4 6) : False := by
  apply h.fail true 1 4 3 5 0 2 3 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x22 | exact _x28 | exact _x31 | exact _x32
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x25 | exact _x34 | exact _x37 | exact _x41
theorem c1301 (_x22 : ¬ p true 0 1) (_x28 : ¬ p true 1 2) (_x31 : ¬ p true 1 5) (_x32 : ¬ p true 1 6) (_x25 : ¬ p true 0 4) (_x34 : ¬ p true 2 4) (_x37 : ¬ p true 3 4) (_x40 : ¬ p true 4 5) : False := by
  apply h.fail true 1 4 3 6 0 2 3 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x22 | exact _x28 | exact _x31 | exact _x32
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x25 | exact _x34 | exact _x37 | exact _x40
theorem c1302 (_x22 : ¬ p true 0 1) (_x28 : ¬ p true 1 2) (_x29 : ¬ p true 1 3) (_x32 : ¬ p true 1 6) (_x34 : ¬ p true 2 4) (_x37 : ¬ p true 3 4) (_x40 : ¬ p true 4 5) (_x41 : ¬ p true 4 6) : False := by
  apply h.fail true 1 4 5 0 0 2 3 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x22 | exact _x28 | exact _x29 | exact _x32
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x34 | exact _x37 | exact _x40 | exact _x41
theorem c1303 (_x22 : ¬ p true 0 1) (_x28 : ¬ p true 1 2) (_x29 : ¬ p true 1 3) (_x32 : ¬ p true 1 6) (_x25 : ¬ p true 0 4) (_x37 : ¬ p true 3 4) (_x40 : ¬ p true 4 5) (_x41 : ¬ p true 4 6) : False := by
  apply h.fail true 1 4 5 2 0 2 3 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x22 | exact _x28 | exact _x29 | exact _x32
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x25 | exact _x37 | exact _x40 | exact _x41
theorem c1304 (_x22 : ¬ p true 0 1) (_x28 : ¬ p true 1 2) (_x29 : ¬ p true 1 3) (_x32 : ¬ p true 1 6) (_x25 : ¬ p true 0 4) (_x34 : ¬ p true 2 4) (_x40 : ¬ p true 4 5) (_x41 : ¬ p true 4 6) : False := by
  apply h.fail true 1 4 5 3 0 2 3 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x22 | exact _x28 | exact _x29 | exact _x32
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x25 | exact _x34 | exact _x40 | exact _x41
theorem c1305 (_x22 : ¬ p true 0 1) (_x28 : ¬ p true 1 2) (_x29 : ¬ p true 1 3) (_x32 : ¬ p true 1 6) (_x25 : ¬ p true 0 4) (_x34 : ¬ p true 2 4) (_x37 : ¬ p true 3 4) (_x41 : ¬ p true 4 6) : False := by
  apply h.fail true 1 4 5 5 0 2 3 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x22 | exact _x28 | exact _x29 | exact _x32
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x25 | exact _x34 | exact _x37 | exact _x41
theorem c1306 (_x22 : ¬ p true 0 1) (_x28 : ¬ p true 1 2) (_x29 : ¬ p true 1 3) (_x32 : ¬ p true 1 6) (_x25 : ¬ p true 0 4) (_x34 : ¬ p true 2 4) (_x37 : ¬ p true 3 4) (_x40 : ¬ p true 4 5) : False := by
  apply h.fail true 1 4 5 6 0 2 3 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x22 | exact _x28 | exact _x29 | exact _x32
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x25 | exact _x34 | exact _x37 | exact _x40
theorem c1307 (_x22 : ¬ p true 0 1) (_x28 : ¬ p true 1 2) (_x29 : ¬ p true 1 3) (_x31 : ¬ p true 1 5) (_x34 : ¬ p true 2 4) (_x37 : ¬ p true 3 4) (_x40 : ¬ p true 4 5) (_x41 : ¬ p true 4 6) : False := by
  apply h.fail true 1 4 6 0 0 2 3 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x22 | exact _x28 | exact _x29 | exact _x31
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x34 | exact _x37 | exact _x40 | exact _x41
theorem c1308 (_x22 : ¬ p true 0 1) (_x28 : ¬ p true 1 2) (_x29 : ¬ p true 1 3) (_x31 : ¬ p true 1 5) (_x25 : ¬ p true 0 4) (_x37 : ¬ p true 3 4) (_x40 : ¬ p true 4 5) (_x41 : ¬ p true 4 6) : False := by
  apply h.fail true 1 4 6 2 0 2 3 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x22 | exact _x28 | exact _x29 | exact _x31
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x25 | exact _x37 | exact _x40 | exact _x41
theorem c1309 (_x22 : ¬ p true 0 1) (_x28 : ¬ p true 1 2) (_x29 : ¬ p true 1 3) (_x31 : ¬ p true 1 5) (_x25 : ¬ p true 0 4) (_x34 : ¬ p true 2 4) (_x40 : ¬ p true 4 5) (_x41 : ¬ p true 4 6) : False := by
  apply h.fail true 1 4 6 3 0 2 3 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x22 | exact _x28 | exact _x29 | exact _x31
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x25 | exact _x34 | exact _x40 | exact _x41
theorem c1310 (_x22 : ¬ p true 0 1) (_x28 : ¬ p true 1 2) (_x29 : ¬ p true 1 3) (_x31 : ¬ p true 1 5) (_x25 : ¬ p true 0 4) (_x34 : ¬ p true 2 4) (_x37 : ¬ p true 3 4) (_x41 : ¬ p true 4 6) : False := by
  apply h.fail true 1 4 6 5 0 2 3 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x22 | exact _x28 | exact _x29 | exact _x31
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x25 | exact _x34 | exact _x37 | exact _x41
theorem c1311 (_x22 : ¬ p true 0 1) (_x28 : ¬ p true 1 2) (_x29 : ¬ p true 1 3) (_x31 : ¬ p true 1 5) (_x25 : ¬ p true 0 4) (_x34 : ¬ p true 2 4) (_x37 : ¬ p true 3 4) (_x40 : ¬ p true 4 5) : False := by
  apply h.fail true 1 4 6 6 0 2 3 5 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x22 | exact _x28 | exact _x29 | exact _x31
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x25 | exact _x34 | exact _x37 | exact _x40
theorem c1312 (_x7 : ¬ p false 1 2) (_x8 : ¬ p false 1 3) (_x9 : ¬ p false 1 4) (_x11 : ¬ p false 1 6) (_x14 : ¬ p false 2 5) (_x17 : ¬ p false 3 5) (_x19 : ¬ p false 4 5) (_x21 : ¬ p false 5 6) : False := by
  apply h.fail false 1 5 0 0 0 2 3 4 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x7 | exact _x8 | exact _x9 | exact _x11
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x14 | exact _x17 | exact _x19 | exact _x21
theorem c1313 (_x7 : ¬ p false 1 2) (_x8 : ¬ p false 1 3) (_x9 : ¬ p false 1 4) (_x11 : ¬ p false 1 6) (_x5 : ¬ p false 0 5) (_x17 : ¬ p false 3 5) (_x19 : ¬ p false 4 5) (_x21 : ¬ p false 5 6) : False := by
  apply h.fail false 1 5 0 2 0 2 3 4 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x7 | exact _x8 | exact _x9 | exact _x11
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x5 | exact _x17 | exact _x19 | exact _x21
theorem c1314 (_x7 : ¬ p false 1 2) (_x8 : ¬ p false 1 3) (_x9 : ¬ p false 1 4) (_x11 : ¬ p false 1 6) (_x5 : ¬ p false 0 5) (_x14 : ¬ p false 2 5) (_x19 : ¬ p false 4 5) (_x21 : ¬ p false 5 6) : False := by
  apply h.fail false 1 5 0 3 0 2 3 4 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x7 | exact _x8 | exact _x9 | exact _x11
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x5 | exact _x14 | exact _x19 | exact _x21
theorem c1315 (_x7 : ¬ p false 1 2) (_x8 : ¬ p false 1 3) (_x9 : ¬ p false 1 4) (_x11 : ¬ p false 1 6) (_x5 : ¬ p false 0 5) (_x14 : ¬ p false 2 5) (_x17 : ¬ p false 3 5) (_x21 : ¬ p false 5 6) : False := by
  apply h.fail false 1 5 0 4 0 2 3 4 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x7 | exact _x8 | exact _x9 | exact _x11
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x5 | exact _x14 | exact _x17 | exact _x21
theorem c1316 (_x7 : ¬ p false 1 2) (_x8 : ¬ p false 1 3) (_x9 : ¬ p false 1 4) (_x11 : ¬ p false 1 6) (_x5 : ¬ p false 0 5) (_x14 : ¬ p false 2 5) (_x17 : ¬ p false 3 5) (_x19 : ¬ p false 4 5) : False := by
  apply h.fail false 1 5 0 6 0 2 3 4 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x7 | exact _x8 | exact _x9 | exact _x11
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x5 | exact _x14 | exact _x17 | exact _x19
theorem c1317 (_x1 : ¬ p false 0 1) (_x8 : ¬ p false 1 3) (_x9 : ¬ p false 1 4) (_x11 : ¬ p false 1 6) (_x14 : ¬ p false 2 5) (_x17 : ¬ p false 3 5) (_x19 : ¬ p false 4 5) (_x21 : ¬ p false 5 6) : False := by
  apply h.fail false 1 5 2 0 0 2 3 4 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x1 | exact _x8 | exact _x9 | exact _x11
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x14 | exact _x17 | exact _x19 | exact _x21
theorem c1318 (_x1 : ¬ p false 0 1) (_x8 : ¬ p false 1 3) (_x9 : ¬ p false 1 4) (_x11 : ¬ p false 1 6) (_x5 : ¬ p false 0 5) (_x17 : ¬ p false 3 5) (_x19 : ¬ p false 4 5) (_x21 : ¬ p false 5 6) : False := by
  apply h.fail false 1 5 2 2 0 2 3 4 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x1 | exact _x8 | exact _x9 | exact _x11
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x5 | exact _x17 | exact _x19 | exact _x21
theorem c1319 (_x1 : ¬ p false 0 1) (_x8 : ¬ p false 1 3) (_x9 : ¬ p false 1 4) (_x11 : ¬ p false 1 6) (_x5 : ¬ p false 0 5) (_x14 : ¬ p false 2 5) (_x19 : ¬ p false 4 5) (_x21 : ¬ p false 5 6) : False := by
  apply h.fail false 1 5 2 3 0 2 3 4 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x1 | exact _x8 | exact _x9 | exact _x11
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x5 | exact _x14 | exact _x19 | exact _x21
theorem c1320 (_x1 : ¬ p false 0 1) (_x8 : ¬ p false 1 3) (_x9 : ¬ p false 1 4) (_x11 : ¬ p false 1 6) (_x5 : ¬ p false 0 5) (_x14 : ¬ p false 2 5) (_x17 : ¬ p false 3 5) (_x21 : ¬ p false 5 6) : False := by
  apply h.fail false 1 5 2 4 0 2 3 4 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x1 | exact _x8 | exact _x9 | exact _x11
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x5 | exact _x14 | exact _x17 | exact _x21
theorem c1321 (_x1 : ¬ p false 0 1) (_x8 : ¬ p false 1 3) (_x9 : ¬ p false 1 4) (_x11 : ¬ p false 1 6) (_x5 : ¬ p false 0 5) (_x14 : ¬ p false 2 5) (_x17 : ¬ p false 3 5) (_x19 : ¬ p false 4 5) : False := by
  apply h.fail false 1 5 2 6 0 2 3 4 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x1 | exact _x8 | exact _x9 | exact _x11
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x5 | exact _x14 | exact _x17 | exact _x19
theorem c1322 (_x1 : ¬ p false 0 1) (_x7 : ¬ p false 1 2) (_x9 : ¬ p false 1 4) (_x11 : ¬ p false 1 6) (_x14 : ¬ p false 2 5) (_x17 : ¬ p false 3 5) (_x19 : ¬ p false 4 5) (_x21 : ¬ p false 5 6) : False := by
  apply h.fail false 1 5 3 0 0 2 3 4 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x1 | exact _x7 | exact _x9 | exact _x11
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x14 | exact _x17 | exact _x19 | exact _x21
theorem c1323 (_x1 : ¬ p false 0 1) (_x7 : ¬ p false 1 2) (_x9 : ¬ p false 1 4) (_x11 : ¬ p false 1 6) (_x5 : ¬ p false 0 5) (_x17 : ¬ p false 3 5) (_x19 : ¬ p false 4 5) (_x21 : ¬ p false 5 6) : False := by
  apply h.fail false 1 5 3 2 0 2 3 4 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x1 | exact _x7 | exact _x9 | exact _x11
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x5 | exact _x17 | exact _x19 | exact _x21
theorem c1324 (_x1 : ¬ p false 0 1) (_x7 : ¬ p false 1 2) (_x9 : ¬ p false 1 4) (_x11 : ¬ p false 1 6) (_x5 : ¬ p false 0 5) (_x14 : ¬ p false 2 5) (_x19 : ¬ p false 4 5) (_x21 : ¬ p false 5 6) : False := by
  apply h.fail false 1 5 3 3 0 2 3 4 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x1 | exact _x7 | exact _x9 | exact _x11
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x5 | exact _x14 | exact _x19 | exact _x21
theorem c1325 (_x1 : ¬ p false 0 1) (_x7 : ¬ p false 1 2) (_x9 : ¬ p false 1 4) (_x11 : ¬ p false 1 6) (_x5 : ¬ p false 0 5) (_x14 : ¬ p false 2 5) (_x17 : ¬ p false 3 5) (_x21 : ¬ p false 5 6) : False := by
  apply h.fail false 1 5 3 4 0 2 3 4 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x1 | exact _x7 | exact _x9 | exact _x11
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x5 | exact _x14 | exact _x17 | exact _x21
theorem c1326 (_x1 : ¬ p false 0 1) (_x7 : ¬ p false 1 2) (_x9 : ¬ p false 1 4) (_x11 : ¬ p false 1 6) (_x5 : ¬ p false 0 5) (_x14 : ¬ p false 2 5) (_x17 : ¬ p false 3 5) (_x19 : ¬ p false 4 5) : False := by
  apply h.fail false 1 5 3 6 0 2 3 4 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x1 | exact _x7 | exact _x9 | exact _x11
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x5 | exact _x14 | exact _x17 | exact _x19
theorem c1327 (_x1 : ¬ p false 0 1) (_x7 : ¬ p false 1 2) (_x8 : ¬ p false 1 3) (_x11 : ¬ p false 1 6) (_x14 : ¬ p false 2 5) (_x17 : ¬ p false 3 5) (_x19 : ¬ p false 4 5) (_x21 : ¬ p false 5 6) : False := by
  apply h.fail false 1 5 4 0 0 2 3 4 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x1 | exact _x7 | exact _x8 | exact _x11
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x14 | exact _x17 | exact _x19 | exact _x21
theorem c1328 (_x1 : ¬ p false 0 1) (_x7 : ¬ p false 1 2) (_x8 : ¬ p false 1 3) (_x11 : ¬ p false 1 6) (_x5 : ¬ p false 0 5) (_x17 : ¬ p false 3 5) (_x19 : ¬ p false 4 5) (_x21 : ¬ p false 5 6) : False := by
  apply h.fail false 1 5 4 2 0 2 3 4 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x1 | exact _x7 | exact _x8 | exact _x11
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x5 | exact _x17 | exact _x19 | exact _x21
theorem c1329 (_x1 : ¬ p false 0 1) (_x7 : ¬ p false 1 2) (_x8 : ¬ p false 1 3) (_x11 : ¬ p false 1 6) (_x5 : ¬ p false 0 5) (_x14 : ¬ p false 2 5) (_x19 : ¬ p false 4 5) (_x21 : ¬ p false 5 6) : False := by
  apply h.fail false 1 5 4 3 0 2 3 4 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x1 | exact _x7 | exact _x8 | exact _x11
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x5 | exact _x14 | exact _x19 | exact _x21
theorem c1330 (_x1 : ¬ p false 0 1) (_x7 : ¬ p false 1 2) (_x8 : ¬ p false 1 3) (_x11 : ¬ p false 1 6) (_x5 : ¬ p false 0 5) (_x14 : ¬ p false 2 5) (_x17 : ¬ p false 3 5) (_x21 : ¬ p false 5 6) : False := by
  apply h.fail false 1 5 4 4 0 2 3 4 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x1 | exact _x7 | exact _x8 | exact _x11
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x5 | exact _x14 | exact _x17 | exact _x21
theorem c1331 (_x1 : ¬ p false 0 1) (_x7 : ¬ p false 1 2) (_x8 : ¬ p false 1 3) (_x11 : ¬ p false 1 6) (_x5 : ¬ p false 0 5) (_x14 : ¬ p false 2 5) (_x17 : ¬ p false 3 5) (_x19 : ¬ p false 4 5) : False := by
  apply h.fail false 1 5 4 6 0 2 3 4 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x1 | exact _x7 | exact _x8 | exact _x11
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x5 | exact _x14 | exact _x17 | exact _x19
theorem c1332 (_x1 : ¬ p false 0 1) (_x7 : ¬ p false 1 2) (_x8 : ¬ p false 1 3) (_x9 : ¬ p false 1 4) (_x14 : ¬ p false 2 5) (_x17 : ¬ p false 3 5) (_x19 : ¬ p false 4 5) (_x21 : ¬ p false 5 6) : False := by
  apply h.fail false 1 5 6 0 0 2 3 4 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x1 | exact _x7 | exact _x8 | exact _x9
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x14 | exact _x17 | exact _x19 | exact _x21
theorem c1333 (_x1 : ¬ p false 0 1) (_x7 : ¬ p false 1 2) (_x8 : ¬ p false 1 3) (_x9 : ¬ p false 1 4) (_x5 : ¬ p false 0 5) (_x17 : ¬ p false 3 5) (_x19 : ¬ p false 4 5) (_x21 : ¬ p false 5 6) : False := by
  apply h.fail false 1 5 6 2 0 2 3 4 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x1 | exact _x7 | exact _x8 | exact _x9
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x5 | exact _x17 | exact _x19 | exact _x21
theorem c1334 (_x1 : ¬ p false 0 1) (_x7 : ¬ p false 1 2) (_x8 : ¬ p false 1 3) (_x9 : ¬ p false 1 4) (_x5 : ¬ p false 0 5) (_x14 : ¬ p false 2 5) (_x19 : ¬ p false 4 5) (_x21 : ¬ p false 5 6) : False := by
  apply h.fail false 1 5 6 3 0 2 3 4 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x1 | exact _x7 | exact _x8 | exact _x9
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x5 | exact _x14 | exact _x19 | exact _x21
theorem c1335 (_x1 : ¬ p false 0 1) (_x7 : ¬ p false 1 2) (_x8 : ¬ p false 1 3) (_x9 : ¬ p false 1 4) (_x5 : ¬ p false 0 5) (_x14 : ¬ p false 2 5) (_x17 : ¬ p false 3 5) (_x21 : ¬ p false 5 6) : False := by
  apply h.fail false 1 5 6 4 0 2 3 4 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x1 | exact _x7 | exact _x8 | exact _x9
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x5 | exact _x14 | exact _x17 | exact _x21
theorem c1336 (_x1 : ¬ p false 0 1) (_x7 : ¬ p false 1 2) (_x8 : ¬ p false 1 3) (_x9 : ¬ p false 1 4) (_x5 : ¬ p false 0 5) (_x14 : ¬ p false 2 5) (_x17 : ¬ p false 3 5) (_x19 : ¬ p false 4 5) : False := by
  apply h.fail false 1 5 6 6 0 2 3 4 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x1 | exact _x7 | exact _x8 | exact _x9
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x5 | exact _x14 | exact _x17 | exact _x19
theorem c1337 (_x28 : ¬ p true 1 2) (_x29 : ¬ p true 1 3) (_x30 : ¬ p true 1 4) (_x32 : ¬ p true 1 6) (_x35 : ¬ p true 2 5) (_x38 : ¬ p true 3 5) (_x40 : ¬ p true 4 5) (_x42 : ¬ p true 5 6) : False := by
  apply h.fail true 1 5 0 0 0 2 3 4 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x28 | exact _x29 | exact _x30 | exact _x32
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x35 | exact _x38 | exact _x40 | exact _x42
theorem c1338 (_x28 : ¬ p true 1 2) (_x29 : ¬ p true 1 3) (_x30 : ¬ p true 1 4) (_x32 : ¬ p true 1 6) (_x26 : ¬ p true 0 5) (_x38 : ¬ p true 3 5) (_x40 : ¬ p true 4 5) (_x42 : ¬ p true 5 6) : False := by
  apply h.fail true 1 5 0 2 0 2 3 4 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x28 | exact _x29 | exact _x30 | exact _x32
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x26 | exact _x38 | exact _x40 | exact _x42
theorem c1339 (_x28 : ¬ p true 1 2) (_x29 : ¬ p true 1 3) (_x30 : ¬ p true 1 4) (_x32 : ¬ p true 1 6) (_x26 : ¬ p true 0 5) (_x35 : ¬ p true 2 5) (_x40 : ¬ p true 4 5) (_x42 : ¬ p true 5 6) : False := by
  apply h.fail true 1 5 0 3 0 2 3 4 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x28 | exact _x29 | exact _x30 | exact _x32
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x26 | exact _x35 | exact _x40 | exact _x42
theorem c1340 (_x28 : ¬ p true 1 2) (_x29 : ¬ p true 1 3) (_x30 : ¬ p true 1 4) (_x32 : ¬ p true 1 6) (_x26 : ¬ p true 0 5) (_x35 : ¬ p true 2 5) (_x38 : ¬ p true 3 5) (_x42 : ¬ p true 5 6) : False := by
  apply h.fail true 1 5 0 4 0 2 3 4 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x28 | exact _x29 | exact _x30 | exact _x32
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x26 | exact _x35 | exact _x38 | exact _x42
theorem c1341 (_x28 : ¬ p true 1 2) (_x29 : ¬ p true 1 3) (_x30 : ¬ p true 1 4) (_x32 : ¬ p true 1 6) (_x26 : ¬ p true 0 5) (_x35 : ¬ p true 2 5) (_x38 : ¬ p true 3 5) (_x40 : ¬ p true 4 5) : False := by
  apply h.fail true 1 5 0 6 0 2 3 4 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x28 | exact _x29 | exact _x30 | exact _x32
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x26 | exact _x35 | exact _x38 | exact _x40
theorem c1342 (_x22 : ¬ p true 0 1) (_x29 : ¬ p true 1 3) (_x30 : ¬ p true 1 4) (_x32 : ¬ p true 1 6) (_x35 : ¬ p true 2 5) (_x38 : ¬ p true 3 5) (_x40 : ¬ p true 4 5) (_x42 : ¬ p true 5 6) : False := by
  apply h.fail true 1 5 2 0 0 2 3 4 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x22 | exact _x29 | exact _x30 | exact _x32
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x35 | exact _x38 | exact _x40 | exact _x42
theorem c1343 (_x22 : ¬ p true 0 1) (_x29 : ¬ p true 1 3) (_x30 : ¬ p true 1 4) (_x32 : ¬ p true 1 6) (_x26 : ¬ p true 0 5) (_x38 : ¬ p true 3 5) (_x40 : ¬ p true 4 5) (_x42 : ¬ p true 5 6) : False := by
  apply h.fail true 1 5 2 2 0 2 3 4 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x22 | exact _x29 | exact _x30 | exact _x32
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x26 | exact _x38 | exact _x40 | exact _x42
theorem c1344 (_x22 : ¬ p true 0 1) (_x29 : ¬ p true 1 3) (_x30 : ¬ p true 1 4) (_x32 : ¬ p true 1 6) (_x26 : ¬ p true 0 5) (_x35 : ¬ p true 2 5) (_x40 : ¬ p true 4 5) (_x42 : ¬ p true 5 6) : False := by
  apply h.fail true 1 5 2 3 0 2 3 4 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x22 | exact _x29 | exact _x30 | exact _x32
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x26 | exact _x35 | exact _x40 | exact _x42
theorem c1345 (_x22 : ¬ p true 0 1) (_x29 : ¬ p true 1 3) (_x30 : ¬ p true 1 4) (_x32 : ¬ p true 1 6) (_x26 : ¬ p true 0 5) (_x35 : ¬ p true 2 5) (_x38 : ¬ p true 3 5) (_x42 : ¬ p true 5 6) : False := by
  apply h.fail true 1 5 2 4 0 2 3 4 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x22 | exact _x29 | exact _x30 | exact _x32
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x26 | exact _x35 | exact _x38 | exact _x42
theorem c1346 (_x22 : ¬ p true 0 1) (_x29 : ¬ p true 1 3) (_x30 : ¬ p true 1 4) (_x32 : ¬ p true 1 6) (_x26 : ¬ p true 0 5) (_x35 : ¬ p true 2 5) (_x38 : ¬ p true 3 5) (_x40 : ¬ p true 4 5) : False := by
  apply h.fail true 1 5 2 6 0 2 3 4 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x22 | exact _x29 | exact _x30 | exact _x32
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x26 | exact _x35 | exact _x38 | exact _x40
theorem c1347 (_x22 : ¬ p true 0 1) (_x28 : ¬ p true 1 2) (_x30 : ¬ p true 1 4) (_x32 : ¬ p true 1 6) (_x35 : ¬ p true 2 5) (_x38 : ¬ p true 3 5) (_x40 : ¬ p true 4 5) (_x42 : ¬ p true 5 6) : False := by
  apply h.fail true 1 5 3 0 0 2 3 4 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x22 | exact _x28 | exact _x30 | exact _x32
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x35 | exact _x38 | exact _x40 | exact _x42
theorem c1348 (_x22 : ¬ p true 0 1) (_x28 : ¬ p true 1 2) (_x30 : ¬ p true 1 4) (_x32 : ¬ p true 1 6) (_x26 : ¬ p true 0 5) (_x38 : ¬ p true 3 5) (_x40 : ¬ p true 4 5) (_x42 : ¬ p true 5 6) : False := by
  apply h.fail true 1 5 3 2 0 2 3 4 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x22 | exact _x28 | exact _x30 | exact _x32
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x26 | exact _x38 | exact _x40 | exact _x42
theorem c1349 (_x22 : ¬ p true 0 1) (_x28 : ¬ p true 1 2) (_x30 : ¬ p true 1 4) (_x32 : ¬ p true 1 6) (_x26 : ¬ p true 0 5) (_x35 : ¬ p true 2 5) (_x40 : ¬ p true 4 5) (_x42 : ¬ p true 5 6) : False := by
  apply h.fail true 1 5 3 3 0 2 3 4 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x22 | exact _x28 | exact _x30 | exact _x32
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x26 | exact _x35 | exact _x40 | exact _x42
theorem c1350 (_x22 : ¬ p true 0 1) (_x28 : ¬ p true 1 2) (_x30 : ¬ p true 1 4) (_x32 : ¬ p true 1 6) (_x26 : ¬ p true 0 5) (_x35 : ¬ p true 2 5) (_x38 : ¬ p true 3 5) (_x42 : ¬ p true 5 6) : False := by
  apply h.fail true 1 5 3 4 0 2 3 4 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x22 | exact _x28 | exact _x30 | exact _x32
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x26 | exact _x35 | exact _x38 | exact _x42
theorem c1351 (_x22 : ¬ p true 0 1) (_x28 : ¬ p true 1 2) (_x30 : ¬ p true 1 4) (_x32 : ¬ p true 1 6) (_x26 : ¬ p true 0 5) (_x35 : ¬ p true 2 5) (_x38 : ¬ p true 3 5) (_x40 : ¬ p true 4 5) : False := by
  apply h.fail true 1 5 3 6 0 2 3 4 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x22 | exact _x28 | exact _x30 | exact _x32
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x26 | exact _x35 | exact _x38 | exact _x40
theorem c1352 (_x22 : ¬ p true 0 1) (_x28 : ¬ p true 1 2) (_x29 : ¬ p true 1 3) (_x32 : ¬ p true 1 6) (_x35 : ¬ p true 2 5) (_x38 : ¬ p true 3 5) (_x40 : ¬ p true 4 5) (_x42 : ¬ p true 5 6) : False := by
  apply h.fail true 1 5 4 0 0 2 3 4 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x22 | exact _x28 | exact _x29 | exact _x32
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x35 | exact _x38 | exact _x40 | exact _x42
theorem c1353 (_x22 : ¬ p true 0 1) (_x28 : ¬ p true 1 2) (_x29 : ¬ p true 1 3) (_x32 : ¬ p true 1 6) (_x26 : ¬ p true 0 5) (_x38 : ¬ p true 3 5) (_x40 : ¬ p true 4 5) (_x42 : ¬ p true 5 6) : False := by
  apply h.fail true 1 5 4 2 0 2 3 4 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x22 | exact _x28 | exact _x29 | exact _x32
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x26 | exact _x38 | exact _x40 | exact _x42
theorem c1354 (_x22 : ¬ p true 0 1) (_x28 : ¬ p true 1 2) (_x29 : ¬ p true 1 3) (_x32 : ¬ p true 1 6) (_x26 : ¬ p true 0 5) (_x35 : ¬ p true 2 5) (_x40 : ¬ p true 4 5) (_x42 : ¬ p true 5 6) : False := by
  apply h.fail true 1 5 4 3 0 2 3 4 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x22 | exact _x28 | exact _x29 | exact _x32
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x26 | exact _x35 | exact _x40 | exact _x42
theorem c1355 (_x22 : ¬ p true 0 1) (_x28 : ¬ p true 1 2) (_x29 : ¬ p true 1 3) (_x32 : ¬ p true 1 6) (_x26 : ¬ p true 0 5) (_x35 : ¬ p true 2 5) (_x38 : ¬ p true 3 5) (_x42 : ¬ p true 5 6) : False := by
  apply h.fail true 1 5 4 4 0 2 3 4 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x22 | exact _x28 | exact _x29 | exact _x32
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x26 | exact _x35 | exact _x38 | exact _x42
theorem c1356 (_x22 : ¬ p true 0 1) (_x28 : ¬ p true 1 2) (_x29 : ¬ p true 1 3) (_x32 : ¬ p true 1 6) (_x26 : ¬ p true 0 5) (_x35 : ¬ p true 2 5) (_x38 : ¬ p true 3 5) (_x40 : ¬ p true 4 5) : False := by
  apply h.fail true 1 5 4 6 0 2 3 4 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x22 | exact _x28 | exact _x29 | exact _x32
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x26 | exact _x35 | exact _x38 | exact _x40
theorem c1357 (_x22 : ¬ p true 0 1) (_x28 : ¬ p true 1 2) (_x29 : ¬ p true 1 3) (_x30 : ¬ p true 1 4) (_x35 : ¬ p true 2 5) (_x38 : ¬ p true 3 5) (_x40 : ¬ p true 4 5) (_x42 : ¬ p true 5 6) : False := by
  apply h.fail true 1 5 6 0 0 2 3 4 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x22 | exact _x28 | exact _x29 | exact _x30
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x35 | exact _x38 | exact _x40 | exact _x42
theorem c1358 (_x22 : ¬ p true 0 1) (_x28 : ¬ p true 1 2) (_x29 : ¬ p true 1 3) (_x30 : ¬ p true 1 4) (_x26 : ¬ p true 0 5) (_x38 : ¬ p true 3 5) (_x40 : ¬ p true 4 5) (_x42 : ¬ p true 5 6) : False := by
  apply h.fail true 1 5 6 2 0 2 3 4 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x22 | exact _x28 | exact _x29 | exact _x30
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x26 | exact _x38 | exact _x40 | exact _x42
theorem c1359 (_x22 : ¬ p true 0 1) (_x28 : ¬ p true 1 2) (_x29 : ¬ p true 1 3) (_x30 : ¬ p true 1 4) (_x26 : ¬ p true 0 5) (_x35 : ¬ p true 2 5) (_x40 : ¬ p true 4 5) (_x42 : ¬ p true 5 6) : False := by
  apply h.fail true 1 5 6 3 0 2 3 4 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x22 | exact _x28 | exact _x29 | exact _x30
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x26 | exact _x35 | exact _x40 | exact _x42
theorem c1360 (_x22 : ¬ p true 0 1) (_x28 : ¬ p true 1 2) (_x29 : ¬ p true 1 3) (_x30 : ¬ p true 1 4) (_x26 : ¬ p true 0 5) (_x35 : ¬ p true 2 5) (_x38 : ¬ p true 3 5) (_x42 : ¬ p true 5 6) : False := by
  apply h.fail true 1 5 6 4 0 2 3 4 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x22 | exact _x28 | exact _x29 | exact _x30
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x26 | exact _x35 | exact _x38 | exact _x42
theorem c1361 (_x22 : ¬ p true 0 1) (_x28 : ¬ p true 1 2) (_x29 : ¬ p true 1 3) (_x30 : ¬ p true 1 4) (_x26 : ¬ p true 0 5) (_x35 : ¬ p true 2 5) (_x38 : ¬ p true 3 5) (_x40 : ¬ p true 4 5) : False := by
  apply h.fail true 1 5 6 6 0 2 3 4 6 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x22 | exact _x28 | exact _x29 | exact _x30
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x26 | exact _x35 | exact _x38 | exact _x40
theorem c1362 (_x7 : ¬ p false 1 2) (_x8 : ¬ p false 1 3) (_x9 : ¬ p false 1 4) (_x10 : ¬ p false 1 5) (_x15 : ¬ p false 2 6) (_x18 : ¬ p false 3 6) (_x20 : ¬ p false 4 6) (_x21 : ¬ p false 5 6) : False := by
  apply h.fail false 1 6 0 0 0 2 3 4 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x7 | exact _x8 | exact _x9 | exact _x10
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x15 | exact _x18 | exact _x20 | exact _x21
theorem c1363 (_x7 : ¬ p false 1 2) (_x8 : ¬ p false 1 3) (_x9 : ¬ p false 1 4) (_x10 : ¬ p false 1 5) (_x6 : ¬ p false 0 6) (_x18 : ¬ p false 3 6) (_x20 : ¬ p false 4 6) (_x21 : ¬ p false 5 6) : False := by
  apply h.fail false 1 6 0 2 0 2 3 4 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x7 | exact _x8 | exact _x9 | exact _x10
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x6 | exact _x18 | exact _x20 | exact _x21
theorem c1364 (_x7 : ¬ p false 1 2) (_x8 : ¬ p false 1 3) (_x9 : ¬ p false 1 4) (_x10 : ¬ p false 1 5) (_x6 : ¬ p false 0 6) (_x15 : ¬ p false 2 6) (_x20 : ¬ p false 4 6) (_x21 : ¬ p false 5 6) : False := by
  apply h.fail false 1 6 0 3 0 2 3 4 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x7 | exact _x8 | exact _x9 | exact _x10
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x6 | exact _x15 | exact _x20 | exact _x21
theorem c1365 (_x7 : ¬ p false 1 2) (_x8 : ¬ p false 1 3) (_x9 : ¬ p false 1 4) (_x10 : ¬ p false 1 5) (_x6 : ¬ p false 0 6) (_x15 : ¬ p false 2 6) (_x18 : ¬ p false 3 6) (_x21 : ¬ p false 5 6) : False := by
  apply h.fail false 1 6 0 4 0 2 3 4 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x7 | exact _x8 | exact _x9 | exact _x10
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x6 | exact _x15 | exact _x18 | exact _x21
theorem c1366 (_x7 : ¬ p false 1 2) (_x8 : ¬ p false 1 3) (_x9 : ¬ p false 1 4) (_x10 : ¬ p false 1 5) (_x6 : ¬ p false 0 6) (_x15 : ¬ p false 2 6) (_x18 : ¬ p false 3 6) (_x20 : ¬ p false 4 6) : False := by
  apply h.fail false 1 6 0 5 0 2 3 4 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x7 | exact _x8 | exact _x9 | exact _x10
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x6 | exact _x15 | exact _x18 | exact _x20
theorem c1367 (_x1 : ¬ p false 0 1) (_x8 : ¬ p false 1 3) (_x9 : ¬ p false 1 4) (_x10 : ¬ p false 1 5) (_x15 : ¬ p false 2 6) (_x18 : ¬ p false 3 6) (_x20 : ¬ p false 4 6) (_x21 : ¬ p false 5 6) : False := by
  apply h.fail false 1 6 2 0 0 2 3 4 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x1 | exact _x8 | exact _x9 | exact _x10
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x15 | exact _x18 | exact _x20 | exact _x21
theorem c1368 (_x1 : ¬ p false 0 1) (_x8 : ¬ p false 1 3) (_x9 : ¬ p false 1 4) (_x10 : ¬ p false 1 5) (_x6 : ¬ p false 0 6) (_x18 : ¬ p false 3 6) (_x20 : ¬ p false 4 6) (_x21 : ¬ p false 5 6) : False := by
  apply h.fail false 1 6 2 2 0 2 3 4 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x1 | exact _x8 | exact _x9 | exact _x10
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x6 | exact _x18 | exact _x20 | exact _x21
theorem c1369 (_x1 : ¬ p false 0 1) (_x8 : ¬ p false 1 3) (_x9 : ¬ p false 1 4) (_x10 : ¬ p false 1 5) (_x6 : ¬ p false 0 6) (_x15 : ¬ p false 2 6) (_x20 : ¬ p false 4 6) (_x21 : ¬ p false 5 6) : False := by
  apply h.fail false 1 6 2 3 0 2 3 4 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x1 | exact _x8 | exact _x9 | exact _x10
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x6 | exact _x15 | exact _x20 | exact _x21
theorem c1370 (_x1 : ¬ p false 0 1) (_x8 : ¬ p false 1 3) (_x9 : ¬ p false 1 4) (_x10 : ¬ p false 1 5) (_x6 : ¬ p false 0 6) (_x15 : ¬ p false 2 6) (_x18 : ¬ p false 3 6) (_x21 : ¬ p false 5 6) : False := by
  apply h.fail false 1 6 2 4 0 2 3 4 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x1 | exact _x8 | exact _x9 | exact _x10
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x6 | exact _x15 | exact _x18 | exact _x21
theorem c1371 (_x1 : ¬ p false 0 1) (_x8 : ¬ p false 1 3) (_x9 : ¬ p false 1 4) (_x10 : ¬ p false 1 5) (_x6 : ¬ p false 0 6) (_x15 : ¬ p false 2 6) (_x18 : ¬ p false 3 6) (_x20 : ¬ p false 4 6) : False := by
  apply h.fail false 1 6 2 5 0 2 3 4 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x1 | exact _x8 | exact _x9 | exact _x10
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x6 | exact _x15 | exact _x18 | exact _x20
theorem c1372 (_x1 : ¬ p false 0 1) (_x7 : ¬ p false 1 2) (_x9 : ¬ p false 1 4) (_x10 : ¬ p false 1 5) (_x15 : ¬ p false 2 6) (_x18 : ¬ p false 3 6) (_x20 : ¬ p false 4 6) (_x21 : ¬ p false 5 6) : False := by
  apply h.fail false 1 6 3 0 0 2 3 4 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x1 | exact _x7 | exact _x9 | exact _x10
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x15 | exact _x18 | exact _x20 | exact _x21
theorem c1373 (_x1 : ¬ p false 0 1) (_x7 : ¬ p false 1 2) (_x9 : ¬ p false 1 4) (_x10 : ¬ p false 1 5) (_x6 : ¬ p false 0 6) (_x18 : ¬ p false 3 6) (_x20 : ¬ p false 4 6) (_x21 : ¬ p false 5 6) : False := by
  apply h.fail false 1 6 3 2 0 2 3 4 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x1 | exact _x7 | exact _x9 | exact _x10
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x6 | exact _x18 | exact _x20 | exact _x21
theorem c1374 (_x1 : ¬ p false 0 1) (_x7 : ¬ p false 1 2) (_x9 : ¬ p false 1 4) (_x10 : ¬ p false 1 5) (_x6 : ¬ p false 0 6) (_x15 : ¬ p false 2 6) (_x20 : ¬ p false 4 6) (_x21 : ¬ p false 5 6) : False := by
  apply h.fail false 1 6 3 3 0 2 3 4 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x1 | exact _x7 | exact _x9 | exact _x10
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x6 | exact _x15 | exact _x20 | exact _x21
theorem c1375 (_x1 : ¬ p false 0 1) (_x7 : ¬ p false 1 2) (_x9 : ¬ p false 1 4) (_x10 : ¬ p false 1 5) (_x6 : ¬ p false 0 6) (_x15 : ¬ p false 2 6) (_x18 : ¬ p false 3 6) (_x21 : ¬ p false 5 6) : False := by
  apply h.fail false 1 6 3 4 0 2 3 4 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x1 | exact _x7 | exact _x9 | exact _x10
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x6 | exact _x15 | exact _x18 | exact _x21
theorem c1376 (_x1 : ¬ p false 0 1) (_x7 : ¬ p false 1 2) (_x9 : ¬ p false 1 4) (_x10 : ¬ p false 1 5) (_x6 : ¬ p false 0 6) (_x15 : ¬ p false 2 6) (_x18 : ¬ p false 3 6) (_x20 : ¬ p false 4 6) : False := by
  apply h.fail false 1 6 3 5 0 2 3 4 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x1 | exact _x7 | exact _x9 | exact _x10
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x6 | exact _x15 | exact _x18 | exact _x20
theorem c1377 (_x1 : ¬ p false 0 1) (_x7 : ¬ p false 1 2) (_x8 : ¬ p false 1 3) (_x10 : ¬ p false 1 5) (_x15 : ¬ p false 2 6) (_x18 : ¬ p false 3 6) (_x20 : ¬ p false 4 6) (_x21 : ¬ p false 5 6) : False := by
  apply h.fail false 1 6 4 0 0 2 3 4 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x1 | exact _x7 | exact _x8 | exact _x10
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x15 | exact _x18 | exact _x20 | exact _x21
theorem c1378 (_x1 : ¬ p false 0 1) (_x7 : ¬ p false 1 2) (_x8 : ¬ p false 1 3) (_x10 : ¬ p false 1 5) (_x6 : ¬ p false 0 6) (_x18 : ¬ p false 3 6) (_x20 : ¬ p false 4 6) (_x21 : ¬ p false 5 6) : False := by
  apply h.fail false 1 6 4 2 0 2 3 4 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x1 | exact _x7 | exact _x8 | exact _x10
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x6 | exact _x18 | exact _x20 | exact _x21
theorem c1379 (_x1 : ¬ p false 0 1) (_x7 : ¬ p false 1 2) (_x8 : ¬ p false 1 3) (_x10 : ¬ p false 1 5) (_x6 : ¬ p false 0 6) (_x15 : ¬ p false 2 6) (_x20 : ¬ p false 4 6) (_x21 : ¬ p false 5 6) : False := by
  apply h.fail false 1 6 4 3 0 2 3 4 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x1 | exact _x7 | exact _x8 | exact _x10
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x6 | exact _x15 | exact _x20 | exact _x21
theorem c1380 (_x1 : ¬ p false 0 1) (_x7 : ¬ p false 1 2) (_x8 : ¬ p false 1 3) (_x10 : ¬ p false 1 5) (_x6 : ¬ p false 0 6) (_x15 : ¬ p false 2 6) (_x18 : ¬ p false 3 6) (_x21 : ¬ p false 5 6) : False := by
  apply h.fail false 1 6 4 4 0 2 3 4 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x1 | exact _x7 | exact _x8 | exact _x10
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x6 | exact _x15 | exact _x18 | exact _x21
theorem c1381 (_x1 : ¬ p false 0 1) (_x7 : ¬ p false 1 2) (_x8 : ¬ p false 1 3) (_x10 : ¬ p false 1 5) (_x6 : ¬ p false 0 6) (_x15 : ¬ p false 2 6) (_x18 : ¬ p false 3 6) (_x20 : ¬ p false 4 6) : False := by
  apply h.fail false 1 6 4 5 0 2 3 4 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x1 | exact _x7 | exact _x8 | exact _x10
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x6 | exact _x15 | exact _x18 | exact _x20
theorem c1382 (_x1 : ¬ p false 0 1) (_x7 : ¬ p false 1 2) (_x8 : ¬ p false 1 3) (_x9 : ¬ p false 1 4) (_x15 : ¬ p false 2 6) (_x18 : ¬ p false 3 6) (_x20 : ¬ p false 4 6) (_x21 : ¬ p false 5 6) : False := by
  apply h.fail false 1 6 5 0 0 2 3 4 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x1 | exact _x7 | exact _x8 | exact _x9
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x15 | exact _x18 | exact _x20 | exact _x21
theorem c1383 (_x1 : ¬ p false 0 1) (_x7 : ¬ p false 1 2) (_x8 : ¬ p false 1 3) (_x9 : ¬ p false 1 4) (_x6 : ¬ p false 0 6) (_x18 : ¬ p false 3 6) (_x20 : ¬ p false 4 6) (_x21 : ¬ p false 5 6) : False := by
  apply h.fail false 1 6 5 2 0 2 3 4 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x1 | exact _x7 | exact _x8 | exact _x9
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x6 | exact _x18 | exact _x20 | exact _x21
theorem c1384 (_x1 : ¬ p false 0 1) (_x7 : ¬ p false 1 2) (_x8 : ¬ p false 1 3) (_x9 : ¬ p false 1 4) (_x6 : ¬ p false 0 6) (_x15 : ¬ p false 2 6) (_x20 : ¬ p false 4 6) (_x21 : ¬ p false 5 6) : False := by
  apply h.fail false 1 6 5 3 0 2 3 4 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x1 | exact _x7 | exact _x8 | exact _x9
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x6 | exact _x15 | exact _x20 | exact _x21
theorem c1385 (_x1 : ¬ p false 0 1) (_x7 : ¬ p false 1 2) (_x8 : ¬ p false 1 3) (_x9 : ¬ p false 1 4) (_x6 : ¬ p false 0 6) (_x15 : ¬ p false 2 6) (_x18 : ¬ p false 3 6) (_x21 : ¬ p false 5 6) : False := by
  apply h.fail false 1 6 5 4 0 2 3 4 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x1 | exact _x7 | exact _x8 | exact _x9
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x6 | exact _x15 | exact _x18 | exact _x21
theorem c1386 (_x1 : ¬ p false 0 1) (_x7 : ¬ p false 1 2) (_x8 : ¬ p false 1 3) (_x9 : ¬ p false 1 4) (_x6 : ¬ p false 0 6) (_x15 : ¬ p false 2 6) (_x18 : ¬ p false 3 6) (_x20 : ¬ p false 4 6) : False := by
  apply h.fail false 1 6 5 5 0 2 3 4 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x1 | exact _x7 | exact _x8 | exact _x9
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x6 | exact _x15 | exact _x18 | exact _x20
theorem c1387 (_x28 : ¬ p true 1 2) (_x29 : ¬ p true 1 3) (_x30 : ¬ p true 1 4) (_x31 : ¬ p true 1 5) (_x36 : ¬ p true 2 6) (_x39 : ¬ p true 3 6) (_x41 : ¬ p true 4 6) (_x42 : ¬ p true 5 6) : False := by
  apply h.fail true 1 6 0 0 0 2 3 4 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x28 | exact _x29 | exact _x30 | exact _x31
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x36 | exact _x39 | exact _x41 | exact _x42
theorem c1388 (_x28 : ¬ p true 1 2) (_x29 : ¬ p true 1 3) (_x30 : ¬ p true 1 4) (_x31 : ¬ p true 1 5) (_x27 : ¬ p true 0 6) (_x39 : ¬ p true 3 6) (_x41 : ¬ p true 4 6) (_x42 : ¬ p true 5 6) : False := by
  apply h.fail true 1 6 0 2 0 2 3 4 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x28 | exact _x29 | exact _x30 | exact _x31
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x27 | exact _x39 | exact _x41 | exact _x42
theorem c1389 (_x28 : ¬ p true 1 2) (_x29 : ¬ p true 1 3) (_x30 : ¬ p true 1 4) (_x31 : ¬ p true 1 5) (_x27 : ¬ p true 0 6) (_x36 : ¬ p true 2 6) (_x41 : ¬ p true 4 6) (_x42 : ¬ p true 5 6) : False := by
  apply h.fail true 1 6 0 3 0 2 3 4 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x28 | exact _x29 | exact _x30 | exact _x31
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x27 | exact _x36 | exact _x41 | exact _x42
theorem c1390 (_x28 : ¬ p true 1 2) (_x29 : ¬ p true 1 3) (_x30 : ¬ p true 1 4) (_x31 : ¬ p true 1 5) (_x27 : ¬ p true 0 6) (_x36 : ¬ p true 2 6) (_x39 : ¬ p true 3 6) (_x42 : ¬ p true 5 6) : False := by
  apply h.fail true 1 6 0 4 0 2 3 4 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x28 | exact _x29 | exact _x30 | exact _x31
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x27 | exact _x36 | exact _x39 | exact _x42
theorem c1391 (_x28 : ¬ p true 1 2) (_x29 : ¬ p true 1 3) (_x30 : ¬ p true 1 4) (_x31 : ¬ p true 1 5) (_x27 : ¬ p true 0 6) (_x36 : ¬ p true 2 6) (_x39 : ¬ p true 3 6) (_x41 : ¬ p true 4 6) : False := by
  apply h.fail true 1 6 0 5 0 2 3 4 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x28 | exact _x29 | exact _x30 | exact _x31
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x27 | exact _x36 | exact _x39 | exact _x41
theorem c1392 (_x22 : ¬ p true 0 1) (_x29 : ¬ p true 1 3) (_x30 : ¬ p true 1 4) (_x31 : ¬ p true 1 5) (_x36 : ¬ p true 2 6) (_x39 : ¬ p true 3 6) (_x41 : ¬ p true 4 6) (_x42 : ¬ p true 5 6) : False := by
  apply h.fail true 1 6 2 0 0 2 3 4 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x22 | exact _x29 | exact _x30 | exact _x31
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x36 | exact _x39 | exact _x41 | exact _x42
theorem c1393 (_x22 : ¬ p true 0 1) (_x29 : ¬ p true 1 3) (_x30 : ¬ p true 1 4) (_x31 : ¬ p true 1 5) (_x27 : ¬ p true 0 6) (_x39 : ¬ p true 3 6) (_x41 : ¬ p true 4 6) (_x42 : ¬ p true 5 6) : False := by
  apply h.fail true 1 6 2 2 0 2 3 4 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x22 | exact _x29 | exact _x30 | exact _x31
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x27 | exact _x39 | exact _x41 | exact _x42
theorem c1394 (_x22 : ¬ p true 0 1) (_x29 : ¬ p true 1 3) (_x30 : ¬ p true 1 4) (_x31 : ¬ p true 1 5) (_x27 : ¬ p true 0 6) (_x36 : ¬ p true 2 6) (_x41 : ¬ p true 4 6) (_x42 : ¬ p true 5 6) : False := by
  apply h.fail true 1 6 2 3 0 2 3 4 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x22 | exact _x29 | exact _x30 | exact _x31
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x27 | exact _x36 | exact _x41 | exact _x42
theorem c1395 (_x22 : ¬ p true 0 1) (_x29 : ¬ p true 1 3) (_x30 : ¬ p true 1 4) (_x31 : ¬ p true 1 5) (_x27 : ¬ p true 0 6) (_x36 : ¬ p true 2 6) (_x39 : ¬ p true 3 6) (_x42 : ¬ p true 5 6) : False := by
  apply h.fail true 1 6 2 4 0 2 3 4 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x22 | exact _x29 | exact _x30 | exact _x31
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x27 | exact _x36 | exact _x39 | exact _x42
theorem c1396 (_x22 : ¬ p true 0 1) (_x29 : ¬ p true 1 3) (_x30 : ¬ p true 1 4) (_x31 : ¬ p true 1 5) (_x27 : ¬ p true 0 6) (_x36 : ¬ p true 2 6) (_x39 : ¬ p true 3 6) (_x41 : ¬ p true 4 6) : False := by
  apply h.fail true 1 6 2 5 0 2 3 4 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x22 | exact _x29 | exact _x30 | exact _x31
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x27 | exact _x36 | exact _x39 | exact _x41
theorem c1397 (_x22 : ¬ p true 0 1) (_x28 : ¬ p true 1 2) (_x30 : ¬ p true 1 4) (_x31 : ¬ p true 1 5) (_x36 : ¬ p true 2 6) (_x39 : ¬ p true 3 6) (_x41 : ¬ p true 4 6) (_x42 : ¬ p true 5 6) : False := by
  apply h.fail true 1 6 3 0 0 2 3 4 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x22 | exact _x28 | exact _x30 | exact _x31
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x36 | exact _x39 | exact _x41 | exact _x42
theorem c1398 (_x22 : ¬ p true 0 1) (_x28 : ¬ p true 1 2) (_x30 : ¬ p true 1 4) (_x31 : ¬ p true 1 5) (_x27 : ¬ p true 0 6) (_x39 : ¬ p true 3 6) (_x41 : ¬ p true 4 6) (_x42 : ¬ p true 5 6) : False := by
  apply h.fail true 1 6 3 2 0 2 3 4 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x22 | exact _x28 | exact _x30 | exact _x31
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x27 | exact _x39 | exact _x41 | exact _x42
theorem c1399 (_x22 : ¬ p true 0 1) (_x28 : ¬ p true 1 2) (_x30 : ¬ p true 1 4) (_x31 : ¬ p true 1 5) (_x27 : ¬ p true 0 6) (_x36 : ¬ p true 2 6) (_x41 : ¬ p true 4 6) (_x42 : ¬ p true 5 6) : False := by
  apply h.fail true 1 6 3 3 0 2 3 4 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x22 | exact _x28 | exact _x30 | exact _x31
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x27 | exact _x36 | exact _x41 | exact _x42
theorem c1400 (_x22 : ¬ p true 0 1) (_x28 : ¬ p true 1 2) (_x30 : ¬ p true 1 4) (_x31 : ¬ p true 1 5) (_x27 : ¬ p true 0 6) (_x36 : ¬ p true 2 6) (_x39 : ¬ p true 3 6) (_x42 : ¬ p true 5 6) : False := by
  apply h.fail true 1 6 3 4 0 2 3 4 5 (by decide)
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x22 | exact _x28 | exact _x30 | exact _x31
  · intro i m ne; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h₁|h₁|h₁|h₁|h₁ <;> subst i <;> first | exact False.elim (ne rfl) | exact _x27 | exact _x36 | exact _x39 | exact _x42
end A5.SevenCert
