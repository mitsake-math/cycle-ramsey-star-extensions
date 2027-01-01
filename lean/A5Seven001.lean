import A5Seven000
namespace A5.SevenCert
variable {p : Coloring} (h : Bad p)
include h
theorem c201 (_x24 : p true 0 3) (_x23 : p true 0 2) (_x28 : p true 1 2) (_x32 : p true 1 6) (_x41 : p true 4 6) (_x37 : p true 3 4) : False := by
  exact h.cycle true 0 2 1 6 4 3 (by decide) _x24 _x23 _x28 _x32 _x41 _x37
theorem c202 (_x6 : p false 0 6) (_x2 : p false 0 2) (_x12 : p false 2 3) (_x8 : p false 1 3) (_x9 : p false 1 4) (_x20 : p false 4 6) : False := by
  exact h.cycle false 0 2 3 1 4 6 (by decide) _x6 _x2 _x12 _x8 _x9 _x20
theorem c203 (_x27 : p true 0 6) (_x23 : p true 0 2) (_x33 : p true 2 3) (_x29 : p true 1 3) (_x30 : p true 1 4) (_x41 : p true 4 6) : False := by
  exact h.cycle true 0 2 3 1 4 6 (by decide) _x27 _x23 _x33 _x29 _x30 _x41
theorem c204 (_x4 : p false 0 4) (_x2 : p false 0 2) (_x12 : p false 2 3) (_x8 : p false 1 3) (_x11 : p false 1 6) (_x20 : p false 4 6) : False := by
  exact h.cycle false 0 2 3 1 6 4 (by decide) _x4 _x2 _x12 _x8 _x11 _x20
theorem c205 (_x25 : p true 0 4) (_x23 : p true 0 2) (_x33 : p true 2 3) (_x29 : p true 1 3) (_x32 : p true 1 6) (_x41 : p true 4 6) : False := by
  exact h.cycle true 0 2 3 1 6 4 (by decide) _x25 _x23 _x33 _x29 _x32 _x41
theorem c206 (_x6 : p false 0 6) (_x2 : p false 0 2) (_x12 : p false 2 3) (_x16 : p false 3 4) (_x9 : p false 1 4) (_x11 : p false 1 6) : False := by
  exact h.cycle false 0 2 3 4 1 6 (by decide) _x6 _x2 _x12 _x16 _x9 _x11
theorem c207 (_x27 : p true 0 6) (_x23 : p true 0 2) (_x33 : p true 2 3) (_x37 : p true 3 4) (_x30 : p true 1 4) (_x32 : p true 1 6) : False := by
  exact h.cycle true 0 2 3 4 1 6 (by decide) _x27 _x23 _x33 _x37 _x30 _x32
theorem c208 (_x4 : p false 0 4) (_x2 : p false 0 2) (_x12 : p false 2 3) (_x18 : p false 3 6) (_x11 : p false 1 6) (_x9 : p false 1 4) : False := by
  exact h.cycle false 0 2 3 6 1 4 (by decide) _x4 _x2 _x12 _x18 _x11 _x9
theorem c209 (_x25 : p true 0 4) (_x23 : p true 0 2) (_x33 : p true 2 3) (_x39 : p true 3 6) (_x32 : p true 1 6) (_x30 : p true 1 4) : False := by
  exact h.cycle true 0 2 3 6 1 4 (by decide) _x25 _x23 _x33 _x39 _x32 _x30
theorem c210 (_x6 : p false 0 6) (_x2 : p false 0 2) (_x13 : p false 2 4) (_x9 : p false 1 4) (_x8 : p false 1 3) (_x18 : p false 3 6) : False := by
  exact h.cycle false 0 2 4 1 3 6 (by decide) _x6 _x2 _x13 _x9 _x8 _x18
theorem c211 (_x27 : p true 0 6) (_x23 : p true 0 2) (_x34 : p true 2 4) (_x30 : p true 1 4) (_x29 : p true 1 3) (_x39 : p true 3 6) : False := by
  exact h.cycle true 0 2 4 1 3 6 (by decide) _x27 _x23 _x34 _x30 _x29 _x39
theorem c212 (_x3 : p false 0 3) (_x2 : p false 0 2) (_x13 : p false 2 4) (_x9 : p false 1 4) (_x11 : p false 1 6) (_x18 : p false 3 6) : False := by
  exact h.cycle false 0 2 4 1 6 3 (by decide) _x3 _x2 _x13 _x9 _x11 _x18
theorem c213 (_x24 : p true 0 3) (_x23 : p true 0 2) (_x34 : p true 2 4) (_x30 : p true 1 4) (_x32 : p true 1 6) (_x39 : p true 3 6) : False := by
  exact h.cycle true 0 2 4 1 6 3 (by decide) _x24 _x23 _x34 _x30 _x32 _x39
theorem c214 (_x6 : p false 0 6) (_x2 : p false 0 2) (_x13 : p false 2 4) (_x16 : p false 3 4) (_x8 : p false 1 3) (_x11 : p false 1 6) : False := by
  exact h.cycle false 0 2 4 3 1 6 (by decide) _x6 _x2 _x13 _x16 _x8 _x11
theorem c215 (_x27 : p true 0 6) (_x23 : p true 0 2) (_x34 : p true 2 4) (_x37 : p true 3 4) (_x29 : p true 1 3) (_x32 : p true 1 6) : False := by
  exact h.cycle true 0 2 4 3 1 6 (by decide) _x27 _x23 _x34 _x37 _x29 _x32
theorem c216 (_x3 : p false 0 3) (_x2 : p false 0 2) (_x13 : p false 2 4) (_x20 : p false 4 6) (_x11 : p false 1 6) (_x8 : p false 1 3) : False := by
  exact h.cycle false 0 2 4 6 1 3 (by decide) _x3 _x2 _x13 _x20 _x11 _x8
theorem c217 (_x24 : p true 0 3) (_x23 : p true 0 2) (_x34 : p true 2 4) (_x41 : p true 4 6) (_x32 : p true 1 6) (_x29 : p true 1 3) : False := by
  exact h.cycle true 0 2 4 6 1 3 (by decide) _x24 _x23 _x34 _x41 _x32 _x29
theorem c218 (_x4 : p false 0 4) (_x2 : p false 0 2) (_x15 : p false 2 6) (_x11 : p false 1 6) (_x8 : p false 1 3) (_x16 : p false 3 4) : False := by
  exact h.cycle false 0 2 6 1 3 4 (by decide) _x4 _x2 _x15 _x11 _x8 _x16
theorem c219 (_x25 : p true 0 4) (_x23 : p true 0 2) (_x36 : p true 2 6) (_x32 : p true 1 6) (_x29 : p true 1 3) (_x37 : p true 3 4) : False := by
  exact h.cycle true 0 2 6 1 3 4 (by decide) _x25 _x23 _x36 _x32 _x29 _x37
theorem c220 (_x3 : p false 0 3) (_x2 : p false 0 2) (_x15 : p false 2 6) (_x11 : p false 1 6) (_x9 : p false 1 4) (_x16 : p false 3 4) : False := by
  exact h.cycle false 0 2 6 1 4 3 (by decide) _x3 _x2 _x15 _x11 _x9 _x16
theorem c221 (_x24 : p true 0 3) (_x23 : p true 0 2) (_x36 : p true 2 6) (_x32 : p true 1 6) (_x30 : p true 1 4) (_x37 : p true 3 4) : False := by
  exact h.cycle true 0 2 6 1 4 3 (by decide) _x24 _x23 _x36 _x32 _x30 _x37
theorem c222 (_x4 : p false 0 4) (_x2 : p false 0 2) (_x15 : p false 2 6) (_x18 : p false 3 6) (_x8 : p false 1 3) (_x9 : p false 1 4) : False := by
  exact h.cycle false 0 2 6 3 1 4 (by decide) _x4 _x2 _x15 _x18 _x8 _x9
theorem c223 (_x25 : p true 0 4) (_x23 : p true 0 2) (_x36 : p true 2 6) (_x39 : p true 3 6) (_x29 : p true 1 3) (_x30 : p true 1 4) : False := by
  exact h.cycle true 0 2 6 3 1 4 (by decide) _x25 _x23 _x36 _x39 _x29 _x30
theorem c224 (_x3 : p false 0 3) (_x2 : p false 0 2) (_x15 : p false 2 6) (_x20 : p false 4 6) (_x9 : p false 1 4) (_x8 : p false 1 3) : False := by
  exact h.cycle false 0 2 6 4 1 3 (by decide) _x3 _x2 _x15 _x20 _x9 _x8
theorem c225 (_x24 : p true 0 3) (_x23 : p true 0 2) (_x36 : p true 2 6) (_x41 : p true 4 6) (_x30 : p true 1 4) (_x29 : p true 1 3) : False := by
  exact h.cycle true 0 2 6 4 1 3 (by decide) _x24 _x23 _x36 _x41 _x30 _x29
theorem c226 (_x6 : p false 0 6) (_x3 : p false 0 3) (_x8 : p false 1 3) (_x7 : p false 1 2) (_x13 : p false 2 4) (_x20 : p false 4 6) : False := by
  exact h.cycle false 0 3 1 2 4 6 (by decide) _x6 _x3 _x8 _x7 _x13 _x20
theorem c227 (_x27 : p true 0 6) (_x24 : p true 0 3) (_x29 : p true 1 3) (_x28 : p true 1 2) (_x34 : p true 2 4) (_x41 : p true 4 6) : False := by
  exact h.cycle true 0 3 1 2 4 6 (by decide) _x27 _x24 _x29 _x28 _x34 _x41
theorem c228 (_x4 : p false 0 4) (_x3 : p false 0 3) (_x8 : p false 1 3) (_x7 : p false 1 2) (_x15 : p false 2 6) (_x20 : p false 4 6) : False := by
  exact h.cycle false 0 3 1 2 6 4 (by decide) _x4 _x3 _x8 _x7 _x15 _x20
theorem c229 (_x25 : p true 0 4) (_x24 : p true 0 3) (_x29 : p true 1 3) (_x28 : p true 1 2) (_x36 : p true 2 6) (_x41 : p true 4 6) : False := by
  exact h.cycle true 0 3 1 2 6 4 (by decide) _x25 _x24 _x29 _x28 _x36 _x41
theorem c230 (_x6 : p false 0 6) (_x3 : p false 0 3) (_x8 : p false 1 3) (_x9 : p false 1 4) (_x13 : p false 2 4) (_x15 : p false 2 6) : False := by
  exact h.cycle false 0 3 1 4 2 6 (by decide) _x6 _x3 _x8 _x9 _x13 _x15
theorem c231 (_x27 : p true 0 6) (_x24 : p true 0 3) (_x29 : p true 1 3) (_x30 : p true 1 4) (_x34 : p true 2 4) (_x36 : p true 2 6) : False := by
  exact h.cycle true 0 3 1 4 2 6 (by decide) _x27 _x24 _x29 _x30 _x34 _x36
theorem c232 (_x4 : p false 0 4) (_x3 : p false 0 3) (_x8 : p false 1 3) (_x11 : p false 1 6) (_x15 : p false 2 6) (_x13 : p false 2 4) : False := by
  exact h.cycle false 0 3 1 6 2 4 (by decide) _x4 _x3 _x8 _x11 _x15 _x13
theorem c233 (_x25 : p true 0 4) (_x24 : p true 0 3) (_x29 : p true 1 3) (_x32 : p true 1 6) (_x36 : p true 2 6) (_x34 : p true 2 4) : False := by
  exact h.cycle true 0 3 1 6 2 4 (by decide) _x25 _x24 _x29 _x32 _x36 _x34
theorem c234 (_x6 : p false 0 6) (_x3 : p false 0 3) (_x12 : p false 2 3) (_x7 : p false 1 2) (_x9 : p false 1 4) (_x20 : p false 4 6) : False := by
  exact h.cycle false 0 3 2 1 4 6 (by decide) _x6 _x3 _x12 _x7 _x9 _x20
theorem c235 (_x27 : p true 0 6) (_x24 : p true 0 3) (_x33 : p true 2 3) (_x28 : p true 1 2) (_x30 : p true 1 4) (_x41 : p true 4 6) : False := by
  exact h.cycle true 0 3 2 1 4 6 (by decide) _x27 _x24 _x33 _x28 _x30 _x41
theorem c236 (_x4 : p false 0 4) (_x3 : p false 0 3) (_x12 : p false 2 3) (_x7 : p false 1 2) (_x11 : p false 1 6) (_x20 : p false 4 6) : False := by
  exact h.cycle false 0 3 2 1 6 4 (by decide) _x4 _x3 _x12 _x7 _x11 _x20
theorem c237 (_x25 : p true 0 4) (_x24 : p true 0 3) (_x33 : p true 2 3) (_x28 : p true 1 2) (_x32 : p true 1 6) (_x41 : p true 4 6) : False := by
  exact h.cycle true 0 3 2 1 6 4 (by decide) _x25 _x24 _x33 _x28 _x32 _x41
theorem c238 (_x6 : p false 0 6) (_x3 : p false 0 3) (_x12 : p false 2 3) (_x13 : p false 2 4) (_x9 : p false 1 4) (_x11 : p false 1 6) : False := by
  exact h.cycle false 0 3 2 4 1 6 (by decide) _x6 _x3 _x12 _x13 _x9 _x11
theorem c239 (_x27 : p true 0 6) (_x24 : p true 0 3) (_x33 : p true 2 3) (_x34 : p true 2 4) (_x30 : p true 1 4) (_x32 : p true 1 6) : False := by
  exact h.cycle true 0 3 2 4 1 6 (by decide) _x27 _x24 _x33 _x34 _x30 _x32
theorem c240 (_x4 : p false 0 4) (_x3 : p false 0 3) (_x12 : p false 2 3) (_x15 : p false 2 6) (_x11 : p false 1 6) (_x9 : p false 1 4) : False := by
  exact h.cycle false 0 3 2 6 1 4 (by decide) _x4 _x3 _x12 _x15 _x11 _x9
theorem c241 (_x25 : p true 0 4) (_x24 : p true 0 3) (_x33 : p true 2 3) (_x36 : p true 2 6) (_x32 : p true 1 6) (_x30 : p true 1 4) : False := by
  exact h.cycle true 0 3 2 6 1 4 (by decide) _x25 _x24 _x33 _x36 _x32 _x30
theorem c242 (_x6 : p false 0 6) (_x3 : p false 0 3) (_x16 : p false 3 4) (_x9 : p false 1 4) (_x7 : p false 1 2) (_x15 : p false 2 6) : False := by
  exact h.cycle false 0 3 4 1 2 6 (by decide) _x6 _x3 _x16 _x9 _x7 _x15
theorem c243 (_x27 : p true 0 6) (_x24 : p true 0 3) (_x37 : p true 3 4) (_x30 : p true 1 4) (_x28 : p true 1 2) (_x36 : p true 2 6) : False := by
  exact h.cycle true 0 3 4 1 2 6 (by decide) _x27 _x24 _x37 _x30 _x28 _x36
theorem c244 (_x6 : p false 0 6) (_x3 : p false 0 3) (_x16 : p false 3 4) (_x13 : p false 2 4) (_x7 : p false 1 2) (_x11 : p false 1 6) : False := by
  exact h.cycle false 0 3 4 2 1 6 (by decide) _x6 _x3 _x16 _x13 _x7 _x11
theorem c245 (_x27 : p true 0 6) (_x24 : p true 0 3) (_x37 : p true 3 4) (_x34 : p true 2 4) (_x28 : p true 1 2) (_x32 : p true 1 6) : False := by
  exact h.cycle true 0 3 4 2 1 6 (by decide) _x27 _x24 _x37 _x34 _x28 _x32
theorem c246 (_x4 : p false 0 4) (_x3 : p false 0 3) (_x18 : p false 3 6) (_x11 : p false 1 6) (_x7 : p false 1 2) (_x13 : p false 2 4) : False := by
  exact h.cycle false 0 3 6 1 2 4 (by decide) _x4 _x3 _x18 _x11 _x7 _x13
theorem c247 (_x25 : p true 0 4) (_x24 : p true 0 3) (_x39 : p true 3 6) (_x32 : p true 1 6) (_x28 : p true 1 2) (_x34 : p true 2 4) : False := by
  exact h.cycle true 0 3 6 1 2 4 (by decide) _x25 _x24 _x39 _x32 _x28 _x34
theorem c248 (_x4 : p false 0 4) (_x3 : p false 0 3) (_x18 : p false 3 6) (_x15 : p false 2 6) (_x7 : p false 1 2) (_x9 : p false 1 4) : False := by
  exact h.cycle false 0 3 6 2 1 4 (by decide) _x4 _x3 _x18 _x15 _x7 _x9
theorem c249 (_x25 : p true 0 4) (_x24 : p true 0 3) (_x39 : p true 3 6) (_x36 : p true 2 6) (_x28 : p true 1 2) (_x30 : p true 1 4) : False := by
  exact h.cycle true 0 3 6 2 1 4 (by decide) _x25 _x24 _x39 _x36 _x28 _x30
theorem c250 (_x6 : p false 0 6) (_x4 : p false 0 4) (_x9 : p false 1 4) (_x7 : p false 1 2) (_x12 : p false 2 3) (_x18 : p false 3 6) : False := by
  exact h.cycle false 0 4 1 2 3 6 (by decide) _x6 _x4 _x9 _x7 _x12 _x18
theorem c251 (_x27 : p true 0 6) (_x25 : p true 0 4) (_x30 : p true 1 4) (_x28 : p true 1 2) (_x33 : p true 2 3) (_x39 : p true 3 6) : False := by
  exact h.cycle true 0 4 1 2 3 6 (by decide) _x27 _x25 _x30 _x28 _x33 _x39
theorem c252 (_x6 : p false 0 6) (_x4 : p false 0 4) (_x9 : p false 1 4) (_x8 : p false 1 3) (_x12 : p false 2 3) (_x15 : p false 2 6) : False := by
  exact h.cycle false 0 4 1 3 2 6 (by decide) _x6 _x4 _x9 _x8 _x12 _x15
theorem c253 (_x27 : p true 0 6) (_x25 : p true 0 4) (_x30 : p true 1 4) (_x29 : p true 1 3) (_x33 : p true 2 3) (_x36 : p true 2 6) : False := by
  exact h.cycle true 0 4 1 3 2 6 (by decide) _x27 _x25 _x30 _x29 _x33 _x36
theorem c254 (_x6 : p false 0 6) (_x4 : p false 0 4) (_x13 : p false 2 4) (_x7 : p false 1 2) (_x8 : p false 1 3) (_x18 : p false 3 6) : False := by
  exact h.cycle false 0 4 2 1 3 6 (by decide) _x6 _x4 _x13 _x7 _x8 _x18
theorem c255 (_x27 : p true 0 6) (_x25 : p true 0 4) (_x34 : p true 2 4) (_x28 : p true 1 2) (_x29 : p true 1 3) (_x39 : p true 3 6) : False := by
  exact h.cycle true 0 4 2 1 3 6 (by decide) _x27 _x25 _x34 _x28 _x29 _x39
theorem c256 (_x6 : p false 0 6) (_x4 : p false 0 4) (_x13 : p false 2 4) (_x12 : p false 2 3) (_x8 : p false 1 3) (_x11 : p false 1 6) : False := by
  exact h.cycle false 0 4 2 3 1 6 (by decide) _x6 _x4 _x13 _x12 _x8 _x11
theorem c257 (_x27 : p true 0 6) (_x25 : p true 0 4) (_x34 : p true 2 4) (_x33 : p true 2 3) (_x29 : p true 1 3) (_x32 : p true 1 6) : False := by
  exact h.cycle true 0 4 2 3 1 6 (by decide) _x27 _x25 _x34 _x33 _x29 _x32
theorem c258 (_x6 : p false 0 6) (_x4 : p false 0 4) (_x16 : p false 3 4) (_x8 : p false 1 3) (_x7 : p false 1 2) (_x15 : p false 2 6) : False := by
  exact h.cycle false 0 4 3 1 2 6 (by decide) _x6 _x4 _x16 _x8 _x7 _x15
theorem c259 (_x27 : p true 0 6) (_x25 : p true 0 4) (_x37 : p true 3 4) (_x29 : p true 1 3) (_x28 : p true 1 2) (_x36 : p true 2 6) : False := by
  exact h.cycle true 0 4 3 1 2 6 (by decide) _x27 _x25 _x37 _x29 _x28 _x36
theorem c260 (_x6 : p false 0 6) (_x4 : p false 0 4) (_x16 : p false 3 4) (_x12 : p false 2 3) (_x7 : p false 1 2) (_x11 : p false 1 6) : False := by
  exact h.cycle false 0 4 3 2 1 6 (by decide) _x6 _x4 _x16 _x12 _x7 _x11
theorem c261 (_x27 : p true 0 6) (_x25 : p true 0 4) (_x37 : p true 3 4) (_x33 : p true 2 3) (_x28 : p true 1 2) (_x32 : p true 1 6) : False := by
  exact h.cycle true 0 4 3 2 1 6 (by decide) _x27 _x25 _x37 _x33 _x28 _x32
theorem c262 (_x6 : p false 0 6) (_x1 : p false 0 1) (_x7 : p false 1 2) (_x12 : p false 2 3) (_x17 : p false 3 5) (_x21 : p false 5 6) : False := by
  exact h.cycle false 0 1 2 3 5 6 (by decide) _x6 _x1 _x7 _x12 _x17 _x21
theorem c263 (_x27 : p true 0 6) (_x22 : p true 0 1) (_x28 : p true 1 2) (_x33 : p true 2 3) (_x38 : p true 3 5) (_x42 : p true 5 6) : False := by
  exact h.cycle true 0 1 2 3 5 6 (by decide) _x27 _x22 _x28 _x33 _x38 _x42
theorem c264 (_x5 : p false 0 5) (_x1 : p false 0 1) (_x7 : p false 1 2) (_x12 : p false 2 3) (_x18 : p false 3 6) (_x21 : p false 5 6) : False := by
  exact h.cycle false 0 1 2 3 6 5 (by decide) _x5 _x1 _x7 _x12 _x18 _x21
theorem c265 (_x26 : p true 0 5) (_x22 : p true 0 1) (_x28 : p true 1 2) (_x33 : p true 2 3) (_x39 : p true 3 6) (_x42 : p true 5 6) : False := by
  exact h.cycle true 0 1 2 3 6 5 (by decide) _x26 _x22 _x28 _x33 _x39 _x42
theorem c266 (_x6 : p false 0 6) (_x1 : p false 0 1) (_x7 : p false 1 2) (_x14 : p false 2 5) (_x17 : p false 3 5) (_x18 : p false 3 6) : False := by
  exact h.cycle false 0 1 2 5 3 6 (by decide) _x6 _x1 _x7 _x14 _x17 _x18
theorem c267 (_x27 : p true 0 6) (_x22 : p true 0 1) (_x28 : p true 1 2) (_x35 : p true 2 5) (_x38 : p true 3 5) (_x39 : p true 3 6) : False := by
  exact h.cycle true 0 1 2 5 3 6 (by decide) _x27 _x22 _x28 _x35 _x38 _x39
theorem c268 (_x3 : p false 0 3) (_x1 : p false 0 1) (_x7 : p false 1 2) (_x14 : p false 2 5) (_x21 : p false 5 6) (_x18 : p false 3 6) : False := by
  exact h.cycle false 0 1 2 5 6 3 (by decide) _x3 _x1 _x7 _x14 _x21 _x18
theorem c269 (_x24 : p true 0 3) (_x22 : p true 0 1) (_x28 : p true 1 2) (_x35 : p true 2 5) (_x42 : p true 5 6) (_x39 : p true 3 6) : False := by
  exact h.cycle true 0 1 2 5 6 3 (by decide) _x24 _x22 _x28 _x35 _x42 _x39
theorem c270 (_x5 : p false 0 5) (_x1 : p false 0 1) (_x7 : p false 1 2) (_x15 : p false 2 6) (_x18 : p false 3 6) (_x17 : p false 3 5) : False := by
  exact h.cycle false 0 1 2 6 3 5 (by decide) _x5 _x1 _x7 _x15 _x18 _x17
theorem c271 (_x26 : p true 0 5) (_x22 : p true 0 1) (_x28 : p true 1 2) (_x36 : p true 2 6) (_x39 : p true 3 6) (_x38 : p true 3 5) : False := by
  exact h.cycle true 0 1 2 6 3 5 (by decide) _x26 _x22 _x28 _x36 _x39 _x38
theorem c272 (_x3 : p false 0 3) (_x1 : p false 0 1) (_x7 : p false 1 2) (_x15 : p false 2 6) (_x21 : p false 5 6) (_x17 : p false 3 5) : False := by
  exact h.cycle false 0 1 2 6 5 3 (by decide) _x3 _x1 _x7 _x15 _x21 _x17
theorem c273 (_x24 : p true 0 3) (_x22 : p true 0 1) (_x28 : p true 1 2) (_x36 : p true 2 6) (_x42 : p true 5 6) (_x38 : p true 3 5) : False := by
  exact h.cycle true 0 1 2 6 5 3 (by decide) _x24 _x22 _x28 _x36 _x42 _x38
theorem c274 (_x6 : p false 0 6) (_x1 : p false 0 1) (_x8 : p false 1 3) (_x12 : p false 2 3) (_x14 : p false 2 5) (_x21 : p false 5 6) : False := by
  exact h.cycle false 0 1 3 2 5 6 (by decide) _x6 _x1 _x8 _x12 _x14 _x21
theorem c275 (_x27 : p true 0 6) (_x22 : p true 0 1) (_x29 : p true 1 3) (_x33 : p true 2 3) (_x35 : p true 2 5) (_x42 : p true 5 6) : False := by
  exact h.cycle true 0 1 3 2 5 6 (by decide) _x27 _x22 _x29 _x33 _x35 _x42
theorem c276 (_x5 : p false 0 5) (_x1 : p false 0 1) (_x8 : p false 1 3) (_x12 : p false 2 3) (_x15 : p false 2 6) (_x21 : p false 5 6) : False := by
  exact h.cycle false 0 1 3 2 6 5 (by decide) _x5 _x1 _x8 _x12 _x15 _x21
theorem c277 (_x26 : p true 0 5) (_x22 : p true 0 1) (_x29 : p true 1 3) (_x33 : p true 2 3) (_x36 : p true 2 6) (_x42 : p true 5 6) : False := by
  exact h.cycle true 0 1 3 2 6 5 (by decide) _x26 _x22 _x29 _x33 _x36 _x42
theorem c278 (_x6 : p false 0 6) (_x1 : p false 0 1) (_x8 : p false 1 3) (_x17 : p false 3 5) (_x14 : p false 2 5) (_x15 : p false 2 6) : False := by
  exact h.cycle false 0 1 3 5 2 6 (by decide) _x6 _x1 _x8 _x17 _x14 _x15
theorem c279 (_x27 : p true 0 6) (_x22 : p true 0 1) (_x29 : p true 1 3) (_x38 : p true 3 5) (_x35 : p true 2 5) (_x36 : p true 2 6) : False := by
  exact h.cycle true 0 1 3 5 2 6 (by decide) _x27 _x22 _x29 _x38 _x35 _x36
theorem c280 (_x2 : p false 0 2) (_x1 : p false 0 1) (_x8 : p false 1 3) (_x17 : p false 3 5) (_x21 : p false 5 6) (_x15 : p false 2 6) : False := by
  exact h.cycle false 0 1 3 5 6 2 (by decide) _x2 _x1 _x8 _x17 _x21 _x15
theorem c281 (_x23 : p true 0 2) (_x22 : p true 0 1) (_x29 : p true 1 3) (_x38 : p true 3 5) (_x42 : p true 5 6) (_x36 : p true 2 6) : False := by
  exact h.cycle true 0 1 3 5 6 2 (by decide) _x23 _x22 _x29 _x38 _x42 _x36
theorem c282 (_x5 : p false 0 5) (_x1 : p false 0 1) (_x8 : p false 1 3) (_x18 : p false 3 6) (_x15 : p false 2 6) (_x14 : p false 2 5) : False := by
  exact h.cycle false 0 1 3 6 2 5 (by decide) _x5 _x1 _x8 _x18 _x15 _x14
theorem c283 (_x26 : p true 0 5) (_x22 : p true 0 1) (_x29 : p true 1 3) (_x39 : p true 3 6) (_x36 : p true 2 6) (_x35 : p true 2 5) : False := by
  exact h.cycle true 0 1 3 6 2 5 (by decide) _x26 _x22 _x29 _x39 _x36 _x35
theorem c284 (_x2 : p false 0 2) (_x1 : p false 0 1) (_x8 : p false 1 3) (_x18 : p false 3 6) (_x21 : p false 5 6) (_x14 : p false 2 5) : False := by
  exact h.cycle false 0 1 3 6 5 2 (by decide) _x2 _x1 _x8 _x18 _x21 _x14
theorem c285 (_x23 : p true 0 2) (_x22 : p true 0 1) (_x29 : p true 1 3) (_x39 : p true 3 6) (_x42 : p true 5 6) (_x35 : p true 2 5) : False := by
  exact h.cycle true 0 1 3 6 5 2 (by decide) _x23 _x22 _x29 _x39 _x42 _x35
theorem c286 (_x6 : p false 0 6) (_x1 : p false 0 1) (_x10 : p false 1 5) (_x14 : p false 2 5) (_x12 : p false 2 3) (_x18 : p false 3 6) : False := by
  exact h.cycle false 0 1 5 2 3 6 (by decide) _x6 _x1 _x10 _x14 _x12 _x18
theorem c287 (_x27 : p true 0 6) (_x22 : p true 0 1) (_x31 : p true 1 5) (_x35 : p true 2 5) (_x33 : p true 2 3) (_x39 : p true 3 6) : False := by
  exact h.cycle true 0 1 5 2 3 6 (by decide) _x27 _x22 _x31 _x35 _x33 _x39
theorem c288 (_x3 : p false 0 3) (_x1 : p false 0 1) (_x10 : p false 1 5) (_x14 : p false 2 5) (_x15 : p false 2 6) (_x18 : p false 3 6) : False := by
  exact h.cycle false 0 1 5 2 6 3 (by decide) _x3 _x1 _x10 _x14 _x15 _x18
theorem c289 (_x24 : p true 0 3) (_x22 : p true 0 1) (_x31 : p true 1 5) (_x35 : p true 2 5) (_x36 : p true 2 6) (_x39 : p true 3 6) : False := by
  exact h.cycle true 0 1 5 2 6 3 (by decide) _x24 _x22 _x31 _x35 _x36 _x39
theorem c290 (_x6 : p false 0 6) (_x1 : p false 0 1) (_x10 : p false 1 5) (_x17 : p false 3 5) (_x12 : p false 2 3) (_x15 : p false 2 6) : False := by
  exact h.cycle false 0 1 5 3 2 6 (by decide) _x6 _x1 _x10 _x17 _x12 _x15
theorem c291 (_x27 : p true 0 6) (_x22 : p true 0 1) (_x31 : p true 1 5) (_x38 : p true 3 5) (_x33 : p true 2 3) (_x36 : p true 2 6) : False := by
  exact h.cycle true 0 1 5 3 2 6 (by decide) _x27 _x22 _x31 _x38 _x33 _x36
theorem c292 (_x2 : p false 0 2) (_x1 : p false 0 1) (_x10 : p false 1 5) (_x17 : p false 3 5) (_x18 : p false 3 6) (_x15 : p false 2 6) : False := by
  exact h.cycle false 0 1 5 3 6 2 (by decide) _x2 _x1 _x10 _x17 _x18 _x15
theorem c293 (_x23 : p true 0 2) (_x22 : p true 0 1) (_x31 : p true 1 5) (_x38 : p true 3 5) (_x39 : p true 3 6) (_x36 : p true 2 6) : False := by
  exact h.cycle true 0 1 5 3 6 2 (by decide) _x23 _x22 _x31 _x38 _x39 _x36
theorem c294 (_x3 : p false 0 3) (_x1 : p false 0 1) (_x10 : p false 1 5) (_x21 : p false 5 6) (_x15 : p false 2 6) (_x12 : p false 2 3) : False := by
  exact h.cycle false 0 1 5 6 2 3 (by decide) _x3 _x1 _x10 _x21 _x15 _x12
theorem c295 (_x24 : p true 0 3) (_x22 : p true 0 1) (_x31 : p true 1 5) (_x42 : p true 5 6) (_x36 : p true 2 6) (_x33 : p true 2 3) : False := by
  exact h.cycle true 0 1 5 6 2 3 (by decide) _x24 _x22 _x31 _x42 _x36 _x33
theorem c296 (_x2 : p false 0 2) (_x1 : p false 0 1) (_x10 : p false 1 5) (_x21 : p false 5 6) (_x18 : p false 3 6) (_x12 : p false 2 3) : False := by
  exact h.cycle false 0 1 5 6 3 2 (by decide) _x2 _x1 _x10 _x21 _x18 _x12
theorem c297 (_x23 : p true 0 2) (_x22 : p true 0 1) (_x31 : p true 1 5) (_x42 : p true 5 6) (_x39 : p true 3 6) (_x33 : p true 2 3) : False := by
  exact h.cycle true 0 1 5 6 3 2 (by decide) _x23 _x22 _x31 _x42 _x39 _x33
theorem c298 (_x5 : p false 0 5) (_x1 : p false 0 1) (_x11 : p false 1 6) (_x15 : p false 2 6) (_x12 : p false 2 3) (_x17 : p false 3 5) : False := by
  exact h.cycle false 0 1 6 2 3 5 (by decide) _x5 _x1 _x11 _x15 _x12 _x17
theorem c299 (_x26 : p true 0 5) (_x22 : p true 0 1) (_x32 : p true 1 6) (_x36 : p true 2 6) (_x33 : p true 2 3) (_x38 : p true 3 5) : False := by
  exact h.cycle true 0 1 6 2 3 5 (by decide) _x26 _x22 _x32 _x36 _x33 _x38
theorem c300 (_x3 : p false 0 3) (_x1 : p false 0 1) (_x11 : p false 1 6) (_x15 : p false 2 6) (_x14 : p false 2 5) (_x17 : p false 3 5) : False := by
  exact h.cycle false 0 1 6 2 5 3 (by decide) _x3 _x1 _x11 _x15 _x14 _x17
theorem c301 (_x24 : p true 0 3) (_x22 : p true 0 1) (_x32 : p true 1 6) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x38 : p true 3 5) : False := by
  exact h.cycle true 0 1 6 2 5 3 (by decide) _x24 _x22 _x32 _x36 _x35 _x38
theorem c302 (_x5 : p false 0 5) (_x1 : p false 0 1) (_x11 : p false 1 6) (_x18 : p false 3 6) (_x12 : p false 2 3) (_x14 : p false 2 5) : False := by
  exact h.cycle false 0 1 6 3 2 5 (by decide) _x5 _x1 _x11 _x18 _x12 _x14
theorem c303 (_x26 : p true 0 5) (_x22 : p true 0 1) (_x32 : p true 1 6) (_x39 : p true 3 6) (_x33 : p true 2 3) (_x35 : p true 2 5) : False := by
  exact h.cycle true 0 1 6 3 2 5 (by decide) _x26 _x22 _x32 _x39 _x33 _x35
theorem c304 (_x2 : p false 0 2) (_x1 : p false 0 1) (_x11 : p false 1 6) (_x18 : p false 3 6) (_x17 : p false 3 5) (_x14 : p false 2 5) : False := by
  exact h.cycle false 0 1 6 3 5 2 (by decide) _x2 _x1 _x11 _x18 _x17 _x14
theorem c305 (_x23 : p true 0 2) (_x22 : p true 0 1) (_x32 : p true 1 6) (_x39 : p true 3 6) (_x38 : p true 3 5) (_x35 : p true 2 5) : False := by
  exact h.cycle true 0 1 6 3 5 2 (by decide) _x23 _x22 _x32 _x39 _x38 _x35
theorem c306 (_x3 : p false 0 3) (_x1 : p false 0 1) (_x11 : p false 1 6) (_x21 : p false 5 6) (_x14 : p false 2 5) (_x12 : p false 2 3) : False := by
  exact h.cycle false 0 1 6 5 2 3 (by decide) _x3 _x1 _x11 _x21 _x14 _x12
theorem c307 (_x24 : p true 0 3) (_x22 : p true 0 1) (_x32 : p true 1 6) (_x42 : p true 5 6) (_x35 : p true 2 5) (_x33 : p true 2 3) : False := by
  exact h.cycle true 0 1 6 5 2 3 (by decide) _x24 _x22 _x32 _x42 _x35 _x33
theorem c308 (_x2 : p false 0 2) (_x1 : p false 0 1) (_x11 : p false 1 6) (_x21 : p false 5 6) (_x17 : p false 3 5) (_x12 : p false 2 3) : False := by
  exact h.cycle false 0 1 6 5 3 2 (by decide) _x2 _x1 _x11 _x21 _x17 _x12
theorem c309 (_x23 : p true 0 2) (_x22 : p true 0 1) (_x32 : p true 1 6) (_x42 : p true 5 6) (_x38 : p true 3 5) (_x33 : p true 2 3) : False := by
  exact h.cycle true 0 1 6 5 3 2 (by decide) _x23 _x22 _x32 _x42 _x38 _x33
theorem c310 (_x6 : p false 0 6) (_x2 : p false 0 2) (_x7 : p false 1 2) (_x8 : p false 1 3) (_x17 : p false 3 5) (_x21 : p false 5 6) : False := by
  exact h.cycle false 0 2 1 3 5 6 (by decide) _x6 _x2 _x7 _x8 _x17 _x21
theorem c311 (_x27 : p true 0 6) (_x23 : p true 0 2) (_x28 : p true 1 2) (_x29 : p true 1 3) (_x38 : p true 3 5) (_x42 : p true 5 6) : False := by
  exact h.cycle true 0 2 1 3 5 6 (by decide) _x27 _x23 _x28 _x29 _x38 _x42
theorem c312 (_x5 : p false 0 5) (_x2 : p false 0 2) (_x7 : p false 1 2) (_x8 : p false 1 3) (_x18 : p false 3 6) (_x21 : p false 5 6) : False := by
  exact h.cycle false 0 2 1 3 6 5 (by decide) _x5 _x2 _x7 _x8 _x18 _x21
theorem c313 (_x26 : p true 0 5) (_x23 : p true 0 2) (_x28 : p true 1 2) (_x29 : p true 1 3) (_x39 : p true 3 6) (_x42 : p true 5 6) : False := by
  exact h.cycle true 0 2 1 3 6 5 (by decide) _x26 _x23 _x28 _x29 _x39 _x42
theorem c314 (_x6 : p false 0 6) (_x2 : p false 0 2) (_x7 : p false 1 2) (_x10 : p false 1 5) (_x17 : p false 3 5) (_x18 : p false 3 6) : False := by
  exact h.cycle false 0 2 1 5 3 6 (by decide) _x6 _x2 _x7 _x10 _x17 _x18
theorem c315 (_x27 : p true 0 6) (_x23 : p true 0 2) (_x28 : p true 1 2) (_x31 : p true 1 5) (_x38 : p true 3 5) (_x39 : p true 3 6) : False := by
  exact h.cycle true 0 2 1 5 3 6 (by decide) _x27 _x23 _x28 _x31 _x38 _x39
theorem c316 (_x3 : p false 0 3) (_x2 : p false 0 2) (_x7 : p false 1 2) (_x10 : p false 1 5) (_x21 : p false 5 6) (_x18 : p false 3 6) : False := by
  exact h.cycle false 0 2 1 5 6 3 (by decide) _x3 _x2 _x7 _x10 _x21 _x18
theorem c317 (_x24 : p true 0 3) (_x23 : p true 0 2) (_x28 : p true 1 2) (_x31 : p true 1 5) (_x42 : p true 5 6) (_x39 : p true 3 6) : False := by
  exact h.cycle true 0 2 1 5 6 3 (by decide) _x24 _x23 _x28 _x31 _x42 _x39
theorem c318 (_x5 : p false 0 5) (_x2 : p false 0 2) (_x7 : p false 1 2) (_x11 : p false 1 6) (_x18 : p false 3 6) (_x17 : p false 3 5) : False := by
  exact h.cycle false 0 2 1 6 3 5 (by decide) _x5 _x2 _x7 _x11 _x18 _x17
theorem c319 (_x26 : p true 0 5) (_x23 : p true 0 2) (_x28 : p true 1 2) (_x32 : p true 1 6) (_x39 : p true 3 6) (_x38 : p true 3 5) : False := by
  exact h.cycle true 0 2 1 6 3 5 (by decide) _x26 _x23 _x28 _x32 _x39 _x38
theorem c320 (_x3 : p false 0 3) (_x2 : p false 0 2) (_x7 : p false 1 2) (_x11 : p false 1 6) (_x21 : p false 5 6) (_x17 : p false 3 5) : False := by
  exact h.cycle false 0 2 1 6 5 3 (by decide) _x3 _x2 _x7 _x11 _x21 _x17
theorem c321 (_x24 : p true 0 3) (_x23 : p true 0 2) (_x28 : p true 1 2) (_x32 : p true 1 6) (_x42 : p true 5 6) (_x38 : p true 3 5) : False := by
  exact h.cycle true 0 2 1 6 5 3 (by decide) _x24 _x23 _x28 _x32 _x42 _x38
theorem c322 (_x6 : p false 0 6) (_x2 : p false 0 2) (_x12 : p false 2 3) (_x8 : p false 1 3) (_x10 : p false 1 5) (_x21 : p false 5 6) : False := by
  exact h.cycle false 0 2 3 1 5 6 (by decide) _x6 _x2 _x12 _x8 _x10 _x21
theorem c323 (_x27 : p true 0 6) (_x23 : p true 0 2) (_x33 : p true 2 3) (_x29 : p true 1 3) (_x31 : p true 1 5) (_x42 : p true 5 6) : False := by
  exact h.cycle true 0 2 3 1 5 6 (by decide) _x27 _x23 _x33 _x29 _x31 _x42
theorem c324 (_x5 : p false 0 5) (_x2 : p false 0 2) (_x12 : p false 2 3) (_x8 : p false 1 3) (_x11 : p false 1 6) (_x21 : p false 5 6) : False := by
  exact h.cycle false 0 2 3 1 6 5 (by decide) _x5 _x2 _x12 _x8 _x11 _x21
theorem c325 (_x26 : p true 0 5) (_x23 : p true 0 2) (_x33 : p true 2 3) (_x29 : p true 1 3) (_x32 : p true 1 6) (_x42 : p true 5 6) : False := by
  exact h.cycle true 0 2 3 1 6 5 (by decide) _x26 _x23 _x33 _x29 _x32 _x42
theorem c326 (_x6 : p false 0 6) (_x2 : p false 0 2) (_x12 : p false 2 3) (_x17 : p false 3 5) (_x10 : p false 1 5) (_x11 : p false 1 6) : False := by
  exact h.cycle false 0 2 3 5 1 6 (by decide) _x6 _x2 _x12 _x17 _x10 _x11
theorem c327 (_x27 : p true 0 6) (_x23 : p true 0 2) (_x33 : p true 2 3) (_x38 : p true 3 5) (_x31 : p true 1 5) (_x32 : p true 1 6) : False := by
  exact h.cycle true 0 2 3 5 1 6 (by decide) _x27 _x23 _x33 _x38 _x31 _x32
theorem c328 (_x5 : p false 0 5) (_x2 : p false 0 2) (_x12 : p false 2 3) (_x18 : p false 3 6) (_x11 : p false 1 6) (_x10 : p false 1 5) : False := by
  exact h.cycle false 0 2 3 6 1 5 (by decide) _x5 _x2 _x12 _x18 _x11 _x10
theorem c329 (_x26 : p true 0 5) (_x23 : p true 0 2) (_x33 : p true 2 3) (_x39 : p true 3 6) (_x32 : p true 1 6) (_x31 : p true 1 5) : False := by
  exact h.cycle true 0 2 3 6 1 5 (by decide) _x26 _x23 _x33 _x39 _x32 _x31
theorem c330 (_x6 : p false 0 6) (_x2 : p false 0 2) (_x14 : p false 2 5) (_x10 : p false 1 5) (_x8 : p false 1 3) (_x18 : p false 3 6) : False := by
  exact h.cycle false 0 2 5 1 3 6 (by decide) _x6 _x2 _x14 _x10 _x8 _x18
theorem c331 (_x27 : p true 0 6) (_x23 : p true 0 2) (_x35 : p true 2 5) (_x31 : p true 1 5) (_x29 : p true 1 3) (_x39 : p true 3 6) : False := by
  exact h.cycle true 0 2 5 1 3 6 (by decide) _x27 _x23 _x35 _x31 _x29 _x39
theorem c332 (_x3 : p false 0 3) (_x2 : p false 0 2) (_x14 : p false 2 5) (_x10 : p false 1 5) (_x11 : p false 1 6) (_x18 : p false 3 6) : False := by
  exact h.cycle false 0 2 5 1 6 3 (by decide) _x3 _x2 _x14 _x10 _x11 _x18
theorem c333 (_x24 : p true 0 3) (_x23 : p true 0 2) (_x35 : p true 2 5) (_x31 : p true 1 5) (_x32 : p true 1 6) (_x39 : p true 3 6) : False := by
  exact h.cycle true 0 2 5 1 6 3 (by decide) _x24 _x23 _x35 _x31 _x32 _x39
theorem c334 (_x6 : p false 0 6) (_x2 : p false 0 2) (_x14 : p false 2 5) (_x17 : p false 3 5) (_x8 : p false 1 3) (_x11 : p false 1 6) : False := by
  exact h.cycle false 0 2 5 3 1 6 (by decide) _x6 _x2 _x14 _x17 _x8 _x11
theorem c335 (_x27 : p true 0 6) (_x23 : p true 0 2) (_x35 : p true 2 5) (_x38 : p true 3 5) (_x29 : p true 1 3) (_x32 : p true 1 6) : False := by
  exact h.cycle true 0 2 5 3 1 6 (by decide) _x27 _x23 _x35 _x38 _x29 _x32
theorem c336 (_x3 : p false 0 3) (_x2 : p false 0 2) (_x14 : p false 2 5) (_x21 : p false 5 6) (_x11 : p false 1 6) (_x8 : p false 1 3) : False := by
  exact h.cycle false 0 2 5 6 1 3 (by decide) _x3 _x2 _x14 _x21 _x11 _x8
theorem c337 (_x24 : p true 0 3) (_x23 : p true 0 2) (_x35 : p true 2 5) (_x42 : p true 5 6) (_x32 : p true 1 6) (_x29 : p true 1 3) : False := by
  exact h.cycle true 0 2 5 6 1 3 (by decide) _x24 _x23 _x35 _x42 _x32 _x29
theorem c338 (_x5 : p false 0 5) (_x2 : p false 0 2) (_x15 : p false 2 6) (_x11 : p false 1 6) (_x8 : p false 1 3) (_x17 : p false 3 5) : False := by
  exact h.cycle false 0 2 6 1 3 5 (by decide) _x5 _x2 _x15 _x11 _x8 _x17
theorem c339 (_x26 : p true 0 5) (_x23 : p true 0 2) (_x36 : p true 2 6) (_x32 : p true 1 6) (_x29 : p true 1 3) (_x38 : p true 3 5) : False := by
  exact h.cycle true 0 2 6 1 3 5 (by decide) _x26 _x23 _x36 _x32 _x29 _x38
theorem c340 (_x3 : p false 0 3) (_x2 : p false 0 2) (_x15 : p false 2 6) (_x11 : p false 1 6) (_x10 : p false 1 5) (_x17 : p false 3 5) : False := by
  exact h.cycle false 0 2 6 1 5 3 (by decide) _x3 _x2 _x15 _x11 _x10 _x17
theorem c341 (_x24 : p true 0 3) (_x23 : p true 0 2) (_x36 : p true 2 6) (_x32 : p true 1 6) (_x31 : p true 1 5) (_x38 : p true 3 5) : False := by
  exact h.cycle true 0 2 6 1 5 3 (by decide) _x24 _x23 _x36 _x32 _x31 _x38
theorem c342 (_x5 : p false 0 5) (_x2 : p false 0 2) (_x15 : p false 2 6) (_x18 : p false 3 6) (_x8 : p false 1 3) (_x10 : p false 1 5) : False := by
  exact h.cycle false 0 2 6 3 1 5 (by decide) _x5 _x2 _x15 _x18 _x8 _x10
theorem c343 (_x26 : p true 0 5) (_x23 : p true 0 2) (_x36 : p true 2 6) (_x39 : p true 3 6) (_x29 : p true 1 3) (_x31 : p true 1 5) : False := by
  exact h.cycle true 0 2 6 3 1 5 (by decide) _x26 _x23 _x36 _x39 _x29 _x31
theorem c344 (_x3 : p false 0 3) (_x2 : p false 0 2) (_x15 : p false 2 6) (_x21 : p false 5 6) (_x10 : p false 1 5) (_x8 : p false 1 3) : False := by
  exact h.cycle false 0 2 6 5 1 3 (by decide) _x3 _x2 _x15 _x21 _x10 _x8
theorem c345 (_x24 : p true 0 3) (_x23 : p true 0 2) (_x36 : p true 2 6) (_x42 : p true 5 6) (_x31 : p true 1 5) (_x29 : p true 1 3) : False := by
  exact h.cycle true 0 2 6 5 1 3 (by decide) _x24 _x23 _x36 _x42 _x31 _x29
theorem c346 (_x6 : p false 0 6) (_x3 : p false 0 3) (_x8 : p false 1 3) (_x7 : p false 1 2) (_x14 : p false 2 5) (_x21 : p false 5 6) : False := by
  exact h.cycle false 0 3 1 2 5 6 (by decide) _x6 _x3 _x8 _x7 _x14 _x21
theorem c347 (_x27 : p true 0 6) (_x24 : p true 0 3) (_x29 : p true 1 3) (_x28 : p true 1 2) (_x35 : p true 2 5) (_x42 : p true 5 6) : False := by
  exact h.cycle true 0 3 1 2 5 6 (by decide) _x27 _x24 _x29 _x28 _x35 _x42
theorem c348 (_x5 : p false 0 5) (_x3 : p false 0 3) (_x8 : p false 1 3) (_x7 : p false 1 2) (_x15 : p false 2 6) (_x21 : p false 5 6) : False := by
  exact h.cycle false 0 3 1 2 6 5 (by decide) _x5 _x3 _x8 _x7 _x15 _x21
theorem c349 (_x26 : p true 0 5) (_x24 : p true 0 3) (_x29 : p true 1 3) (_x28 : p true 1 2) (_x36 : p true 2 6) (_x42 : p true 5 6) : False := by
  exact h.cycle true 0 3 1 2 6 5 (by decide) _x26 _x24 _x29 _x28 _x36 _x42
theorem c350 (_x6 : p false 0 6) (_x3 : p false 0 3) (_x8 : p false 1 3) (_x10 : p false 1 5) (_x14 : p false 2 5) (_x15 : p false 2 6) : False := by
  exact h.cycle false 0 3 1 5 2 6 (by decide) _x6 _x3 _x8 _x10 _x14 _x15
theorem c351 (_x27 : p true 0 6) (_x24 : p true 0 3) (_x29 : p true 1 3) (_x31 : p true 1 5) (_x35 : p true 2 5) (_x36 : p true 2 6) : False := by
  exact h.cycle true 0 3 1 5 2 6 (by decide) _x27 _x24 _x29 _x31 _x35 _x36
theorem c352 (_x5 : p false 0 5) (_x3 : p false 0 3) (_x8 : p false 1 3) (_x11 : p false 1 6) (_x15 : p false 2 6) (_x14 : p false 2 5) : False := by
  exact h.cycle false 0 3 1 6 2 5 (by decide) _x5 _x3 _x8 _x11 _x15 _x14
theorem c353 (_x26 : p true 0 5) (_x24 : p true 0 3) (_x29 : p true 1 3) (_x32 : p true 1 6) (_x36 : p true 2 6) (_x35 : p true 2 5) : False := by
  exact h.cycle true 0 3 1 6 2 5 (by decide) _x26 _x24 _x29 _x32 _x36 _x35
theorem c354 (_x6 : p false 0 6) (_x3 : p false 0 3) (_x12 : p false 2 3) (_x7 : p false 1 2) (_x10 : p false 1 5) (_x21 : p false 5 6) : False := by
  exact h.cycle false 0 3 2 1 5 6 (by decide) _x6 _x3 _x12 _x7 _x10 _x21
theorem c355 (_x27 : p true 0 6) (_x24 : p true 0 3) (_x33 : p true 2 3) (_x28 : p true 1 2) (_x31 : p true 1 5) (_x42 : p true 5 6) : False := by
  exact h.cycle true 0 3 2 1 5 6 (by decide) _x27 _x24 _x33 _x28 _x31 _x42
theorem c356 (_x5 : p false 0 5) (_x3 : p false 0 3) (_x12 : p false 2 3) (_x7 : p false 1 2) (_x11 : p false 1 6) (_x21 : p false 5 6) : False := by
  exact h.cycle false 0 3 2 1 6 5 (by decide) _x5 _x3 _x12 _x7 _x11 _x21
theorem c357 (_x26 : p true 0 5) (_x24 : p true 0 3) (_x33 : p true 2 3) (_x28 : p true 1 2) (_x32 : p true 1 6) (_x42 : p true 5 6) : False := by
  exact h.cycle true 0 3 2 1 6 5 (by decide) _x26 _x24 _x33 _x28 _x32 _x42
theorem c358 (_x6 : p false 0 6) (_x3 : p false 0 3) (_x12 : p false 2 3) (_x14 : p false 2 5) (_x10 : p false 1 5) (_x11 : p false 1 6) : False := by
  exact h.cycle false 0 3 2 5 1 6 (by decide) _x6 _x3 _x12 _x14 _x10 _x11
theorem c359 (_x27 : p true 0 6) (_x24 : p true 0 3) (_x33 : p true 2 3) (_x35 : p true 2 5) (_x31 : p true 1 5) (_x32 : p true 1 6) : False := by
  exact h.cycle true 0 3 2 5 1 6 (by decide) _x27 _x24 _x33 _x35 _x31 _x32
theorem c360 (_x5 : p false 0 5) (_x3 : p false 0 3) (_x12 : p false 2 3) (_x15 : p false 2 6) (_x11 : p false 1 6) (_x10 : p false 1 5) : False := by
  exact h.cycle false 0 3 2 6 1 5 (by decide) _x5 _x3 _x12 _x15 _x11 _x10
theorem c361 (_x26 : p true 0 5) (_x24 : p true 0 3) (_x33 : p true 2 3) (_x36 : p true 2 6) (_x32 : p true 1 6) (_x31 : p true 1 5) : False := by
  exact h.cycle true 0 3 2 6 1 5 (by decide) _x26 _x24 _x33 _x36 _x32 _x31
theorem c362 (_x6 : p false 0 6) (_x3 : p false 0 3) (_x17 : p false 3 5) (_x10 : p false 1 5) (_x7 : p false 1 2) (_x15 : p false 2 6) : False := by
  exact h.cycle false 0 3 5 1 2 6 (by decide) _x6 _x3 _x17 _x10 _x7 _x15
theorem c363 (_x27 : p true 0 6) (_x24 : p true 0 3) (_x38 : p true 3 5) (_x31 : p true 1 5) (_x28 : p true 1 2) (_x36 : p true 2 6) : False := by
  exact h.cycle true 0 3 5 1 2 6 (by decide) _x27 _x24 _x38 _x31 _x28 _x36
theorem c364 (_x6 : p false 0 6) (_x3 : p false 0 3) (_x17 : p false 3 5) (_x14 : p false 2 5) (_x7 : p false 1 2) (_x11 : p false 1 6) : False := by
  exact h.cycle false 0 3 5 2 1 6 (by decide) _x6 _x3 _x17 _x14 _x7 _x11
theorem c365 (_x27 : p true 0 6) (_x24 : p true 0 3) (_x38 : p true 3 5) (_x35 : p true 2 5) (_x28 : p true 1 2) (_x32 : p true 1 6) : False := by
  exact h.cycle true 0 3 5 2 1 6 (by decide) _x27 _x24 _x38 _x35 _x28 _x32
theorem c366 (_x5 : p false 0 5) (_x3 : p false 0 3) (_x18 : p false 3 6) (_x11 : p false 1 6) (_x7 : p false 1 2) (_x14 : p false 2 5) : False := by
  exact h.cycle false 0 3 6 1 2 5 (by decide) _x5 _x3 _x18 _x11 _x7 _x14
theorem c367 (_x26 : p true 0 5) (_x24 : p true 0 3) (_x39 : p true 3 6) (_x32 : p true 1 6) (_x28 : p true 1 2) (_x35 : p true 2 5) : False := by
  exact h.cycle true 0 3 6 1 2 5 (by decide) _x26 _x24 _x39 _x32 _x28 _x35
theorem c368 (_x5 : p false 0 5) (_x3 : p false 0 3) (_x18 : p false 3 6) (_x15 : p false 2 6) (_x7 : p false 1 2) (_x10 : p false 1 5) : False := by
  exact h.cycle false 0 3 6 2 1 5 (by decide) _x5 _x3 _x18 _x15 _x7 _x10
theorem c369 (_x26 : p true 0 5) (_x24 : p true 0 3) (_x39 : p true 3 6) (_x36 : p true 2 6) (_x28 : p true 1 2) (_x31 : p true 1 5) : False := by
  exact h.cycle true 0 3 6 2 1 5 (by decide) _x26 _x24 _x39 _x36 _x28 _x31
theorem c370 (_x6 : p false 0 6) (_x5 : p false 0 5) (_x10 : p false 1 5) (_x7 : p false 1 2) (_x12 : p false 2 3) (_x18 : p false 3 6) : False := by
  exact h.cycle false 0 5 1 2 3 6 (by decide) _x6 _x5 _x10 _x7 _x12 _x18
theorem c371 (_x27 : p true 0 6) (_x26 : p true 0 5) (_x31 : p true 1 5) (_x28 : p true 1 2) (_x33 : p true 2 3) (_x39 : p true 3 6) : False := by
  exact h.cycle true 0 5 1 2 3 6 (by decide) _x27 _x26 _x31 _x28 _x33 _x39
theorem c372 (_x6 : p false 0 6) (_x5 : p false 0 5) (_x10 : p false 1 5) (_x8 : p false 1 3) (_x12 : p false 2 3) (_x15 : p false 2 6) : False := by
  exact h.cycle false 0 5 1 3 2 6 (by decide) _x6 _x5 _x10 _x8 _x12 _x15
theorem c373 (_x27 : p true 0 6) (_x26 : p true 0 5) (_x31 : p true 1 5) (_x29 : p true 1 3) (_x33 : p true 2 3) (_x36 : p true 2 6) : False := by
  exact h.cycle true 0 5 1 3 2 6 (by decide) _x27 _x26 _x31 _x29 _x33 _x36
theorem c374 (_x6 : p false 0 6) (_x5 : p false 0 5) (_x14 : p false 2 5) (_x7 : p false 1 2) (_x8 : p false 1 3) (_x18 : p false 3 6) : False := by
  exact h.cycle false 0 5 2 1 3 6 (by decide) _x6 _x5 _x14 _x7 _x8 _x18
theorem c375 (_x27 : p true 0 6) (_x26 : p true 0 5) (_x35 : p true 2 5) (_x28 : p true 1 2) (_x29 : p true 1 3) (_x39 : p true 3 6) : False := by
  exact h.cycle true 0 5 2 1 3 6 (by decide) _x27 _x26 _x35 _x28 _x29 _x39
theorem c376 (_x6 : p false 0 6) (_x5 : p false 0 5) (_x14 : p false 2 5) (_x12 : p false 2 3) (_x8 : p false 1 3) (_x11 : p false 1 6) : False := by
  exact h.cycle false 0 5 2 3 1 6 (by decide) _x6 _x5 _x14 _x12 _x8 _x11
theorem c377 (_x27 : p true 0 6) (_x26 : p true 0 5) (_x35 : p true 2 5) (_x33 : p true 2 3) (_x29 : p true 1 3) (_x32 : p true 1 6) : False := by
  exact h.cycle true 0 5 2 3 1 6 (by decide) _x27 _x26 _x35 _x33 _x29 _x32
theorem c378 (_x6 : p false 0 6) (_x5 : p false 0 5) (_x17 : p false 3 5) (_x8 : p false 1 3) (_x7 : p false 1 2) (_x15 : p false 2 6) : False := by
  exact h.cycle false 0 5 3 1 2 6 (by decide) _x6 _x5 _x17 _x8 _x7 _x15
theorem c379 (_x27 : p true 0 6) (_x26 : p true 0 5) (_x38 : p true 3 5) (_x29 : p true 1 3) (_x28 : p true 1 2) (_x36 : p true 2 6) : False := by
  exact h.cycle true 0 5 3 1 2 6 (by decide) _x27 _x26 _x38 _x29 _x28 _x36
theorem c380 (_x6 : p false 0 6) (_x5 : p false 0 5) (_x17 : p false 3 5) (_x12 : p false 2 3) (_x7 : p false 1 2) (_x11 : p false 1 6) : False := by
  exact h.cycle false 0 5 3 2 1 6 (by decide) _x6 _x5 _x17 _x12 _x7 _x11
theorem c381 (_x27 : p true 0 6) (_x26 : p true 0 5) (_x38 : p true 3 5) (_x33 : p true 2 3) (_x28 : p true 1 2) (_x32 : p true 1 6) : False := by
  exact h.cycle true 0 5 3 2 1 6 (by decide) _x27 _x26 _x38 _x33 _x28 _x32
theorem c382 (_x6 : p false 0 6) (_x1 : p false 0 1) (_x7 : p false 1 2) (_x13 : p false 2 4) (_x19 : p false 4 5) (_x21 : p false 5 6) : False := by
  exact h.cycle false 0 1 2 4 5 6 (by decide) _x6 _x1 _x7 _x13 _x19 _x21
theorem c383 (_x27 : p true 0 6) (_x22 : p true 0 1) (_x28 : p true 1 2) (_x34 : p true 2 4) (_x40 : p true 4 5) (_x42 : p true 5 6) : False := by
  exact h.cycle true 0 1 2 4 5 6 (by decide) _x27 _x22 _x28 _x34 _x40 _x42
theorem c384 (_x5 : p false 0 5) (_x1 : p false 0 1) (_x7 : p false 1 2) (_x13 : p false 2 4) (_x20 : p false 4 6) (_x21 : p false 5 6) : False := by
  exact h.cycle false 0 1 2 4 6 5 (by decide) _x5 _x1 _x7 _x13 _x20 _x21
theorem c385 (_x26 : p true 0 5) (_x22 : p true 0 1) (_x28 : p true 1 2) (_x34 : p true 2 4) (_x41 : p true 4 6) (_x42 : p true 5 6) : False := by
  exact h.cycle true 0 1 2 4 6 5 (by decide) _x26 _x22 _x28 _x34 _x41 _x42
theorem c386 (_x6 : p false 0 6) (_x1 : p false 0 1) (_x7 : p false 1 2) (_x14 : p false 2 5) (_x19 : p false 4 5) (_x20 : p false 4 6) : False := by
  exact h.cycle false 0 1 2 5 4 6 (by decide) _x6 _x1 _x7 _x14 _x19 _x20
theorem c387 (_x27 : p true 0 6) (_x22 : p true 0 1) (_x28 : p true 1 2) (_x35 : p true 2 5) (_x40 : p true 4 5) (_x41 : p true 4 6) : False := by
  exact h.cycle true 0 1 2 5 4 6 (by decide) _x27 _x22 _x28 _x35 _x40 _x41
theorem c388 (_x4 : p false 0 4) (_x1 : p false 0 1) (_x7 : p false 1 2) (_x14 : p false 2 5) (_x21 : p false 5 6) (_x20 : p false 4 6) : False := by
  exact h.cycle false 0 1 2 5 6 4 (by decide) _x4 _x1 _x7 _x14 _x21 _x20
theorem c389 (_x25 : p true 0 4) (_x22 : p true 0 1) (_x28 : p true 1 2) (_x35 : p true 2 5) (_x42 : p true 5 6) (_x41 : p true 4 6) : False := by
  exact h.cycle true 0 1 2 5 6 4 (by decide) _x25 _x22 _x28 _x35 _x42 _x41
theorem c390 (_x5 : p false 0 5) (_x1 : p false 0 1) (_x7 : p false 1 2) (_x15 : p false 2 6) (_x20 : p false 4 6) (_x19 : p false 4 5) : False := by
  exact h.cycle false 0 1 2 6 4 5 (by decide) _x5 _x1 _x7 _x15 _x20 _x19
theorem c391 (_x26 : p true 0 5) (_x22 : p true 0 1) (_x28 : p true 1 2) (_x36 : p true 2 6) (_x41 : p true 4 6) (_x40 : p true 4 5) : False := by
  exact h.cycle true 0 1 2 6 4 5 (by decide) _x26 _x22 _x28 _x36 _x41 _x40
theorem c392 (_x4 : p false 0 4) (_x1 : p false 0 1) (_x7 : p false 1 2) (_x15 : p false 2 6) (_x21 : p false 5 6) (_x19 : p false 4 5) : False := by
  exact h.cycle false 0 1 2 6 5 4 (by decide) _x4 _x1 _x7 _x15 _x21 _x19
theorem c393 (_x25 : p true 0 4) (_x22 : p true 0 1) (_x28 : p true 1 2) (_x36 : p true 2 6) (_x42 : p true 5 6) (_x40 : p true 4 5) : False := by
  exact h.cycle true 0 1 2 6 5 4 (by decide) _x25 _x22 _x28 _x36 _x42 _x40
theorem c394 (_x6 : p false 0 6) (_x1 : p false 0 1) (_x9 : p false 1 4) (_x13 : p false 2 4) (_x14 : p false 2 5) (_x21 : p false 5 6) : False := by
  exact h.cycle false 0 1 4 2 5 6 (by decide) _x6 _x1 _x9 _x13 _x14 _x21
theorem c395 (_x27 : p true 0 6) (_x22 : p true 0 1) (_x30 : p true 1 4) (_x34 : p true 2 4) (_x35 : p true 2 5) (_x42 : p true 5 6) : False := by
  exact h.cycle true 0 1 4 2 5 6 (by decide) _x27 _x22 _x30 _x34 _x35 _x42
theorem c396 (_x5 : p false 0 5) (_x1 : p false 0 1) (_x9 : p false 1 4) (_x13 : p false 2 4) (_x15 : p false 2 6) (_x21 : p false 5 6) : False := by
  exact h.cycle false 0 1 4 2 6 5 (by decide) _x5 _x1 _x9 _x13 _x15 _x21
theorem c397 (_x26 : p true 0 5) (_x22 : p true 0 1) (_x30 : p true 1 4) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x42 : p true 5 6) : False := by
  exact h.cycle true 0 1 4 2 6 5 (by decide) _x26 _x22 _x30 _x34 _x36 _x42
theorem c398 (_x6 : p false 0 6) (_x1 : p false 0 1) (_x9 : p false 1 4) (_x19 : p false 4 5) (_x14 : p false 2 5) (_x15 : p false 2 6) : False := by
  exact h.cycle false 0 1 4 5 2 6 (by decide) _x6 _x1 _x9 _x19 _x14 _x15
theorem c399 (_x27 : p true 0 6) (_x22 : p true 0 1) (_x30 : p true 1 4) (_x40 : p true 4 5) (_x35 : p true 2 5) (_x36 : p true 2 6) : False := by
  exact h.cycle true 0 1 4 5 2 6 (by decide) _x27 _x22 _x30 _x40 _x35 _x36
theorem c400 (_x2 : p false 0 2) (_x1 : p false 0 1) (_x9 : p false 1 4) (_x19 : p false 4 5) (_x21 : p false 5 6) (_x15 : p false 2 6) : False := by
  exact h.cycle false 0 1 4 5 6 2 (by decide) _x2 _x1 _x9 _x19 _x21 _x15
end A5.SevenCert
