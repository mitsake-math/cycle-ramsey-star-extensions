import A5SevenCircS01
namespace A5.SevenCirc
variable {p:P} (h:Bad p)
include h
theorem c283 (_x4 : p 0 4) (_x3 : p 0 3) (_x18 : p 3 6) (_x15 : p 2 6) (_x13 : p 2 4) : False := by
  exact (h.ban5 0 3 6 2 4 (by decide)).1 _x4 _x3 _x18 _x15 _x13
theorem c284 (_x4 : ¬ p 0 4) (_x3 : ¬ p 0 3) (_x18 : ¬ p 3 6) (_x15 : ¬ p 2 6) (_x13 : ¬ p 2 4) : False := by
  exact (h.ban5 0 3 6 2 4 (by decide)).2 _x4 _x3 _x18 _x15 _x13
theorem c285 (_x6 : p 0 6) (_x4 : p 0 4) (_x13 : p 2 4) (_x12 : p 2 3) (_x18 : p 3 6) : False := by
  exact (h.ban5 0 4 2 3 6 (by decide)).1 _x6 _x4 _x13 _x12 _x18
theorem c286 (_x6 : ¬ p 0 6) (_x4 : ¬ p 0 4) (_x13 : ¬ p 2 4) (_x12 : ¬ p 2 3) (_x18 : ¬ p 3 6) : False := by
  exact (h.ban5 0 4 2 3 6 (by decide)).2 _x6 _x4 _x13 _x12 _x18
theorem c287 (_x6 : p 0 6) (_x4 : p 0 4) (_x16 : p 3 4) (_x12 : p 2 3) (_x15 : p 2 6) : False := by
  exact (h.ban5 0 4 3 2 6 (by decide)).1 _x6 _x4 _x16 _x12 _x15
theorem c288 (_x6 : ¬ p 0 6) (_x4 : ¬ p 0 4) (_x16 : ¬ p 3 4) (_x12 : ¬ p 2 3) (_x15 : ¬ p 2 6) : False := by
  exact (h.ban5 0 4 3 2 6 (by decide)).2 _x6 _x4 _x16 _x12 _x15
theorem c289 (_x6 : p 0 6) (_x2 : p 0 2) (_x12 : p 2 3) (_x17 : p 3 5) (_x21 : p 5 6) : False := by
  exact (h.ban5 0 2 3 5 6 (by decide)).1 _x6 _x2 _x12 _x17 _x21
theorem c290 (_x6 : ¬ p 0 6) (_x2 : ¬ p 0 2) (_x12 : ¬ p 2 3) (_x17 : ¬ p 3 5) (_x21 : ¬ p 5 6) : False := by
  exact (h.ban5 0 2 3 5 6 (by decide)).2 _x6 _x2 _x12 _x17 _x21
theorem c291 (_x5 : p 0 5) (_x2 : p 0 2) (_x12 : p 2 3) (_x18 : p 3 6) (_x21 : p 5 6) : False := by
  exact (h.ban5 0 2 3 6 5 (by decide)).1 _x5 _x2 _x12 _x18 _x21
theorem c292 (_x5 : ¬ p 0 5) (_x2 : ¬ p 0 2) (_x12 : ¬ p 2 3) (_x18 : ¬ p 3 6) (_x21 : ¬ p 5 6) : False := by
  exact (h.ban5 0 2 3 6 5 (by decide)).2 _x5 _x2 _x12 _x18 _x21
theorem c293 (_x6 : p 0 6) (_x2 : p 0 2) (_x14 : p 2 5) (_x17 : p 3 5) (_x18 : p 3 6) : False := by
  exact (h.ban5 0 2 5 3 6 (by decide)).1 _x6 _x2 _x14 _x17 _x18
theorem c294 (_x6 : ¬ p 0 6) (_x2 : ¬ p 0 2) (_x14 : ¬ p 2 5) (_x17 : ¬ p 3 5) (_x18 : ¬ p 3 6) : False := by
  exact (h.ban5 0 2 5 3 6 (by decide)).2 _x6 _x2 _x14 _x17 _x18
theorem c295 (_x3 : p 0 3) (_x2 : p 0 2) (_x14 : p 2 5) (_x21 : p 5 6) (_x18 : p 3 6) : False := by
  exact (h.ban5 0 2 5 6 3 (by decide)).1 _x3 _x2 _x14 _x21 _x18
theorem c296 (_x3 : ¬ p 0 3) (_x2 : ¬ p 0 2) (_x14 : ¬ p 2 5) (_x21 : ¬ p 5 6) (_x18 : ¬ p 3 6) : False := by
  exact (h.ban5 0 2 5 6 3 (by decide)).2 _x3 _x2 _x14 _x21 _x18
theorem c297 (_x5 : p 0 5) (_x2 : p 0 2) (_x15 : p 2 6) (_x18 : p 3 6) (_x17 : p 3 5) : False := by
  exact (h.ban5 0 2 6 3 5 (by decide)).1 _x5 _x2 _x15 _x18 _x17
theorem c298 (_x5 : ¬ p 0 5) (_x2 : ¬ p 0 2) (_x15 : ¬ p 2 6) (_x18 : ¬ p 3 6) (_x17 : ¬ p 3 5) : False := by
  exact (h.ban5 0 2 6 3 5 (by decide)).2 _x5 _x2 _x15 _x18 _x17
theorem c299 (_x3 : p 0 3) (_x2 : p 0 2) (_x15 : p 2 6) (_x21 : p 5 6) (_x17 : p 3 5) : False := by
  exact (h.ban5 0 2 6 5 3 (by decide)).1 _x3 _x2 _x15 _x21 _x17
theorem c300 (_x3 : ¬ p 0 3) (_x2 : ¬ p 0 2) (_x15 : ¬ p 2 6) (_x21 : ¬ p 5 6) (_x17 : ¬ p 3 5) : False := by
  exact (h.ban5 0 2 6 5 3 (by decide)).2 _x3 _x2 _x15 _x21 _x17
theorem c301 (_x6 : p 0 6) (_x3 : p 0 3) (_x12 : p 2 3) (_x14 : p 2 5) (_x21 : p 5 6) : False := by
  exact (h.ban5 0 3 2 5 6 (by decide)).1 _x6 _x3 _x12 _x14 _x21
theorem c302 (_x6 : ¬ p 0 6) (_x3 : ¬ p 0 3) (_x12 : ¬ p 2 3) (_x14 : ¬ p 2 5) (_x21 : ¬ p 5 6) : False := by
  exact (h.ban5 0 3 2 5 6 (by decide)).2 _x6 _x3 _x12 _x14 _x21
theorem c303 (_x5 : p 0 5) (_x3 : p 0 3) (_x12 : p 2 3) (_x15 : p 2 6) (_x21 : p 5 6) : False := by
  exact (h.ban5 0 3 2 6 5 (by decide)).1 _x5 _x3 _x12 _x15 _x21
theorem c304 (_x5 : ¬ p 0 5) (_x3 : ¬ p 0 3) (_x12 : ¬ p 2 3) (_x15 : ¬ p 2 6) (_x21 : ¬ p 5 6) : False := by
  exact (h.ban5 0 3 2 6 5 (by decide)).2 _x5 _x3 _x12 _x15 _x21
theorem c305 (_x6 : p 0 6) (_x3 : p 0 3) (_x17 : p 3 5) (_x14 : p 2 5) (_x15 : p 2 6) : False := by
  exact (h.ban5 0 3 5 2 6 (by decide)).1 _x6 _x3 _x17 _x14 _x15
theorem c306 (_x6 : ¬ p 0 6) (_x3 : ¬ p 0 3) (_x17 : ¬ p 3 5) (_x14 : ¬ p 2 5) (_x15 : ¬ p 2 6) : False := by
  exact (h.ban5 0 3 5 2 6 (by decide)).2 _x6 _x3 _x17 _x14 _x15
theorem c307 (_x5 : p 0 5) (_x3 : p 0 3) (_x18 : p 3 6) (_x15 : p 2 6) (_x14 : p 2 5) : False := by
  exact (h.ban5 0 3 6 2 5 (by decide)).1 _x5 _x3 _x18 _x15 _x14
theorem c308 (_x5 : ¬ p 0 5) (_x3 : ¬ p 0 3) (_x18 : ¬ p 3 6) (_x15 : ¬ p 2 6) (_x14 : ¬ p 2 5) : False := by
  exact (h.ban5 0 3 6 2 5 (by decide)).2 _x5 _x3 _x18 _x15 _x14
theorem c310 (_x6 : ¬ p 0 6) (_x5 : ¬ p 0 5) (_x14 : ¬ p 2 5) (_x12 : ¬ p 2 3) (_x18 : ¬ p 3 6) : False := by
  exact (h.ban5 0 5 2 3 6 (by decide)).2 _x6 _x5 _x14 _x12 _x18
theorem c311 (_x6 : p 0 6) (_x5 : p 0 5) (_x17 : p 3 5) (_x12 : p 2 3) (_x15 : p 2 6) : False := by
  exact (h.ban5 0 5 3 2 6 (by decide)).1 _x6 _x5 _x17 _x12 _x15
theorem c312 (_x6 : ¬ p 0 6) (_x5 : ¬ p 0 5) (_x17 : ¬ p 3 5) (_x12 : ¬ p 2 3) (_x15 : ¬ p 2 6) : False := by
  exact (h.ban5 0 5 3 2 6 (by decide)).2 _x6 _x5 _x17 _x12 _x15
theorem c313 (_x6 : p 0 6) (_x2 : p 0 2) (_x13 : p 2 4) (_x19 : p 4 5) (_x21 : p 5 6) : False := by
  exact (h.ban5 0 2 4 5 6 (by decide)).1 _x6 _x2 _x13 _x19 _x21
theorem c314 (_x6 : ¬ p 0 6) (_x2 : ¬ p 0 2) (_x13 : ¬ p 2 4) (_x19 : ¬ p 4 5) (_x21 : ¬ p 5 6) : False := by
  exact (h.ban5 0 2 4 5 6 (by decide)).2 _x6 _x2 _x13 _x19 _x21
theorem c315 (_x5 : p 0 5) (_x2 : p 0 2) (_x13 : p 2 4) (_x20 : p 4 6) (_x21 : p 5 6) : False := by
  exact (h.ban5 0 2 4 6 5 (by decide)).1 _x5 _x2 _x13 _x20 _x21
theorem c316 (_x5 : ¬ p 0 5) (_x2 : ¬ p 0 2) (_x13 : ¬ p 2 4) (_x20 : ¬ p 4 6) (_x21 : ¬ p 5 6) : False := by
  exact (h.ban5 0 2 4 6 5 (by decide)).2 _x5 _x2 _x13 _x20 _x21
theorem c317 (_x6 : p 0 6) (_x2 : p 0 2) (_x14 : p 2 5) (_x19 : p 4 5) (_x20 : p 4 6) : False := by
  exact (h.ban5 0 2 5 4 6 (by decide)).1 _x6 _x2 _x14 _x19 _x20
theorem c318 (_x6 : ¬ p 0 6) (_x2 : ¬ p 0 2) (_x14 : ¬ p 2 5) (_x19 : ¬ p 4 5) (_x20 : ¬ p 4 6) : False := by
  exact (h.ban5 0 2 5 4 6 (by decide)).2 _x6 _x2 _x14 _x19 _x20
theorem c319 (_x4 : p 0 4) (_x2 : p 0 2) (_x14 : p 2 5) (_x21 : p 5 6) (_x20 : p 4 6) : False := by
  exact (h.ban5 0 2 5 6 4 (by decide)).1 _x4 _x2 _x14 _x21 _x20
theorem c320 (_x4 : ¬ p 0 4) (_x2 : ¬ p 0 2) (_x14 : ¬ p 2 5) (_x21 : ¬ p 5 6) (_x20 : ¬ p 4 6) : False := by
  exact (h.ban5 0 2 5 6 4 (by decide)).2 _x4 _x2 _x14 _x21 _x20
theorem c321 (_x5 : p 0 5) (_x2 : p 0 2) (_x15 : p 2 6) (_x20 : p 4 6) (_x19 : p 4 5) : False := by
  exact (h.ban5 0 2 6 4 5 (by decide)).1 _x5 _x2 _x15 _x20 _x19
theorem c322 (_x5 : ¬ p 0 5) (_x2 : ¬ p 0 2) (_x15 : ¬ p 2 6) (_x20 : ¬ p 4 6) (_x19 : ¬ p 4 5) : False := by
  exact (h.ban5 0 2 6 4 5 (by decide)).2 _x5 _x2 _x15 _x20 _x19
theorem c323 (_x4 : p 0 4) (_x2 : p 0 2) (_x15 : p 2 6) (_x21 : p 5 6) (_x19 : p 4 5) : False := by
  exact (h.ban5 0 2 6 5 4 (by decide)).1 _x4 _x2 _x15 _x21 _x19
theorem c324 (_x4 : ¬ p 0 4) (_x2 : ¬ p 0 2) (_x15 : ¬ p 2 6) (_x21 : ¬ p 5 6) (_x19 : ¬ p 4 5) : False := by
  exact (h.ban5 0 2 6 5 4 (by decide)).2 _x4 _x2 _x15 _x21 _x19
theorem c325 (_x6 : p 0 6) (_x4 : p 0 4) (_x13 : p 2 4) (_x14 : p 2 5) (_x21 : p 5 6) : False := by
  exact (h.ban5 0 4 2 5 6 (by decide)).1 _x6 _x4 _x13 _x14 _x21
theorem c326 (_x6 : ¬ p 0 6) (_x4 : ¬ p 0 4) (_x13 : ¬ p 2 4) (_x14 : ¬ p 2 5) (_x21 : ¬ p 5 6) : False := by
  exact (h.ban5 0 4 2 5 6 (by decide)).2 _x6 _x4 _x13 _x14 _x21
theorem c327 (_x5 : p 0 5) (_x4 : p 0 4) (_x13 : p 2 4) (_x15 : p 2 6) (_x21 : p 5 6) : False := by
  exact (h.ban5 0 4 2 6 5 (by decide)).1 _x5 _x4 _x13 _x15 _x21
theorem c328 (_x5 : ¬ p 0 5) (_x4 : ¬ p 0 4) (_x13 : ¬ p 2 4) (_x15 : ¬ p 2 6) (_x21 : ¬ p 5 6) : False := by
  exact (h.ban5 0 4 2 6 5 (by decide)).2 _x5 _x4 _x13 _x15 _x21
theorem c329 (_x6 : p 0 6) (_x4 : p 0 4) (_x19 : p 4 5) (_x14 : p 2 5) (_x15 : p 2 6) : False := by
  exact (h.ban5 0 4 5 2 6 (by decide)).1 _x6 _x4 _x19 _x14 _x15
theorem c330 (_x6 : ¬ p 0 6) (_x4 : ¬ p 0 4) (_x19 : ¬ p 4 5) (_x14 : ¬ p 2 5) (_x15 : ¬ p 2 6) : False := by
  exact (h.ban5 0 4 5 2 6 (by decide)).2 _x6 _x4 _x19 _x14 _x15
theorem c331 (_x5 : p 0 5) (_x4 : p 0 4) (_x20 : p 4 6) (_x15 : p 2 6) (_x14 : p 2 5) : False := by
  exact (h.ban5 0 4 6 2 5 (by decide)).1 _x5 _x4 _x20 _x15 _x14
theorem c332 (_x5 : ¬ p 0 5) (_x4 : ¬ p 0 4) (_x20 : ¬ p 4 6) (_x15 : ¬ p 2 6) (_x14 : ¬ p 2 5) : False := by
  exact (h.ban5 0 4 6 2 5 (by decide)).2 _x5 _x4 _x20 _x15 _x14
theorem c333 (_x6 : p 0 6) (_x5 : p 0 5) (_x14 : p 2 5) (_x13 : p 2 4) (_x20 : p 4 6) : False := by
  exact (h.ban5 0 5 2 4 6 (by decide)).1 _x6 _x5 _x14 _x13 _x20
theorem c334 (_x6 : ¬ p 0 6) (_x5 : ¬ p 0 5) (_x14 : ¬ p 2 5) (_x13 : ¬ p 2 4) (_x20 : ¬ p 4 6) : False := by
  exact (h.ban5 0 5 2 4 6 (by decide)).2 _x6 _x5 _x14 _x13 _x20
theorem c335 (_x6 : p 0 6) (_x5 : p 0 5) (_x19 : p 4 5) (_x13 : p 2 4) (_x15 : p 2 6) : False := by
  exact (h.ban5 0 5 4 2 6 (by decide)).1 _x6 _x5 _x19 _x13 _x15
theorem c336 (_x6 : ¬ p 0 6) (_x5 : ¬ p 0 5) (_x19 : ¬ p 4 5) (_x13 : ¬ p 2 4) (_x15 : ¬ p 2 6) : False := by
  exact (h.ban5 0 5 4 2 6 (by decide)).2 _x6 _x5 _x19 _x13 _x15
theorem c337 (_x6 : p 0 6) (_x3 : p 0 3) (_x16 : p 3 4) (_x19 : p 4 5) (_x21 : p 5 6) : False := by
  exact (h.ban5 0 3 4 5 6 (by decide)).1 _x6 _x3 _x16 _x19 _x21
theorem c338 (_x6 : ¬ p 0 6) (_x3 : ¬ p 0 3) (_x16 : ¬ p 3 4) (_x19 : ¬ p 4 5) (_x21 : ¬ p 5 6) : False := by
  exact (h.ban5 0 3 4 5 6 (by decide)).2 _x6 _x3 _x16 _x19 _x21
theorem c339 (_x5 : p 0 5) (_x3 : p 0 3) (_x16 : p 3 4) (_x20 : p 4 6) (_x21 : p 5 6) : False := by
  exact (h.ban5 0 3 4 6 5 (by decide)).1 _x5 _x3 _x16 _x20 _x21
theorem c340 (_x5 : ¬ p 0 5) (_x3 : ¬ p 0 3) (_x16 : ¬ p 3 4) (_x20 : ¬ p 4 6) (_x21 : ¬ p 5 6) : False := by
  exact (h.ban5 0 3 4 6 5 (by decide)).2 _x5 _x3 _x16 _x20 _x21
theorem c341 (_x6 : p 0 6) (_x3 : p 0 3) (_x17 : p 3 5) (_x19 : p 4 5) (_x20 : p 4 6) : False := by
  exact (h.ban5 0 3 5 4 6 (by decide)).1 _x6 _x3 _x17 _x19 _x20
theorem c342 (_x6 : ¬ p 0 6) (_x3 : ¬ p 0 3) (_x17 : ¬ p 3 5) (_x19 : ¬ p 4 5) (_x20 : ¬ p 4 6) : False := by
  exact (h.ban5 0 3 5 4 6 (by decide)).2 _x6 _x3 _x17 _x19 _x20
theorem c343 (_x4 : p 0 4) (_x3 : p 0 3) (_x17 : p 3 5) (_x21 : p 5 6) (_x20 : p 4 6) : False := by
  exact (h.ban5 0 3 5 6 4 (by decide)).1 _x4 _x3 _x17 _x21 _x20
theorem c344 (_x4 : ¬ p 0 4) (_x3 : ¬ p 0 3) (_x17 : ¬ p 3 5) (_x21 : ¬ p 5 6) (_x20 : ¬ p 4 6) : False := by
  exact (h.ban5 0 3 5 6 4 (by decide)).2 _x4 _x3 _x17 _x21 _x20
theorem c345 (_x5 : p 0 5) (_x3 : p 0 3) (_x18 : p 3 6) (_x20 : p 4 6) (_x19 : p 4 5) : False := by
  exact (h.ban5 0 3 6 4 5 (by decide)).1 _x5 _x3 _x18 _x20 _x19
theorem c346 (_x5 : ¬ p 0 5) (_x3 : ¬ p 0 3) (_x18 : ¬ p 3 6) (_x20 : ¬ p 4 6) (_x19 : ¬ p 4 5) : False := by
  exact (h.ban5 0 3 6 4 5 (by decide)).2 _x5 _x3 _x18 _x20 _x19
theorem c347 (_x4 : p 0 4) (_x3 : p 0 3) (_x18 : p 3 6) (_x21 : p 5 6) (_x19 : p 4 5) : False := by
  exact (h.ban5 0 3 6 5 4 (by decide)).1 _x4 _x3 _x18 _x21 _x19
theorem c348 (_x4 : ¬ p 0 4) (_x3 : ¬ p 0 3) (_x18 : ¬ p 3 6) (_x21 : ¬ p 5 6) (_x19 : ¬ p 4 5) : False := by
  exact (h.ban5 0 3 6 5 4 (by decide)).2 _x4 _x3 _x18 _x21 _x19
theorem c349 (_x6 : p 0 6) (_x4 : p 0 4) (_x16 : p 3 4) (_x17 : p 3 5) (_x21 : p 5 6) : False := by
  exact (h.ban5 0 4 3 5 6 (by decide)).1 _x6 _x4 _x16 _x17 _x21
theorem c350 (_x6 : ¬ p 0 6) (_x4 : ¬ p 0 4) (_x16 : ¬ p 3 4) (_x17 : ¬ p 3 5) (_x21 : ¬ p 5 6) : False := by
  exact (h.ban5 0 4 3 5 6 (by decide)).2 _x6 _x4 _x16 _x17 _x21
theorem c351 (_x5 : p 0 5) (_x4 : p 0 4) (_x16 : p 3 4) (_x18 : p 3 6) (_x21 : p 5 6) : False := by
  exact (h.ban5 0 4 3 6 5 (by decide)).1 _x5 _x4 _x16 _x18 _x21
theorem c352 (_x5 : ¬ p 0 5) (_x4 : ¬ p 0 4) (_x16 : ¬ p 3 4) (_x18 : ¬ p 3 6) (_x21 : ¬ p 5 6) : False := by
  exact (h.ban5 0 4 3 6 5 (by decide)).2 _x5 _x4 _x16 _x18 _x21
theorem c353 (_x6 : p 0 6) (_x4 : p 0 4) (_x19 : p 4 5) (_x17 : p 3 5) (_x18 : p 3 6) : False := by
  exact (h.ban5 0 4 5 3 6 (by decide)).1 _x6 _x4 _x19 _x17 _x18
theorem c354 (_x6 : ¬ p 0 6) (_x4 : ¬ p 0 4) (_x19 : ¬ p 4 5) (_x17 : ¬ p 3 5) (_x18 : ¬ p 3 6) : False := by
  exact (h.ban5 0 4 5 3 6 (by decide)).2 _x6 _x4 _x19 _x17 _x18
theorem c355 (_x5 : p 0 5) (_x4 : p 0 4) (_x20 : p 4 6) (_x18 : p 3 6) (_x17 : p 3 5) : False := by
  exact (h.ban5 0 4 6 3 5 (by decide)).1 _x5 _x4 _x20 _x18 _x17
theorem c357 (_x6 : p 0 6) (_x5 : p 0 5) (_x17 : p 3 5) (_x16 : p 3 4) (_x20 : p 4 6) : False := by
  exact (h.ban5 0 5 3 4 6 (by decide)).1 _x6 _x5 _x17 _x16 _x20
theorem c358 (_x6 : ¬ p 0 6) (_x5 : ¬ p 0 5) (_x17 : ¬ p 3 5) (_x16 : ¬ p 3 4) (_x20 : ¬ p 4 6) : False := by
  exact (h.ban5 0 5 3 4 6 (by decide)).2 _x6 _x5 _x17 _x16 _x20
theorem c359 (_x6 : p 0 6) (_x5 : p 0 5) (_x19 : p 4 5) (_x16 : p 3 4) (_x18 : p 3 6) : False := by
  exact (h.ban5 0 5 4 3 6 (by decide)).1 _x6 _x5 _x19 _x16 _x18
theorem c360 (_x6 : ¬ p 0 6) (_x5 : ¬ p 0 5) (_x19 : ¬ p 4 5) (_x16 : ¬ p 3 4) (_x18 : ¬ p 3 6) : False := by
  exact (h.ban5 0 5 4 3 6 (by decide)).2 _x6 _x5 _x19 _x16 _x18
theorem c361 (_x10 : p 1 5) (_x7 : p 1 2) (_x12 : p 2 3) (_x16 : p 3 4) (_x19 : p 4 5) : False := by
  exact (h.ban5 1 2 3 4 5 (by decide)).1 _x10 _x7 _x12 _x16 _x19
theorem c362 (_x10 : ¬ p 1 5) (_x7 : ¬ p 1 2) (_x12 : ¬ p 2 3) (_x16 : ¬ p 3 4) (_x19 : ¬ p 4 5) : False := by
  exact (h.ban5 1 2 3 4 5 (by decide)).2 _x10 _x7 _x12 _x16 _x19
theorem c363 (_x9 : p 1 4) (_x7 : p 1 2) (_x12 : p 2 3) (_x17 : p 3 5) (_x19 : p 4 5) : False := by
  exact (h.ban5 1 2 3 5 4 (by decide)).1 _x9 _x7 _x12 _x17 _x19
theorem c364 (_x9 : ¬ p 1 4) (_x7 : ¬ p 1 2) (_x12 : ¬ p 2 3) (_x17 : ¬ p 3 5) (_x19 : ¬ p 4 5) : False := by
  exact (h.ban5 1 2 3 5 4 (by decide)).2 _x9 _x7 _x12 _x17 _x19
theorem c365 (_x10 : p 1 5) (_x7 : p 1 2) (_x13 : p 2 4) (_x16 : p 3 4) (_x17 : p 3 5) : False := by
  exact (h.ban5 1 2 4 3 5 (by decide)).1 _x10 _x7 _x13 _x16 _x17
theorem c367 (_x8 : p 1 3) (_x7 : p 1 2) (_x13 : p 2 4) (_x19 : p 4 5) (_x17 : p 3 5) : False := by
  exact (h.ban5 1 2 4 5 3 (by decide)).1 _x8 _x7 _x13 _x19 _x17
theorem c368 (_x8 : ¬ p 1 3) (_x7 : ¬ p 1 2) (_x13 : ¬ p 2 4) (_x19 : ¬ p 4 5) (_x17 : ¬ p 3 5) : False := by
  exact (h.ban5 1 2 4 5 3 (by decide)).2 _x8 _x7 _x13 _x19 _x17
theorem c369 (_x9 : p 1 4) (_x7 : p 1 2) (_x14 : p 2 5) (_x17 : p 3 5) (_x16 : p 3 4) : False := by
  exact (h.ban5 1 2 5 3 4 (by decide)).1 _x9 _x7 _x14 _x17 _x16
theorem c370 (_x9 : ¬ p 1 4) (_x7 : ¬ p 1 2) (_x14 : ¬ p 2 5) (_x17 : ¬ p 3 5) (_x16 : ¬ p 3 4) : False := by
  exact (h.ban5 1 2 5 3 4 (by decide)).2 _x9 _x7 _x14 _x17 _x16
theorem c371 (_x8 : p 1 3) (_x7 : p 1 2) (_x14 : p 2 5) (_x19 : p 4 5) (_x16 : p 3 4) : False := by
  exact (h.ban5 1 2 5 4 3 (by decide)).1 _x8 _x7 _x14 _x19 _x16
theorem c372 (_x8 : ¬ p 1 3) (_x7 : ¬ p 1 2) (_x14 : ¬ p 2 5) (_x19 : ¬ p 4 5) (_x16 : ¬ p 3 4) : False := by
  exact (h.ban5 1 2 5 4 3 (by decide)).2 _x8 _x7 _x14 _x19 _x16
theorem c373 (_x10 : p 1 5) (_x8 : p 1 3) (_x12 : p 2 3) (_x13 : p 2 4) (_x19 : p 4 5) : False := by
  exact (h.ban5 1 3 2 4 5 (by decide)).1 _x10 _x8 _x12 _x13 _x19
theorem c374 (_x10 : ¬ p 1 5) (_x8 : ¬ p 1 3) (_x12 : ¬ p 2 3) (_x13 : ¬ p 2 4) (_x19 : ¬ p 4 5) : False := by
  exact (h.ban5 1 3 2 4 5 (by decide)).2 _x10 _x8 _x12 _x13 _x19
theorem c375 (_x9 : p 1 4) (_x8 : p 1 3) (_x12 : p 2 3) (_x14 : p 2 5) (_x19 : p 4 5) : False := by
  exact (h.ban5 1 3 2 5 4 (by decide)).1 _x9 _x8 _x12 _x14 _x19
theorem c376 (_x9 : ¬ p 1 4) (_x8 : ¬ p 1 3) (_x12 : ¬ p 2 3) (_x14 : ¬ p 2 5) (_x19 : ¬ p 4 5) : False := by
  exact (h.ban5 1 3 2 5 4 (by decide)).2 _x9 _x8 _x12 _x14 _x19
theorem c377 (_x10 : p 1 5) (_x8 : p 1 3) (_x16 : p 3 4) (_x13 : p 2 4) (_x14 : p 2 5) : False := by
  exact (h.ban5 1 3 4 2 5 (by decide)).1 _x10 _x8 _x16 _x13 _x14
theorem c378 (_x10 : ¬ p 1 5) (_x8 : ¬ p 1 3) (_x16 : ¬ p 3 4) (_x13 : ¬ p 2 4) (_x14 : ¬ p 2 5) : False := by
  exact (h.ban5 1 3 4 2 5 (by decide)).2 _x10 _x8 _x16 _x13 _x14
theorem c379 (_x9 : p 1 4) (_x8 : p 1 3) (_x17 : p 3 5) (_x14 : p 2 5) (_x13 : p 2 4) : False := by
  exact (h.ban5 1 3 5 2 4 (by decide)).1 _x9 _x8 _x17 _x14 _x13
theorem c380 (_x9 : ¬ p 1 4) (_x8 : ¬ p 1 3) (_x17 : ¬ p 3 5) (_x14 : ¬ p 2 5) (_x13 : ¬ p 2 4) : False := by
  exact (h.ban5 1 3 5 2 4 (by decide)).2 _x9 _x8 _x17 _x14 _x13
theorem c381 (_x10 : p 1 5) (_x9 : p 1 4) (_x13 : p 2 4) (_x12 : p 2 3) (_x17 : p 3 5) : False := by
  exact (h.ban5 1 4 2 3 5 (by decide)).1 _x10 _x9 _x13 _x12 _x17
theorem c382 (_x10 : ¬ p 1 5) (_x9 : ¬ p 1 4) (_x13 : ¬ p 2 4) (_x12 : ¬ p 2 3) (_x17 : ¬ p 3 5) : False := by
  exact (h.ban5 1 4 2 3 5 (by decide)).2 _x10 _x9 _x13 _x12 _x17
theorem c383 (_x10 : p 1 5) (_x9 : p 1 4) (_x16 : p 3 4) (_x12 : p 2 3) (_x14 : p 2 5) : False := by
  exact (h.ban5 1 4 3 2 5 (by decide)).1 _x10 _x9 _x16 _x12 _x14
theorem c384 (_x10 : ¬ p 1 5) (_x9 : ¬ p 1 4) (_x16 : ¬ p 3 4) (_x12 : ¬ p 2 3) (_x14 : ¬ p 2 5) : False := by
  exact (h.ban5 1 4 3 2 5 (by decide)).2 _x10 _x9 _x16 _x12 _x14
theorem c385 (_x11 : p 1 6) (_x7 : p 1 2) (_x12 : p 2 3) (_x16 : p 3 4) (_x20 : p 4 6) : False := by
  exact (h.ban5 1 2 3 4 6 (by decide)).1 _x11 _x7 _x12 _x16 _x20
theorem c386 (_x11 : ¬ p 1 6) (_x7 : ¬ p 1 2) (_x12 : ¬ p 2 3) (_x16 : ¬ p 3 4) (_x20 : ¬ p 4 6) : False := by
  exact (h.ban5 1 2 3 4 6 (by decide)).2 _x11 _x7 _x12 _x16 _x20
theorem c387 (_x9 : p 1 4) (_x7 : p 1 2) (_x12 : p 2 3) (_x18 : p 3 6) (_x20 : p 4 6) : False := by
  exact (h.ban5 1 2 3 6 4 (by decide)).1 _x9 _x7 _x12 _x18 _x20
theorem c388 (_x9 : ¬ p 1 4) (_x7 : ¬ p 1 2) (_x12 : ¬ p 2 3) (_x18 : ¬ p 3 6) (_x20 : ¬ p 4 6) : False := by
  exact (h.ban5 1 2 3 6 4 (by decide)).2 _x9 _x7 _x12 _x18 _x20
theorem c389 (_x11 : p 1 6) (_x7 : p 1 2) (_x13 : p 2 4) (_x16 : p 3 4) (_x18 : p 3 6) : False := by
  exact (h.ban5 1 2 4 3 6 (by decide)).1 _x11 _x7 _x13 _x16 _x18
theorem c390 (_x11 : ¬ p 1 6) (_x7 : ¬ p 1 2) (_x13 : ¬ p 2 4) (_x16 : ¬ p 3 4) (_x18 : ¬ p 3 6) : False := by
  exact (h.ban5 1 2 4 3 6 (by decide)).2 _x11 _x7 _x13 _x16 _x18
theorem c391 (_x8 : p 1 3) (_x7 : p 1 2) (_x13 : p 2 4) (_x20 : p 4 6) (_x18 : p 3 6) : False := by
  exact (h.ban5 1 2 4 6 3 (by decide)).1 _x8 _x7 _x13 _x20 _x18
theorem c392 (_x8 : ¬ p 1 3) (_x7 : ¬ p 1 2) (_x13 : ¬ p 2 4) (_x20 : ¬ p 4 6) (_x18 : ¬ p 3 6) : False := by
  exact (h.ban5 1 2 4 6 3 (by decide)).2 _x8 _x7 _x13 _x20 _x18
theorem c393 (_x9 : p 1 4) (_x7 : p 1 2) (_x15 : p 2 6) (_x18 : p 3 6) (_x16 : p 3 4) : False := by
  exact (h.ban5 1 2 6 3 4 (by decide)).1 _x9 _x7 _x15 _x18 _x16
theorem c394 (_x9 : ¬ p 1 4) (_x7 : ¬ p 1 2) (_x15 : ¬ p 2 6) (_x18 : ¬ p 3 6) (_x16 : ¬ p 3 4) : False := by
  exact (h.ban5 1 2 6 3 4 (by decide)).2 _x9 _x7 _x15 _x18 _x16
theorem c395 (_x8 : p 1 3) (_x7 : p 1 2) (_x15 : p 2 6) (_x20 : p 4 6) (_x16 : p 3 4) : False := by
  exact (h.ban5 1 2 6 4 3 (by decide)).1 _x8 _x7 _x15 _x20 _x16
theorem c396 (_x8 : ¬ p 1 3) (_x7 : ¬ p 1 2) (_x15 : ¬ p 2 6) (_x20 : ¬ p 4 6) (_x16 : ¬ p 3 4) : False := by
  exact (h.ban5 1 2 6 4 3 (by decide)).2 _x8 _x7 _x15 _x20 _x16
theorem c397 (_x11 : p 1 6) (_x8 : p 1 3) (_x12 : p 2 3) (_x13 : p 2 4) (_x20 : p 4 6) : False := by
  exact (h.ban5 1 3 2 4 6 (by decide)).1 _x11 _x8 _x12 _x13 _x20
theorem c399 (_x9 : p 1 4) (_x8 : p 1 3) (_x12 : p 2 3) (_x15 : p 2 6) (_x20 : p 4 6) : False := by
  exact (h.ban5 1 3 2 6 4 (by decide)).1 _x9 _x8 _x12 _x15 _x20
theorem c400 (_x9 : ¬ p 1 4) (_x8 : ¬ p 1 3) (_x12 : ¬ p 2 3) (_x15 : ¬ p 2 6) (_x20 : ¬ p 4 6) : False := by
  exact (h.ban5 1 3 2 6 4 (by decide)).2 _x9 _x8 _x12 _x15 _x20
theorem c401 (_x11 : p 1 6) (_x8 : p 1 3) (_x16 : p 3 4) (_x13 : p 2 4) (_x15 : p 2 6) : False := by
  exact (h.ban5 1 3 4 2 6 (by decide)).1 _x11 _x8 _x16 _x13 _x15
theorem c402 (_x11 : ¬ p 1 6) (_x8 : ¬ p 1 3) (_x16 : ¬ p 3 4) (_x13 : ¬ p 2 4) (_x15 : ¬ p 2 6) : False := by
  exact (h.ban5 1 3 4 2 6 (by decide)).2 _x11 _x8 _x16 _x13 _x15
theorem c403 (_x9 : p 1 4) (_x8 : p 1 3) (_x18 : p 3 6) (_x15 : p 2 6) (_x13 : p 2 4) : False := by
  exact (h.ban5 1 3 6 2 4 (by decide)).1 _x9 _x8 _x18 _x15 _x13
theorem c404 (_x9 : ¬ p 1 4) (_x8 : ¬ p 1 3) (_x18 : ¬ p 3 6) (_x15 : ¬ p 2 6) (_x13 : ¬ p 2 4) : False := by
  exact (h.ban5 1 3 6 2 4 (by decide)).2 _x9 _x8 _x18 _x15 _x13
theorem c405 (_x11 : p 1 6) (_x9 : p 1 4) (_x13 : p 2 4) (_x12 : p 2 3) (_x18 : p 3 6) : False := by
  exact (h.ban5 1 4 2 3 6 (by decide)).1 _x11 _x9 _x13 _x12 _x18
theorem c406 (_x11 : ¬ p 1 6) (_x9 : ¬ p 1 4) (_x13 : ¬ p 2 4) (_x12 : ¬ p 2 3) (_x18 : ¬ p 3 6) : False := by
  exact (h.ban5 1 4 2 3 6 (by decide)).2 _x11 _x9 _x13 _x12 _x18
theorem c407 (_x11 : p 1 6) (_x9 : p 1 4) (_x16 : p 3 4) (_x12 : p 2 3) (_x15 : p 2 6) : False := by
  exact (h.ban5 1 4 3 2 6 (by decide)).1 _x11 _x9 _x16 _x12 _x15
theorem c408 (_x11 : ¬ p 1 6) (_x9 : ¬ p 1 4) (_x16 : ¬ p 3 4) (_x12 : ¬ p 2 3) (_x15 : ¬ p 2 6) : False := by
  exact (h.ban5 1 4 3 2 6 (by decide)).2 _x11 _x9 _x16 _x12 _x15
theorem c409 (_x11 : p 1 6) (_x7 : p 1 2) (_x12 : p 2 3) (_x17 : p 3 5) (_x21 : p 5 6) : False := by
  exact (h.ban5 1 2 3 5 6 (by decide)).1 _x11 _x7 _x12 _x17 _x21
theorem c410 (_x11 : ¬ p 1 6) (_x7 : ¬ p 1 2) (_x12 : ¬ p 2 3) (_x17 : ¬ p 3 5) (_x21 : ¬ p 5 6) : False := by
  exact (h.ban5 1 2 3 5 6 (by decide)).2 _x11 _x7 _x12 _x17 _x21
theorem c411 (_x10 : p 1 5) (_x7 : p 1 2) (_x12 : p 2 3) (_x18 : p 3 6) (_x21 : p 5 6) : False := by
  exact (h.ban5 1 2 3 6 5 (by decide)).1 _x10 _x7 _x12 _x18 _x21
theorem c412 (_x10 : ¬ p 1 5) (_x7 : ¬ p 1 2) (_x12 : ¬ p 2 3) (_x18 : ¬ p 3 6) (_x21 : ¬ p 5 6) : False := by
  exact (h.ban5 1 2 3 6 5 (by decide)).2 _x10 _x7 _x12 _x18 _x21
theorem c414 (_x11 : ¬ p 1 6) (_x7 : ¬ p 1 2) (_x14 : ¬ p 2 5) (_x17 : ¬ p 3 5) (_x18 : ¬ p 3 6) : False := by
  exact (h.ban5 1 2 5 3 6 (by decide)).2 _x11 _x7 _x14 _x17 _x18
theorem c415 (_x8 : p 1 3) (_x7 : p 1 2) (_x14 : p 2 5) (_x21 : p 5 6) (_x18 : p 3 6) : False := by
  exact (h.ban5 1 2 5 6 3 (by decide)).1 _x8 _x7 _x14 _x21 _x18
theorem c416 (_x8 : ¬ p 1 3) (_x7 : ¬ p 1 2) (_x14 : ¬ p 2 5) (_x21 : ¬ p 5 6) (_x18 : ¬ p 3 6) : False := by
  exact (h.ban5 1 2 5 6 3 (by decide)).2 _x8 _x7 _x14 _x21 _x18
theorem c417 (_x10 : p 1 5) (_x7 : p 1 2) (_x15 : p 2 6) (_x18 : p 3 6) (_x17 : p 3 5) : False := by
  exact (h.ban5 1 2 6 3 5 (by decide)).1 _x10 _x7 _x15 _x18 _x17
theorem c418 (_x10 : ¬ p 1 5) (_x7 : ¬ p 1 2) (_x15 : ¬ p 2 6) (_x18 : ¬ p 3 6) (_x17 : ¬ p 3 5) : False := by
  exact (h.ban5 1 2 6 3 5 (by decide)).2 _x10 _x7 _x15 _x18 _x17
theorem c419 (_x8 : p 1 3) (_x7 : p 1 2) (_x15 : p 2 6) (_x21 : p 5 6) (_x17 : p 3 5) : False := by
  exact (h.ban5 1 2 6 5 3 (by decide)).1 _x8 _x7 _x15 _x21 _x17
theorem c420 (_x8 : ¬ p 1 3) (_x7 : ¬ p 1 2) (_x15 : ¬ p 2 6) (_x21 : ¬ p 5 6) (_x17 : ¬ p 3 5) : False := by
  exact (h.ban5 1 2 6 5 3 (by decide)).2 _x8 _x7 _x15 _x21 _x17
theorem c421 (_x11 : p 1 6) (_x8 : p 1 3) (_x12 : p 2 3) (_x14 : p 2 5) (_x21 : p 5 6) : False := by
  exact (h.ban5 1 3 2 5 6 (by decide)).1 _x11 _x8 _x12 _x14 _x21
theorem c422 (_x11 : ¬ p 1 6) (_x8 : ¬ p 1 3) (_x12 : ¬ p 2 3) (_x14 : ¬ p 2 5) (_x21 : ¬ p 5 6) : False := by
  exact (h.ban5 1 3 2 5 6 (by decide)).2 _x11 _x8 _x12 _x14 _x21
theorem c423 (_x10 : p 1 5) (_x8 : p 1 3) (_x12 : p 2 3) (_x15 : p 2 6) (_x21 : p 5 6) : False := by
  exact (h.ban5 1 3 2 6 5 (by decide)).1 _x10 _x8 _x12 _x15 _x21
theorem c424 (_x10 : ¬ p 1 5) (_x8 : ¬ p 1 3) (_x12 : ¬ p 2 3) (_x15 : ¬ p 2 6) (_x21 : ¬ p 5 6) : False := by
  exact (h.ban5 1 3 2 6 5 (by decide)).2 _x10 _x8 _x12 _x15 _x21
theorem c425 (_x11 : p 1 6) (_x8 : p 1 3) (_x17 : p 3 5) (_x14 : p 2 5) (_x15 : p 2 6) : False := by
  exact (h.ban5 1 3 5 2 6 (by decide)).1 _x11 _x8 _x17 _x14 _x15
theorem c426 (_x11 : ¬ p 1 6) (_x8 : ¬ p 1 3) (_x17 : ¬ p 3 5) (_x14 : ¬ p 2 5) (_x15 : ¬ p 2 6) : False := by
  exact (h.ban5 1 3 5 2 6 (by decide)).2 _x11 _x8 _x17 _x14 _x15
theorem c427 (_x10 : p 1 5) (_x8 : p 1 3) (_x18 : p 3 6) (_x15 : p 2 6) (_x14 : p 2 5) : False := by
  exact (h.ban5 1 3 6 2 5 (by decide)).1 _x10 _x8 _x18 _x15 _x14
end A5.SevenCirc
