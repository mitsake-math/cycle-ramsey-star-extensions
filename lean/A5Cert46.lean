import A5Cert45
namespace A5.SixCert
variable {p : I → I → Prop} (h : NoHex p)
include h
theorem c9340 (_x1 : ¬ p 0 1) (_x26 : ¬ p 5 6) (_x3 : ¬ p 0 3) (_x22 : ¬ p 3 7) (_x12 : ¬ p 1 6) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  exact c1383 h _x3 _x1 _x12 _x26 h0 _x22
theorem c9341 (_x1 : ¬ p 0 1) (_x26 : ¬ p 5 6) (_x12 : ¬ p 1 6) (_x2 : ¬ p 0 2) (_x23 : ¬ p 4 5) : False := by
  have h0 : ¬ p 2 4 := fun t => c8810 h t
  exact c719 h _x2 _x1 _x12 _x26 _x23 h0
theorem c9342 (_x19 : ¬ p 3 4) (_x12 : ¬ p 1 6) (_x3 : ¬ p 0 3) (_x17 : ¬ p 2 6) (_x1 : ¬ p 0 1) : False := by
  have h0 : ¬ p 2 4 := fun t => c8810 h t
  exact c159 h _x3 _x1 _x12 _x17 h0 _x19
theorem c9343 (_x1 : ¬ p 0 1) (_x3 : ¬ p 0 3) (_x21 : ¬ p 3 6) (_x10 : ¬ p 1 4) (_x17 : ¬ p 2 6) : False := by
  have h0 : ¬ p 2 4 := fun t => c8810 h t
  exact c147 h _x3 _x1 _x10 h0 _x17 _x21
theorem c9344 (_x14 : ¬ p 2 3) (_x21 : ¬ p 3 6) (_x11 : ¬ p 1 5) (_x18 : ¬ p 2 7) (_x12 : ¬ p 1 6) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  exact c2409 h _x12 _x11 h0 _x18 _x14 _x21
theorem c9345 (_x12 : ¬ p 1 6) (_x21 : ¬ p 3 6) (_x18 : ¬ p 2 7) (_x20 : ¬ p 3 5) (_x8 : ¬ p 1 2) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  exact c2373 h _x12 _x8 _x18 h0 _x20 _x21
theorem c9346 (_x18 : ¬ p 2 7) (_x8 : ¬ p 1 2) (_x23 : ¬ p 4 5) (_x12 : ¬ p 1 6) (_x24 : ¬ p 4 6) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  exact c2445 h _x12 _x8 _x18 h0 _x23 _x24
theorem c9347 (_x18 : ¬ p 2 7) (_x23 : ¬ p 4 5) (_x17 : ¬ p 2 6) (_x12 : ¬ p 1 6) (_x10 : ¬ p 1 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  exact c2455 h _x12 _x10 _x23 h0 _x18 _x17
theorem c9348 (_x23 : ¬ p 4 5) (_x21 : ¬ p 3 6) (_x10 : ¬ p 1 4) (_x22 : ¬ p 3 7) (_x12 : ¬ p 1 6) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  exact c2527 h _x12 _x10 _x23 h0 _x22 _x21
theorem c9349 (_x12 : ¬ p 1 6) (_x21 : ¬ p 3 6) (_x25 : ¬ p 4 7) (_x20 : ¬ p 3 5) (_x10 : ¬ p 1 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  exact c2539 h _x12 _x10 _x25 h0 _x20 _x21
theorem c9350 (_x23 : ¬ p 4 5) (_x7 : ¬ p 0 7) (_x6 : ¬ p 0 6) (_x10 : ¬ p 1 4) (_x12 : ¬ p 1 6) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  exact c1501 h _x7 _x6 _x12 _x10 _x23 h0
theorem c9351 (_x26 : ¬ p 5 6) (_x9 : ¬ p 1 3) (_x3 : ¬ p 0 3) (_x12 : ¬ p 1 6) (_x7 : ¬ p 0 7) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  exact c1393 h _x7 _x3 _x9 _x12 _x26 h0
theorem c9352 (_x1 : ¬ p 0 1) (_x23 : ¬ p 4 5) (_x12 : ¬ p 1 6) (_x7 : ¬ p 0 7) (_x24 : ¬ p 4 6) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  exact c1449 h _x7 _x1 _x12 _x24 _x23 h0
theorem c9353 (_x12 : ¬ p 1 6) (_x26 : ¬ p 5 6) (_x14 : ¬ p 2 3) (_x22 : ¬ p 3 7) (_x8 : ¬ p 1 2) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  exact c2355 h _x12 _x8 _x14 _x22 h0 _x26
theorem c9354 (_x12 : ¬ p 1 6) (_x19 : ¬ p 3 4) (_x10 : ¬ p 1 4) (_x22 : ¬ p 3 7) (_x26 : ¬ p 5 6) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  exact c2523 h _x12 _x10 _x19 _x22 h0 _x26
theorem c9355 (_x13 : ¬ p 1 7) (_x23 : ¬ p 4 5) (_x19 : ¬ p 3 4) (_x12 : ¬ p 1 6) (_x21 : ¬ p 3 6) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  exact c2557 h _x13 _x12 _x21 _x19 _x23 h0
theorem c9356 (_x20 : ¬ p 3 5) (_x13 : ¬ p 1 7) (_x24 : ¬ p 4 6) (_x12 : ¬ p 1 6) (_x19 : ¬ p 3 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  exact c2561 h _x13 _x12 _x24 _x19 _x20 h0
theorem c9358 (_x4 : ¬ p 0 4) (_x12 : ¬ p 1 6) (_x17 : ¬ p 2 6) (_x11 : ¬ p 1 5) (_x5 : ¬ p 0 5) : False := by
  have h0 : ¬ p 2 4 := fun t => c8810 h t
  exact c771 h _x5 _x4 h0 _x17 _x12 _x11
theorem c9359 (_x1 : ¬ p 0 1) (_x7 : ¬ p 0 7) (_x12 : ¬ p 1 6) (_x25 : ¬ p 4 7) (_x17 : ¬ p 2 6) : False := by
  have h0 : ¬ p 2 4 := fun t => c8810 h t
  exact c921 h _x7 _x1 _x12 _x17 h0 _x25
theorem c9360 (_x13 : ¬ p 1 7) (_x21 : ¬ p 3 6) (_x18 : ¬ p 2 7) (_x19 : ¬ p 3 4) (_x12 : ¬ p 1 6) : False := by
  have h0 : ¬ p 2 4 := fun t => c8810 h t
  exact c2347 h _x13 _x12 _x21 _x19 h0 _x18
theorem c9361 (_x4 : ¬ p 0 4) (_x3 : ¬ p 0 3) (_x23 : ¬ p 4 5) (_x13 : ¬ p 1 7) (_x9 : ¬ p 1 3) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  exact c1235 h _x4 _x3 _x9 _x13 h0 _x23
theorem c9362 (_x13 : ¬ p 1 7) (_x21 : ¬ p 3 6) (_x12 : ¬ p 1 6) (_x5 : ¬ p 0 5) (_x3 : ¬ p 0 3) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  exact c1403 h _x5 _x3 _x21 _x12 _x13 h0
theorem c9363 (_x21 : ¬ p 3 6) (_x5 : ¬ p 0 5) (_x24 : ¬ p 4 6) (_x3 : ¬ p 0 3) (_x25 : ¬ p 4 7) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  exact c1979 h _x5 _x3 _x21 _x24 _x25 h0
theorem c9364 (_x24 : ¬ p 4 6) (_x26 : ¬ p 5 6) (_x7 : ¬ p 0 7) (_x3 : ¬ p 0 3) (_x19 : ¬ p 3 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  exact c1969 h _x7 _x3 _x19 _x24 _x26 h0
theorem c9365 (_x5 : ¬ p 0 5) (_x13 : ¬ p 1 7) (_x19 : ¬ p 3 4) (_x3 : ¬ p 0 3) (_x10 : ¬ p 1 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  exact c1239 h _x5 _x3 _x19 _x10 _x13 h0
theorem c9366 (_x5 : ¬ p 0 5) (_x1 : ¬ p 0 1) (_x19 : ¬ p 3 4) (_x22 : ¬ p 3 7) (_x10 : ¬ p 1 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  exact c1191 h _x5 _x1 _x10 _x19 _x22 h0
theorem c9367 (_x19 : ¬ p 3 4) (_x13 : ¬ p 1 7) (_x18 : ¬ p 2 7) (_x3 : ¬ p 0 3) (_x1 : ¬ p 0 1) : False := by
  have h0 : ¬ p 2 4 := fun t => c8810 h t
  exact c279 h _x3 _x1 _x13 _x18 h0 _x19
theorem c9368 (_x22 : ¬ p 3 7) (_x13 : ¬ p 1 7) (_x19 : ¬ p 3 4) (_x1 : ¬ p 0 1) (_x2 : ¬ p 0 2) : False := by
  have h0 : ¬ p 2 4 := fun t => c8810 h t
  exact c283 h _x2 _x1 _x13 _x22 _x19 h0
theorem c9369 (_x7 : ¬ p 0 7) (_x19 : ¬ p 3 4) (_x18 : ¬ p 2 7) (_x1 : ¬ p 0 1) (_x9 : ¬ p 1 3) : False := by
  have h0 : ¬ p 2 4 := fun t => c8810 h t
  exact c257 h _x7 _x1 _x9 _x19 h0 _x18
theorem c9370 (_x13 : ¬ p 1 7) (_x9 : ¬ p 1 3) (_x2 : ¬ p 0 2) (_x7 : ¬ p 0 7) (_x19 : ¬ p 3 4) : False := by
  have h0 : ¬ p 2 4 := fun t => c8810 h t
  exact c313 h _x7 _x2 h0 _x19 _x9 _x13
theorem c9372 (_x7 : ¬ p 0 7) (_x19 : ¬ p 3 4) (_x18 : ¬ p 2 7) (_x5 : ¬ p 0 5) (_x20 : ¬ p 3 5) : False := by
  have h0 : ¬ p 2 4 := fun t => c8810 h t
  exact c1747 h _x7 _x5 _x20 _x19 h0 _x18
theorem c9373 (_x9 : ¬ p 1 3) (_x14 : ¬ p 2 3) (_x13 : ¬ p 1 7) (_x5 : ¬ p 0 5) (_x2 : ¬ p 0 2) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  exact c543 h _x5 _x2 _x14 _x9 _x13 h0
theorem c9374 (_x14 : ¬ p 2 3) (_x7 : ¬ p 0 7) (_x23 : ¬ p 4 5) (_x2 : ¬ p 0 2) (_x19 : ¬ p 3 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  exact c1633 h _x7 _x2 _x14 _x19 _x23 h0
theorem c9375 (_x5 : ¬ p 0 5) (_x19 : ¬ p 3 4) (_x14 : ¬ p 2 3) (_x25 : ¬ p 4 7) (_x2 : ¬ p 0 2) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  exact c1635 h _x5 _x2 _x14 _x19 _x25 h0
theorem c9376 (_x14 : ¬ p 2 3) (_x21 : ¬ p 3 6) (_x2 : ¬ p 0 2) (_x7 : ¬ p 0 7) (_x26 : ¬ p 5 6) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  exact c1825 h _x7 _x2 _x14 _x21 _x26 h0
theorem c9377 (_x14 : ¬ p 2 3) (_x8 : ¬ p 1 2) (_x5 : ¬ p 0 5) (_x13 : ¬ p 1 7) (_x3 : ¬ p 0 3) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  exact c575 h _x5 _x3 _x14 _x8 _x13 h0
theorem c9378 (_x1 : ¬ p 0 1) (_x8 : ¬ p 1 2) (_x22 : ¬ p 3 7) (_x5 : ¬ p 0 5) (_x14 : ¬ p 2 3) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  exact c483 h _x5 _x1 _x8 _x14 _x22 h0
theorem c9380 (_x14 : ¬ p 2 3) (_x16 : ¬ p 2 5) (_x7 : ¬ p 0 7) (_x6 : ¬ p 0 6) (_x21 : ¬ p 3 6) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  exact c1889 h _x7 _x6 _x21 _x14 _x16 h0
theorem c9381 (_x14 : ¬ p 2 3) (_x8 : ¬ p 1 2) (_x23 : ¬ p 4 5) (_x13 : ¬ p 1 7) (_x19 : ¬ p 3 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  exact c2161 h _x13 _x8 _x14 _x19 _x23 h0
theorem c9382 (_x20 : ¬ p 3 5) (_x8 : ¬ p 1 2) (_x14 : ¬ p 2 3) (_x25 : ¬ p 4 7) (_x10 : ¬ p 1 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  exact c2167 h _x10 _x8 _x14 _x20 h0 _x25
theorem c9383 (_x23 : ¬ p 4 5) (_x8 : ¬ p 1 2) (_x14 : ¬ p 2 3) (_x10 : ¬ p 1 4) (_x22 : ¬ p 3 7) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  exact c2171 h _x10 _x8 _x14 _x22 h0 _x23
theorem c9386 (_x13 : ¬ p 1 7) (_x14 : ¬ p 2 3) (_x25 : ¬ p 4 7) (_x11 : ¬ p 1 5) (_x20 : ¬ p 3 5) : False := by
  have h0 : ¬ p 2 4 := fun t => c8810 h t
  exact c2273 h _x13 _x11 _x20 _x14 h0 _x25
theorem c9388 (_x9 : ¬ p 1 3) (_x14 : ¬ p 2 3) (_x5 : ¬ p 0 5) (_x11 : ¬ p 1 5) (_x4 : ¬ p 0 4) : False := by
  have h0 : ¬ p 2 4 := fun t => c8810 h t
  exact c115 h _x5 _x4 h0 _x14 _x9 _x11
theorem c9389 (_x14 : ¬ p 2 3) (_x12 : ¬ p 1 6) (_x11 : ¬ p 1 5) (_x24 : ¬ p 4 6) (_x20 : ¬ p 3 5) : False := by
  have h0 : ¬ p 2 4 := fun t => c8810 h t
  exact c2153 h _x12 _x11 _x20 _x14 h0 _x24
theorem c9390 (_x4 : ¬ p 0 4) (_x14 : ¬ p 2 3) (_x1 : ¬ p 0 1) (_x20 : ¬ p 3 5) (_x11 : ¬ p 1 5) : False := by
  have h0 : ¬ p 2 4 := fun t => c8810 h t
  exact c41 h _x4 _x1 _x11 _x20 _x14 h0
theorem c9392 (_x21 : ¬ p 3 6) (_x2 : ¬ p 0 2) (_x17 : ¬ p 2 6) (_x20 : ¬ p 3 5) (_x7 : ¬ p 0 7) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  exact c1833 h _x7 _x2 _x17 _x21 _x20 h0
theorem c9394 (_x12 : ¬ p 1 6) (_x21 : ¬ p 3 6) (_x1 : ¬ p 0 1) (_x7 : ¬ p 0 7) (_x20 : ¬ p 3 5) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  exact c1377 h _x7 _x1 _x12 _x21 _x20 h0
theorem c9395 (_x20 : ¬ p 3 5) (_x21 : ¬ p 3 6) (_x17 : ¬ p 2 6) (_x11 : ¬ p 1 5) (_x10 : ¬ p 1 4) : False := by
  have h0 : ¬ p 2 4 := fun t => c8810 h t
  exact c2131 h _x11 _x10 h0 _x17 _x21 _x20
theorem c9396 (_x20 : ¬ p 3 5) (_x2 : ¬ p 0 2) (_x10 : ¬ p 1 4) (_x11 : ¬ p 1 5) (_x3 : ¬ p 0 3) : False := by
  have h0 : ¬ p 2 4 := fun t => c8810 h t
  exact c71 h _x3 _x2 h0 _x10 _x11 _x20
theorem c9397 (_x20 : ¬ p 3 5) (_x9 : ¬ p 1 3) (_x5 : ¬ p 0 5) (_x2 : ¬ p 0 2) (_x10 : ¬ p 1 4) : False := by
  have h0 : ¬ p 2 4 := fun t => c8810 h t
  exact c69 h _x5 _x2 h0 _x10 _x9 _x20
theorem c9398 (_x14 : ¬ p 2 3) (_x20 : ¬ p 3 5) (_x1 : ¬ p 0 1) (_x5 : ¬ p 0 5) (_x10 : ¬ p 1 4) : False := by
  have h0 : ¬ p 2 4 := fun t => c8810 h t
  exact c25 h _x5 _x1 _x10 h0 _x14 _x20
theorem c9399 (_x5 : ¬ p 0 5) (_x25 : ¬ p 4 7) (_x22 : ¬ p 3 7) (_x2 : ¬ p 0 2) (_x20 : ¬ p 3 5) : False := by
  have h0 : ¬ p 2 4 := fun t => c8810 h t
  exact c1653 h _x5 _x2 h0 _x25 _x22 _x20
theorem c9400 (_x4 : ¬ p 0 4) (_x21 : ¬ p 3 6) (_x5 : ¬ p 0 5) (_x20 : ¬ p 3 5) (_x17 : ¬ p 2 6) : False := by
  have h0 : ¬ p 2 4 := fun t => c8810 h t
  exact c1603 h _x5 _x4 h0 _x17 _x21 _x20
theorem c9401 (_x4 : ¬ p 0 4) (_x9 : ¬ p 1 3) (_x20 : ¬ p 3 5) (_x8 : ¬ p 1 2) (_x5 : ¬ p 0 5) : False := by
  have h0 : ¬ p 2 4 := fun t => c8810 h t
  exact c113 h _x5 _x4 h0 _x8 _x9 _x20
theorem c9402 (_x4 : ¬ p 0 4) (_x20 : ¬ p 3 5) (_x5 : ¬ p 0 5) (_x22 : ¬ p 3 7) (_x18 : ¬ p 2 7) : False := by
  have h0 : ¬ p 2 4 := fun t => c8810 h t
  exact c1723 h _x5 _x4 h0 _x18 _x22 _x20
theorem c9404 (_x9 : ¬ p 1 3) (_x3 : ¬ p 0 3) (_x7 : ¬ p 0 7) (_x10 : ¬ p 1 4) (_x23 : ¬ p 4 5) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  exact c1225 h _x7 _x3 _x9 _x10 _x23 h0
theorem c9405 (_x8 : ¬ p 1 2) (_x23 : ¬ p 4 5) (_x2 : ¬ p 0 2) (_x7 : ¬ p 0 7) (_x10 : ¬ p 1 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  exact c841 h _x7 _x2 _x8 _x10 _x23 h0
theorem c9406 (_x1 : ¬ p 0 1) (_x26 : ¬ p 5 6) (_x7 : ¬ p 0 7) (_x24 : ¬ p 4 6) (_x10 : ¬ p 1 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  exact c1441 h _x7 _x1 _x10 _x24 _x26 h0
theorem c9407 (_x22 : ¬ p 3 7) (_x2 : ¬ p 0 2) (_x10 : ¬ p 1 4) (_x7 : ¬ p 0 7) (_x9 : ¬ p 1 3) : False := by
  have h0 : ¬ p 2 4 := fun t => c8810 h t
  exact c309 h _x7 _x2 h0 _x10 _x9 _x22
theorem c9408 (_x9 : ¬ p 1 3) (_x8 : ¬ p 1 2) (_x3 : ¬ p 0 3) (_x25 : ¬ p 4 7) (_x7 : ¬ p 0 7) : False := by
  have h0 : ¬ p 2 4 := fun t => c8810 h t
  exact c325 h _x7 _x3 _x9 _x8 h0 _x25
theorem c9409 (_x19 : ¬ p 3 4) (_x8 : ¬ p 1 2) (_x3 : ¬ p 0 3) (_x7 : ¬ p 0 7) (_x13 : ¬ p 1 7) : False := by
  have h0 : ¬ p 2 4 := fun t => c8810 h t
  exact c343 h _x7 _x3 _x19 h0 _x8 _x13
theorem c9411 (_x22 : ¬ p 3 7) (_x4 : ¬ p 0 4) (_x9 : ¬ p 1 3) (_x8 : ¬ p 1 2) (_x7 : ¬ p 0 7) : False := by
  have h0 : ¬ p 2 4 := fun t => c8810 h t
  exact c353 h _x7 _x4 h0 _x8 _x9 _x22
theorem c9412 (_x5 : ¬ p 0 5) (_x23 : ¬ p 4 5) (_x14 : ¬ p 2 3) (_x7 : ¬ p 0 7) (_x22 : ¬ p 3 7) : False := by
  have h0 : ¬ p 2 4 := fun t => c8810 h t
  exact c1749 h _x7 _x5 _x23 h0 _x14 _x22
theorem c9413 (_x23 : ¬ p 4 5) (_x8 : ¬ p 1 2) (_x7 : ¬ p 0 7) (_x13 : ¬ p 1 7) (_x5 : ¬ p 0 5) : False := by
  have h0 : ¬ p 2 4 := fun t => c8810 h t
  exact c911 h _x7 _x5 _x23 h0 _x8 _x13
theorem c9414 (_x13 : ¬ p 1 7) (_x24 : ¬ p 4 6) (_x2 : ¬ p 0 2) (_x7 : ¬ p 0 7) (_x12 : ¬ p 1 6) : False := by
  have h0 : ¬ p 2 4 := fun t => c8810 h t
  exact c941 h _x7 _x2 h0 _x24 _x12 _x13
theorem c9415 (_x4 : ¬ p 0 4) (_x13 : ¬ p 1 7) (_x17 : ¬ p 2 6) (_x12 : ¬ p 1 6) (_x7 : ¬ p 0 7) : False := by
  have h0 : ¬ p 2 4 := fun t => c8810 h t
  exact c961 h _x7 _x4 h0 _x17 _x12 _x13
theorem c9416 (_x13 : ¬ p 1 7) (_x21 : ¬ p 3 6) (_x19 : ¬ p 3 4) (_x26 : ¬ p 5 6) (_x10 : ¬ p 1 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  exact c2521 h _x13 _x10 _x19 _x21 _x26 h0
theorem c9417 (_x5 : ¬ p 0 5) (_x13 : ¬ p 1 7) (_x11 : ¬ p 1 5) (_x2 : ¬ p 0 2) (_x25 : ¬ p 4 7) : False := by
  have h0 : ¬ p 2 4 := fun t => c8810 h t
  exact c859 h _x5 _x2 h0 _x25 _x13 _x11
theorem c9419 (_x24 : ¬ p 4 6) (_x26 : ¬ p 5 6) (_x18 : ¬ p 2 7) (_x10 : ¬ p 1 4) (_x8 : ¬ p 1 2) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  exact c2447 h _x10 _x8 _x18 h0 _x26 _x24
theorem c9422 (_x5 : ¬ p 0 5) (_x20 : ¬ p 3 5) (_x1 : ¬ p 0 1) (_x19 : ¬ p 3 4) (_x8 : ¬ p 1 2) : False := by
  have h0 : ¬ p 2 4 := fun t => c8810 h t
  exact c5 h _x5 _x1 _x8 h0 _x19 _x20
theorem c9423 (_x4 : ¬ p 0 4) (_x9 : ¬ p 1 3) (_x22 : ¬ p 3 7) (_x10 : ¬ p 1 4) (_x5 : ¬ p 0 5) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  exact c1263 h _x5 _x4 _x10 _x9 _x22 h0
theorem c9424 (_x5 : ¬ p 0 5) (_x8 : ¬ p 1 2) (_x10 : ¬ p 1 4) (_x2 : ¬ p 0 2) (_x25 : ¬ p 4 7) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  exact c843 h _x5 _x2 _x8 _x10 _x25 h0
theorem c9425 (_x5 : ¬ p 0 5) (_x9 : ¬ p 1 3) (_x10 : ¬ p 1 4) (_x3 : ¬ p 0 3) (_x25 : ¬ p 4 7) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  exact c1227 h _x5 _x3 _x9 _x10 _x25 h0
theorem c9426 (_x5 : ¬ p 0 5) (_x14 : ¬ p 2 3) (_x11 : ¬ p 1 5) (_x10 : ¬ p 1 4) (_x3 : ¬ p 0 3) : False := by
  have h0 : ¬ p 2 4 := fun t => c8810 h t
  exact c97 h _x5 _x3 _x14 h0 _x10 _x11
theorem c9427 (_x5 : ¬ p 0 5) (_x18 : ¬ p 2 7) (_x11 : ¬ p 1 5) (_x10 : ¬ p 1 4) (_x7 : ¬ p 0 7) : False := by
  have h0 : ¬ p 2 4 := fun t => c8810 h t
  exact c903 h _x7 _x5 _x11 _x10 h0 _x18
theorem c9428 (_x5 : ¬ p 0 5) (_x10 : ¬ p 1 4) (_x11 : ¬ p 1 5) (_x6 : ¬ p 0 6) (_x17 : ¬ p 2 6) : False := by
  have h0 : ¬ p 2 4 := fun t => c8810 h t
  exact c783 h _x6 _x5 _x11 _x10 h0 _x17
theorem c9429 (_x13 : ¬ p 1 7) (_x16 : ¬ p 2 5) (_x10 : ¬ p 1 4) (_x5 : ¬ p 0 5) (_x7 : ¬ p 0 7) : False := by
  have h0 : ¬ p 2 4 := fun t => c8810 h t
  exact c907 h _x7 _x5 _x16 h0 _x10 _x13
theorem c9453 (_x16 : p 2 5) (_x17 : p 2 6) (_x5 : p 0 5) (_x11 : p 1 5) (_x22 : ¬ p 3 7) (_x3 : p 0 3) (_x7 : ¬ p 0 7) (_x21 : p 3 6) (_x19 : ¬ p 3 4) : False := by
  have h0 : ¬ p 2 4 := fun t => c8810 h t
  exact c3849 h _x21 _x16 _x17 _x19 _x11 _x22 h0 _x7 _x5 _x3
theorem c9532 (_x4 : ¬ p 0 4) (_x26 : ¬ p 5 6) (_x10 : ¬ p 1 4) (_x21 : p 3 6) (_x18 : p 2 7) (_x17 : p 2 6) (_x3 : ¬ p 0 3) (_x5 : p 0 5) (_x12 : ¬ p 1 6) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  exact c5567 h _x12 _x18 h0 _x21 _x4 _x10 _x17 _x5 _x26 _x3
theorem c9541 (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  exact c5213 h h0 _x3 _x2
theorem c9562 (_x17 : p 2 6) (_x4 : p 0 4) (_x6 : ¬ p 0 6) (_x9 : ¬ p 1 3) (_x2 : p 0 2) (_x21 : ¬ p 3 6) (_x19 : ¬ p 3 4) (_x5 : ¬ p 0 5) (_x12 : p 1 6) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  exact c4635 h _x6 _x19 _x12 _x9 _x17 _x21 h0 _x5 _x4 _x2
theorem c9589 (_x22 : ¬ p 3 7) (_x17 : p 2 6) (_x3 : p 0 3) (_x4 : ¬ p 0 4) (_x11 : ¬ p 1 5) (_x24 : p 4 6) (_x8 : ¬ p 1 2) (_x18 : p 2 7) : False := by
  have h0 : ¬ p 2 4 := fun t => c8810 h t
  have h1 : ¬ p 5 7 := fun t => c7412 h t
  exact c4943 h _x8 _x11 _x17 _x22 _x24 h0 _x18 h1 _x4 _x3
theorem c9611 (_x12 : ¬ p 1 6) (_x26 : ¬ p 5 6) (_x13 : p 1 7) (_x19 : ¬ p 3 4) (_x14 : ¬ p 2 3) (_x4 : p 0 4) (_x24 : ¬ p 4 6) (_x3 : p 0 3) (_x8 : ¬ p 1 2) : False := by
  have h0 : ¬ p 2 4 := fun t => c8810 h t
  exact c6265 h _x19 h0 _x8 _x13 _x14 _x3 _x4 _x24 _x12 _x26
theorem c9614 (_x19 : ¬ p 3 4) (_x4 : ¬ p 0 4) (_x17 : ¬ p 2 6) (_x12 : ¬ p 1 6) (_x9 : ¬ p 1 3) : False := by
  have h0 : ¬ p 2 4 := fun t => c8810 h t
  exact c6422 h _x9 _x17 _x19 _x4 h0 _x12
theorem c9621 (_x26 : ¬ p 5 6) (_x19 : ¬ p 3 4) (_x4 : ¬ p 0 4) (_x16 : ¬ p 2 5) (_x21 : ¬ p 3 6) : False := by
  have h0 : ¬ p 2 4 := fun t => c8810 h t
  exact c6419 h _x16 _x21 _x19 _x4 h0 _x26
theorem c9624 (_x8 : ¬ p 1 2) (_x3 : p 0 3) (_x13 : ¬ p 1 7) (_x19 : p 3 4) (_x24 : p 4 6) (_x12 : p 1 6) (_x7 : ¬ p 0 7) (_x23 : ¬ p 4 5) : False := by
  have h0 : ¬ p 2 4 := fun t => c8810 h t
  exact c5884 h _x23 _x24 _x12 h0 _x19 _x8 _x3 _x7 _x13
theorem c9625 (_x1 : ¬ p 0 1) (_x26 : ¬ p 5 6) (_x5 : ¬ p 0 5) (_x4 : ¬ p 0 4) (_x25 : p 4 7) (_x20 : p 3 5) (_x19 : p 3 4) (_x13 : p 1 7) (_x12 : ¬ p 1 6) : False := by
  have h0 : ¬ p 2 4 := fun t => c8810 h t
  exact c6108 h h0 _x19 _x1 _x20 _x25 _x5 _x13 _x4 _x12 _x26
theorem c9627 (_x26 : ¬ p 5 6) (_x14 : ¬ p 2 3) (_x23 : ¬ p 4 5) (_x19 : ¬ p 3 4) (_x6 : ¬ p 0 6) : False := by
  have h0 : ¬ p 2 4 := fun t => c8810 h t
  exact c6444 h _x6 _x14 _x23 _x19 h0 _x26
theorem c9629 (_x24 : ¬ p 4 6) (_x26 : ¬ p 5 6) (_x5 : ¬ p 0 5) (_x18 : ¬ p 2 7) (_x2 : ¬ p 0 2) (_x20 : p 3 5) (_x3 : p 0 3) (_x12 : ¬ p 1 6) : False := by
  have h0 : ¬ p 2 4 := fun t => c8810 h t
  exact c6087 h _x5 _x18 h0 _x20 _x3 _x2 _x24 _x12 _x26
theorem c9634 (_x9 : ¬ p 1 3) (_x26 : ¬ p 5 6) (_x7 : p 0 7) (_x4 : p 0 4) (_x8 : p 1 2) (_x13 : p 1 7) (_x19 : ¬ p 3 4) (_x12 : ¬ p 1 6) (_x14 : ¬ p 2 3) : False := by
  have h0 : ¬ p 2 4 := fun t => c8810 h t
  exact c6263 h _x9 _x19 h0 _x8 _x13 _x14 _x7 _x4 _x12 _x26
theorem c9637 (_x13 : ¬ p 1 7) (_x2 : ¬ p 0 2) (_x3 : ¬ p 0 3) (_x24 : p 4 6) (_x18 : ¬ p 2 7) (_x19 : ¬ p 3 4) (_x7 : ¬ p 0 7) (_x16 : p 2 5) (_x21 : p 3 6) (_x20 : p 3 5) : False := by
  have h0 : ¬ p 2 4 := fun t => c8810 h t
  exact c7137 h _x13 _x19 _x18 h0 _x2 _x3 _x20 _x7 _x16 _x21 _x24
theorem c9642 (_x1 : ¬ p 0 1) (_x18 : p 2 7) (_x23 : p 4 5) (_x10 : ¬ p 1 4) (_x4 : ¬ p 0 4) (_x13 : ¬ p 1 7) (_x17 : ¬ p 2 6) (_x14 : p 2 3) (_x6 : ¬ p 0 6) (_x21 : p 3 6) : False := by
  have h0 : ¬ p 2 4 := fun t => c8810 h t
  exact c7437 h _x13 _x21 h0 _x23 _x10 _x1 _x4 _x17 _x14 _x6 _x18
theorem c9643 (_x1 : ¬ p 0 1) (_x26 : ¬ p 5 6) (_x21 : p 3 6) (_x10 : ¬ p 1 4) (_x24 : p 4 6) (_x6 : ¬ p 0 6) (_x20 : p 3 5) (_x18 : p 2 7) : False := by
  have h0 : ¬ p 2 4 := fun t => c8810 h t
  exact c7440 h _x1 _x26 _x21 h0 _x10 _x24 _x6 _x20 _x18
theorem c9649 (_x9 : p 1 3) (_x21 : ¬ p 3 6) (_x4 : ¬ p 0 4) (_x18 : p 2 7) (_x7 : p 0 7) (_x16 : p 2 5) (_x10 : ¬ p 1 4) (_x5 : p 0 5) (_x11 : p 1 5) (_x17 : ¬ p 2 6) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 1 2 := fun t => c594 h _x7 _x5 _x16 t _x9 _x22
  have h1 : ¬ p 0 3 := fun t => c570 h _x7 t _x9 _x11 _x16 _x18
  exact c227 h _x4 h1 _x21 _x17 h0 _x10
theorem c9650 (_x21 : ¬ p 3 6) (_x4 : ¬ p 0 4) (_x18 : p 2 7) (_x7 : p 0 7) (_x16 : p 2 5) (_x10 : ¬ p 1 4) (_x5 : p 0 5) (_x6 : ¬ p 0 6) (_x11 : p 1 5) (_x17 : ¬ p 2 6) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 1 3 := fun t => c9649 h t _x21 _x4 _x18 _x7 _x16 _x10 _x5 _x11 _x17 _x22
  have h1 : p 0 3 := Classical.byContradiction (fun t => c9103 h h0 t _x10 _x17 _x6)
  have h2 : p 0 2 := Classical.byContradiction (fun t => c9221 h h0 t _x10 _x21 _x6)
  exact c9541 h h1 h2
theorem c9651 (_x9 : ¬ p 1 3) (_x4 : ¬ p 0 4) (_x13 : p 1 7) (_x18 : p 2 7) (_x10 : ¬ p 1 4) (_x5 : p 0 5) (_x6 : ¬ p 0 6) (_x11 : p 1 5) (_x17 : ¬ p 2 6) : False := by
  have h0 : p 0 3 := Classical.byContradiction (fun t => c9103 h _x9 t _x10 _x17 _x6)
  have h1 : p 2 3 := Classical.byContradiction (fun t => c231 h _x6 _x4 _x10 _x9 t _x17)
  exact c580 h _x5 h0 h1 _x18 _x13 _x11
theorem c9652 (_x23 : ¬ p 4 5) (_x12 : ¬ p 1 6) (_x25 : ¬ p 4 7) (_x6 : ¬ p 0 6) (_x17 : ¬ p 2 6) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 1 4 := fun t => c8888 h t _x25 _x6 _x17 _x19 _x22
  have h1 : p 2 5 := Classical.byContradiction (fun t => c8977 h _x12 t _x17 h0 _x25)
  have h2 : p 0 5 := Classical.byContradiction (fun t => c9258 h t _x25 _x6 _x17)
  have h3 : p 1 5 := Classical.byContradiction (fun t => c8885 h t _x17 _x22 _x19)
  have h4 : p 0 7 := Classical.byContradiction (fun t => c9350 h _x23 t _x6 h0 _x12)
  have h5 : p 2 7 := Classical.byContradiction (fun t => c9347 h t _x23 _x17 _x12 h0)
  have h6 : p 1 7 := Classical.byContradiction (fun t => c8964 h t _x23 _x17 _x12)
  have h7 : ¬ p 0 4 := fun t => c1732 h h2 t _x19 _x22 h5 h1
  have h8 : p 3 6 := Classical.byContradiction (fun t => c9650 h t h7 h5 h4 h1 h0 h2 _x6 h3 _x17 _x22)
  have h9 : p 1 3 := Classical.byContradiction (fun t => c9651 h t h7 h6 h5 h0 h2 _x6 h3 _x17)
  have h10 : ¬ p 1 2 := fun t => c594 h h4 h2 h1 t h9 _x22
  have h11 : ¬ p 5 6 := fun t => c2390 h h6 h9 h8 t h1 h5
  exact c8959 h h11 h10 _x25 h0 _x17
theorem c9653 (_x12 : ¬ p 1 6) (_x25 : ¬ p 4 7) (_x6 : ¬ p 0 6) (_x17 : ¬ p 2 6) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 1 4 := fun t => c8888 h t _x25 _x6 _x17 _x19 _x22
  have h1 : p 0 5 := Classical.byContradiction (fun t => c9258 h t _x25 _x6 _x17)
  have h2 : p 1 5 := Classical.byContradiction (fun t => c8885 h t _x17 _x22 _x19)
  have h3 : p 2 5 := Classical.byContradiction (fun t => c8977 h _x12 t _x17 h0 _x25)
  have h4 : p 4 5 := Classical.byContradiction (fun t => c9652 h t _x12 _x25 _x6 _x17 _x19 _x22)
  have h5 : p 0 7 := Classical.byContradiction (fun t => c8889 h t h4 _x25 _x6 _x17 _x19 _x22)
  have h6 : ¬ p 0 2 := fun t => c1662 h h5 t h3 h4 _x19 _x22
  have h7 : p 5 6 := Classical.byContradiction (fun t => c9054 h t h6 _x25 _x6)
  have h8 : p 1 7 := Classical.byContradiction (fun t => c9288 h t h6 _x12 _x6 _x25)
  have h9 : ¬ p 4 6 := fun t => c2024 h h5 h1 h7 t _x19 _x22
  have h10 : ¬ p 0 3 := fun t => c1242 h h5 t _x19 h4 h2 h8
  have h11 : ¬ p 1 3 := fun t => c1296 h h5 h1 h4 _x19 t h8
  have h12 : ¬ p 1 2 := fun t => c2190 h h8 t h3 h4 _x19 _x22
  exact c9282 h h9 h11 h10 h12 _x6
theorem c9654 (_x25 : ¬ p 4 7) (_x6 : ¬ p 0 6) (_x17 : ¬ p 2 6) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : p 1 5 := Classical.byContradiction (fun t => c8885 h t _x17 _x22 _x19)
  have h1 : p 0 5 := Classical.byContradiction (fun t => c9258 h t _x25 _x6 _x17)
  have h2 : p 1 6 := Classical.byContradiction (fun t => c9653 h t _x25 _x6 _x17 _x19 _x22)
  have h3 : ¬ p 4 5 := fun t => c8890 h t h2 _x25 _x6 _x17 _x19 _x22
  have h4 : ¬ p 3 5 := fun t => c8893 h h2 t _x25 _x6 _x17 _x19 _x22
  have h5 : p 0 7 := Classical.byContradiction (fun t => c8949 h t h3 _x17 _x6)
  have h6 : p 3 6 := Classical.byContradiction (fun t => c8936 h t h4 _x25 _x17)
  exact c1414 h h5 h1 h0 h2 h6 _x22
theorem c9655 (_x23 : ¬ p 4 5) (_x5 : p 0 5) (_x6 : ¬ p 0 6) (_x17 : ¬ p 2 6) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : p 4 7 := Classical.byContradiction (fun t => c9654 h t _x6 _x17 _x19 _x22)
  have h1 : p 1 5 := Classical.byContradiction (fun t => c8885 h t _x17 _x22 _x19)
  have h2 : p 0 7 := Classical.byContradiction (fun t => c8949 h t _x23 _x17 _x6)
  have h3 : ¬ p 1 4 := fun t => c1288 h h2 _x5 h1 t _x19 _x22
  have h4 : ¬ p 1 3 := fun t => c1286 h h2 _x5 h1 t _x19 h0
  have h5 : p 0 3 := Classical.byContradiction (fun t => c9103 h h4 t h3 _x17 _x6)
  have h6 : ¬ p 0 2 := fun t => c5541 h h5 t
  have h7 : ¬ p 1 7 := fun t => c1244 h _x5 h5 _x19 h0 t h1
  have h8 : p 3 6 := Classical.byContradiction (fun t => c9221 h h4 h6 h3 t _x6)
  have h9 : p 1 6 := Classical.byContradiction (fun t => c8964 h h7 _x23 _x17 t)
  exact c1414 h h2 _x5 h1 h9 h8 _x22
theorem c9656 (_x7 : p 0 7) (_x21 : ¬ p 3 6) (_x5 : p 0 5) (_x6 : ¬ p 0 6) (_x17 : ¬ p 2 6) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : p 4 5 := Classical.byContradiction (fun t => c9655 h t _x5 _x6 _x17 _x19 _x22)
  have h1 : p 4 7 := Classical.byContradiction (fun t => c9654 h t _x6 _x17 _x19 _x22)
  have h2 : p 1 5 := Classical.byContradiction (fun t => c8885 h t _x17 _x22 _x19)
  have h3 : ¬ p 1 4 := fun t => c1288 h _x7 _x5 h2 t _x19 _x22
  have h4 : ¬ p 0 1 := fun t => c1206 h _x7 t h2 h0 _x19 _x22
  have h5 : ¬ p 1 3 := fun t => c1286 h _x7 _x5 h2 t _x19 h1
  have h6 : p 0 3 := Classical.byContradiction (fun t => c9343 h h4 t _x21 h3 _x17)
  have h7 : p 0 2 := Classical.byContradiction (fun t => c9221 h h5 t h3 _x21 _x6)
  exact c9541 h h6 h7
theorem c9657 (_x13 : p 1 7) (_x7 : ¬ p 0 7) (_x12 : p 1 6) (_x23 : p 4 5) (_x5 : p 0 5) (_x17 : ¬ p 2 6) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : p 1 5 := Classical.byContradiction (fun t => c8885 h t _x17 _x22 _x19)
  have h1 : ¬ p 0 4 := fun t => c1276 h _x5 t _x19 _x22 _x13 h0
  have h2 : ¬ p 5 6 := fun t => c2568 h _x13 _x12 t _x23 _x19 _x22
  exact c8954 h h1 h2 _x17 _x7
theorem c9658 (_x12 : p 1 6) (_x5 : p 0 5) (_x6 : ¬ p 0 6) (_x17 : ¬ p 2 6) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : p 4 5 := Classical.byContradiction (fun t => c9655 h t _x5 _x6 _x17 _x19 _x22)
  have h1 : p 4 7 := Classical.byContradiction (fun t => c9654 h t _x6 _x17 _x19 _x22)
  have h2 : p 1 5 := Classical.byContradiction (fun t => c8885 h t _x17 _x22 _x19)
  have h3 : ¬ p 3 6 := fun t => c2548 h _x12 h2 h0 h1 _x22 t
  have h4 : ¬ p 0 7 := fun t => c9656 h t h3 _x5 _x6 _x17 _x19 _x22
  have h5 : ¬ p 1 7 := fun t => c9657 h t h4 _x12 h0 _x5 _x17 _x19 _x22
  have h6 : p 1 4 := Classical.byContradiction (fun t => c9297 h h5 h4 t _x17 _x6)
  have h7 : ¬ p 0 3 := fun t => c1258 h _x5 t _x22 h1 h6 h2
  have h8 : p 2 5 := Classical.byContradiction (fun t => c8953 h t h3 _x17 h7 h4)
  have h9 : p 1 2 := Classical.byContradiction (fun t => c655 h h4 h7 h3 _x17 t h5)
  have h10 : ¬ p 2 3 := fun t => c2268 h h2 h6 h1 _x22 t h8
  have h11 : ¬ p 3 5 := fun t => c2188 h h6 h9 h8 t _x22 h1
  exact c8948 h h10 h11 _x6 h4 _x17
theorem c9659 (_x10 : p 1 4) (_x21 : ¬ p 3 6) (_x7 : ¬ p 0 7) (_x5 : p 0 5) (_x6 : ¬ p 0 6) (_x17 : ¬ p 2 6) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 1 6 := fun t => c9658 h t _x5 _x6 _x17 _x19 _x22
  have h1 : p 4 7 := Classical.byContradiction (fun t => c9654 h t _x6 _x17 _x19 _x22)
  have h2 : p 1 5 := Classical.byContradiction (fun t => c8885 h t _x17 _x22 _x19)
  have h3 : ¬ p 0 3 := fun t => c1258 h _x5 t _x22 h1 _x10 h2
  have h4 : p 2 5 := Classical.byContradiction (fun t => c8953 h t _x21 _x17 h3 _x7)
  have h5 : ¬ p 2 3 := fun t => c2268 h h2 _x10 h1 _x22 t h4
  have h6 : ¬ p 2 7 := fun t => c2260 h h2 _x10 _x19 _x22 t h4
  have h7 : p 3 5 := Classical.byContradiction (fun t => c8948 h h5 t _x6 _x7 _x17)
  have h8 : p 0 1 := Classical.byContradiction (fun t => c613 h _x7 t h0 _x21 h5 h6)
  exact c1198 h _x5 h8 _x10 h1 _x22 h7
theorem c9660 (_x21 : ¬ p 3 6) (_x7 : ¬ p 0 7) (_x5 : p 0 5) (_x6 : ¬ p 0 6) (_x17 : ¬ p 2 6) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 1 6 := fun t => c9658 h t _x5 _x6 _x17 _x19 _x22
  have h1 : p 4 5 := Classical.byContradiction (fun t => c9655 h t _x5 _x6 _x17 _x19 _x22)
  have h2 : p 1 5 := Classical.byContradiction (fun t => c8885 h t _x17 _x22 _x19)
  have h3 : ¬ p 1 4 := fun t => c9659 h t _x21 _x7 _x5 _x6 _x17 _x19 _x22
  have h4 : p 1 7 := Classical.byContradiction (fun t => c9297 h t _x7 h3 _x17 _x6)
  have h5 : p 2 7 := Classical.byContradiction (fun t => c9286 h t _x7 h3 h0 _x6)
  have h6 : ¬ p 0 4 := fun t => c1276 h _x5 t _x19 _x22 h4 h2
  have h7 : ¬ p 0 2 := fun t => c1670 h _x5 t h5 _x22 _x19 h1
  have h8 : ¬ p 2 3 := fun t => c2280 h h4 h2 h1 _x19 t h5
  exact c187 h h6 h7 h8 _x21 h0 h3
theorem c9661 (_x13 : p 1 7) (_x21 : p 3 6) (_x7 : ¬ p 0 7) (_x5 : p 0 5) (_x25 : p 4 7) (_x17 : ¬ p 2 6) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : p 1 5 := Classical.byContradiction (fun t => c8885 h t _x17 _x22 _x19)
  have h1 : ¬ p 0 4 := fun t => c1276 h _x5 t _x19 _x22 _x13 h0
  have h2 : ¬ p 5 6 := fun t => c2550 h _x13 h0 t _x21 _x19 _x25
  exact c8954 h h1 h2 _x17 _x7
theorem c9662 (_x7 : ¬ p 0 7) (_x5 : p 0 5) (_x6 : ¬ p 0 6) (_x17 : ¬ p 2 6) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 1 6 := fun t => c9658 h t _x5 _x6 _x17 _x19 _x22
  have h1 : p 4 7 := Classical.byContradiction (fun t => c9654 h t _x6 _x17 _x19 _x22)
  have h2 : p 1 5 := Classical.byContradiction (fun t => c8885 h t _x17 _x22 _x19)
  have h3 : p 3 6 := Classical.byContradiction (fun t => c9660 h t _x7 _x5 _x6 _x17 _x19 _x22)
  have h4 : ¬ p 1 7 := fun t => c9661 h t h3 _x7 _x5 h1 _x17 _x19 _x22
  have h5 : p 1 4 := Classical.byContradiction (fun t => c9297 h h4 _x7 t _x17 _x6)
  have h6 : p 0 4 := Classical.byContradiction (fun t => c9415 h t h4 _x17 h0 _x7)
  have h7 : ¬ p 0 3 := fun t => c1258 h _x5 t _x22 h1 h5 h2
  have h8 : ¬ p 5 6 := fun t => c2538 h h2 h5 h1 _x22 h3 t
  have h9 : ¬ p 1 3 := fun t => c1284 h _x5 h6 h1 _x22 t h2
  exact c9351 h h8 h9 h7 h0 _x7
theorem c9663 (_x5 : p 0 5) (_x6 : ¬ p 0 6) (_x17 : ¬ p 2 6) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : p 4 7 := Classical.byContradiction (fun t => c9654 h t _x6 _x17 _x19 _x22)
  have h1 : p 1 5 := Classical.byContradiction (fun t => c8885 h t _x17 _x22 _x19)
  have h2 : p 0 7 := Classical.byContradiction (fun t => c9662 h t _x5 _x6 _x17 _x19 _x22)
  have h3 : ¬ p 1 4 := fun t => c1288 h h2 _x5 h1 t _x19 _x22
  have h4 : ¬ p 1 3 := fun t => c1286 h h2 _x5 h1 t _x19 h0
  have h5 : p 3 6 := Classical.byContradiction (fun t => c9656 h h2 t _x5 _x6 _x17 _x19 _x22)
  have h6 : p 0 3 := Classical.byContradiction (fun t => c9103 h h4 t h3 _x17 _x6)
  have h7 : ¬ p 5 6 := fun t => c2022 h h2 _x5 t h5 _x19 h0
  have h8 : ¬ p 1 7 := fun t => c1244 h _x5 h6 _x19 h0 t h1
  exact c8967 h h7 h8 _x17 h3
theorem c9664 (_x13 : ¬ p 1 7) (_x10 : ¬ p 1 4) (_x21 : p 3 6) (_x7 : p 0 7) (_x5 : ¬ p 0 5) (_x25 : p 4 7) (_x6 : ¬ p 0 6) (_x17 : ¬ p 2 6) (_x22 : p 3 7) : False := by
  have h0 : p 1 2 := Classical.byContradiction (fun t => c8970 h _x13 t _x5 _x17 _x6)
  have h1 : p 4 6 := Classical.byContradiction (fun t => c9275 h _x13 t _x6 _x5 _x10)
  have h2 : p 0 2 := Classical.byContradiction (fun t => c9044 h _x13 t _x5 _x10)
  have h3 : ¬ p 2 3 := fun t => c1754 h _x7 h2 t _x21 h1 _x25
  have h4 : ¬ p 0 3 := fun t => c5541 h t h2
  have h5 : ¬ p 1 6 := fun t => c626 h _x7 h2 h0 t _x21 _x22
  exact c9114 h h3 h4 _x6 _x10 h5
theorem c9665 (_x10 : ¬ p 1 4) (_x21 : p 3 6) (_x7 : p 0 7) (_x6 : ¬ p 0 6) (_x17 : ¬ p 2 6) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 0 5 := fun t => c9663 h t _x6 _x17 _x19 _x22
  have h1 : p 4 7 := Classical.byContradiction (fun t => c9654 h t _x6 _x17 _x19 _x22)
  have h2 : p 1 5 := Classical.byContradiction (fun t => c8885 h t _x17 _x22 _x19)
  have h3 : p 1 7 := Classical.byContradiction (fun t => c9664 h t _x10 _x21 _x7 h0 h1 _x6 _x17 _x22)
  have h4 : ¬ p 5 6 := fun t => c2550 h h3 h2 t _x21 _x19 h1
  have h5 : p 0 1 := Classical.byContradiction (fun t => c8960 h h4 h0 t _x17 _x10)
  have h6 : ¬ p 3 5 := fun t => c1202 h _x7 h5 h2 t _x19 h1
  have h7 : ¬ p 4 5 := fun t => c1206 h _x7 h5 h2 t _x19 _x22
  have h8 : ¬ p 1 6 := fun t => c1306 h _x7 h5 t _x21 _x19 h1
  have h9 : p 0 3 := Classical.byContradiction (fun t => c9113 h h6 h7 _x6 _x17 t)
  have h10 : p 0 2 := Classical.byContradiction (fun t => c749 h h0 t _x17 h8 _x10 h7)
  exact c9541 h h9 h10
theorem c9666 (_x3 : p 0 3) (_x13 : p 1 7) (_x10 : p 1 4) (_x21 : p 3 6) (_x7 : p 0 7) (_x5 : ¬ p 0 5) (_x25 : p 4 7) (_x6 : ¬ p 0 6) (_x11 : p 1 5) (_x19 : p 3 4) : False := by
  have h0 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h1 : ¬ p 4 5 := fun t => c1242 h _x7 _x3 _x19 t _x11 _x13
  have h2 : ¬ p 3 5 := fun t => c1246 h _x7 _x3 t _x11 _x10 _x25
  have h3 : ¬ p 1 6 := fun t => c1330 h _x7 _x3 _x21 t _x10 _x25
  have h4 : ¬ p 4 6 := fun t => c1334 h _x7 _x3 _x21 t _x10 _x13
  have h5 : p 1 2 := Classical.byContradiction (fun t => c9295 h h1 t h3 _x6 _x5)
  have h6 : p 2 3 := Classical.byContradiction (fun t => c1517 h _x6 h0 t h2 h1 h4)
  exact c334 h _x7 _x3 h6 h5 _x10 _x25
theorem c9667 (_x23 : ¬ p 4 5) (_x12 : ¬ p 1 6) (_x3 : ¬ p 0 3) (_x7 : p 0 7) (_x5 : ¬ p 0 5) (_x25 : p 4 7) (_x6 : ¬ p 0 6) (_x11 : p 1 5) (_x17 : ¬ p 2 6) (_x19 : p 3 4) : False := by
  have h0 : p 0 1 := Classical.byContradiction (fun t => c9241 h _x23 t _x5 _x12 _x17)
  have h1 : p 3 5 := Classical.byContradiction (fun t => c9113 h t _x23 _x6 _x17 _x3)
  exact c1202 h _x7 h0 _x11 h1 _x19 _x25
theorem c9668 (_x12 : ¬ p 1 6) (_x13 : p 1 7) (_x21 : p 3 6) (_x7 : p 0 7) (_x6 : ¬ p 0 6) (_x17 : ¬ p 2 6) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : p 1 5 := Classical.byContradiction (fun t => c8885 h t _x17 _x22 _x19)
  have h1 : p 4 7 := Classical.byContradiction (fun t => c9654 h t _x6 _x17 _x19 _x22)
  have h2 : ¬ p 0 5 := fun t => c9663 h t _x6 _x17 _x19 _x22
  have h3 : p 1 4 := Classical.byContradiction (fun t => c9665 h t _x21 _x7 _x6 _x17 _x19 _x22)
  have h4 : ¬ p 0 3 := fun t => c9666 h t _x13 h3 _x21 _x7 h2 h1 _x6 h0 _x19
  have h5 : p 4 5 := Classical.byContradiction (fun t => c9667 h t _x12 h4 _x7 h2 h1 _x6 h0 _x17 _x19)
  have h6 : ¬ p 0 1 := fun t => c1206 h _x7 t h0 h5 _x19 _x22
  have h7 : ¬ p 4 6 := fun t => c2546 h _x13 h0 h5 t _x21 _x22
  have h8 : p 2 7 := Classical.byContradiction (fun t => c8946 h h6 t _x12 h2 _x17)
  have h9 : p 2 5 := Classical.byContradiction (fun t => c9028 h h6 _x12 h7 h2 t)
  exact c2260 h h0 h3 _x19 _x22 h8 h9
theorem c9669 (_x13 : p 1 7) (_x21 : p 3 6) (_x7 : p 0 7) (_x6 : ¬ p 0 6) (_x17 : ¬ p 2 6) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : p 1 5 := Classical.byContradiction (fun t => c8885 h t _x17 _x22 _x19)
  have h1 : p 4 7 := Classical.byContradiction (fun t => c9654 h t _x6 _x17 _x19 _x22)
  have h2 : p 1 4 := Classical.byContradiction (fun t => c9665 h t _x21 _x7 _x6 _x17 _x19 _x22)
  have h3 : ¬ p 5 6 := fun t => c2538 h h0 h2 h1 _x22 _x21 t
  have h4 : ¬ p 0 5 := fun t => c9663 h t _x6 _x17 _x19 _x22
  have h5 : ¬ p 0 3 := fun t => c9666 h t _x13 h2 _x21 _x7 h4 h1 _x6 h0 _x19
  have h6 : p 1 6 := Classical.byContradiction (fun t => c9668 h t _x13 _x21 _x7 _x6 _x17 _x19 _x22)
  have h7 : ¬ p 4 5 := fun t => c2548 h h6 h0 t h1 _x22 _x21
  have h8 : ¬ p 0 4 := fun t => c1342 h _x7 t h2 h6 _x21 _x22
  have h9 : p 2 3 := Classical.byContradiction (fun t => c9071 h h3 t h5 h7 _x6)
  have h10 : p 3 5 := Classical.byContradiction (fun t => c9113 h t h7 _x6 _x17 h5)
  have h11 : p 2 7 := Classical.byContradiction (fun t => c9151 h h8 t _x17 _x6 h7)
  exact c2266 h h0 h2 h1 h11 h9 h10
theorem c9670 (_x21 : p 3 6) (_x7 : p 0 7) (_x6 : ¬ p 0 6) (_x17 : ¬ p 2 6) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 0 5 := fun t => c9663 h t _x6 _x17 _x19 _x22
  have h1 : p 4 7 := Classical.byContradiction (fun t => c9654 h t _x6 _x17 _x19 _x22)
  have h2 : p 1 5 := Classical.byContradiction (fun t => c8885 h t _x17 _x22 _x19)
  have h3 : p 1 4 := Classical.byContradiction (fun t => c9665 h t _x21 _x7 _x6 _x17 _x19 _x22)
  have h4 : ¬ p 5 6 := fun t => c2538 h h2 h3 h1 _x22 _x21 t
  have h5 : ¬ p 1 7 := fun t => c9669 h t _x21 _x7 _x6 _x17 _x19 _x22
  have h6 : p 1 2 := Classical.byContradiction (fun t => c8970 h h5 t h0 _x17 _x6)
  have h7 : ¬ p 0 2 := fun t => c294 h _x7 t h6 h3 _x19 _x22
  have h8 : p 1 6 := Classical.byContradiction (fun t => c8940 h h5 t _x17 h7 h0)
  have h9 : p 0 1 := Classical.byContradiction (fun t => c8971 h h5 t _x17 h7 h4)
  exact c1306 h _x7 h9 h8 _x21 _x19 h1
theorem c9671 (_x1 : p 0 1) (_x2 : ¬ p 0 2) (_x21 : ¬ p 3 6) (_x7 : p 0 7) (_x25 : p 4 7) (_x6 : ¬ p 0 6) (_x11 : p 1 5) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 3 5 := fun t => c1202 h _x7 _x1 _x11 t _x19 _x25
  have h1 : ¬ p 4 5 := fun t => c1206 h _x7 _x1 _x11 t _x19 _x22
  exact c9233 h h0 h1 _x21 _x2 _x6
theorem c9672 (_x13 : ¬ p 1 7) (_x10 : p 1 4) (_x7 : p 0 7) (_x6 : ¬ p 0 6) (_x17 : ¬ p 2 6) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 3 6 := fun t => c9670 h t _x7 _x6 _x17 _x19 _x22
  have h1 : ¬ p 0 5 := fun t => c9663 h t _x6 _x17 _x19 _x22
  have h2 : p 4 7 := Classical.byContradiction (fun t => c9654 h t _x6 _x17 _x19 _x22)
  have h3 : p 1 5 := Classical.byContradiction (fun t => c8885 h t _x17 _x22 _x19)
  have h4 : p 1 2 := Classical.byContradiction (fun t => c8970 h _x13 t h1 _x17 _x6)
  have h5 : ¬ p 0 2 := fun t => c294 h _x7 t h4 _x10 _x19 _x22
  have h6 : p 1 6 := Classical.byContradiction (fun t => c8940 h _x13 t _x17 h5 h1)
  have h7 : ¬ p 0 1 := fun t => c9671 h t h5 h0 _x7 h2 _x6 h3 _x19 _x22
  have h8 : p 3 5 := Classical.byContradiction (fun t => c9276 h _x13 h0 t _x6 h7)
  have h9 : p 5 6 := Classical.byContradiction (fun t => c8971 h _x13 h7 _x17 h5 t)
  exact c2536 h h6 _x10 h2 _x22 h8 h9
theorem c9673 (_x24 : ¬ p 4 6) (_x10 : p 1 4) (_x21 : ¬ p 3 6) (_x7 : p 0 7) (_x5 : ¬ p 0 5) (_x25 : p 4 7) (_x6 : ¬ p 0 6) (_x11 : p 1 5) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : p 2 7 := Classical.byContradiction (fun t => c9096 h _x24 t _x6 _x5)
  have h1 : ¬ p 2 5 := fun t => c2260 h _x11 _x10 _x19 _x22 h0 t
  have h2 : p 0 3 := Classical.byContradiction (fun t => c9027 h h1 _x24 _x5 _x21 t)
  have h3 : ¬ p 0 2 := fun t => c5541 h h2 t
  have h4 : ¬ p 3 5 := fun t => c1246 h _x7 h2 t _x11 _x10 _x25
  exact c9234 h _x24 _x21 h4 h3 _x5
theorem c9674 (_x20 : ¬ p 3 5) (_x1 : ¬ p 0 1) (_x2 : ¬ p 0 2) (_x21 : ¬ p 3 6) (_x6 : ¬ p 0 6) (_x17 : ¬ p 2 6) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 0 5 := fun t => c9663 h t _x6 _x17 _x19 _x22
  have h1 : p 1 5 := Classical.byContradiction (fun t => c8885 h t _x17 _x22 _x19)
  have h2 : p 4 5 := Classical.byContradiction (fun t => c9233 h _x20 t _x21 _x2 _x6)
  have h3 : p 1 2 := Classical.byContradiction (fun t => c369 h h0 _x1 t _x17 _x21 _x20)
  have h4 : p 2 7 := Classical.byContradiction (fun t => c9009 h t _x21 _x20 _x6 _x2)
  exact c2198 h h1 h3 h4 _x22 _x19 h2
theorem c9675 (_x2 : ¬ p 0 2) (_x10 : p 1 4) (_x7 : p 0 7) (_x6 : ¬ p 0 6) (_x17 : ¬ p 2 6) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : p 1 5 := Classical.byContradiction (fun t => c8885 h t _x17 _x22 _x19)
  have h1 : p 1 7 := Classical.byContradiction (fun t => c9672 h t _x10 _x7 _x6 _x17 _x19 _x22)
  have h2 : p 4 7 := Classical.byContradiction (fun t => c9654 h t _x6 _x17 _x19 _x22)
  have h3 : ¬ p 0 5 := fun t => c9663 h t _x6 _x17 _x19 _x22
  have h4 : ¬ p 3 6 := fun t => c9670 h t _x7 _x6 _x17 _x19 _x22
  have h5 : p 4 6 := Classical.byContradiction (fun t => c9673 h t _x10 h4 _x7 h3 h2 _x6 h0 _x19 _x22)
  have h6 : ¬ p 5 6 := fun t => c2552 h h1 h0 t h5 _x19 _x22
  have h7 : ¬ p 0 1 := fun t => c9671 h t _x2 h4 _x7 h2 _x6 h0 _x19 _x22
  have h8 : p 3 5 := Classical.byContradiction (fun t => c9674 h t h7 _x2 h4 _x6 _x17 _x19 _x22)
  have h9 : ¬ p 1 6 := fun t => c2544 h t h0 h8 _x22 h2 h5
  have h10 : ¬ p 0 4 := fun t => c1274 h _x7 t _x19 h8 h0 h1
  exact c9625 h h7 h6 h3 h10 h2 h8 _x19 h1 h9
theorem c9676 (_x10 : p 1 4) (_x7 : p 0 7) (_x6 : ¬ p 0 6) (_x17 : ¬ p 2 6) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 3 6 := fun t => c9670 h t _x7 _x6 _x17 _x19 _x22
  have h1 : ¬ p 0 5 := fun t => c9663 h t _x6 _x17 _x19 _x22
  have h2 : p 4 7 := Classical.byContradiction (fun t => c9654 h t _x6 _x17 _x19 _x22)
  have h3 : p 1 5 := Classical.byContradiction (fun t => c8885 h t _x17 _x22 _x19)
  have h4 : p 1 7 := Classical.byContradiction (fun t => c9672 h t _x10 _x7 _x6 _x17 _x19 _x22)
  have h5 : p 4 6 := Classical.byContradiction (fun t => c9673 h t _x10 h0 _x7 h1 h2 _x6 h3 _x19 _x22)
  have h6 : ¬ p 5 6 := fun t => c2552 h h4 h3 t h5 _x19 _x22
  have h7 : p 0 2 := Classical.byContradiction (fun t => c9675 h t _x10 _x7 _x6 _x17 _x19 _x22)
  have h8 : ¬ p 0 3 := fun t => c5541 h t h7
  have h9 : ¬ p 1 2 := fun t => c294 h _x7 h7 t _x10 _x19 _x22
  have h10 : ¬ p 1 3 := fun t => c5619 h h2 _x22 t h6 h7
  have h11 : ¬ p 2 5 := fun t => c862 h _x7 h7 t h3 _x10 h2
  exact c445 h _x6 h8 h10 h9 h11 h6
theorem c9677 (_x3 : ¬ p 0 3) (_x10 : ¬ p 1 4) (_x21 : ¬ p 3 6) (_x7 : p 0 7) (_x5 : ¬ p 0 5) (_x17 : ¬ p 2 6) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : p 1 5 := Classical.byContradiction (fun t => c8885 h t _x17 _x22 _x19)
  have h1 : p 0 1 := Classical.byContradiction (fun t => c9343 h t _x3 _x21 _x10 _x17)
  have h2 : p 4 5 := Classical.byContradiction (fun t => c9228 h t _x5 _x3 _x21 _x17)
  exact c1206 h _x7 h1 h0 h2 _x19 _x22
theorem c9678 (_x7 : p 0 7) (_x6 : ¬ p 0 6) (_x17 : ¬ p 2 6) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 0 5 := fun t => c9663 h t _x6 _x17 _x19 _x22
  have h1 : p 4 7 := Classical.byContradiction (fun t => c9654 h t _x6 _x17 _x19 _x22)
  have h2 : p 1 5 := Classical.byContradiction (fun t => c8885 h t _x17 _x22 _x19)
  have h3 : ¬ p 3 6 := fun t => c9670 h t _x7 _x6 _x17 _x19 _x22
  have h4 : ¬ p 1 4 := fun t => c9676 h t _x7 _x6 _x17 _x19 _x22
  have h5 : p 0 3 := Classical.byContradiction (fun t => c9677 h t h4 h3 _x7 h0 _x17 _x19 _x22)
  have h6 : ¬ p 0 2 := fun t => c5541 h h5 t
  have h7 : p 1 7 := Classical.byContradiction (fun t => c9044 h t h6 h0 h4)
  have h8 : ¬ p 0 1 := fun t => c9671 h t h6 h3 _x7 h1 _x6 h2 _x19 _x22
  have h9 : ¬ p 4 5 := fun t => c1242 h _x7 h5 _x19 t h2 h7
  have h10 : p 2 5 := Classical.byContradiction (fun t => c689 h _x6 h8 h4 h9 t _x17)
  have h11 : p 2 3 := Classical.byContradiction (fun t => c9224 h t h8 h3 h4 _x6)
  exact c2270 h h7 h2 h10 h11 _x19 h1
theorem c9679 (_x1 : ¬ p 0 1) (_x13 : p 1 7) (_x10 : ¬ p 1 4) (_x21 : ¬ p 3 6) (_x7 : ¬ p 0 7) (_x25 : p 4 7) (_x6 : ¬ p 0 6) (_x11 : p 1 5) (_x19 : p 3 4) : False := by
  have h0 : p 2 5 := Classical.byContradiction (fun t => c9176 h t _x1 _x7 _x10)
  have h1 : p 2 3 := Classical.byContradiction (fun t => c9224 h t _x1 _x21 _x10 _x6)
  exact c2270 h _x13 _x11 h0 h1 _x19 _x25
theorem c9680 (_x10 : ¬ p 1 4) (_x2 : ¬ p 0 2) (_x21 : ¬ p 3 6) (_x6 : ¬ p 0 6) (_x17 : ¬ p 2 6) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 0 7 := fun t => c9678 h t _x6 _x17 _x19 _x22
  have h1 : p 3 5 := Classical.byContradiction (fun t => c9392 h _x21 _x2 _x17 t h0)
  have h2 : p 4 5 := Classical.byContradiction (fun t => c8949 h h0 t _x17 _x6)
  have h3 : p 4 7 := Classical.byContradiction (fun t => c9654 h t _x6 _x17 _x19 _x22)
  have h4 : p 1 5 := Classical.byContradiction (fun t => c8885 h t _x17 _x22 _x19)
  have h5 : p 1 7 := Classical.byContradiction (fun t => c9297 h t h0 _x10 _x17 _x6)
  have h6 : p 0 1 := Classical.byContradiction (fun t => c9679 h t h5 _x10 _x21 h0 h3 _x6 h4 _x19)
  have h7 : ¬ p 0 3 := fun t => c1208 h t h6 h4 h2 h3 _x22
  have h8 : ¬ p 0 4 := fun t => c1216 h t h6 h5 _x22 h1 h2
  have h9 : p 1 6 := Classical.byContradiction (fun t => c9124 h _x21 h7 t _x2 _x10)
  have h10 : p 5 6 := Classical.byContradiction (fun t => c8954 h h8 t _x17 h0)
  exact c2568 h h5 h9 h10 h2 _x19 _x22
theorem c9681 (_x3 : ¬ p 0 3) (_x10 : p 1 4) (_x21 : ¬ p 3 6) (_x6 : ¬ p 0 6) (_x17 : ¬ p 2 6) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 0 7 := fun t => c9678 h t _x6 _x17 _x19 _x22
  have h1 : ¬ p 0 5 := fun t => c9663 h t _x6 _x17 _x19 _x22
  have h2 : p 1 5 := Classical.byContradiction (fun t => c8885 h t _x17 _x22 _x19)
  have h3 : p 2 5 := Classical.byContradiction (fun t => c8953 h t _x21 _x17 _x3 h0)
  have h4 : p 2 7 := Classical.byContradiction (fun t => c8992 h t h1 _x21 _x17 _x3)
  exact c2260 h h2 _x10 _x19 _x22 h4 h3
theorem c9682 (_x16 : p 2 5) (_x10 : p 1 4) (_x21 : ¬ p 3 6) (_x5 : ¬ p 0 5) (_x25 : p 4 7) (_x6 : ¬ p 0 6) (_x11 : p 1 5) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 2 3 := fun t => c2268 h _x11 _x10 _x25 _x22 t _x16
  have h1 : ¬ p 2 7 := fun t => c2260 h _x11 _x10 _x19 _x22 t _x16
  exact c9256 h h1 h0 _x5 _x21 _x6
theorem c9683 (_x2 : ¬ p 0 2) (_x21 : ¬ p 3 6) (_x6 : ¬ p 0 6) (_x17 : ¬ p 2 6) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 0 7 := fun t => c9678 h t _x6 _x17 _x19 _x22
  have h1 : p 4 5 := Classical.byContradiction (fun t => c8949 h h0 t _x17 _x6)
  have h2 : ¬ p 0 5 := fun t => c9663 h t _x6 _x17 _x19 _x22
  have h3 : p 4 7 := Classical.byContradiction (fun t => c9654 h t _x6 _x17 _x19 _x22)
  have h4 : p 1 5 := Classical.byContradiction (fun t => c8885 h t _x17 _x22 _x19)
  have h5 : p 3 5 := Classical.byContradiction (fun t => c9392 h _x21 _x2 _x17 t h0)
  have h6 : p 1 4 := Classical.byContradiction (fun t => c9680 h t _x2 _x21 _x6 _x17 _x19 _x22)
  have h7 : p 0 3 := Classical.byContradiction (fun t => c9681 h t h6 _x21 _x6 _x17 _x19 _x22)
  have h8 : ¬ p 0 1 := fun t => c1208 h h7 t h4 h1 h3 _x22
  have h9 : ¬ p 2 5 := fun t => c9682 h t h6 _x21 h2 h3 _x6 h4 _x19 _x22
  have h10 : p 4 6 := Classical.byContradiction (fun t => c9192 h h9 t _x6 h0)
  have h11 : p 1 6 := Classical.byContradiction (fun t => c8951 h h8 t h0 h9 _x17)
  exact c2544 h h11 h4 h5 _x22 h3 h10
theorem c9684 (_x21 : ¬ p 3 6) (_x6 : ¬ p 0 6) (_x17 : ¬ p 2 6) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 0 7 := fun t => c9678 h t _x6 _x17 _x19 _x22
  have h1 : ¬ p 0 5 := fun t => c9663 h t _x6 _x17 _x19 _x22
  have h2 : p 4 7 := Classical.byContradiction (fun t => c9654 h t _x6 _x17 _x19 _x22)
  have h3 : p 1 5 := Classical.byContradiction (fun t => c8885 h t _x17 _x22 _x19)
  have h4 : p 0 2 := Classical.byContradiction (fun t => c9683 h t _x21 _x6 _x17 _x19 _x22)
  have h5 : ¬ p 0 3 := fun t => c5541 h t h4
  have h6 : p 2 5 := Classical.byContradiction (fun t => c8953 h t _x21 _x17 h5 h0)
  have h7 : p 2 7 := Classical.byContradiction (fun t => c8992 h t h1 _x21 _x17 h5)
  have h8 : ¬ p 1 4 := fun t => c9681 h h5 t _x21 _x6 _x17 _x19 _x22
  have h9 : ¬ p 1 3 := fun t => c2228 h h3 t _x19 h2 h7 h6
  exact c9103 h h9 h5 h8 _x17 _x6
theorem c9685 (_x10 : ¬ p 1 4) (_x6 : ¬ p 0 6) (_x17 : ¬ p 2 6) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 0 7 := fun t => c9678 h t _x6 _x17 _x19 _x22
  have h1 : p 4 5 := Classical.byContradiction (fun t => c8949 h h0 t _x17 _x6)
  have h2 : p 4 7 := Classical.byContradiction (fun t => c9654 h t _x6 _x17 _x19 _x22)
  have h3 : p 1 5 := Classical.byContradiction (fun t => c8885 h t _x17 _x22 _x19)
  have h4 : p 3 6 := Classical.byContradiction (fun t => c9684 h t _x6 _x17 _x19 _x22)
  have h5 : ¬ p 1 6 := fun t => c2548 h t h3 h1 h2 _x22 h4
  have h6 : ¬ p 0 5 := fun t => c9663 h t _x6 _x17 _x19 _x22
  have h7 : p 1 7 := Classical.byContradiction (fun t => c9297 h t h0 _x10 _x17 _x6)
  have h8 : p 2 5 := Classical.byContradiction (fun t => c9291 h t h5 _x10 _x6 h6)
  have h9 : ¬ p 5 6 := fun t => c2550 h h7 h3 t h4 _x19 h2
  have h10 : ¬ p 2 3 := fun t => c2270 h h7 h3 h8 t _x19 h2
  have h11 : p 0 4 := Classical.byContradiction (fun t => c8954 h t h9 _x17 h0)
  have h12 : p 0 3 := Classical.byContradiction (fun t => c9114 h h10 t _x6 _x10 h5)
  exact c1256 h h11 h12 _x22 h7 h3 h1
theorem c9686 (_x16 : p 2 5) (_x6 : ¬ p 0 6) (_x17 : ¬ p 2 6) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : p 1 4 := Classical.byContradiction (fun t => c9685 h t _x6 _x17 _x19 _x22)
  have h1 : ¬ p 0 7 := fun t => c9678 h t _x6 _x17 _x19 _x22
  have h2 : p 4 5 := Classical.byContradiction (fun t => c8949 h h1 t _x17 _x6)
  have h3 : p 4 7 := Classical.byContradiction (fun t => c9654 h t _x6 _x17 _x19 _x22)
  have h4 : p 1 5 := Classical.byContradiction (fun t => c8885 h t _x17 _x22 _x19)
  have h5 : p 3 6 := Classical.byContradiction (fun t => c9684 h t _x6 _x17 _x19 _x22)
  have h6 : ¬ p 1 6 := fun t => c2548 h t h4 h2 h3 _x22 h5
  have h7 : ¬ p 0 5 := fun t => c9663 h t _x6 _x17 _x19 _x22
  have h8 : ¬ p 2 3 := fun t => c2268 h h4 h0 h3 _x22 t _x16
  have h9 : ¬ p 2 7 := fun t => c2260 h h4 h0 _x19 _x22 t _x16
  have h10 : p 3 5 := Classical.byContradiction (fun t => c8948 h h8 t _x6 h1 _x17)
  have h11 : p 1 2 := Classical.byContradiction (fun t => c9253 h h9 t _x6 h7 h6)
  exact c2188 h h0 h11 _x16 h10 _x22 h3
theorem c9687 (_x6 : ¬ p 0 6) (_x17 : ¬ p 2 6) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : p 1 5 := Classical.byContradiction (fun t => c8885 h t _x17 _x22 _x19)
  have h1 : p 4 7 := Classical.byContradiction (fun t => c9654 h t _x6 _x17 _x19 _x22)
  have h2 : ¬ p 0 5 := fun t => c9663 h t _x6 _x17 _x19 _x22
  have h3 : ¬ p 0 7 := fun t => c9678 h t _x6 _x17 _x19 _x22
  have h4 : p 4 5 := Classical.byContradiction (fun t => c8949 h h3 t _x17 _x6)
  have h5 : p 3 6 := Classical.byContradiction (fun t => c9684 h t _x6 _x17 _x19 _x22)
  have h6 : ¬ p 1 6 := fun t => c2548 h t h0 h4 h1 _x22 h5
  have h7 : ¬ p 2 5 := fun t => c9686 h t _x6 _x17 _x19 _x22
  have h8 : p 4 6 := Classical.byContradiction (fun t => c9192 h h7 t _x6 h3)
  have h9 : p 1 7 := Classical.byContradiction (fun t => c1033 h h3 h2 h7 _x17 h6 t)
  exact c2546 h h9 h0 h4 h8 h5 _x22
theorem c9688 (_x12 : ¬ p 1 6) (_x7 : ¬ p 0 7) (_x25 : p 4 7) (_x5 : ¬ p 0 5) (_x16 : ¬ p 2 5) (_x17 : ¬ p 2 6) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : p 0 6 := Classical.byContradiction (fun t => c9687 h t _x17 _x19 _x22)
  have h1 : p 1 5 := Classical.byContradiction (fun t => c8885 h t _x17 _x22 _x19)
  have h2 : p 0 1 := Classical.byContradiction (fun t => c8951 h t _x12 _x7 _x16 _x17)
  have h3 : p 1 7 := Classical.byContradiction (fun t => c1033 h _x7 _x5 _x16 _x17 _x12 t)
  have h4 : ¬ p 4 6 := fun t => c1314 h h0 h2 h3 _x22 _x19 t
  have h5 : ¬ p 3 6 := fun t => c1318 h h0 h2 h3 _x25 _x19 t
  have h6 : p 0 3 := Classical.byContradiction (fun t => c9027 h _x16 h4 _x5 h5 t)
  have h7 : p 0 4 := Classical.byContradiction (fun t => c9193 h h4 t _x16 _x17 _x7)
  have h8 : ¬ p 0 2 := fun t => c5541 h h6 t
  have h9 : ¬ p 3 5 := fun t => c1204 h h7 h2 h1 t _x22 _x25
  exact c9392 h h5 h8 _x17 h9 _x7
theorem c9689 (_x3 : p 0 3) (_x12 : p 1 6) (_x25 : p 4 7) (_x5 : ¬ p 0 5) (_x6 : p 0 6) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h1 : ¬ p 1 4 := fun t => c1340 h _x6 _x3 _x22 _x25 t _x12
  have h2 : ¬ p 1 7 := fun t => c1328 h _x6 _x3 _x19 _x25 t _x12
  exact c9044 h h2 h0 _x5 h1
theorem c9690 (_x13 : ¬ p 1 7) (_x14 : p 2 3) (_x23 : ¬ p 4 5) (_x21 : p 3 6) (_x7 : ¬ p 0 7) (_x25 : p 4 7) (_x5 : ¬ p 0 5) (_x16 : ¬ p 2 5) (_x6 : p 0 6) (_x11 : p 1 5) (_x17 : ¬ p 2 6) (_x22 : p 3 7) : False := by
  have h0 : p 1 4 := Classical.byContradiction (fun t => c9429 h _x13 _x16 t _x5 _x7)
  have h1 : p 1 2 := Classical.byContradiction (fun t => c9413 h _x23 t _x7 _x13 _x5)
  have h2 : ¬ p 5 6 := fun t => c2538 h _x11 h0 _x25 _x22 _x21 t
  have h3 : ¬ p 0 4 := fun t => c230 h _x6 t h0 h1 _x14 _x21
  exact c8954 h h3 h2 _x17 _x7
theorem c9691 (_x7 : ¬ p 0 7) (_x25 : p 4 7) (_x5 : ¬ p 0 5) (_x16 : ¬ p 2 5) (_x17 : ¬ p 2 6) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : p 0 6 := Classical.byContradiction (fun t => c9687 h t _x17 _x19 _x22)
  have h1 : p 1 5 := Classical.byContradiction (fun t => c8885 h t _x17 _x22 _x19)
  have h2 : p 1 6 := Classical.byContradiction (fun t => c9688 h t _x7 _x25 _x5 _x16 _x17 _x19 _x22)
  have h3 : ¬ p 0 3 := fun t => c9689 h t h2 _x25 _x5 h0 _x19 _x22
  have h4 : p 3 6 := Classical.byContradiction (fun t => c8953 h _x16 t _x17 h3 _x7)
  have h5 : ¬ p 4 5 := fun t => c2548 h h2 h1 t _x25 _x22 h4
  have h6 : p 2 3 := Classical.byContradiction (fun t => c9073 h t _x7 h3 h5)
  have h7 : p 1 7 := Classical.byContradiction (fun t => c9690 h t h6 h5 h4 _x7 _x25 _x5 _x16 h0 h1 _x17 _x22)
  have h8 : ¬ p 0 4 := fun t => c1348 h h0 t _x19 _x22 h7 h2
  have h9 : ¬ p 5 6 := fun t => c2550 h h7 h1 t h4 _x19 _x25
  exact c8954 h h8 h9 _x17 _x7
theorem c9692 (_x12 : p 1 6) (_x7 : p 0 7) (_x25 : p 4 7) (_x5 : ¬ p 0 5) (_x16 : ¬ p 2 5) (_x6 : p 0 6) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 1 4 := fun t => c1360 h _x7 _x6 _x12 t _x19 _x22
  have h1 : ¬ p 1 3 := fun t => c1358 h _x7 _x6 _x12 t _x19 _x25
  have h2 : ¬ p 0 3 := fun t => c9689 h t _x12 _x25 _x5 _x6 _x19 _x22
  exact c9111 h _x16 h1 h0 _x5 h2
theorem c9693 (_x3 : ¬ p 0 3) (_x25 : p 4 7) (_x5 : ¬ p 0 5) (_x16 : ¬ p 2 5) (_x17 : ¬ p 2 6) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : p 0 6 := Classical.byContradiction (fun t => c9687 h t _x17 _x19 _x22)
  have h1 : p 0 7 := Classical.byContradiction (fun t => c9691 h t _x25 _x5 _x16 _x17 _x19 _x22)
  have h2 : ¬ p 1 6 := fun t => c9692 h t h1 _x25 _x5 _x16 h0 _x19 _x22
  have h3 : p 1 5 := Classical.byContradiction (fun t => c8885 h t _x17 _x22 _x19)
  have h4 : p 1 3 := Classical.byContradiction (fun t => c451 h _x5 _x3 t h2 _x17 _x16)
  have h5 : ¬ p 5 6 := fun t => c1438 h h1 h0 t h3 h4 _x22
  have h6 : ¬ p 0 2 := fun t => c5619 h _x25 _x22 h4 h5 t
  have h7 : p 1 7 := Classical.byContradiction (fun t => c8940 h t h2 _x17 h6 _x5)
  have h8 : p 1 4 := Classical.byContradiction (fun t => c9042 h h5 h6 t h2 _x5)
  have h9 : ¬ p 4 6 := fun t => c1368 h h1 h0 t _x19 h4 h7
  have h10 : ¬ p 3 6 := fun t => c1364 h h1 h0 t _x19 h8 h7
  exact c9027 h _x16 h9 _x5 h10 _x3
theorem c9694 (_x25 : p 4 7) (_x5 : ¬ p 0 5) (_x16 : ¬ p 2 5) (_x17 : ¬ p 2 6) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : p 0 6 := Classical.byContradiction (fun t => c9687 h t _x17 _x19 _x22)
  have h1 : p 1 5 := Classical.byContradiction (fun t => c8885 h t _x17 _x22 _x19)
  have h2 : p 0 7 := Classical.byContradiction (fun t => c9691 h t _x25 _x5 _x16 _x17 _x19 _x22)
  have h3 : ¬ p 1 6 := fun t => c9692 h t h2 _x25 _x5 _x16 h0 _x19 _x22
  have h4 : p 0 3 := Classical.byContradiction (fun t => c9693 h t _x25 _x5 _x16 _x17 _x19 _x22)
  have h5 : ¬ p 0 2 := fun t => c5541 h h4 t
  have h6 : p 1 7 := Classical.byContradiction (fun t => c8940 h t h3 _x17 h5 _x5)
  have h7 : ¬ p 4 5 := fun t => c1242 h h2 h4 _x19 t h1 h6
  have h8 : p 1 4 := Classical.byContradiction (fun t => c749 h _x5 h5 _x17 h3 t h7)
  have h9 : ¬ p 3 5 := fun t => c1246 h h2 h4 t h1 h8 _x25
  have h10 : ¬ p 4 6 := fun t => c1336 h h0 h4 _x22 h6 h8 t
  have h11 : ¬ p 3 6 := fun t => c1364 h h2 h0 t _x19 h8 h6
  exact c9234 h h10 h11 h9 h5 _x5
theorem c9695 (_x3 : p 0 3) (_x10 : p 1 4) (_x12 : ¬ p 1 6) (_x25 : ¬ p 4 7) (_x5 : ¬ p 0 5) (_x6 : p 0 6) (_x17 : ¬ p 2 6) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h1 : p 1 7 := Classical.byContradiction (fun t => c8940 h t _x12 _x17 h0 _x5)
  have h2 : p 4 6 := Classical.byContradiction (fun t => c8944 h _x5 t _x17 _x25 h0)
  exact c1336 h _x6 _x3 _x22 h1 _x10 h2
theorem c9696 (_x12 : ¬ p 1 6) (_x7 : p 0 7) (_x5 : ¬ p 0 5) (_x16 : ¬ p 2 5) (_x17 : ¬ p 2 6) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 4 7 := fun t => c9694 h t _x5 _x16 _x17 _x19 _x22
  have h1 : p 0 6 := Classical.byContradiction (fun t => c9687 h t _x17 _x19 _x22)
  have h2 : p 1 5 := Classical.byContradiction (fun t => c8885 h t _x17 _x22 _x19)
  have h3 : p 1 4 := Classical.byContradiction (fun t => c8977 h _x12 _x16 _x17 t h0)
  have h4 : ¬ p 0 3 := fun t => c9695 h t h3 _x12 h0 _x5 h1 _x17 _x22
  have h5 : p 2 3 := Classical.byContradiction (fun t => c9069 h _x5 t h4 h0)
  have h6 : p 1 3 := Classical.byContradiction (fun t => c451 h _x5 h4 t _x12 _x17 _x16)
  have h7 : ¬ p 5 6 := fun t => c1438 h _x7 h1 t h2 h6 _x22
  have h8 : ¬ p 4 6 := fun t => c1366 h _x7 h1 t h3 h6 _x22
  have h9 : p 1 7 := Classical.byContradiction (fun t => c9178 h t h7 _x16 _x12 h0)
  have h10 : p 0 2 := Classical.byContradiction (fun t => c8944 h _x5 h8 _x17 h0 t)
  exact c306 h _x7 h10 h5 _x19 h3 h9
theorem c9697 (_x3 : ¬ p 0 3) (_x10 : ¬ p 1 4) (_x12 : p 1 6) (_x7 : p 0 7) (_x25 : ¬ p 4 7) (_x5 : ¬ p 0 5) (_x6 : p 0 6) (_x11 : p 1 5) (_x17 : ¬ p 2 6) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 3 5 := fun t => c1432 h _x7 _x6 _x12 _x11 t _x22
  have h1 : p 3 6 := Classical.byContradiction (fun t => c8936 h t h0 _x25 _x17)
  have h2 : p 2 3 := Classical.byContradiction (fun t => c9069 h _x5 t _x3 _x25)
  have h3 : p 0 1 := Classical.byContradiction (fun t => c9332 h h0 t _x3 _x10 _x25)
  have h4 : ¬ p 1 2 := fun t => c662 h _x7 _x6 _x12 t h2 _x22
  have h5 : ¬ p 5 6 := fun t => c1374 h _x7 h3 _x11 t h1 _x22
  exact c8959 h h5 h4 _x25 _x10 _x17
theorem c9698 (_x7 : p 0 7) (_x5 : ¬ p 0 5) (_x16 : ¬ p 2 5) (_x17 : ¬ p 2 6) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 4 7 := fun t => c9694 h t _x5 _x16 _x17 _x19 _x22
  have h1 : p 0 6 := Classical.byContradiction (fun t => c9687 h t _x17 _x19 _x22)
  have h2 : p 1 5 := Classical.byContradiction (fun t => c8885 h t _x17 _x22 _x19)
  have h3 : p 1 6 := Classical.byContradiction (fun t => c9696 h t _x7 _x5 _x16 _x17 _x19 _x22)
  have h4 : ¬ p 3 5 := fun t => c1432 h _x7 h1 h3 h2 t _x22
  have h5 : ¬ p 1 4 := fun t => c1360 h _x7 h1 h3 t _x19 _x22
  have h6 : p 0 3 := Classical.byContradiction (fun t => c9697 h t h5 h3 _x7 h0 _x5 h1 h2 _x17 _x22)
  have h7 : ¬ p 0 2 := fun t => c5541 h h6 t
  have h8 : p 1 7 := Classical.byContradiction (fun t => c9044 h t h7 _x5 h5)
  have h9 : p 4 6 := Classical.byContradiction (fun t => c8944 h _x5 t _x17 h0 h7)
  have h10 : p 1 3 := Classical.byContradiction (fun t => c9397 h h4 t _x5 h7 h5)
  exact c1368 h _x7 h1 h9 _x19 h10 h8
theorem c9699 (_x5 : ¬ p 0 5) (_x16 : ¬ p 2 5) (_x17 : ¬ p 2 6) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : p 0 6 := Classical.byContradiction (fun t => c9687 h t _x17 _x19 _x22)
  have h1 : p 1 5 := Classical.byContradiction (fun t => c8885 h t _x17 _x22 _x19)
  have h2 : ¬ p 4 7 := fun t => c9694 h t _x5 _x16 _x17 _x19 _x22
  have h3 : ¬ p 0 7 := fun t => c9698 h t _x5 _x16 _x17 _x19 _x22
  have h4 : p 4 6 := Classical.byContradiction (fun t => c1941 h h3 _x5 _x16 _x17 t h2)
  have h5 : p 5 6 := Classical.byContradiction (fun t => c8955 h _x5 t h2 h3 _x17)
  have h6 : ¬ p 1 7 := fun t => c2552 h t h1 h5 h4 _x19 _x22
  have h7 : p 1 4 := Classical.byContradiction (fun t => c9429 h h6 _x16 t _x5 h3)
  have h8 : p 0 1 := Classical.byContradiction (fun t => c9201 h _x5 t h6 _x16 h2)
  have h9 : ¬ p 0 3 := fun t => c1118 h h0 t _x19 h7 h1 h5
  have h10 : ¬ p 3 5 := fun t => c1082 h h0 h8 h1 t _x19 h4
  exact c9209 h _x16 h9 h10 h2 h3
theorem c9700 (_x10 : p 1 4) (_x3 : ¬ p 0 3) (_x25 : ¬ p 4 7) (_x5 : p 0 5) (_x17 : ¬ p 2 6) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : p 0 6 := Classical.byContradiction (fun t => c9687 h t _x17 _x19 _x22)
  have h1 : p 1 5 := Classical.byContradiction (fun t => c8885 h t _x17 _x22 _x19)
  have h2 : ¬ p 0 7 := fun t => c1288 h t _x5 h1 _x10 _x19 _x22
  have h3 : ¬ p 3 6 := fun t => c1168 h h0 _x5 h1 _x10 _x19 t
  exact c9217 h h3 _x3 _x17 h2 _x25
theorem c9701 (_x7 : ¬ p 0 7) (_x3 : ¬ p 0 3) (_x25 : ¬ p 4 7) (_x16 : ¬ p 2 5) (_x17 : ¬ p 2 6) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : p 0 5 := Classical.byContradiction (fun t => c9699 h t _x16 _x17 _x19 _x22)
  have h1 : ¬ p 1 4 := fun t => c9700 h t _x3 _x25 h0 _x17 _x19 _x22
  have h2 : p 1 6 := Classical.byContradiction (fun t => c8977 h t _x16 _x17 h1 _x25)
  have h3 : p 0 6 := Classical.byContradiction (fun t => c9687 h t _x17 _x19 _x22)
  have h4 : p 1 5 := Classical.byContradiction (fun t => c8885 h t _x17 _x22 _x19)
  have h5 : p 3 6 := Classical.byContradiction (fun t => c9217 h t _x3 _x17 _x7 _x25)
  have h6 : p 3 5 := Classical.byContradiction (fun t => c9209 h _x16 _x3 t _x25 _x7)
  have h7 : p 0 1 := Classical.byContradiction (fun t => c9176 h _x16 t _x7 h1)
  have h8 : ¬ p 1 7 := fun t => c1416 h h3 h0 h4 t _x22 h5
  have h9 : ¬ p 4 6 := fun t => c1098 h h0 h7 h2 t _x19 h6
  exact c8968 h h9 _x16 h8 h1 _x17
theorem c9702 (_x3 : ¬ p 0 3) (_x25 : ¬ p 4 7) (_x16 : ¬ p 2 5) (_x17 : ¬ p 2 6) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : p 0 5 := Classical.byContradiction (fun t => c9699 h t _x16 _x17 _x19 _x22)
  have h1 : p 0 6 := Classical.byContradiction (fun t => c9687 h t _x17 _x19 _x22)
  have h2 : p 1 5 := Classical.byContradiction (fun t => c8885 h t _x17 _x22 _x19)
  have h3 : ¬ p 1 4 := fun t => c9700 h t _x3 _x25 h0 _x17 _x19 _x22
  have h4 : p 1 6 := Classical.byContradiction (fun t => c8977 h t _x16 _x17 h3 _x25)
  have h5 : p 0 7 := Classical.byContradiction (fun t => c9701 h t _x3 _x25 _x16 _x17 _x19 _x22)
  have h6 : ¬ p 3 5 := fun t => c1432 h h5 h1 h4 h2 t _x22
  have h7 : ¬ p 3 6 := fun t => c1414 h h5 h0 h2 h4 t _x22
  exact c8936 h h7 h6 _x25 _x17
theorem c9703 (_x10 : ¬ p 1 4) (_x25 : ¬ p 4 7) (_x16 : ¬ p 2 5) (_x17 : ¬ p 2 6) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : p 0 3 := Classical.byContradiction (fun t => c9702 h t _x25 _x16 _x17 _x19 _x22)
  have h1 : ¬ p 0 2 := fun t => c5541 h h0 t
  have h2 : p 0 5 := Classical.byContradiction (fun t => c9699 h t _x16 _x17 _x19 _x22)
  have h3 : p 0 6 := Classical.byContradiction (fun t => c9687 h t _x17 _x19 _x22)
  have h4 : p 1 5 := Classical.byContradiction (fun t => c8885 h t _x17 _x22 _x19)
  have h5 : p 1 6 := Classical.byContradiction (fun t => c8977 h t _x16 _x17 _x10 _x25)
  have h6 : ¬ p 4 6 := fun t => c1124 h h2 h0 _x19 t h5 h4
  have h7 : ¬ p 4 5 := fun t => c1122 h h3 h0 _x19 t h4 h5
  have h8 : p 1 7 := Classical.byContradiction (fun t => c8968 h h6 _x16 t _x10 _x17)
  have h9 : ¬ p 0 4 := fun t => c1276 h h2 t _x19 _x22 h8 h4
  have h10 : ¬ p 3 5 := fun t => c1420 h h3 h2 t _x22 h8 h5
  have h11 : ¬ p 3 6 := fun t => c1416 h h3 h2 h4 h8 _x22 t
  exact c1551 h h9 h1 _x17 h11 h10 h7
theorem c9704 (_x25 : ¬ p 4 7) (_x16 : ¬ p 2 5) (_x17 : ¬ p 2 6) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : p 0 5 := Classical.byContradiction (fun t => c9699 h t _x16 _x17 _x19 _x22)
  have h1 : p 0 6 := Classical.byContradiction (fun t => c9687 h t _x17 _x19 _x22)
  have h2 : p 1 5 := Classical.byContradiction (fun t => c8885 h t _x17 _x22 _x19)
  have h3 : p 0 3 := Classical.byContradiction (fun t => c9702 h t _x25 _x16 _x17 _x19 _x22)
  have h4 : ¬ p 0 2 := fun t => c5541 h h3 t
  have h5 : p 1 4 := Classical.byContradiction (fun t => c9703 h t _x25 _x16 _x17 _x19 _x22)
  have h6 : ¬ p 0 7 := fun t => c1288 h t h0 h2 h5 _x19 _x22
  have h7 : ¬ p 3 6 := fun t => c1168 h h1 h0 h2 h5 _x19 t
  have h8 : ¬ p 5 6 := fun t => c1118 h h1 h3 _x19 h5 h2 t
  have h9 : p 3 5 := Classical.byContradiction (fun t => c9392 h h7 h4 _x17 t h6)
  have h10 : p 4 6 := Classical.byContradiction (fun t => c9053 h h8 t h4 h6)
  exact c1126 h h1 h3 h9 h2 h5 h10
theorem c9705 (_x3 : p 0 3) (_x16 : ¬ p 2 5) (_x17 : ¬ p 2 6) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : p 4 7 := Classical.byContradiction (fun t => c9704 h t _x16 _x17 _x19 _x22)
  have h1 : p 0 5 := Classical.byContradiction (fun t => c9699 h t _x16 _x17 _x19 _x22)
  have h2 : p 1 5 := Classical.byContradiction (fun t => c8885 h t _x17 _x22 _x19)
  have h3 : ¬ p 1 7 := fun t => c1244 h h1 _x3 _x19 h0 t h2
  have h4 : ¬ p 1 4 := fun t => c1258 h h1 _x3 _x22 h0 t h2
  have h5 : p 5 6 := Classical.byContradiction (fun t => c8967 h t h3 _x17 h4)
  have h6 : p 4 6 := Classical.byContradiction (fun t => c8968 h t _x16 h3 h4 _x17)
  exact c1988 h h1 _x3 _x22 h0 h6 h5
theorem c9706 (_x24 : p 4 6) (_x10 : ¬ p 1 4) (_x16 : ¬ p 2 5) (_x17 : ¬ p 2 6) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 0 3 := fun t => c9705 h t _x16 _x17 _x19 _x22
  have h1 : p 4 7 := Classical.byContradiction (fun t => c9704 h t _x16 _x17 _x19 _x22)
  have h2 : p 0 5 := Classical.byContradiction (fun t => c9699 h t _x16 _x17 _x19 _x22)
  have h3 : p 0 6 := Classical.byContradiction (fun t => c9687 h t _x17 _x19 _x22)
  have h4 : p 1 5 := Classical.byContradiction (fun t => c8885 h t _x17 _x22 _x19)
  have h5 : ¬ p 1 3 := fun t => c1166 h h3 h2 h4 t _x19 _x24
  have h6 : ¬ p 1 7 := fun t => c1488 h h3 h2 h4 t h1 _x24
  have h7 : ¬ p 3 5 := fun t => c2016 h h3 h2 t _x22 h1 _x24
  have h8 : p 3 6 := Classical.byContradiction (fun t => c8966 h _x16 h6 _x17 h5 t)
  have h9 : p 5 6 := Classical.byContradiction (fun t => c8972 h h7 t h5 _x10 _x17)
  have h10 : p 2 7 := Classical.byContradiction (fun t => c8924 h h7 h5 t _x10)
  have h11 : p 0 2 := Classical.byContradiction (fun t => c9160 h _x16 h6 h5 t h0)
  exact c1844 h h2 h11 h10 _x22 h8 h9
theorem c9707 (_x10 : ¬ p 1 4) (_x16 : ¬ p 2 5) (_x17 : ¬ p 2 6) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 0 3 := fun t => c9705 h t _x16 _x17 _x19 _x22
  have h1 : p 4 7 := Classical.byContradiction (fun t => c9704 h t _x16 _x17 _x19 _x22)
  have h2 : p 0 5 := Classical.byContradiction (fun t => c9699 h t _x16 _x17 _x19 _x22)
  have h3 : p 0 6 := Classical.byContradiction (fun t => c9687 h t _x17 _x19 _x22)
  have h4 : p 1 5 := Classical.byContradiction (fun t => c8885 h t _x17 _x22 _x19)
  have h5 : ¬ p 4 6 := fun t => c9706 h t _x10 _x16 _x17 _x19 _x22
  have h6 : p 1 7 := Classical.byContradiction (fun t => c8968 h h5 _x16 t _x10 _x17)
  have h7 : ¬ p 0 4 := fun t => c1276 h h2 t _x19 _x22 h6 h4
  have h8 : ¬ p 3 6 := fun t => c1416 h h3 h2 h4 h6 _x22 t
  have h9 : p 3 5 := Classical.byContradiction (fun t => c1583 h h7 h0 t _x16 _x17 h5)
  have h10 : p 0 7 := Classical.byContradiction (fun t => c9193 h h5 h7 _x16 _x17 t)
  have h11 : p 5 6 := Classical.byContradiction (fun t => c9136 h h7 t h0 h8 _x16)
  exact c2038 h h10 h3 h11 h9 _x19 h1
theorem c9708 (_x16 : ¬ p 2 5) (_x17 : ¬ p 2 6) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : p 0 6 := Classical.byContradiction (fun t => c9687 h t _x17 _x19 _x22)
  have h1 : p 1 5 := Classical.byContradiction (fun t => c8885 h t _x17 _x22 _x19)
  have h2 : p 0 5 := Classical.byContradiction (fun t => c9699 h t _x16 _x17 _x19 _x22)
  have h3 : ¬ p 0 3 := fun t => c9705 h t _x16 _x17 _x19 _x22
  have h4 : p 1 4 := Classical.byContradiction (fun t => c9707 h t _x16 _x17 _x19 _x22)
  have h5 : ¬ p 0 7 := fun t => c1288 h t h2 h1 h4 _x19 _x22
  have h6 : ¬ p 3 6 := fun t => c1168 h h0 h2 h1 h4 _x19 t
  exact c8953 h _x16 h6 _x17 h3 h5
theorem c9709 (_x10 : p 1 4) (_x3 : ¬ p 0 3) (_x5 : p 0 5) (_x17 : ¬ p 2 6) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : p 2 5 := Classical.byContradiction (fun t => c9708 h t _x17 _x19 _x22)
  have h1 : p 0 6 := Classical.byContradiction (fun t => c9687 h t _x17 _x19 _x22)
  have h2 : p 1 5 := Classical.byContradiction (fun t => c8885 h t _x17 _x22 _x19)
  have h3 : ¬ p 0 7 := fun t => c1288 h t _x5 h2 _x10 _x19 _x22
  have h4 : ¬ p 3 6 := fun t => c1168 h h1 _x5 h2 _x10 _x19 t
  have h5 : p 4 7 := Classical.byContradiction (fun t => c9700 h _x10 _x3 t _x5 _x17 _x19 _x22)
  have h6 : ¬ p 2 3 := fun t => c2268 h h2 _x10 h5 _x22 t h0
  have h7 : ¬ p 2 7 := fun t => c2260 h h2 _x10 _x19 _x22 t h0
  have h8 : p 5 6 := Classical.byContradiction (fun t => c8952 h h6 t h3 _x3 _x17)
  have h9 : p 4 6 := Classical.byContradiction (fun t => c9120 h h4 t h7 _x3 h3)
  have h10 : ¬ p 1 7 := fun t => c2552 h t h2 h8 h9 _x19 _x22
  have h11 : ¬ p 1 2 := fun t => c786 h h1 _x5 h0 t _x10 h9
  exact c655 h h3 _x3 h4 _x17 h11 h10
theorem c9710 (_x24 : p 4 6) (_x25 : p 4 7) (_x10 : ¬ p 1 4) (_x5 : p 0 5) (_x17 : ¬ p 2 6) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : p 2 5 := Classical.byContradiction (fun t => c9708 h t _x17 _x19 _x22)
  have h1 : p 0 6 := Classical.byContradiction (fun t => c9687 h t _x17 _x19 _x22)
  have h2 : p 1 5 := Classical.byContradiction (fun t => c8885 h t _x17 _x22 _x19)
  have h3 : ¬ p 1 3 := fun t => c1166 h h1 _x5 h2 t _x19 _x24
  have h4 : ¬ p 2 7 := fun t => c1944 h h1 _x5 h0 t _x25 _x24
  have h5 : ¬ p 3 5 := fun t => c2016 h h1 _x5 t _x22 _x25 _x24
  exact c8924 h h5 h3 h4 _x10
theorem c9711 (_x7 : ¬ p 0 7) (_x21 : ¬ p 3 6) (_x3 : ¬ p 0 3) (_x5 : p 0 5) (_x17 : ¬ p 2 6) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 1 4 := fun t => c9709 h t _x3 _x5 _x17 _x19 _x22
  have h1 : p 0 1 := Classical.byContradiction (fun t => c9343 h t _x3 _x21 h0 _x17)
  have h2 : p 4 7 := Classical.byContradiction (fun t => c9217 h _x21 _x3 _x17 _x7 t)
  have h3 : ¬ p 4 6 := fun t => c9710 h t h2 h0 _x5 _x17 _x19 _x22
  have h4 : p 1 7 := Classical.byContradiction (fun t => c1333 h _x7 _x3 _x21 h3 h0 t)
  have h5 : p 4 5 := Classical.byContradiction (fun t => c9237 h _x21 _x7 t _x3 h3)
  exact c1214 h _x5 h1 h4 _x22 _x19 h5
theorem c9712 (_x25 : p 4 7) (_x21 : ¬ p 3 6) (_x3 : ¬ p 0 3) (_x5 : p 0 5) (_x17 : ¬ p 2 6) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 1 4 := fun t => c9709 h t _x3 _x5 _x17 _x19 _x22
  have h1 : p 0 1 := Classical.byContradiction (fun t => c9343 h t _x3 _x21 h0 _x17)
  have h2 : p 1 5 := Classical.byContradiction (fun t => c8885 h t _x17 _x22 _x19)
  have h3 : p 0 7 := Classical.byContradiction (fun t => c9711 h t _x21 _x3 _x5 _x17 _x19 _x22)
  have h4 : ¬ p 4 5 := fun t => c1206 h h3 h1 h2 t _x19 _x22
  have h5 : p 2 5 := Classical.byContradiction (fun t => c9708 h t _x17 _x19 _x22)
  have h6 : ¬ p 4 6 := fun t => c9710 h t _x25 h0 _x5 _x17 _x19 _x22
  have h7 : ¬ p 1 3 := fun t => c1286 h h3 _x5 h2 t _x19 _x25
  have h8 : ¬ p 3 5 := fun t => c1202 h h3 h1 h2 t _x19 _x25
  have h9 : p 1 7 := Classical.byContradiction (fun t => c8916 h h7 t _x21 h6 h4)
  have h10 : p 0 2 := Classical.byContradiction (fun t => c203 h _x3 t _x17 h6 h0 h7)
  have h11 : p 5 6 := Classical.byContradiction (fun t => c8972 h h8 t h7 h0 _x17)
  have h12 : p 1 6 := Classical.byContradiction (fun t => c9243 h h8 h4 _x17 t h7)
  exact c1014 h h3 h10 h5 h11 h12 h9
theorem c9713 (_x21 : ¬ p 3 6) (_x3 : ¬ p 0 3) (_x5 : p 0 5) (_x17 : ¬ p 2 6) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 1 4 := fun t => c9709 h t _x3 _x5 _x17 _x19 _x22
  have h1 : p 2 5 := Classical.byContradiction (fun t => c9708 h t _x17 _x19 _x22)
  have h2 : p 0 6 := Classical.byContradiction (fun t => c9687 h t _x17 _x19 _x22)
  have h3 : p 1 5 := Classical.byContradiction (fun t => c8885 h t _x17 _x22 _x19)
  have h4 : p 0 1 := Classical.byContradiction (fun t => c9343 h t _x3 _x21 h0 _x17)
  have h5 : p 0 7 := Classical.byContradiction (fun t => c9711 h t _x21 _x3 _x5 _x17 _x19 _x22)
  have h6 : ¬ p 2 3 := fun t => c506 h h5 h4 h3 h1 t _x22
  have h7 : ¬ p 4 7 := fun t => c9712 h t _x21 _x3 _x5 _x17 _x19 _x22
  have h8 : p 3 5 := Classical.byContradiction (fun t => c8936 h _x21 t h7 _x17)
  have h9 : p 5 6 := Classical.byContradiction (fun t => c9039 h h6 t _x21 h7)
  have h10 : ¬ p 1 6 := fun t => c1382 h h5 h4 t h9 h8 _x22
  have h11 : ¬ p 1 7 := fun t => c1386 h h2 h4 t _x22 h8 h9
  exact c9225 h h11 _x21 h6 h7 h10
theorem c9714 (_x7 : p 0 7) (_x3 : ¬ p 0 3) (_x5 : p 0 5) (_x17 : ¬ p 2 6) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 1 4 := fun t => c9709 h t _x3 _x5 _x17 _x19 _x22
  have h1 : p 0 6 := Classical.byContradiction (fun t => c9687 h t _x17 _x19 _x22)
  have h2 : p 1 5 := Classical.byContradiction (fun t => c8885 h t _x17 _x22 _x19)
  have h3 : p 3 6 := Classical.byContradiction (fun t => c9713 h t _x3 _x5 _x17 _x19 _x22)
  have h4 : ¬ p 1 7 := fun t => c1416 h h1 _x5 h2 t _x22 h3
  have h5 : p 5 6 := Classical.byContradiction (fun t => c8967 h t h4 _x17 h0)
  have h6 : ¬ p 1 6 := fun t => c1414 h _x7 _x5 h2 t h3 _x22
  have h7 : ¬ p 4 5 := fun t => c2040 h _x7 h1 h5 t _x19 _x22
  exact c8964 h h4 h7 _x17 h6
theorem c9715 (_x3 : ¬ p 0 3) (_x5 : p 0 5) (_x17 : ¬ p 2 6) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : p 2 5 := Classical.byContradiction (fun t => c9708 h t _x17 _x19 _x22)
  have h1 : p 0 6 := Classical.byContradiction (fun t => c9687 h t _x17 _x19 _x22)
  have h2 : p 1 5 := Classical.byContradiction (fun t => c8885 h t _x17 _x22 _x19)
  have h3 : ¬ p 1 4 := fun t => c9709 h t _x3 _x5 _x17 _x19 _x22
  have h4 : p 3 6 := Classical.byContradiction (fun t => c9713 h t _x3 _x5 _x17 _x19 _x22)
  have h5 : ¬ p 1 7 := fun t => c1416 h h1 _x5 h2 t _x22 h4
  have h6 : ¬ p 2 7 := fun t => c1872 h h1 _x5 h0 t _x22 h4
  have h7 : ¬ p 0 7 := fun t => c9714 h t _x3 _x5 _x17 _x19 _x22
  have h8 : p 2 3 := Classical.byContradiction (fun t => c9109 h h5 t _x3 h3 h7)
  have h9 : p 1 3 := Classical.byContradiction (fun t => c9112 h t h6 h7 _x3 h3)
  have h10 : ¬ p 0 1 := fun t => c386 h h1 t h2 h0 h8 h4
  have h11 : ¬ p 4 6 := fun t => c1622 h h1 _x5 h0 h8 _x19 t
  have h12 : ¬ p 1 6 := fun t => c476 h h1 _x5 h0 h8 h9 t
  exact c9024 h h10 h6 h7 h11 h12
theorem c9716 (_x7 : ¬ p 0 7) (_x21 : p 3 6) (_x5 : p 0 5) (_x17 : ¬ p 2 6) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : p 0 6 := Classical.byContradiction (fun t => c9687 h t _x17 _x19 _x22)
  have h1 : p 1 5 := Classical.byContradiction (fun t => c8885 h t _x17 _x22 _x19)
  have h2 : ¬ p 1 4 := fun t => c1168 h h0 _x5 h1 t _x19 _x21
  have h3 : ¬ p 1 7 := fun t => c1416 h h0 _x5 h1 t _x22 _x21
  have h4 : p 5 6 := Classical.byContradiction (fun t => c8967 h t h3 _x17 h2)
  have h5 : p 0 3 := Classical.byContradiction (fun t => c9715 h t _x5 _x17 _x19 _x22)
  have h6 : ¬ p 0 2 := fun t => c5541 h h5 t
  have h7 : p 2 5 := Classical.byContradiction (fun t => c9708 h t _x17 _x19 _x22)
  have h8 : p 4 6 := Classical.byContradiction (fun t => c949 h _x7 h6 _x17 t h2 h3)
  have h9 : ¬ p 1 3 := fun t => c1166 h h0 _x5 h1 t _x19 h8
  have h10 : ¬ p 4 7 := fun t => c1988 h _x5 h5 _x22 t h8 h4
  have h11 : ¬ p 2 3 := fun t => c1622 h h0 _x5 h7 t _x19 h8
  exact c301 h _x7 h6 h11 h9 h2 h10
theorem c9717 (_x21 : p 3 6) (_x5 : p 0 5) (_x17 : ¬ p 2 6) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : p 0 6 := Classical.byContradiction (fun t => c9687 h t _x17 _x19 _x22)
  have h1 : p 1 5 := Classical.byContradiction (fun t => c8885 h t _x17 _x22 _x19)
  have h2 : ¬ p 1 4 := fun t => c1168 h h0 _x5 h1 t _x19 _x21
  have h3 : ¬ p 1 7 := fun t => c1416 h h0 _x5 h1 t _x22 _x21
  have h4 : p 5 6 := Classical.byContradiction (fun t => c8967 h t h3 _x17 h2)
  have h5 : p 0 7 := Classical.byContradiction (fun t => c9716 h t _x21 _x5 _x17 _x19 _x22)
  have h6 : ¬ p 1 6 := fun t => c1414 h h5 _x5 h1 t _x21 _x22
  have h7 : ¬ p 4 5 := fun t => c2040 h h5 h0 h4 t _x19 _x22
  exact c8964 h h3 h7 _x17 h6
theorem c9718 (_x13 : ¬ p 1 7) (_x7 : p 0 7) (_x5 : p 0 5) (_x17 : ¬ p 2 6) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : p 1 5 := Classical.byContradiction (fun t => c8885 h t _x17 _x22 _x19)
  have h1 : ¬ p 1 4 := fun t => c1288 h _x7 _x5 h0 t _x19 _x22
  have h2 : ¬ p 3 6 := fun t => c9717 h t _x5 _x17 _x19 _x22
  have h3 : p 0 3 := Classical.byContradiction (fun t => c9715 h t _x5 _x17 _x19 _x22)
  have h4 : p 2 5 := Classical.byContradiction (fun t => c9708 h t _x17 _x19 _x22)
  have h5 : p 0 6 := Classical.byContradiction (fun t => c9687 h t _x17 _x19 _x22)
  have h6 : p 5 6 := Classical.byContradiction (fun t => c8967 h t _x13 _x17 h1)
  have h7 : ¬ p 2 7 := fun t => c1864 h h5 h3 _x22 t h4 h6
  have h8 : ¬ p 2 3 := fun t => c1894 h _x7 h5 h6 h4 t _x22
  have h9 : ¬ p 4 6 := fun t => c2024 h _x7 _x5 h6 t _x19 _x22
  exact c2335 h _x13 h1 h9 h2 h8 h7
theorem c9719 (_x7 : p 0 7) (_x5 : p 0 5) (_x17 : ¬ p 2 6) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 3 6 := fun t => c9717 h t _x5 _x17 _x19 _x22
  have h1 : p 0 3 := Classical.byContradiction (fun t => c9715 h t _x5 _x17 _x19 _x22)
  have h2 : ¬ p 0 2 := fun t => c5541 h h1 t
  have h3 : p 2 5 := Classical.byContradiction (fun t => c9708 h t _x17 _x19 _x22)
  have h4 : p 0 6 := Classical.byContradiction (fun t => c9687 h t _x17 _x19 _x22)
  have h5 : p 1 5 := Classical.byContradiction (fun t => c8885 h t _x17 _x22 _x19)
  have h6 : p 1 7 := Classical.byContradiction (fun t => c9718 h t _x7 _x5 _x17 _x19 _x22)
  have h7 : ¬ p 0 4 := fun t => c1276 h _x5 t _x19 _x22 h6 h5
  have h8 : ¬ p 4 5 := fun t => c1242 h _x7 h1 _x19 t h5 h6
  have h9 : ¬ p 5 6 := fun t => c1408 h h4 h1 _x22 h6 h5 t
  have h10 : ¬ p 2 3 := fun t => c578 h _x7 h1 t h3 h5 h6
  exact c1523 h h7 h2 h10 h0 h9 h8
theorem c9720 (_x13 : p 1 7) (_x5 : p 0 5) (_x17 : ¬ p 2 6) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 0 7 := fun t => c9719 h t _x5 _x17 _x19 _x22
  have h1 : p 0 3 := Classical.byContradiction (fun t => c9715 h t _x5 _x17 _x19 _x22)
  have h2 : p 0 6 := Classical.byContradiction (fun t => c9687 h t _x17 _x19 _x22)
  have h3 : p 1 5 := Classical.byContradiction (fun t => c8885 h t _x17 _x22 _x19)
  have h4 : ¬ p 0 4 := fun t => c1276 h _x5 t _x19 _x22 _x13 h3
  have h5 : ¬ p 5 6 := fun t => c1408 h h2 h1 _x22 _x13 h3 t
  exact c8954 h h4 h5 _x17 h0
theorem c9721 (_x5 : p 0 5) (_x17 : ¬ p 2 6) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : p 0 6 := Classical.byContradiction (fun t => c9687 h t _x17 _x19 _x22)
  have h1 : p 1 5 := Classical.byContradiction (fun t => c8885 h t _x17 _x22 _x19)
  have h2 : p 0 3 := Classical.byContradiction (fun t => c9715 h t _x5 _x17 _x19 _x22)
  have h3 : ¬ p 0 2 := fun t => c5541 h h2 t
  have h4 : ¬ p 3 6 := fun t => c9717 h t _x5 _x17 _x19 _x22
  have h5 : ¬ p 0 7 := fun t => c9719 h t _x5 _x17 _x19 _x22
  have h6 : ¬ p 1 7 := fun t => c9720 h t _x5 _x17 _x19 _x22
  have h7 : p 1 3 := Classical.byContradiction (fun t => c637 h h5 h3 _x17 h4 t h6)
  have h8 : ¬ p 4 6 := fun t => c1166 h h0 _x5 h1 h7 _x19 t
  have h9 : p 1 4 := Classical.byContradiction (fun t => c949 h h5 h3 _x17 h8 t h6)
  have h10 : p 5 6 := Classical.byContradiction (fun t => c9053 h t h8 h3 h5)
  exact c1118 h h0 h2 _x19 h9 h1 h10
theorem c9722 (_x3 : p 0 3) (_x26 : p 5 6) (_x13 : ¬ p 1 7) (_x5 : ¬ p 0 5) (_x6 : p 0 6) (_x11 : p 1 5) (_x19 : p 3 4) : False := by
  have h0 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h1 : ¬ p 1 4 := fun t => c1118 h _x6 _x3 _x19 t _x11 _x26
  exact c9044 h _x13 h0 _x5 h1
theorem c9723 (_x2 : ¬ p 0 2) (_x26 : p 5 6) (_x13 : ¬ p 1 7) (_x17 : ¬ p 2 6) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : p 1 5 := Classical.byContradiction (fun t => c8885 h t _x17 _x22 _x19)
  have h1 : p 0 6 := Classical.byContradiction (fun t => c9687 h t _x17 _x19 _x22)
  have h2 : ¬ p 0 5 := fun t => c9721 h t _x17 _x19 _x22
  have h3 : ¬ p 0 3 := fun t => c9722 h t _x26 _x13 h2 h1 h0 _x19
  have h4 : p 2 5 := Classical.byContradiction (fun t => c9708 h t _x17 _x19 _x22)
  have h5 : p 1 4 := Classical.byContradiction (fun t => c9044 h _x13 _x2 h2 t)
  have h6 : p 1 6 := Classical.byContradiction (fun t => c8940 h _x13 t _x17 _x2 h2)
  have h7 : ¬ p 2 7 := fun t => c2260 h h0 h5 _x19 _x22 t h4
  have h8 : ¬ p 2 3 := fun t => c2134 h h6 h5 _x19 t h4 _x26
  have h9 : p 3 6 := Classical.byContradiction (fun t => c8992 h h7 h2 t _x17 h3)
  have h10 : p 4 7 := Classical.byContradiction (fun t => c9069 h h2 h8 h3 t)
  exact c2538 h h0 h5 h10 _x22 h9 _x26
theorem c9724 (_x10 : p 1 4) (_x2 : p 0 2) (_x3 : ¬ p 0 3) (_x7 : ¬ p 0 7) (_x17 : ¬ p 2 6) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 0 5 := fun t => c9721 h t _x17 _x19 _x22
  have h1 : p 2 5 := Classical.byContradiction (fun t => c9708 h t _x17 _x19 _x22)
  have h2 : p 0 6 := Classical.byContradiction (fun t => c9687 h t _x17 _x19 _x22)
  have h3 : p 1 5 := Classical.byContradiction (fun t => c8885 h t _x17 _x22 _x19)
  have h4 : ¬ p 2 7 := fun t => c2260 h h3 _x10 _x19 _x22 t h1
  have h5 : ¬ p 4 6 := fun t => c742 h h2 _x2 h1 h3 _x10 t
  have h6 : p 3 6 := Classical.byContradiction (fun t => c8992 h h4 h0 t _x17 _x3)
  have h7 : p 4 5 := Classical.byContradiction (fun t => c1945 h _x7 h0 t h5 _x17 h4)
  exact c1542 h h2 _x2 h1 h7 _x19 h6
theorem c9725 (_x26 : p 5 6) (_x13 : ¬ p 1 7) (_x7 : ¬ p 0 7) (_x17 : ¬ p 2 6) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 0 5 := fun t => c9721 h t _x17 _x19 _x22
  have h1 : p 2 5 := Classical.byContradiction (fun t => c9708 h t _x17 _x19 _x22)
  have h2 : p 0 6 := Classical.byContradiction (fun t => c9687 h t _x17 _x19 _x22)
  have h3 : p 1 5 := Classical.byContradiction (fun t => c8885 h t _x17 _x22 _x19)
  have h4 : ¬ p 0 3 := fun t => c9722 h t _x26 _x13 h0 h2 h3 _x19
  have h5 : p 0 2 := Classical.byContradiction (fun t => c9723 h t _x26 _x13 _x17 _x19 _x22)
  have h6 : ¬ p 1 4 := fun t => c9724 h t h5 h4 _x7 _x17 _x19 _x22
  have h7 : p 2 3 := Classical.byContradiction (fun t => c9109 h _x13 t h4 h6 _x7)
  have h8 : ¬ p 0 4 := fun t => c1606 h h2 t _x19 h7 h1 _x26
  have h9 : ¬ p 1 3 := fun t => c422 h h2 h5 h7 t h3 _x26
  have h10 : ¬ p 4 5 := fun t => c1514 h h2 h5 h7 _x19 t _x26
  exact c9361 h h8 h4 h10 _x13 h9
theorem c9726 (_x13 : ¬ p 1 7) (_x7 : ¬ p 0 7) (_x17 : ¬ p 2 6) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 0 5 := fun t => c9721 h t _x17 _x19 _x22
  have h1 : p 2 5 := Classical.byContradiction (fun t => c9708 h t _x17 _x19 _x22)
  have h2 : p 0 6 := Classical.byContradiction (fun t => c9687 h t _x17 _x19 _x22)
  have h3 : p 1 5 := Classical.byContradiction (fun t => c8885 h t _x17 _x22 _x19)
  have h4 : ¬ p 5 6 := fun t => c9725 h t _x13 _x7 _x17 _x19 _x22
  have h5 : p 4 7 := Classical.byContradiction (fun t => c8955 h h0 h4 t _x7 _x17)
  have h6 : p 1 4 := Classical.byContradiction (fun t => c8967 h h4 _x13 _x17 t)
  have h7 : p 1 2 := Classical.byContradiction (fun t => c1039 h _x7 h0 h4 _x17 t _x13)
  have h8 : ¬ p 2 3 := fun t => c2268 h h3 h6 h5 _x22 t h1
  have h9 : ¬ p 3 5 := fun t => c2188 h h6 h7 h1 t _x22 h5
  have h10 : p 0 3 := Classical.byContradiction (fun t => c8952 h h8 h4 _x7 t _x17)
  have h11 : p 1 6 := Classical.byContradiction (fun t => c8963 h _x13 h8 h9 t _x17)
  exact c9689 h h10 h11 h5 h0 h2 _x19 _x22
theorem c9727 (_x26 : ¬ p 5 6) (_x7 : ¬ p 0 7) (_x17 : ¬ p 2 6) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : p 1 7 := Classical.byContradiction (fun t => c9726 h t _x7 _x17 _x19 _x22)
  have h1 : ¬ p 0 5 := fun t => c9721 h t _x17 _x19 _x22
  have h2 : p 2 5 := Classical.byContradiction (fun t => c9708 h t _x17 _x19 _x22)
  have h3 : p 0 6 := Classical.byContradiction (fun t => c9687 h t _x17 _x19 _x22)
  have h4 : p 1 5 := Classical.byContradiction (fun t => c8885 h t _x17 _x22 _x19)
  have h5 : p 0 4 := Classical.byContradiction (fun t => c8954 h t _x26 _x17 _x7)
  have h6 : p 4 7 := Classical.byContradiction (fun t => c8955 h h1 _x26 t _x7 _x17)
  have h7 : ¬ p 1 6 := fun t => c1348 h h3 h5 _x19 _x22 h0 t
  have h8 : ¬ p 0 2 := fun t => c864 h h5 t h2 h4 h0 h6
  have h9 : ¬ p 2 3 := fun t => c2270 h h0 h4 h2 t _x19 h6
  have h10 : p 4 6 := Classical.byContradiction (fun t => c9053 h _x26 t h8 _x7)
  have h11 : p 1 3 := Classical.byContradiction (fun t => c423 h h1 h8 h9 t h7 _x26)
  have h12 : p 0 3 := Classical.byContradiction (fun t => c8952 h h9 _x26 _x7 t _x17)
  exact c1324 h h3 h12 h11 h0 h6 h10
theorem c9728 (_x14 : ¬ p 2 3) (_x7 : ¬ p 0 7) (_x17 : ¬ p 2 6) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : p 1 5 := Classical.byContradiction (fun t => c8885 h t _x17 _x22 _x19)
  have h1 : p 0 6 := Classical.byContradiction (fun t => c9687 h t _x17 _x19 _x22)
  have h2 : p 1 7 := Classical.byContradiction (fun t => c9726 h t _x7 _x17 _x19 _x22)
  have h3 : p 5 6 := Classical.byContradiction (fun t => c9727 h t _x7 _x17 _x19 _x22)
  have h4 : ¬ p 0 3 := fun t => c1408 h h1 t _x22 h2 h0 h3
  have h5 : ¬ p 4 6 := fun t => c2552 h h2 h0 h3 t _x19 _x22
  have h6 : ¬ p 0 5 := fun t => c9721 h t _x17 _x19 _x22
  have h7 : p 4 5 := Classical.byContradiction (fun t => c9073 h _x14 _x7 h4 t)
  have h8 : p 4 7 := Classical.byContradiction (fun t => c9069 h h6 _x14 h4 t)
  have h9 : ¬ p 0 1 := fun t => c1458 h h1 t h2 h8 h7 h3
  have h10 : ¬ p 1 6 := fun t => c2568 h h2 t h3 h7 _x19 _x22
  exact c9110 h h9 _x14 h5 h4 h10
theorem c9729 (_x7 : ¬ p 0 7) (_x17 : ¬ p 2 6) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 0 5 := fun t => c9721 h t _x17 _x19 _x22
  have h1 : p 2 5 := Classical.byContradiction (fun t => c9708 h t _x17 _x19 _x22)
  have h2 : p 0 6 := Classical.byContradiction (fun t => c9687 h t _x17 _x19 _x22)
  have h3 : p 1 5 := Classical.byContradiction (fun t => c8885 h t _x17 _x22 _x19)
  have h4 : p 1 7 := Classical.byContradiction (fun t => c9726 h t _x7 _x17 _x19 _x22)
  have h5 : p 5 6 := Classical.byContradiction (fun t => c9727 h t _x7 _x17 _x19 _x22)
  have h6 : ¬ p 4 6 := fun t => c2552 h h4 h3 h5 t _x19 _x22
  have h7 : ¬ p 0 3 := fun t => c1408 h h2 t _x22 h4 h3 h5
  have h8 : p 2 3 := Classical.byContradiction (fun t => c9728 h t _x7 _x17 _x19 _x22)
  have h9 : ¬ p 4 7 := fun t => c2270 h h4 h3 h1 h8 _x19 t
  have h10 : ¬ p 0 4 := fun t => c1606 h h2 t _x19 h8 h1 h5
  have h11 : ¬ p 1 6 := fun t => c2422 h h4 t h5 h1 h8 _x22
  have h12 : p 3 6 := Classical.byContradiction (fun t => c9363 h t h0 h6 h7 h9)
  have h13 : p 0 2 := Classical.byContradiction (fun t => c8944 h h0 h6 _x17 h9 t)
  have h14 : p 1 3 := Classical.byContradiction (fun t => c9100 h h10 t _x17 h11 h7)
  exact c430 h h2 h13 h1 h3 h14 h12
theorem c9730 (_x26 : p 5 6) (_x13 : p 1 7) (_x17 : ¬ p 2 6) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : p 0 7 := Classical.byContradiction (fun t => c9729 h t _x17 _x19 _x22)
  have h1 : ¬ p 0 5 := fun t => c9721 h t _x17 _x19 _x22
  have h2 : p 2 5 := Classical.byContradiction (fun t => c9708 h t _x17 _x19 _x22)
  have h3 : p 0 6 := Classical.byContradiction (fun t => c9687 h t _x17 _x19 _x22)
  have h4 : p 1 5 := Classical.byContradiction (fun t => c8885 h t _x17 _x22 _x19)
  have h5 : ¬ p 0 3 := fun t => c1408 h h3 t _x22 _x13 h4 _x26
  have h6 : ¬ p 1 2 := fun t => c1056 h h0 h3 _x26 h2 t _x13
  have h7 : ¬ p 4 5 := fun t => c2040 h h0 h3 _x26 t _x19 _x22
  have h8 : ¬ p 1 3 := fun t => c1438 h h0 h3 _x26 h4 t _x22
  exact c9115 h h8 h6 h5 h1 h7
theorem c9731 (_x9 : ¬ p 1 3) (_x3 : ¬ p 0 3) (_x13 : p 1 7) (_x17 : ¬ p 2 6) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 5 6 := fun t => c9730 h t _x13 _x17 _x19 _x22
  have h1 : p 0 7 := Classical.byContradiction (fun t => c9729 h t _x17 _x19 _x22)
  have h2 : ¬ p 0 5 := fun t => c9721 h t _x17 _x19 _x22
  have h3 : p 2 5 := Classical.byContradiction (fun t => c9708 h t _x17 _x19 _x22)
  have h4 : p 0 6 := Classical.byContradiction (fun t => c9687 h t _x17 _x19 _x22)
  have h5 : p 1 5 := Classical.byContradiction (fun t => c8885 h t _x17 _x22 _x19)
  have h6 : p 1 2 := Classical.byContradiction (fun t => c447 h h2 _x3 _x9 t _x17 h0)
  have h7 : ¬ p 4 5 := fun t => c2190 h _x13 h6 h3 t _x19 _x22
  have h8 : p 3 6 := Classical.byContradiction (fun t => c9228 h h7 h2 _x3 t _x17)
  have h9 : ¬ p 3 5 := fun t => c1436 h h1 h4 h8 t h5 _x13
  have h10 : ¬ p 1 4 := fun t => c1364 h h1 h4 h8 _x19 t _x13
  have h11 : ¬ p 0 2 := fun t => c628 h h4 t h6 _x13 _x22 h8
  exact c9397 h h9 _x9 h2 h11 h10
theorem c9732 (_x3 : ¬ p 0 3) (_x13 : p 1 7) (_x17 : ¬ p 2 6) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 5 6 := fun t => c9730 h t _x13 _x17 _x19 _x22
  have h1 : p 0 7 := Classical.byContradiction (fun t => c9729 h t _x17 _x19 _x22)
  have h2 : ¬ p 0 5 := fun t => c9721 h t _x17 _x19 _x22
  have h3 : p 2 5 := Classical.byContradiction (fun t => c9708 h t _x17 _x19 _x22)
  have h4 : p 0 6 := Classical.byContradiction (fun t => c9687 h t _x17 _x19 _x22)
  have h5 : p 1 5 := Classical.byContradiction (fun t => c8885 h t _x17 _x22 _x19)
  have h6 : p 1 3 := Classical.byContradiction (fun t => c9731 h t _x3 _x13 _x17 _x19 _x22)
  have h7 : ¬ p 0 2 := fun t => c550 h h1 t h3 h5 h6 _x22
  have h8 : ¬ p 4 6 := fun t => c1368 h h1 h4 t _x19 h6 _x13
  have h9 : p 4 7 := Classical.byContradiction (fun t => c8944 h h2 h8 _x17 t h7)
  have h10 : p 2 3 := Classical.byContradiction (fun t => c9067 h h8 h0 _x3 h2 t)
  exact c2270 h _x13 h5 h3 h10 _x19 h9
theorem c9733 (_x9 : p 1 3) (_x3 : p 0 3) (_x26 : ¬ p 5 6) (_x13 : p 1 7) (_x7 : p 0 7) (_x5 : ¬ p 0 5) (_x16 : p 2 5) (_x6 : p 0 6) (_x11 : p 1 5) (_x19 : p 3 4) : False := by
  have h0 : ¬ p 2 3 := fun t => c578 h _x7 _x3 t _x16 _x11 _x13
  have h1 : ¬ p 4 5 := fun t => c1242 h _x7 _x3 _x19 t _x11 _x13
  have h2 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h3 : ¬ p 2 7 := fun t => c570 h _x7 _x3 _x9 _x11 _x16 t
  have h4 : ¬ p 4 6 := fun t => c1368 h _x7 _x6 t _x19 _x9 _x13
  have h5 : p 0 4 := Classical.byContradiction (fun t => c9012 h h4 _x26 t h2 h3)
  have h6 : p 3 6 := Classical.byContradiction (fun t => c8981 h h4 h0 h3 h1 t)
  have h7 : p 4 7 := Classical.byContradiction (fun t => c1915 h _x5 h2 h3 t h4 _x26)
  exact c1354 h _x6 h5 h7 _x13 _x9 h6
theorem c9734 (_x13 : p 1 7) (_x17 : ¬ p 2 6) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : p 0 7 := Classical.byContradiction (fun t => c9729 h t _x17 _x19 _x22)
  have h1 : ¬ p 0 5 := fun t => c9721 h t _x17 _x19 _x22
  have h2 : p 2 5 := Classical.byContradiction (fun t => c9708 h t _x17 _x19 _x22)
  have h3 : p 0 6 := Classical.byContradiction (fun t => c9687 h t _x17 _x19 _x22)
  have h4 : p 1 5 := Classical.byContradiction (fun t => c8885 h t _x17 _x22 _x19)
  have h5 : ¬ p 5 6 := fun t => c9730 h t _x13 _x17 _x19 _x22
  have h6 : p 0 3 := Classical.byContradiction (fun t => c9732 h t _x13 _x17 _x19 _x22)
  have h7 : ¬ p 0 2 := fun t => c5541 h h6 t
  have h8 : ¬ p 4 5 := fun t => c1242 h h0 h6 _x19 t h4 _x13
  have h9 : ¬ p 2 3 := fun t => c578 h h0 h6 t h2 h4 _x13
  have h10 : ¬ p 1 3 := fun t => c9733 h t h6 h5 _x13 h0 h1 h2 h3 h4 _x19
  have h11 : p 1 6 := Classical.byContradiction (fun t => c423 h h1 h7 h9 h10 t h5)
  have h12 : p 1 4 := Classical.byContradiction (fun t => c2099 h t h10 h9 _x17 h5 h8)
  exact c1360 h h0 h3 h11 h12 _x19 _x22
theorem c9735 (_x26 : ¬ p 5 6) (_x17 : ¬ p 2 6) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 1 7 := fun t => c9734 h t _x17 _x19 _x22
  have h1 : p 0 7 := Classical.byContradiction (fun t => c9729 h t _x17 _x19 _x22)
  have h2 : ¬ p 0 5 := fun t => c9721 h t _x17 _x19 _x22
  have h3 : p 2 5 := Classical.byContradiction (fun t => c9708 h t _x17 _x19 _x22)
  have h4 : p 0 6 := Classical.byContradiction (fun t => c9687 h t _x17 _x19 _x22)
  have h5 : p 1 5 := Classical.byContradiction (fun t => c8885 h t _x17 _x22 _x19)
  have h6 : p 1 4 := Classical.byContradiction (fun t => c8967 h _x26 h0 _x17 t)
  have h7 : ¬ p 2 7 := fun t => c2260 h h5 h6 _x19 _x22 t h3
  have h8 : ¬ p 1 6 := fun t => c1360 h h1 h4 t h6 _x19 _x22
  have h9 : p 0 1 := Classical.byContradiction (fun t => c1003 h h2 t h0 h7 _x17 _x26)
  have h10 : p 4 5 := Classical.byContradiction (fun t => c8964 h h0 t _x17 h8)
  exact c1206 h h1 h9 h5 h10 _x19 _x22
theorem c9736 (_x17 : ¬ p 2 6) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : p 1 5 := Classical.byContradiction (fun t => c8885 h t _x17 _x22 _x19)
  have h1 : p 0 6 := Classical.byContradiction (fun t => c9687 h t _x17 _x19 _x22)
  have h2 : p 2 5 := Classical.byContradiction (fun t => c9708 h t _x17 _x19 _x22)
  have h3 : p 0 7 := Classical.byContradiction (fun t => c9729 h t _x17 _x19 _x22)
  have h4 : ¬ p 1 7 := fun t => c9734 h t _x17 _x19 _x22
  have h5 : p 5 6 := Classical.byContradiction (fun t => c9735 h t _x17 _x19 _x22)
  have h6 : ¬ p 2 3 := fun t => c1894 h h3 h1 h5 h2 t _x22
  have h7 : ¬ p 4 5 := fun t => c2040 h h3 h1 h5 t _x19 _x22
  have h8 : ¬ p 1 3 := fun t => c1438 h h3 h1 h5 h0 t _x22
  exact c9091 h h6 h4 h7 h8
theorem c9737 (_x11 : p 1 5) (_x7 : p 0 7) (_x6 : p 0 6) (_x26 : p 5 6) (_x13 : ¬ p 1 7) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 4 5 := fun t => c2040 h _x7 _x6 _x26 t _x19 _x22
  have h1 : p 2 6 := Classical.byContradiction (fun t => c9736 h t _x19 _x22)
  have h2 : ¬ p 1 3 := fun t => c1438 h _x7 _x6 _x26 _x11 t _x22
  have h3 : p 2 3 := Classical.byContradiction (fun t => c9091 h t _x13 h0 h2)
  have h4 : ¬ p 1 4 := fun t => c2136 h _x11 t _x19 h3 h1 _x26
  have h5 : ¬ p 2 5 := fun t => c1894 h _x7 _x6 _x26 t h3 _x22
  have h6 : ¬ p 0 5 := fun t => c1878 h _x7 t _x26 h1 h3 _x22
  have h7 : p 0 3 := Classical.byContradiction (fun t => c9111 h h5 h2 h4 h6 t)
  exact c9722 h h7 _x26 _x13 h6 _x6 _x11 _x19
theorem c9738 (_x9 : ¬ p 1 3) (_x7 : p 0 7) (_x6 : p 0 6) (_x26 : p 5 6) (_x13 : ¬ p 1 7) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 1 5 := fun t => c9737 h t _x7 _x6 _x26 _x13 _x19 _x22
  have h1 : ¬ p 4 5 := fun t => c2040 h _x7 _x6 _x26 t _x19 _x22
  have h2 : p 2 6 := Classical.byContradiction (fun t => c9736 h t _x19 _x22)
  have h3 : p 2 3 := Classical.byContradiction (fun t => c9091 h t _x13 h1 _x9)
  have h4 : ¬ p 4 7 := fun t => c1814 h _x7 _x6 h2 h3 _x19 t
  have h5 : ¬ p 0 5 := fun t => c1878 h _x7 t _x26 h2 h3 _x22
  have h6 : p 0 2 := Classical.byContradiction (fun t => c9417 h h5 _x13 h0 t h4)
  have h7 : p 0 3 := Classical.byContradiction (fun t => c1233 h h5 t _x9 _x13 h4 h1)
  exact c9541 h h7 h6
theorem c9739 (_x2 : p 0 2) (_x16 : ¬ p 2 5) (_x9 : p 1 3) (_x7 : p 0 7) (_x13 : ¬ p 1 7) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : p 2 6 := Classical.byContradiction (fun t => c9736 h t _x19 _x22)
  have h1 : ¬ p 1 6 := fun t => c634 h _x7 _x2 h0 t _x9 _x22
  have h2 : ¬ p 4 6 := fun t => c1766 h _x7 _x2 h0 t _x19 _x22
  exact c9092 h h2 _x16 _x13 h1
theorem c9740 (_x5 : ¬ p 0 5) (_x2 : ¬ p 0 2) (_x16 : ¬ p 2 5) (_x8 : ¬ p 1 2) (_x11 : ¬ p 1 5) (_x23 : ¬ p 4 5) (_x7 : p 0 7) (_x6 : p 0 6) (_x13 : ¬ p 1 7) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : p 0 4 := Classical.byContradiction (fun t => c9004 h t _x8 _x2 _x23 _x13)
  have h1 : p 0 1 := Classical.byContradiction (fun t => c9097 h t _x13 _x2 _x23)
  have h2 : p 2 6 := Classical.byContradiction (fun t => c9736 h t _x19 _x22)
  have h3 : p 4 7 := Classical.byContradiction (fun t => c849 h _x5 _x2 _x8 _x13 t _x23)
  have h4 : p 1 4 := Classical.byContradiction (fun t => c9044 h _x13 _x2 _x5 t)
  have h5 : ¬ p 2 3 := fun t => c1812 h _x6 h0 h3 _x22 t h2
  have h6 : ¬ p 1 6 := fun t => c9692 h t _x7 h3 _x5 _x16 _x6 _x19 _x22
  have h7 : ¬ p 3 6 := fun t => c1304 h _x6 h1 h4 h3 _x22 t
  exact c9216 h h5 _x23 h7 _x11 h6
theorem c9741 (_x16 : ¬ p 2 5) (_x7 : p 0 7) (_x6 : p 0 6) (_x26 : p 5 6) (_x13 : ¬ p 1 7) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : p 2 6 := Classical.byContradiction (fun t => c9736 h t _x19 _x22)
  have h1 : p 1 3 := Classical.byContradiction (fun t => c9738 h t _x7 _x6 _x26 _x13 _x19 _x22)
  have h2 : ¬ p 1 2 := fun t => c666 h _x7 _x6 h0 t h1 _x22
  have h3 : ¬ p 1 5 := fun t => c9737 h t _x7 _x6 _x26 _x13 _x19 _x22
  have h4 : ¬ p 4 5 := fun t => c2040 h _x7 _x6 _x26 t _x19 _x22
  have h5 : ¬ p 0 2 := fun t => c9739 h t _x16 h1 _x7 _x13 _x19 _x22
  have h6 : p 0 1 := Classical.byContradiction (fun t => c9097 h t _x13 h5 h4)
  have h7 : ¬ p 2 7 := fun t => c608 h _x6 h6 h1 _x22 t h0
  have h8 : p 0 5 := Classical.byContradiction (fun t => c9740 h t h5 _x16 h2 h3 h4 _x7 _x6 _x13 _x19 _x22)
  have h9 : ¬ p 4 6 := fun t => c2024 h _x7 h8 _x26 t _x19 _x22
  have h10 : ¬ p 1 6 := fun t => c1422 h _x7 h8 _x26 t h1 _x22
  exact c9099 h h9 h7 h10 h3
theorem c9742 (_x7 : p 0 7) (_x6 : p 0 6) (_x26 : p 5 6) (_x13 : ¬ p 1 7) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : p 2 6 := Classical.byContradiction (fun t => c9736 h t _x19 _x22)
  have h1 : ¬ p 4 5 := fun t => c2040 h _x7 _x6 _x26 t _x19 _x22
  have h2 : ¬ p 1 5 := fun t => c9737 h t _x7 _x6 _x26 _x13 _x19 _x22
  have h3 : p 1 3 := Classical.byContradiction (fun t => c9738 h t _x7 _x6 _x26 _x13 _x19 _x22)
  have h4 : ¬ p 1 2 := fun t => c666 h _x7 _x6 h0 t h3 _x22
  have h5 : p 2 5 := Classical.byContradiction (fun t => c9741 h t _x7 _x6 _x26 _x13 _x19 _x22)
  have h6 : ¬ p 3 5 := fun t => c1888 h _x7 _x6 h0 h5 t _x22
  have h7 : ¬ p 2 3 := fun t => c1894 h _x7 _x6 _x26 h5 t _x22
  have h8 : p 4 7 := Classical.byContradiction (fun t => c9386 h _x13 h7 t h2 h6)
  have h9 : p 1 4 := Classical.byContradiction (fun t => c9084 h _x13 h7 h6 t)
  have h10 : ¬ p 1 6 := fun t => c1358 h _x7 _x6 t h3 _x19 h8
  have h11 : ¬ p 4 6 := fun t => c1366 h _x7 _x6 t h9 h3 _x22
  exact c2045 h h10 h4 h7 h6 h1 h11
theorem c9743 (_x23 : ¬ p 4 5) (_x12 : ¬ p 1 6) (_x16 : p 2 5) (_x9 : p 1 3) (_x11 : ¬ p 1 5) (_x7 : ¬ p 0 7) (_x26 : p 5 6) (_x13 : ¬ p 1 7) (_x22 : p 3 7) : False := by
  have h0 : p 0 2 := Classical.byContradiction (fun t => c9238 h _x13 _x23 t _x7 _x11)
  have h1 : ¬ p 0 3 := fun t => c5541 h t h0
  have h2 : p 3 6 := Classical.byContradiction (fun t => c9316 h t h1 _x7 _x12 _x11)
  have h3 : p 2 3 := Classical.byContradiction (fun t => c9073 h t _x7 h1 _x23)
  have h4 : ¬ p 0 1 := fun t => c384 h h0 t _x9 h2 _x26 _x16
  have h5 : p 2 7 := Classical.byContradiction (fun t => c9000 h h4 t _x23 _x7 _x11)
  have h6 : ¬ p 4 6 := fun t => c7913 h _x22 h3 h4 _x11 t _x16 h5 h1 _x26
  exact c9352 h h4 _x23 _x12 _x7 h6
theorem c9744 (_x23 : p 4 5) (_x16 : p 2 5) (_x9 : p 1 3) (_x11 : ¬ p 1 5) (_x6 : p 0 6) (_x26 : p 5 6) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : p 2 6 := Classical.byContradiction (fun t => c9736 h t _x19 _x22)
  have h1 : ¬ p 2 7 := fun t => c2640 h t h0 _x26 _x23 _x19 _x22
  have h2 : ¬ p 0 3 := fun t => c1578 h _x6 t _x19 _x23 _x16 h0
  have h3 : ¬ p 0 1 := fun t => c1058 h _x6 t _x9 _x19 _x23 _x26
  have h4 : p 0 4 := Classical.byContradiction (fun t => c9304 h t h1 _x11 h3)
  have h5 : p 2 3 := Classical.byContradiction (fun t => c9302 h t h1 h3 _x11 h2)
  exact c1606 h _x6 h4 _x19 h5 _x16 _x26
theorem c9745 (_x16 : p 2 5) (_x9 : p 1 3) (_x11 : ¬ p 1 5) (_x6 : p 0 6) (_x26 : p 5 6) (_x13 : ¬ p 1 7) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 0 7 := fun t => c9742 h t _x6 _x26 _x13 _x19 _x22
  have h1 : p 2 6 := Classical.byContradiction (fun t => c9736 h t _x19 _x22)
  have h2 : ¬ p 4 5 := fun t => c9744 h t _x16 _x9 _x11 _x6 _x26 _x19 _x22
  have h3 : p 0 2 := Classical.byContradiction (fun t => c9238 h _x13 h2 t h0 _x11)
  have h4 : p 1 6 := Classical.byContradiction (fun t => c9743 h h2 t _x16 _x9 _x11 h0 _x26 _x13 _x22)
  have h5 : ¬ p 0 3 := fun t => c5541 h t h3
  have h6 : ¬ p 2 7 := fun t => c2392 h h4 _x9 _x22 t _x16 _x26
  have h7 : ¬ p 3 5 := fun t => c434 h _x6 h3 _x16 t _x9 h4
  have h8 : ¬ p 0 4 := fun t => c198 h t h3 h1 h4 _x9 _x19
  exact c9132 h h8 h6 h7 h5
theorem c9747 (_x2 : ¬ p 0 2) (_x18 : ¬ p 2 7) (_x16 : ¬ p 2 5) (_x9 : p 1 3) (_x11 : ¬ p 1 5) (_x7 : ¬ p 0 7) (_x6 : p 0 6) (_x26 : p 5 6) (_x13 : ¬ p 1 7) (_x19 : p 3 4) : False := by
  have h0 : p 0 4 := Classical.byContradiction (fun t => c9198 h t _x16 _x11 _x13 _x7)
  have h1 : p 1 4 := Classical.byContradiction (fun t => c9043 h _x2 _x7 _x11 t)
  have h2 : p 4 5 := Classical.byContradiction (fun t => c9238 h _x13 t _x2 _x7 _x11)
  have h3 : ¬ p 3 5 := fun t => c1142 h _x6 h0 h1 _x9 t _x26
  have h4 : ¬ p 0 3 := fun t => c1106 h _x6 t _x9 h1 h2 _x26
  have h5 : ¬ p 0 1 := fun t => c1058 h _x6 t _x9 _x19 h2 _x26
  exact c519 h h4 h5 _x13 _x18 _x16 h3
theorem c9748 (_x9 : p 1 3) (_x11 : ¬ p 1 5) (_x6 : p 0 6) (_x26 : p 5 6) (_x13 : ¬ p 1 7) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 0 7 := fun t => c9742 h t _x6 _x26 _x13 _x19 _x22
  have h1 : p 2 6 := Classical.byContradiction (fun t => c9736 h t _x19 _x22)
  have h2 : ¬ p 2 5 := fun t => c9745 h t _x9 _x11 _x6 _x26 _x13 _x19 _x22
  have h3 : p 0 4 := Classical.byContradiction (fun t => c9198 h t h2 _x11 _x13 h0)
  have h4 : ¬ p 2 7 := fun t => c1804 h _x6 h3 _x19 _x22 t h1
  have h5 : ¬ p 1 2 := fun t => c238 h _x6 h3 _x19 _x9 t h1
  have h6 : p 0 2 := Classical.byContradiction (fun t => c9747 h t h4 h2 _x9 _x11 h0 _x6 _x26 _x13 _x19)
  have h7 : ¬ p 0 3 := fun t => c5541 h t h6
  have h8 : ¬ p 3 5 := fun t => c1558 h h3 h6 h1 _x26 t _x19
  exact c581 h h0 h7 h8 _x11 h5 h4
theorem c9749 (_x2 : p 0 2) (_x18 : ¬ p 2 7) (_x4 : p 0 4) (_x9 : ¬ p 1 3) (_x11 : ¬ p 1 5) (_x7 : ¬ p 0 7) (_x6 : p 0 6) (_x26 : p 5 6) (_x17 : p 2 6) (_x19 : p 3 4) : False := by
  have h0 : ¬ p 0 3 := fun t => c5541 h t _x2
  have h1 : ¬ p 3 5 := fun t => c1558 h _x4 _x2 _x17 _x26 t _x19
  have h2 : p 2 5 := Classical.byContradiction (fun t => c569 h _x7 h0 _x9 _x11 t _x18)
  have h3 : p 1 4 := Classical.byContradiction (fun t => c9112 h _x9 _x18 _x7 h0 t)
  have h4 : p 1 2 := Classical.byContradiction (fun t => c581 h _x7 h0 h1 _x11 t _x18)
  exact c758 h _x6 _x4 h3 h4 h2 _x26
theorem c9750 (_x4 : p 0 4) (_x11 : ¬ p 1 5) (_x6 : p 0 6) (_x26 : p 5 6) (_x13 : ¬ p 1 7) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 1 3 := fun t => c9748 h t _x11 _x6 _x26 _x13 _x19 _x22
  have h1 : ¬ p 0 7 := fun t => c9742 h t _x6 _x26 _x13 _x19 _x22
  have h2 : p 2 6 := Classical.byContradiction (fun t => c9736 h t _x19 _x22)
  have h3 : ¬ p 2 7 := fun t => c1804 h _x6 _x4 _x19 _x22 t h2
  have h4 : ¬ p 0 2 := fun t => c9749 h t h3 _x4 h0 _x11 h1 _x6 _x26 h2 _x19
  have h5 : p 4 5 := Classical.byContradiction (fun t => c9238 h _x13 t h4 h1 _x11)
  have h6 : p 0 3 := Classical.byContradiction (fun t => c9014 h h0 h3 _x11 h4 t)
  have h7 : p 2 3 := Classical.byContradiction (fun t => c9309 h h0 t _x11 h1 h4)
  exact c1572 h _x4 h6 h7 h2 _x26 h5
theorem c9751 (_x2 : ¬ p 0 2) (_x11 : ¬ p 1 5) (_x6 : p 0 6) (_x26 : p 5 6) (_x13 : ¬ p 1 7) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 1 3 := fun t => c9748 h t _x11 _x6 _x26 _x13 _x19 _x22
  have h1 : ¬ p 0 7 := fun t => c9742 h t _x6 _x26 _x13 _x19 _x22
  have h2 : ¬ p 0 4 := fun t => c9750 h t _x11 _x6 _x26 _x13 _x19 _x22
  have h3 : p 2 3 := Classical.byContradiction (fun t => c9155 h t h2 h1 _x13 h0)
  have h4 : p 1 2 := Classical.byContradiction (fun t => c9057 h t h2 _x11 h1)
  have h5 : p 2 6 := Classical.byContradiction (fun t => c9736 h t _x19 _x22)
  have h6 : p 1 4 := Classical.byContradiction (fun t => c9043 h _x2 h1 _x11 t)
  have h7 : p 4 5 := Classical.byContradiction (fun t => c9238 h _x13 t _x2 h1 _x11)
  have h8 : ¬ p 0 3 := fun t => c222 h _x6 t _x19 h6 h4 h5
  have h9 : ¬ p 4 7 := fun t => c2586 h h5 h3 _x22 t h7 _x26
  exact c9105 h h0 _x13 h8 h9 _x2
theorem c9752 (_x11 : ¬ p 1 5) (_x6 : p 0 6) (_x26 : p 5 6) (_x13 : ¬ p 1 7) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 0 7 := fun t => c9742 h t _x6 _x26 _x13 _x19 _x22
  have h1 : ¬ p 1 3 := fun t => c9748 h t _x11 _x6 _x26 _x13 _x19 _x22
  have h2 : ¬ p 0 4 := fun t => c9750 h t _x11 _x6 _x26 _x13 _x19 _x22
  have h3 : p 2 3 := Classical.byContradiction (fun t => c9155 h t h2 h0 _x13 h1)
  have h4 : p 0 2 := Classical.byContradiction (fun t => c9751 h t _x11 _x6 _x26 _x13 _x19 _x22)
  have h5 : ¬ p 0 3 := fun t => c5541 h t h4
  have h6 : ¬ p 4 5 := fun t => c1514 h _x6 h4 h3 _x19 t _x26
  exact c9361 h h2 h5 h6 _x13 h1
theorem c9753 (_x23 : ¬ p 4 5) (_x3 : ¬ p 0 3) (_x9 : ¬ p 1 3) (_x11 : p 1 5) (_x7 : ¬ p 0 7) (_x26 : p 5 6) (_x13 : ¬ p 1 7) (_x17 : p 2 6) (_x19 : p 3 4) : False := by
  have h0 : p 1 4 := Classical.byContradiction (fun t => c9404 h _x9 _x3 _x7 t _x23)
  have h1 : p 2 3 := Classical.byContradiction (fun t => c9091 h t _x13 _x23 _x9)
  exact c2136 h _x11 h0 _x19 h1 _x17 _x26
theorem c9754 (_x2 : p 0 2) (_x9 : ¬ p 1 3) (_x6 : p 0 6) (_x26 : p 5 6) (_x13 : ¬ p 1 7) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : p 1 5 := Classical.byContradiction (fun t => c9752 h t _x6 _x26 _x13 _x19 _x22)
  have h1 : ¬ p 0 7 := fun t => c9742 h t _x6 _x26 _x13 _x19 _x22
  have h2 : p 2 6 := Classical.byContradiction (fun t => c9736 h t _x19 _x22)
  have h3 : ¬ p 0 3 := fun t => c5541 h t _x2
  have h4 : p 4 5 := Classical.byContradiction (fun t => c9753 h t h3 _x9 h0 h1 _x26 _x13 h2 _x19)
  have h5 : ¬ p 2 7 := fun t => c2640 h t h2 _x26 h4 _x19 _x22
  have h6 : p 0 4 := Classical.byContradiction (fun t => c9101 h _x9 _x13 t h5 h3)
  have h7 : p 1 4 := Classical.byContradiction (fun t => c9112 h _x9 h5 h1 h3 t)
  exact c756 h h6 _x2 h2 _x26 h0 h7
theorem c9755 (_x3 : ¬ p 0 3) (_x9 : ¬ p 1 3) (_x6 : p 0 6) (_x26 : p 5 6) (_x13 : ¬ p 1 7) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 0 2 := fun t => c9754 h t _x9 _x6 _x26 _x13 _x19 _x22
  have h1 : p 1 5 := Classical.byContradiction (fun t => c9752 h t _x6 _x26 _x13 _x19 _x22)
  have h2 : ¬ p 0 7 := fun t => c9742 h t _x6 _x26 _x13 _x19 _x22
  have h3 : p 2 6 := Classical.byContradiction (fun t => c9736 h t _x19 _x22)
  have h4 : p 4 7 := Classical.byContradiction (fun t => c9105 h _x9 _x13 _x3 t h0)
  have h5 : p 2 5 := Classical.byContradiction (fun t => c9160 h t _x13 _x9 h0 _x3)
  have h6 : p 4 5 := Classical.byContradiction (fun t => c9753 h t _x3 _x9 h1 h2 _x26 _x13 h3 _x19)
  have h7 : ¬ p 3 6 := fun t => c2620 h h3 h5 h6 h4 _x22 t
  have h8 : ¬ p 2 7 := fun t => c2640 h t h3 _x26 h6 _x19 _x22
  have h9 : ¬ p 2 3 := fun t => c2586 h h3 t _x22 h4 h6 _x26
  have h10 : p 1 6 := Classical.byContradiction (fun t => c641 h _x3 h0 h8 _x13 t h7)
  have h11 : p 0 4 := Classical.byContradiction (fun t => c9101 h _x9 _x13 t h8 _x3)
  have h12 : p 1 4 := Classical.byContradiction (fun t => c9112 h _x9 h8 h2 _x3 t)
  have h13 : p 0 5 := Classical.byContradiction (fun t => c9373 h _x9 h9 _x13 t h0)
  exact c764 h h13 h11 h12 h10 h3 h5
theorem c9756 (_x9 : ¬ p 1 3) (_x6 : p 0 6) (_x26 : p 5 6) (_x13 : ¬ p 1 7) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : p 1 5 := Classical.byContradiction (fun t => c9752 h t _x6 _x26 _x13 _x19 _x22)
  have h1 : ¬ p 0 7 := fun t => c9742 h t _x6 _x26 _x13 _x19 _x22
  have h2 : p 2 6 := Classical.byContradiction (fun t => c9736 h t _x19 _x22)
  have h3 : ¬ p 0 2 := fun t => c9754 h t _x9 _x6 _x26 _x13 _x19 _x22
  have h4 : p 0 3 := Classical.byContradiction (fun t => c9755 h t _x9 _x6 _x26 _x13 _x19 _x22)
  have h5 : ¬ p 1 4 := fun t => c1118 h _x6 h4 _x19 t h0 _x26
  have h6 : p 0 5 := Classical.byContradiction (fun t => c9722 h h4 _x26 _x13 t _x6 h0 _x19)
  have h7 : ¬ p 2 7 := fun t => c1866 h h6 h4 _x22 t h2 _x26
  have h8 : p 3 5 := Classical.byContradiction (fun t => c8924 h t _x9 h7 h5)
  have h9 : ¬ p 1 2 := fun t => c462 h _x6 h4 h8 h0 t h2
  have h10 : p 4 5 := Classical.byContradiction (fun t => c9405 h h9 t h3 h1 h5)
  have h11 : ¬ p 4 7 := fun t => c1986 h _x6 h4 _x22 t h10 _x26
  have h12 : ¬ p 2 3 := fun t => c1632 h _x6 h6 h10 _x19 t h2
  exact c301 h h1 h3 h12 _x9 h5 h11
end A5.SixCert
