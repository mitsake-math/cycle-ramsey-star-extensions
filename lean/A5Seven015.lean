import A5Seven014
namespace A5.SevenCert
variable {p : Coloring} (h : Bad p)
include h
theorem c3527 (_x41 : ¬ p true 4 6) (_x30 : ¬ p true 1 4) (_x31 : p true 1 5) (_x39 : p true 3 6) (_x37 : ¬ p true 3 4) (_x33 : p true 2 3) (_x29 : p true 1 3) (_x42 : p true 5 6) (_x38 : p true 3 5) (_x34 : ¬ p true 2 4) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x28 : p true 1 2) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c3526 h t _x41 _x30 _x31 _x39 _x37 _x33 _x29 _x42 _x38 _x34 _x36 _x28)
  have h1 : ¬ p true 0 2 := fun t => c285 h t h0 _x29 _x39 _x42 _x35
  have h2 : ¬ p true 0 5 := fun t => c277 h t h0 _x29 _x33 _x36 _x42
  have h3 : ¬ p true 0 6 := fun t => c275 h t h0 _x29 _x33 _x35 _x42
  have h4 : ¬ p true 0 3 := fun t => c289 h t h0 _x31 _x35 _x36 _x39
  exact c1040 h h1 h4 h2 h3 _x30 _x34 _x37 _x41
theorem c3528 (_x26 : ¬ p true 0 5) (_x23 : ¬ p true 0 2) (_x22 : ¬ p true 0 1) (_x40 : ¬ p true 4 5) (_x30 : ¬ p true 1 4) (_x31 : p true 1 5) (_x37 : ¬ p true 3 4) (_x38 : p true 3 5) (_x34 : ¬ p true 2 4) (_x36 : p true 2 6) (_x28 : p true 1 2) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c1051 h _x22 _x23 _x26 t _x30 _x34 _x37 _x40)
  have h1 : p true 0 3 := Classical.byContradiction (fun t => c1061 h _x22 _x23 t _x26 _x30 _x34 _x37 _x40)
  exact c363 h h0 h1 _x38 _x31 _x28 _x36
theorem c3529 (_x23 : ¬ p true 0 2) (_x22 : ¬ p true 0 1) (_x40 : ¬ p true 4 5) (_x30 : ¬ p true 1 4) (_x31 : p true 1 5) (_x37 : ¬ p true 3 4) (_x33 : p true 2 3) (_x29 : p true 1 3) (_x42 : p true 5 6) (_x38 : p true 3 5) (_x34 : ¬ p true 2 4) (_x36 : p true 2 6) (_x28 : p true 1 2) : False := by
  have h0 : p true 0 5 := Classical.byContradiction (fun t => c3528 h t _x23 _x22 _x40 _x30 _x31 _x37 _x38 _x34 _x36 _x28)
  have h1 : ¬ p true 0 3 := fun t => c349 h h0 t _x29 _x28 _x36 _x42
  have h2 : ¬ p true 0 6 := fun t => c373 h t h0 _x31 _x29 _x33 _x36
  exact c1056 h _x22 _x23 h1 h2 _x30 _x34 _x37 _x40
theorem c3530 (_x22 : ¬ p true 0 1) (_x40 : ¬ p true 4 5) (_x30 : ¬ p true 1 4) (_x31 : p true 1 5) (_x39 : p true 3 6) (_x37 : ¬ p true 3 4) (_x33 : p true 2 3) (_x29 : p true 1 3) (_x42 : p true 5 6) (_x38 : p true 3 5) (_x34 : ¬ p true 2 4) (_x36 : p true 2 6) (_x28 : p true 1 2) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c3529 h t _x22 _x40 _x30 _x31 _x37 _x33 _x29 _x42 _x38 _x34 _x36 _x28)
  have h1 : ¬ p true 0 6 := fun t => c323 h t h0 _x33 _x29 _x31 _x42
  have h2 : ¬ p true 0 5 := fun t => c343 h t h0 _x36 _x39 _x29 _x31
  have h3 : ¬ p true 0 3 := fun t => c345 h t h0 _x36 _x42 _x31 _x29
  exact c1046 h _x22 h3 h2 h1 _x30 _x34 _x37 _x40
theorem c3531 (_x30 : ¬ p true 1 4) (_x31 : p true 1 5) (_x28 : p true 1 2) (_x39 : p true 3 6) (_x37 : ¬ p true 3 4) (_x33 : p true 2 3) (_x29 : p true 1 3) (_x42 : p true 5 6) (_x38 : p true 3 5) (_x34 : ¬ p true 2 4) (_x36 : p true 2 6) (_x35 : p true 2 5) : False := by
  have h0 : p true 4 6 := Classical.byContradiction (fun t => c3527 h t _x30 _x31 _x39 _x37 _x33 _x29 _x42 _x38 _x34 _x36 _x35 _x28)
  have h1 : ¬ p true 4 5 := fun t => c785 h _x29 _x28 _x36 h0 t _x38
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c3530 h t h1 _x30 _x31 _x39 _x37 _x33 _x29 _x42 _x38 _x34 _x36 _x28)
  have h3 : ¬ p true 0 2 := fun t => c285 h t h2 _x29 _x39 _x42 _x35
  have h4 : ¬ p true 0 5 := fun t => c277 h t h2 _x29 _x33 _x36 _x42
  have h5 : ¬ p true 0 6 := fun t => c275 h t h2 _x29 _x33 _x35 _x42
  have h6 : ¬ p true 0 3 := fun t => c289 h t h2 _x31 _x35 _x36 _x39
  exact c1041 h h3 h6 h4 h5 _x30 _x34 _x37 h1
theorem c3532 (_x26 : ¬ p true 0 5) (_x23 : ¬ p true 0 2) (_x22 : ¬ p true 0 1) (_x40 : ¬ p true 4 5) (_x41 : ¬ p true 4 6) (_x31 : p true 1 5) (_x37 : ¬ p true 3 4) (_x38 : p true 3 5) (_x34 : ¬ p true 2 4) (_x36 : p true 2 6) (_x28 : p true 1 2) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c1047 h _x22 _x23 _x26 t _x34 _x37 _x40 _x41)
  have h1 : p true 0 3 := Classical.byContradiction (fun t => c1057 h _x22 _x23 t _x26 _x34 _x37 _x40 _x41)
  exact c363 h h0 h1 _x38 _x31 _x28 _x36
theorem c3533 (_x23 : ¬ p true 0 2) (_x22 : ¬ p true 0 1) (_x40 : ¬ p true 4 5) (_x41 : ¬ p true 4 6) (_x31 : p true 1 5) (_x37 : ¬ p true 3 4) (_x33 : p true 2 3) (_x29 : p true 1 3) (_x42 : p true 5 6) (_x38 : p true 3 5) (_x34 : ¬ p true 2 4) (_x36 : p true 2 6) (_x28 : p true 1 2) : False := by
  have h0 : p true 0 5 := Classical.byContradiction (fun t => c3532 h t _x23 _x22 _x40 _x41 _x31 _x37 _x38 _x34 _x36 _x28)
  have h1 : ¬ p true 0 3 := fun t => c349 h h0 t _x29 _x28 _x36 _x42
  have h2 : ¬ p true 0 6 := fun t => c373 h t h0 _x31 _x29 _x33 _x36
  exact c1052 h _x22 _x23 h1 h2 _x34 _x37 _x40 _x41
theorem c3534 (_x22 : ¬ p true 0 1) (_x40 : ¬ p true 4 5) (_x41 : ¬ p true 4 6) (_x31 : p true 1 5) (_x39 : p true 3 6) (_x37 : ¬ p true 3 4) (_x33 : p true 2 3) (_x29 : p true 1 3) (_x42 : p true 5 6) (_x38 : p true 3 5) (_x34 : ¬ p true 2 4) (_x36 : p true 2 6) (_x28 : p true 1 2) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c3533 h t _x22 _x40 _x41 _x31 _x37 _x33 _x29 _x42 _x38 _x34 _x36 _x28)
  have h1 : ¬ p true 0 6 := fun t => c323 h t h0 _x33 _x29 _x31 _x42
  have h2 : ¬ p true 0 5 := fun t => c343 h t h0 _x36 _x39 _x29 _x31
  have h3 : ¬ p true 0 3 := fun t => c345 h t h0 _x36 _x42 _x31 _x29
  exact c1042 h _x22 h3 h2 h1 _x34 _x37 _x40 _x41
theorem c3535 (_x31 : p true 1 5) (_x39 : p true 3 6) (_x28 : p true 1 2) (_x35 : p true 2 5) (_x37 : ¬ p true 3 4) (_x33 : p true 2 3) (_x29 : p true 1 3) (_x42 : p true 5 6) (_x38 : p true 3 5) (_x34 : ¬ p true 2 4) (_x36 : p true 2 6) : False := by
  have h0 : p true 1 4 := Classical.byContradiction (fun t => c3531 h t _x31 _x28 _x39 _x37 _x33 _x29 _x42 _x38 _x34 _x36 _x35)
  have h1 : ¬ p true 4 6 := fun t => c813 h h0 _x29 _x38 _x35 _x36 t
  have h2 : ¬ p true 4 5 := fun t => c753 h h0 _x28 _x33 _x39 _x42 t
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c3534 h t h2 h1 _x31 _x39 _x37 _x33 _x29 _x42 _x38 _x34 _x36 _x28)
  have h4 : ¬ p true 0 2 := fun t => c285 h t h3 _x29 _x39 _x42 _x35
  have h5 : ¬ p true 0 5 := fun t => c277 h t h3 _x29 _x33 _x36 _x42
  have h6 : ¬ p true 0 6 := fun t => c275 h t h3 _x29 _x33 _x35 _x42
  have h7 : ¬ p true 0 3 := fun t => c289 h t h3 _x31 _x35 _x36 _x39
  exact c1037 h h4 h7 h5 h6 _x34 _x37 h2 h1
theorem c3536 (_x33 : p true 2 3) (_x11 : p false 1 6) (_x29 : p true 1 3) (_x42 : p true 5 6) (_x38 : p true 3 5) (_x34 : ¬ p true 2 4) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x28 : p true 1 2) (_x6 : p false 0 6) (_x5 : p false 0 5) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h1 : ¬ p true 3 4 := fun t => c3522 h t _x33 _x11 _x29 _x42 _x38 _x34 _x36 _x35 _x28 _x5 _x3 _x2
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h1)
  have h3 : ¬ p false 3 6 := fun t => c184 h _x2 _x1 _x11 t h2 h0
  have h4 : p true 3 6 := Classical.byContradiction (fun t => c18 h h3 t)
  have h5 : ¬ p false 1 5 := fun t => c3523 h t h2 _x11 _x29 _x38 h0 _x36 _x28 _x6 _x5 _x3 _x2
  have h6 : p true 1 5 := Classical.byContradiction (fun t => c10 h h5 t)
  exact c3535 h h6 h4 _x28 _x35 h1 _x33 _x29 _x42 _x38 _x34 _x36
theorem c3537 (_x11 : p false 1 6) (_x29 : p true 1 3) (_x42 : p true 5 6) (_x38 : p true 3 5) (_x34 : ¬ p true 2 4) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x28 : p true 1 2) (_x6 : p false 0 6) (_x5 : p false 0 5) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h1 : ¬ p true 2 3 := fun t => c3536 h t _x11 _x29 _x42 _x38 _x34 _x36 _x35 _x28 _x6 _x5 _x3 _x2 _x1
  have h2 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h1)
  have h3 : ¬ p false 4 6 := fun t => c186 h _x3 _x1 _x11 t h0 h2
  have h4 : ¬ p false 1 4 := fun t => c238 h _x6 _x3 h2 h0 t _x11
  have h5 : p true 4 6 := Classical.byContradiction (fun t => c20 h h3 t)
  have h6 : p true 1 4 := Classical.byContradiction (fun t => c9 h h4 t)
  exact c813 h h6 _x29 _x38 _x35 _x36 h5
theorem c3538 (_x26 : ¬ p true 0 5) (_x23 : ¬ p true 0 2) (_x22 : ¬ p true 0 1) (_x41 : ¬ p true 4 6) (_x40 : ¬ p true 4 5) (_x30 : ¬ p true 1 4) (_x29 : p true 1 3) (_x42 : p true 5 6) (_x34 : ¬ p true 2 4) (_x35 : p true 2 5) (_x28 : p true 1 2) : False := by
  have h0 : p true 0 3 := Classical.byContradiction (fun t => c1059 h _x22 _x23 t _x26 _x30 _x34 _x40 _x41)
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c1049 h _x22 _x23 _x26 t _x30 _x34 _x40 _x41)
  exact c347 h h1 h0 _x29 _x28 _x35 _x42
theorem c3539 (_x23 : ¬ p true 0 2) (_x22 : ¬ p true 0 1) (_x41 : ¬ p true 4 6) (_x40 : ¬ p true 4 5) (_x30 : ¬ p true 1 4) (_x33 : p true 2 3) (_x32 : p true 1 6) (_x29 : p true 1 3) (_x42 : p true 5 6) (_x34 : ¬ p true 2 4) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x28 : p true 1 2) : False := by
  have h0 : p true 0 5 := Classical.byContradiction (fun t => c3538 h t _x23 _x22 _x41 _x40 _x30 _x29 _x42 _x34 _x35 _x28)
  have h1 : ¬ p true 0 6 := fun t => c377 h t h0 _x35 _x33 _x29 _x32
  have h2 : ¬ p true 0 3 := fun t => c349 h h0 t _x29 _x28 _x36 _x42
  exact c1054 h _x22 _x23 h2 h1 _x30 _x34 _x40 _x41
theorem c3540 (_x22 : ¬ p true 0 1) (_x37 : p true 3 4) (_x33 : p true 2 3) (_x32 : p true 1 6) (_x29 : p true 1 3) (_x42 : p true 5 6) (_x38 : p true 3 5) (_x34 : ¬ p true 2 4) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 4 6 := fun t => c777 h _x29 _x28 _x35 _x42 t _x37
  have h1 : ¬ p true 4 5 := fun t => c807 h _x32 _x29 _x37 t _x35 _x36
  have h2 : ¬ p true 1 4 := fun t => c787 h t _x28 _x36 _x42 _x38 _x37
  have h3 : p true 0 2 := Classical.byContradiction (fun t => c3539 h t _x22 h0 h1 h2 _x33 _x32 _x29 _x42 _x34 _x36 _x35 _x28)
  have h4 : ¬ p true 0 5 := fun t => c325 h t h3 _x33 _x29 _x32 _x42
  have h5 : ¬ p true 0 6 := fun t => c335 h t h3 _x35 _x38 _x29 _x32
  have h6 : ¬ p true 0 3 := fun t => c337 h t h3 _x35 _x42 _x32 _x29
  exact c1044 h _x22 h6 h4 h5 h2 _x34 h1 h0
theorem c3541 (_x37 : p true 3 4) (_x10 : p false 1 5) (_x33 : p true 2 3) (_x32 : p true 1 6) (_x29 : p true 1 3) (_x42 : p true 5 6) (_x38 : p true 3 5) (_x34 : ¬ p true 2 4) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x28 : p true 1 2) (_x3 : p false 0 3) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p true 1 4 := fun t => c787 h t _x28 _x36 _x42 _x38 _x37
  have h1 : ¬ p true 4 5 := fun t => c807 h _x32 _x29 _x37 t _x35 _x36
  have h2 : ¬ p true 4 6 := fun t => c777 h _x29 _x28 _x35 _x42 t _x37
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h1)
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h2)
  have h5 : ¬ p false 3 6 := fun t => c532 h _x3 _x1 _x10 h3 h4 t
  have h6 : p true 3 6 := Classical.byContradiction (fun t => c18 h h5 t)
  have h7 : p true 0 1 := Classical.byContradiction (fun t => c3540 h t _x37 _x33 _x32 _x29 _x42 _x38 _x34 _x36 _x35 _x28)
  have h8 : ¬ p true 0 2 := fun t => c285 h t h7 _x29 h6 _x42 _x35
  have h9 : ¬ p true 0 3 := fun t => c307 h t h7 _x32 _x42 _x35 _x33
  have h10 : ¬ p true 0 5 := fun t => c277 h t h7 _x29 _x33 _x36 _x42
  have h11 : ¬ p true 0 6 := fun t => c275 h t h7 _x29 _x33 _x35 _x42
  exact c1039 h h8 h9 h10 h11 h0 _x34 h1 h2
theorem c3542 (_x26 : ¬ p true 0 5) (_x23 : ¬ p true 0 2) (_x22 : ¬ p true 0 1) (_x40 : ¬ p true 4 5) (_x30 : ¬ p true 1 4) (_x37 : ¬ p true 3 4) (_x32 : p true 1 6) (_x38 : p true 3 5) (_x34 : ¬ p true 2 4) (_x35 : p true 2 5) (_x28 : p true 1 2) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c1051 h _x22 _x23 _x26 t _x30 _x34 _x37 _x40)
  have h1 : p true 0 3 := Classical.byContradiction (fun t => c1061 h _x22 _x23 t _x26 _x30 _x34 _x37 _x40)
  exact c365 h h0 h1 _x38 _x35 _x28 _x32
theorem c3543 (_x23 : ¬ p true 0 2) (_x22 : ¬ p true 0 1) (_x40 : ¬ p true 4 5) (_x30 : ¬ p true 1 4) (_x37 : ¬ p true 3 4) (_x33 : p true 2 3) (_x32 : p true 1 6) (_x29 : p true 1 3) (_x42 : p true 5 6) (_x38 : p true 3 5) (_x34 : ¬ p true 2 4) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x28 : p true 1 2) : False := by
  have h0 : p true 0 5 := Classical.byContradiction (fun t => c3542 h t _x23 _x22 _x40 _x30 _x37 _x32 _x38 _x34 _x35 _x28)
  have h1 : ¬ p true 0 6 := fun t => c377 h t h0 _x35 _x33 _x29 _x32
  have h2 : ¬ p true 0 3 := fun t => c349 h h0 t _x29 _x28 _x36 _x42
  exact c1056 h _x22 _x23 h2 h1 _x30 _x34 _x37 _x40
theorem c3544 (_x22 : ¬ p true 0 1) (_x40 : ¬ p true 4 5) (_x28 : p true 1 2) (_x30 : ¬ p true 1 4) (_x37 : ¬ p true 3 4) (_x33 : p true 2 3) (_x32 : p true 1 6) (_x29 : p true 1 3) (_x42 : p true 5 6) (_x38 : p true 3 5) (_x34 : ¬ p true 2 4) (_x36 : p true 2 6) (_x35 : p true 2 5) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c3543 h t _x22 _x40 _x30 _x37 _x33 _x32 _x29 _x42 _x38 _x34 _x36 _x35 _x28)
  have h1 : ¬ p true 0 5 := fun t => c325 h t h0 _x33 _x29 _x32 _x42
  have h2 : ¬ p true 0 6 := fun t => c335 h t h0 _x35 _x38 _x29 _x32
  have h3 : ¬ p true 0 3 := fun t => c337 h t h0 _x35 _x42 _x32 _x29
  exact c1046 h _x22 h3 h1 h2 _x30 _x34 _x37 _x40
theorem c3545 (_x40 : ¬ p true 4 5) (_x39 : p true 3 6) (_x30 : ¬ p true 1 4) (_x37 : ¬ p true 3 4) (_x33 : p true 2 3) (_x32 : p true 1 6) (_x29 : p true 1 3) (_x42 : p true 5 6) (_x38 : p true 3 5) (_x34 : ¬ p true 2 4) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x28 : p true 1 2) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c3544 h t _x40 _x28 _x30 _x37 _x33 _x32 _x29 _x42 _x38 _x34 _x36 _x35)
  have h1 : ¬ p true 0 2 := fun t => c285 h t h0 _x29 _x39 _x42 _x35
  have h2 : ¬ p true 0 3 := fun t => c307 h t h0 _x32 _x42 _x35 _x33
  have h3 : ¬ p true 0 5 := fun t => c277 h t h0 _x29 _x33 _x36 _x42
  have h4 : ¬ p true 0 6 := fun t => c275 h t h0 _x29 _x33 _x35 _x42
  exact c1041 h h1 h2 h3 h4 _x30 _x34 _x37 _x40
theorem c3546 (_x26 : ¬ p true 0 5) (_x23 : ¬ p true 0 2) (_x22 : ¬ p true 0 1) (_x41 : ¬ p true 4 6) (_x30 : ¬ p true 1 4) (_x37 : ¬ p true 3 4) (_x32 : p true 1 6) (_x38 : p true 3 5) (_x34 : ¬ p true 2 4) (_x35 : p true 2 5) (_x28 : p true 1 2) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c1050 h _x22 _x23 _x26 t _x30 _x34 _x37 _x41)
  have h1 : p true 0 3 := Classical.byContradiction (fun t => c1060 h _x22 _x23 t _x26 _x30 _x34 _x37 _x41)
  exact c365 h h0 h1 _x38 _x35 _x28 _x32
theorem c3547 (_x23 : ¬ p true 0 2) (_x22 : ¬ p true 0 1) (_x41 : ¬ p true 4 6) (_x30 : ¬ p true 1 4) (_x37 : ¬ p true 3 4) (_x33 : p true 2 3) (_x32 : p true 1 6) (_x29 : p true 1 3) (_x42 : p true 5 6) (_x38 : p true 3 5) (_x34 : ¬ p true 2 4) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x28 : p true 1 2) : False := by
  have h0 : p true 0 5 := Classical.byContradiction (fun t => c3546 h t _x23 _x22 _x41 _x30 _x37 _x32 _x38 _x34 _x35 _x28)
  have h1 : ¬ p true 0 6 := fun t => c377 h t h0 _x35 _x33 _x29 _x32
  have h2 : ¬ p true 0 3 := fun t => c349 h h0 t _x29 _x28 _x36 _x42
  exact c1055 h _x22 _x23 h2 h1 _x30 _x34 _x37 _x41
theorem c3548 (_x22 : ¬ p true 0 1) (_x41 : ¬ p true 4 6) (_x28 : p true 1 2) (_x30 : ¬ p true 1 4) (_x37 : ¬ p true 3 4) (_x33 : p true 2 3) (_x32 : p true 1 6) (_x29 : p true 1 3) (_x42 : p true 5 6) (_x38 : p true 3 5) (_x34 : ¬ p true 2 4) (_x36 : p true 2 6) (_x35 : p true 2 5) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c3547 h t _x22 _x41 _x30 _x37 _x33 _x32 _x29 _x42 _x38 _x34 _x36 _x35 _x28)
  have h1 : ¬ p true 0 5 := fun t => c325 h t h0 _x33 _x29 _x32 _x42
  have h2 : ¬ p true 0 6 := fun t => c335 h t h0 _x35 _x38 _x29 _x32
  have h3 : ¬ p true 0 3 := fun t => c337 h t h0 _x35 _x42 _x32 _x29
  exact c1045 h _x22 h3 h1 h2 _x30 _x34 _x37 _x41
theorem c3549 (_x39 : p true 3 6) (_x30 : ¬ p true 1 4) (_x28 : p true 1 2) (_x37 : ¬ p true 3 4) (_x33 : p true 2 3) (_x32 : p true 1 6) (_x29 : p true 1 3) (_x42 : p true 5 6) (_x38 : p true 3 5) (_x34 : ¬ p true 2 4) (_x36 : p true 2 6) (_x35 : p true 2 5) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c3545 h t _x39 _x30 _x37 _x33 _x32 _x29 _x42 _x38 _x34 _x36 _x35 _x28)
  have h1 : ¬ p true 4 6 := fun t => c785 h _x29 _x28 _x36 t h0 _x38
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c3548 h t h1 _x28 _x30 _x37 _x33 _x32 _x29 _x42 _x38 _x34 _x36 _x35)
  have h3 : ¬ p true 0 2 := fun t => c285 h t h2 _x29 _x39 _x42 _x35
  have h4 : ¬ p true 0 3 := fun t => c307 h t h2 _x32 _x42 _x35 _x33
  have h5 : ¬ p true 0 5 := fun t => c277 h t h2 _x29 _x33 _x36 _x42
  have h6 : ¬ p true 0 6 := fun t => c275 h t h2 _x29 _x33 _x35 _x42
  exact c1040 h h3 h4 h5 h6 _x30 _x34 _x37 h1
theorem c3550 (_x30 : ¬ p true 1 4) (_x37 : ¬ p true 3 4) (_x10 : p false 1 5) (_x33 : p true 2 3) (_x32 : p true 1 6) (_x29 : p true 1 3) (_x42 : p true 5 6) (_x38 : p true 3 5) (_x34 : ¬ p true 2 4) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x28 : p true 1 2) (_x6 : p false 0 6) (_x5 : p false 0 5) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h1 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h2 : ¬ p false 3 6 := fun t => c612 h _x6 _x5 _x10 h1 h0 t
  have h3 : p true 3 6 := Classical.byContradiction (fun t => c18 h h2 t)
  exact c3549 h h3 _x30 _x28 _x37 _x33 _x32 _x29 _x42 _x38 _x34 _x36 _x35
theorem c3551 (_x26 : ¬ p true 0 5) (_x23 : ¬ p true 0 2) (_x22 : ¬ p true 0 1) (_x40 : ¬ p true 4 5) (_x41 : ¬ p true 4 6) (_x37 : ¬ p true 3 4) (_x32 : p true 1 6) (_x38 : p true 3 5) (_x34 : ¬ p true 2 4) (_x35 : p true 2 5) (_x28 : p true 1 2) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c1047 h _x22 _x23 _x26 t _x34 _x37 _x40 _x41)
  have h1 : p true 0 3 := Classical.byContradiction (fun t => c1057 h _x22 _x23 t _x26 _x34 _x37 _x40 _x41)
  exact c365 h h0 h1 _x38 _x35 _x28 _x32
theorem c3552 (_x23 : ¬ p true 0 2) (_x22 : ¬ p true 0 1) (_x40 : ¬ p true 4 5) (_x41 : ¬ p true 4 6) (_x37 : ¬ p true 3 4) (_x33 : p true 2 3) (_x32 : p true 1 6) (_x29 : p true 1 3) (_x42 : p true 5 6) (_x38 : p true 3 5) (_x34 : ¬ p true 2 4) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x28 : p true 1 2) : False := by
  have h0 : p true 0 5 := Classical.byContradiction (fun t => c3551 h t _x23 _x22 _x40 _x41 _x37 _x32 _x38 _x34 _x35 _x28)
  have h1 : ¬ p true 0 6 := fun t => c377 h t h0 _x35 _x33 _x29 _x32
  have h2 : ¬ p true 0 3 := fun t => c349 h h0 t _x29 _x28 _x36 _x42
  exact c1052 h _x22 _x23 h2 h1 _x34 _x37 _x40 _x41
theorem c3553 (_x22 : ¬ p true 0 1) (_x40 : ¬ p true 4 5) (_x28 : p true 1 2) (_x41 : ¬ p true 4 6) (_x37 : ¬ p true 3 4) (_x33 : p true 2 3) (_x32 : p true 1 6) (_x29 : p true 1 3) (_x42 : p true 5 6) (_x38 : p true 3 5) (_x34 : ¬ p true 2 4) (_x36 : p true 2 6) (_x35 : p true 2 5) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c3552 h t _x22 _x40 _x41 _x37 _x33 _x32 _x29 _x42 _x38 _x34 _x36 _x35 _x28)
  have h1 : ¬ p true 0 5 := fun t => c325 h t h0 _x33 _x29 _x32 _x42
  have h2 : ¬ p true 0 6 := fun t => c335 h t h0 _x35 _x38 _x29 _x32
  have h3 : ¬ p true 0 3 := fun t => c337 h t h0 _x35 _x42 _x32 _x29
  exact c1042 h _x22 h3 h1 h2 _x34 _x37 _x40 _x41
theorem c3554 (_x10 : p false 1 5) (_x33 : p true 2 3) (_x32 : p true 1 6) (_x29 : p true 1 3) (_x42 : p true 5 6) (_x38 : p true 3 5) (_x34 : ¬ p true 2 4) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x28 : p true 1 2) (_x6 : p false 0 6) (_x5 : p false 0 5) (_x3 : p false 0 3) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p true 3 4 := fun t => c3541 h t _x10 _x33 _x32 _x29 _x42 _x38 _x34 _x36 _x35 _x28 _x3 _x1
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c3550 h t h0 _x10 _x33 _x32 _x29 _x42 _x38 _x34 _x36 _x35 _x28 _x6 _x5)
  have h2 : ¬ p true 4 6 := fun t => c813 h h1 _x29 _x38 _x35 _x36 t
  have h3 : ¬ p true 4 5 := fun t => c845 h _x32 h1 t _x38 _x33 _x36
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h2)
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h3)
  have h6 : ¬ p false 3 6 := fun t => c532 h _x3 _x1 _x10 h5 h4 t
  have h7 : p true 3 6 := Classical.byContradiction (fun t => c18 h h6 t)
  have h8 : p true 0 1 := Classical.byContradiction (fun t => c3553 h t h3 _x28 h2 h0 _x33 _x32 _x29 _x42 _x38 _x34 _x36 _x35)
  have h9 : ¬ p true 0 2 := fun t => c285 h t h8 _x29 h7 _x42 _x35
  have h10 : ¬ p true 0 3 := fun t => c307 h t h8 _x32 _x42 _x35 _x33
  have h11 : ¬ p true 0 5 := fun t => c277 h t h8 _x29 _x33 _x36 _x42
  have h12 : ¬ p true 0 6 := fun t => c275 h t h8 _x29 _x33 _x35 _x42
  exact c1037 h h9 h10 h11 h12 _x34 h0 h3 h2
theorem c3555 (_x37 : p true 3 4) (_x33 : p true 2 3) (_x32 : p true 1 6) (_x29 : p true 1 3) (_x42 : p true 5 6) (_x38 : p true 3 5) (_x34 : ¬ p true 2 4) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 1 4 := fun t => c787 h t _x28 _x36 _x42 _x38 _x37
  have h1 : ¬ p true 4 5 := fun t => c807 h _x32 _x29 _x37 t _x35 _x36
  have h2 : ¬ p true 4 6 := fun t => c777 h _x29 _x28 _x35 _x42 t _x37
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c3540 h t _x37 _x33 _x32 _x29 _x42 _x38 _x34 _x36 _x35 _x28)
  have h4 : ¬ p true 0 3 := fun t => c307 h t h3 _x32 _x42 _x35 _x33
  have h5 : ¬ p true 0 5 := fun t => c277 h t h3 _x29 _x33 _x36 _x42
  have h6 : ¬ p true 0 2 := fun t => c281 h t h3 _x29 _x38 _x42 _x36
  have h7 : ¬ p true 0 6 := fun t => c275 h t h3 _x29 _x33 _x35 _x42
  exact c1039 h h6 h4 h5 h7 h0 _x34 h1 h2
theorem c3556 (_x40 : ¬ p true 4 5) (_x30 : ¬ p true 1 4) (_x31 : p true 1 5) (_x33 : p true 2 3) (_x32 : p true 1 6) (_x29 : p true 1 3) (_x42 : p true 5 6) (_x38 : p true 3 5) (_x34 : ¬ p true 2 4) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 3 4 := fun t => c3555 h t _x33 _x32 _x29 _x42 _x38 _x34 _x36 _x35 _x28
  have h1 : ¬ p true 3 6 := fun t => c3535 h _x31 t _x28 _x35 h0 _x33 _x29 _x42 _x38 _x34 _x36
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c3544 h t _x40 _x28 _x30 h0 _x33 _x32 _x29 _x42 _x38 _x34 _x36 _x35)
  have h3 : ¬ p true 0 3 := fun t => c2590 h _x32 _x34 _x30 _x38 _x31 t _x40 _x35 h2 h0 h1 _x33
  have h4 : ¬ p true 0 5 := fun t => c277 h t h2 _x29 _x33 _x36 _x42
  have h5 : ¬ p true 0 2 := fun t => c281 h t h2 _x29 _x38 _x42 _x36
  have h6 : ¬ p true 0 6 := fun t => c275 h t h2 _x29 _x33 _x35 _x42
  exact c1041 h h5 h3 h4 h6 _x30 _x34 h0 _x40
theorem c3557 (_x41 : ¬ p true 4 6) (_x30 : ¬ p true 1 4) (_x28 : p true 1 2) (_x35 : p true 2 5) (_x37 : ¬ p true 3 4) (_x33 : p true 2 3) (_x32 : p true 1 6) (_x29 : p true 1 3) (_x42 : p true 5 6) (_x38 : p true 3 5) (_x34 : ¬ p true 2 4) (_x36 : p true 2 6) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c3548 h t _x41 _x28 _x30 _x37 _x33 _x32 _x29 _x42 _x38 _x34 _x36 _x35)
  have h1 : ¬ p true 0 3 := fun t => c307 h t h0 _x32 _x42 _x35 _x33
  have h2 : ¬ p true 0 5 := fun t => c277 h t h0 _x29 _x33 _x36 _x42
  have h3 : ¬ p true 0 2 := fun t => c281 h t h0 _x29 _x38 _x42 _x36
  have h4 : ¬ p true 0 6 := fun t => c275 h t h0 _x29 _x33 _x35 _x42
  exact c1040 h h3 h1 h2 h4 _x30 _x34 _x37 _x41
theorem c3558 (_x30 : ¬ p true 1 4) (_x31 : p true 1 5) (_x33 : p true 2 3) (_x32 : p true 1 6) (_x29 : p true 1 3) (_x42 : p true 5 6) (_x38 : p true 3 5) (_x34 : ¬ p true 2 4) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 3 4 := fun t => c3555 h t _x33 _x32 _x29 _x42 _x38 _x34 _x36 _x35 _x28
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c3556 h t _x30 _x31 _x33 _x32 _x29 _x42 _x38 _x34 _x36 _x35 _x28)
  have h2 : ¬ p true 4 6 := fun t => c785 h _x29 _x28 _x36 t h1 _x38
  exact c3557 h h2 _x30 _x28 _x35 h0 _x33 _x32 _x29 _x42 _x38 _x34 _x36
theorem c3559 (_x40 : ¬ p true 4 5) (_x41 : ¬ p true 4 6) (_x28 : p true 1 2) (_x35 : p true 2 5) (_x37 : ¬ p true 3 4) (_x33 : p true 2 3) (_x32 : p true 1 6) (_x29 : p true 1 3) (_x42 : p true 5 6) (_x38 : p true 3 5) (_x34 : ¬ p true 2 4) (_x36 : p true 2 6) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c3553 h t _x40 _x28 _x41 _x37 _x33 _x32 _x29 _x42 _x38 _x34 _x36 _x35)
  have h1 : ¬ p true 0 3 := fun t => c307 h t h0 _x32 _x42 _x35 _x33
  have h2 : ¬ p true 0 5 := fun t => c277 h t h0 _x29 _x33 _x36 _x42
  have h3 : ¬ p true 0 2 := fun t => c281 h t h0 _x29 _x38 _x42 _x36
  have h4 : ¬ p true 0 6 := fun t => c275 h t h0 _x29 _x33 _x35 _x42
  exact c1037 h h3 h1 h2 h4 _x34 _x37 _x40 _x41
theorem c3560 (_x33 : p true 2 3) (_x32 : p true 1 6) (_x1 : p false 0 1) (_x29 : p true 1 3) (_x42 : p true 5 6) (_x38 : p true 3 5) (_x34 : ¬ p true 2 4) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x28 : p true 1 2) (_x6 : p false 0 6) (_x5 : p false 0 5) (_x3 : p false 0 3) : False := by
  have h0 : ¬ p false 1 5 := fun t => c3554 h t _x33 _x32 _x29 _x42 _x38 _x34 _x36 _x35 _x28 _x6 _x5 _x3 _x1
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c10 h h0 t)
  have h2 : ¬ p true 3 4 := fun t => c3555 h t _x33 _x32 _x29 _x42 _x38 _x34 _x36 _x35 _x28
  have h3 : p true 1 4 := Classical.byContradiction (fun t => c3558 h t h1 _x33 _x32 _x29 _x42 _x38 _x34 _x36 _x35 _x28)
  have h4 : ¬ p true 4 6 := fun t => c813 h h3 _x29 _x38 _x35 _x36 t
  have h5 : ¬ p true 4 5 := fun t => c845 h _x32 h3 t _x38 _x33 _x36
  exact c3559 h h5 h4 _x28 _x35 h2 _x33 _x32 _x29 _x42 _x38 _x34 _x36
theorem c3561 (_x23 : ¬ p true 0 2) (_x22 : ¬ p true 0 1) (_x39 : p true 3 6) (_x31 : p true 1 5) (_x41 : ¬ p true 4 6) (_x40 : ¬ p true 4 5) (_x30 : ¬ p true 1 4) (_x29 : p true 1 3) (_x42 : p true 5 6) (_x34 : ¬ p true 2 4) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x28 : p true 1 2) : False := by
  have h0 : p true 0 5 := Classical.byContradiction (fun t => c3518 h t _x23 _x22 _x31 _x40 _x41 _x30 _x29 _x34 _x36 _x35)
  have h1 : ¬ p true 0 3 := fun t => c349 h h0 t _x29 _x28 _x36 _x42
  have h2 : ¬ p true 0 6 := fun t => c375 h t h0 _x35 _x28 _x29 _x39
  exact c1054 h _x22 _x23 h1 h2 _x30 _x34 _x40 _x41
theorem c3562 (_x22 : ¬ p true 0 1) (_x39 : p true 3 6) (_x31 : p true 1 5) (_x41 : ¬ p true 4 6) (_x40 : ¬ p true 4 5) (_x30 : ¬ p true 1 4) (_x32 : p true 1 6) (_x29 : p true 1 3) (_x42 : p true 5 6) (_x38 : p true 3 5) (_x34 : ¬ p true 2 4) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x28 : p true 1 2) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c3561 h t _x22 _x39 _x31 _x41 _x40 _x30 _x29 _x42 _x34 _x36 _x35 _x28)
  have h1 : ¬ p true 0 6 := fun t => c335 h t h0 _x35 _x38 _x29 _x32
  have h2 : ¬ p true 0 3 := fun t => c337 h t h0 _x35 _x42 _x32 _x29
  have h3 : ¬ p true 0 5 := fun t => c339 h t h0 _x36 _x32 _x29 _x38
  exact c1044 h _x22 h2 h3 h1 _x30 _x34 _x40 _x41
theorem c3563 (_x39 : p true 3 6) (_x31 : p true 1 5) (_x28 : p true 1 2) (_x41 : ¬ p true 4 6) (_x40 : ¬ p true 4 5) (_x30 : ¬ p true 1 4) (_x32 : p true 1 6) (_x29 : p true 1 3) (_x42 : p true 5 6) (_x38 : p true 3 5) (_x34 : ¬ p true 2 4) (_x36 : p true 2 6) (_x35 : p true 2 5) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c3562 h t _x39 _x31 _x41 _x40 _x30 _x32 _x29 _x42 _x38 _x34 _x36 _x35 _x28)
  have h1 : ¬ p true 0 2 := fun t => c285 h t h0 _x29 _x39 _x42 _x35
  have h2 : ¬ p true 0 3 := fun t => c301 h t h0 _x32 _x36 _x35 _x38
  have h3 : ¬ p true 0 6 := fun t => c279 h t h0 _x29 _x38 _x35 _x36
  have h4 : ¬ p true 0 5 := fun t => c283 h t h0 _x29 _x39 _x36 _x35
  exact c1039 h h1 h2 h4 h3 _x30 _x34 _x40 _x41
theorem c3564 (_x37 : p true 3 4) (_x32 : p true 1 6) (_x29 : p true 1 3) (_x42 : p true 5 6) (_x38 : p true 3 5) (_x34 : ¬ p true 2 4) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x28 : p true 1 2) (_x6 : p false 0 6) (_x5 : p false 0 5) (_x3 : p false 0 3) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p true 2 3 := fun t => c3560 h t _x32 _x1 _x29 _x42 _x38 _x34 _x36 _x35 _x28 _x6 _x5 _x3
  have h1 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h0)
  have h2 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h3 : ¬ p true 1 4 := fun t => c787 h t _x28 _x36 _x42 _x38 _x37
  have h4 : ¬ p true 4 5 := fun t => c807 h _x32 _x29 _x37 t _x35 _x36
  have h5 : ¬ p true 4 6 := fun t => c777 h _x29 _x28 _x35 _x42 t _x37
  have h6 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h3)
  have h7 : ¬ p false 1 5 := fun t => c118 h _x5 _x3 h1 h2 h6 t
  have h8 : ¬ p false 3 6 := fun t => c166 h _x6 _x1 h6 h2 h1 t
  have h9 : p true 1 5 := Classical.byContradiction (fun t => c10 h h7 t)
  have h10 : p true 3 6 := Classical.byContradiction (fun t => c18 h h8 t)
  exact c3563 h h10 h9 _x28 h5 h4 h3 _x32 _x29 _x42 _x38 _x34 _x36 _x35
theorem c3565 (_x23 : ¬ p true 0 2) (_x22 : ¬ p true 0 1) (_x39 : p true 3 6) (_x31 : p true 1 5) (_x40 : ¬ p true 4 5) (_x30 : ¬ p true 1 4) (_x37 : ¬ p true 3 4) (_x29 : p true 1 3) (_x42 : p true 5 6) (_x38 : p true 3 5) (_x34 : ¬ p true 2 4) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x28 : p true 1 2) : False := by
  have h0 : p true 0 5 := Classical.byContradiction (fun t => c3528 h t _x23 _x22 _x40 _x30 _x31 _x37 _x38 _x34 _x36 _x28)
  have h1 : ¬ p true 0 3 := fun t => c349 h h0 t _x29 _x28 _x36 _x42
  have h2 : ¬ p true 0 6 := fun t => c375 h t h0 _x35 _x28 _x29 _x39
  exact c1056 h _x22 _x23 h1 h2 _x30 _x34 _x37 _x40
theorem c3566 (_x22 : ¬ p true 0 1) (_x39 : p true 3 6) (_x31 : p true 1 5) (_x40 : ¬ p true 4 5) (_x30 : ¬ p true 1 4) (_x37 : ¬ p true 3 4) (_x32 : p true 1 6) (_x29 : p true 1 3) (_x42 : p true 5 6) (_x38 : p true 3 5) (_x34 : ¬ p true 2 4) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x28 : p true 1 2) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c3565 h t _x22 _x39 _x31 _x40 _x30 _x37 _x29 _x42 _x38 _x34 _x36 _x35 _x28)
  have h1 : ¬ p true 0 6 := fun t => c335 h t h0 _x35 _x38 _x29 _x32
  have h2 : ¬ p true 0 3 := fun t => c337 h t h0 _x35 _x42 _x32 _x29
  have h3 : ¬ p true 0 5 := fun t => c339 h t h0 _x36 _x32 _x29 _x38
  exact c1046 h _x22 h2 h3 h1 _x30 _x34 _x37 _x40
theorem c3567 (_x39 : p true 3 6) (_x31 : p true 1 5) (_x28 : p true 1 2) (_x40 : ¬ p true 4 5) (_x30 : ¬ p true 1 4) (_x37 : ¬ p true 3 4) (_x32 : p true 1 6) (_x29 : p true 1 3) (_x42 : p true 5 6) (_x38 : p true 3 5) (_x34 : ¬ p true 2 4) (_x36 : p true 2 6) (_x35 : p true 2 5) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c3566 h t _x39 _x31 _x40 _x30 _x37 _x32 _x29 _x42 _x38 _x34 _x36 _x35 _x28)
  have h1 : ¬ p true 0 2 := fun t => c285 h t h0 _x29 _x39 _x42 _x35
  have h2 : ¬ p true 0 3 := fun t => c301 h t h0 _x32 _x36 _x35 _x38
  have h3 : ¬ p true 0 6 := fun t => c279 h t h0 _x29 _x38 _x35 _x36
  have h4 : ¬ p true 0 5 := fun t => c283 h t h0 _x29 _x39 _x36 _x35
  exact c1041 h h1 h2 h4 h3 _x30 _x34 _x37 _x40
theorem c3568 (_x41 : p true 4 6) (_x32 : p true 1 6) (_x29 : p true 1 3) (_x42 : p true 5 6) (_x38 : p true 3 5) (_x34 : ¬ p true 2 4) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x28 : p true 1 2) (_x6 : p false 0 6) (_x5 : p false 0 5) (_x3 : p false 0 3) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p true 3 4 := fun t => c3564 h t _x32 _x29 _x42 _x38 _x34 _x36 _x35 _x28 _x6 _x5 _x3 _x1
  have h1 : ¬ p true 2 3 := fun t => c3560 h t _x32 _x1 _x29 _x42 _x38 _x34 _x36 _x35 _x28 _x6 _x5 _x3
  have h2 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h1)
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h4 : ¬ p true 1 4 := fun t => c813 h t _x29 _x38 _x35 _x36 _x41
  have h5 : ¬ p true 4 5 := fun t => c785 h _x29 _x28 _x36 _x41 t _x38
  have h6 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h4)
  have h7 : ¬ p false 1 5 := fun t => c118 h _x5 _x3 h2 h3 h6 t
  have h8 : ¬ p false 3 6 := fun t => c166 h _x6 _x1 h6 h3 h2 t
  have h9 : p true 1 5 := Classical.byContradiction (fun t => c10 h h7 t)
  have h10 : p true 3 6 := Classical.byContradiction (fun t => c18 h h8 t)
  exact c3567 h h10 h9 _x28 h5 h4 h0 _x32 _x29 _x42 _x38 _x34 _x36 _x35
theorem c3569 (_x23 : ¬ p true 0 2) (_x22 : ¬ p true 0 1) (_x39 : p true 3 6) (_x31 : p true 1 5) (_x30 : ¬ p true 1 4) (_x41 : ¬ p true 4 6) (_x37 : ¬ p true 3 4) (_x29 : p true 1 3) (_x42 : p true 5 6) (_x38 : p true 3 5) (_x34 : ¬ p true 2 4) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x28 : p true 1 2) : False := by
  have h0 : p true 0 5 := Classical.byContradiction (fun t => c3524 h t _x23 _x22 _x41 _x30 _x31 _x37 _x38 _x34 _x36 _x28)
  have h1 : ¬ p true 0 3 := fun t => c349 h h0 t _x29 _x28 _x36 _x42
  have h2 : ¬ p true 0 6 := fun t => c375 h t h0 _x35 _x28 _x29 _x39
  exact c1055 h _x22 _x23 h1 h2 _x30 _x34 _x37 _x41
theorem c3570 (_x22 : ¬ p true 0 1) (_x39 : p true 3 6) (_x31 : p true 1 5) (_x30 : ¬ p true 1 4) (_x41 : ¬ p true 4 6) (_x37 : ¬ p true 3 4) (_x32 : p true 1 6) (_x29 : p true 1 3) (_x42 : p true 5 6) (_x38 : p true 3 5) (_x34 : ¬ p true 2 4) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x28 : p true 1 2) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c3569 h t _x22 _x39 _x31 _x30 _x41 _x37 _x29 _x42 _x38 _x34 _x36 _x35 _x28)
  have h1 : ¬ p true 0 6 := fun t => c335 h t h0 _x35 _x38 _x29 _x32
  have h2 : ¬ p true 0 3 := fun t => c337 h t h0 _x35 _x42 _x32 _x29
  have h3 : ¬ p true 0 5 := fun t => c339 h t h0 _x36 _x32 _x29 _x38
  exact c1045 h _x22 h2 h3 h1 _x30 _x34 _x37 _x41
theorem c3571 (_x39 : p true 3 6) (_x31 : p true 1 5) (_x28 : p true 1 2) (_x30 : ¬ p true 1 4) (_x41 : ¬ p true 4 6) (_x37 : ¬ p true 3 4) (_x32 : p true 1 6) (_x29 : p true 1 3) (_x42 : p true 5 6) (_x38 : p true 3 5) (_x34 : ¬ p true 2 4) (_x36 : p true 2 6) (_x35 : p true 2 5) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c3570 h t _x39 _x31 _x30 _x41 _x37 _x32 _x29 _x42 _x38 _x34 _x36 _x35 _x28)
  have h1 : ¬ p true 0 2 := fun t => c285 h t h0 _x29 _x39 _x42 _x35
  have h2 : ¬ p true 0 3 := fun t => c301 h t h0 _x32 _x36 _x35 _x38
  have h3 : ¬ p true 0 6 := fun t => c279 h t h0 _x29 _x38 _x35 _x36
  have h4 : ¬ p true 0 5 := fun t => c283 h t h0 _x29 _x39 _x36 _x35
  exact c1040 h h1 h2 h4 h3 _x30 _x34 _x37 _x41
theorem c3572 (_x30 : ¬ p true 1 4) (_x32 : p true 1 6) (_x29 : p true 1 3) (_x42 : p true 5 6) (_x38 : p true 3 5) (_x34 : ¬ p true 2 4) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x28 : p true 1 2) (_x6 : p false 0 6) (_x5 : p false 0 5) (_x3 : p false 0 3) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p true 4 6 := fun t => c3568 h t _x32 _x29 _x42 _x38 _x34 _x36 _x35 _x28 _x6 _x5 _x3 _x1
  have h1 : ¬ p true 3 4 := fun t => c3564 h t _x32 _x29 _x42 _x38 _x34 _x36 _x35 _x28 _x6 _x5 _x3 _x1
  have h2 : ¬ p true 2 3 := fun t => c3560 h t _x32 _x1 _x29 _x42 _x38 _x34 _x36 _x35 _x28 _x6 _x5 _x3
  have h3 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h2)
  have h4 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h5 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h6 : ¬ p false 1 5 := fun t => c118 h _x5 _x3 h3 h4 h5 t
  have h7 : ¬ p false 3 6 := fun t => c166 h _x6 _x1 h5 h4 h3 t
  have h8 : p true 1 5 := Classical.byContradiction (fun t => c10 h h6 t)
  have h9 : p true 3 6 := Classical.byContradiction (fun t => c18 h h7 t)
  exact c3571 h h9 h8 _x28 _x30 h0 h1 _x32 _x29 _x42 _x38 _x34 _x36 _x35
theorem c3573 (_x10 : p false 1 5) (_x17 : ¬ p false 3 5) (_x14 : ¬ p false 2 5) (_x21 : ¬ p false 5 6) (_x8 : ¬ p false 1 3) (_x16 : p false 3 4) (_x12 : p false 2 3) (_x11 : ¬ p false 1 6) (_x13 : p false 2 4) (_x7 : ¬ p false 1 2) (_x5 : p false 0 5) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 1 4 := fun t => c118 h _x5 _x3 _x12 _x13 t _x10
  have h1 : ¬ p false 4 5 := fun t => c68 h _x2 _x1 _x10 t _x16 _x12
  exact c1312 h _x7 _x8 h0 _x11 _x14 _x17 h1 _x21
theorem c3574 (_x18 : p false 3 6) (_x17 : ¬ p false 3 5) (_x14 : ¬ p false 2 5) (_x21 : ¬ p false 5 6) (_x8 : ¬ p false 1 3) (_x12 : p false 2 3) (_x11 : ¬ p false 1 6) (_x13 : p false 2 4) (_x7 : ¬ p false 1 2) (_x6 : p false 0 6) (_x5 : p false 0 5) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 4 5 := fun t => c738 h _x6 _x5 t _x13 _x12 _x18
  have h1 : ¬ p false 1 4 := fun t => c166 h _x6 _x1 t _x13 _x12 _x18
  exact c1312 h _x7 _x8 h1 _x11 _x14 _x17 h0 _x21
theorem c3575 (_x23 : ¬ p true 0 2) (_x22 : ¬ p true 0 1) (_x40 : ¬ p true 4 5) (_x39 : p true 3 6) (_x31 : p true 1 5) (_x41 : ¬ p true 4 6) (_x37 : ¬ p true 3 4) (_x29 : p true 1 3) (_x42 : p true 5 6) (_x38 : p true 3 5) (_x34 : ¬ p true 2 4) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x28 : p true 1 2) : False := by
  have h0 : p true 0 5 := Classical.byContradiction (fun t => c3532 h t _x23 _x22 _x40 _x41 _x31 _x37 _x38 _x34 _x36 _x28)
  have h1 : ¬ p true 0 3 := fun t => c349 h h0 t _x29 _x28 _x36 _x42
  have h2 : ¬ p true 0 6 := fun t => c375 h t h0 _x35 _x28 _x29 _x39
  exact c1052 h _x22 _x23 h1 h2 _x34 _x37 _x40 _x41
theorem c3576 (_x22 : ¬ p true 0 1) (_x40 : ¬ p true 4 5) (_x39 : p true 3 6) (_x31 : p true 1 5) (_x41 : ¬ p true 4 6) (_x37 : ¬ p true 3 4) (_x32 : p true 1 6) (_x29 : p true 1 3) (_x42 : p true 5 6) (_x38 : p true 3 5) (_x34 : ¬ p true 2 4) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x28 : p true 1 2) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c3575 h t _x22 _x40 _x39 _x31 _x41 _x37 _x29 _x42 _x38 _x34 _x36 _x35 _x28)
  have h1 : ¬ p true 0 6 := fun t => c335 h t h0 _x35 _x38 _x29 _x32
  have h2 : ¬ p true 0 3 := fun t => c337 h t h0 _x35 _x42 _x32 _x29
  have h3 : ¬ p true 0 5 := fun t => c339 h t h0 _x36 _x32 _x29 _x38
  exact c1042 h _x22 h2 h3 h1 _x34 _x37 _x40 _x41
theorem c3577 (_x40 : ¬ p true 4 5) (_x39 : p true 3 6) (_x28 : p true 1 2) (_x31 : p true 1 5) (_x41 : ¬ p true 4 6) (_x37 : ¬ p true 3 4) (_x32 : p true 1 6) (_x29 : p true 1 3) (_x42 : p true 5 6) (_x38 : p true 3 5) (_x34 : ¬ p true 2 4) (_x36 : p true 2 6) (_x35 : p true 2 5) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c3576 h t _x40 _x39 _x31 _x41 _x37 _x32 _x29 _x42 _x38 _x34 _x36 _x35 _x28)
  have h1 : ¬ p true 0 2 := fun t => c285 h t h0 _x29 _x39 _x42 _x35
  have h2 : ¬ p true 0 3 := fun t => c301 h t h0 _x32 _x36 _x35 _x38
  have h3 : ¬ p true 0 6 := fun t => c279 h t h0 _x29 _x38 _x35 _x36
  have h4 : ¬ p true 0 5 := fun t => c283 h t h0 _x29 _x39 _x36 _x35
  exact c1037 h h1 h2 h4 h3 _x34 _x37 _x40 _x41
theorem c3578 (_x38 : p true 3 5) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x6 : p false 0 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p true 2 4 := fun t => c3466 h t _x36 _x35 _x6 _x5 _x4 _x3 _x2 _x1
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h0)
  have h2 : ¬ p false 1 2 := fun t => c3285 h t _x6 _x1 _x5 _x4 _x3 _x2
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h h2 t)
  have h4 : p true 5 6 := Classical.byContradiction (fun t => c3494 h t _x38 _x36 _x35 _x6 _x5 _x4 _x3 _x2 _x1)
  have h5 : p true 1 3 := Classical.byContradiction (fun t => c3517 h t _x38 _x36 _x35 _x6 _x5 _x4 _x3 _x2 _x1)
  have h6 : ¬ p false 1 6 := fun t => c3537 h t h5 h4 _x38 h0 _x36 _x35 h3 _x6 _x5 _x3 _x2 _x1
  have h7 : p true 1 6 := Classical.byContradiction (fun t => c11 h h6 t)
  have h8 : ¬ p true 2 3 := fun t => c3560 h t h7 _x1 h5 h4 _x38 h0 _x36 _x35 h3 _x6 _x5 _x3
  have h9 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h8)
  have h10 : ¬ p true 3 4 := fun t => c3564 h t h7 h5 h4 _x38 h0 _x36 _x35 h3 _x6 _x5 _x3 _x1
  have h11 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h10)
  have h12 : ¬ p true 4 6 := fun t => c3568 h t h7 h5 h4 _x38 h0 _x36 _x35 h3 _x6 _x5 _x3 _x1
  have h13 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h12)
  have h14 : ¬ p false 1 3 := fun t => c154 h _x6 _x1 t h9 h1 h13
  have h15 : ¬ p false 5 6 := fun t => c624 h _x5 _x2 h9 h11 h13 t
  have h16 : ¬ p false 2 5 := fun t => c730 h _x6 _x5 t h9 h11 h13
  have h17 : ¬ p false 3 5 := fun t => c734 h _x6 _x5 t h9 h1 h13
  have h18 : p true 1 4 := Classical.byContradiction (fun t => c3572 h t h7 h5 h4 _x38 h0 _x36 _x35 h3 _x6 _x5 _x3 _x1)
  have h19 : ¬ p false 1 5 := fun t => c3573 h t h17 h16 h15 h14 h11 h9 h6 h1 h2 _x5 _x3 _x2 _x1
  have h20 : p true 1 5 := Classical.byContradiction (fun t => c10 h h19 t)
  have h21 : ¬ p false 3 6 := fun t => c3574 h t h17 h16 h15 h14 h9 h6 h1 h2 _x6 _x5 _x1
  have h22 : p true 3 6 := Classical.byContradiction (fun t => c18 h h21 t)
  have h23 : ¬ p true 4 5 := fun t => c821 h h18 h5 h22 _x36 _x35 t
  exact c3577 h h23 h22 h3 h20 h12 h10 h7 h5 h4 _x38 h0 _x36 _x35
theorem c3579 (_x8 : p false 1 3) (_x15 : ¬ p false 2 6) (_x12 : ¬ p false 2 3) (_x20 : ¬ p false 4 6) (_x16 : ¬ p false 3 4) (_x17 : p false 3 5) (_x13 : p false 2 4) (_x7 : ¬ p false 1 2) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 1 4 := fun t => c90 h _x5 _x2 _x13 t _x8 _x17
  have h1 : ¬ p false 2 5 := fun t => c42 h _x4 _x1 _x8 _x17 t _x13
  have h2 : ¬ p false 4 5 := fun t => c44 h _x2 _x1 _x8 _x17 t _x13
  exact c1462 h _x7 _x12 h1 _x15 h0 _x16 h2 _x20
theorem c3580 (_x11 : p false 1 6) (_x9 : ¬ p false 1 4) (_x10 : p false 1 5) (_x12 : ¬ p false 2 3) (_x16 : ¬ p false 3 4) (_x21 : p false 5 6) (_x17 : p false 3 5) (_x13 : p false 2 4) (_x7 : ¬ p false 1 2) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 4 5 := fun t => c428 h _x2 _x1 _x11 _x21 t _x13
  have h1 : ¬ p false 2 5 := fun t => c426 h _x4 _x1 _x11 _x21 t _x13
  exact c3342 h _x10 h1 h0 _x12 _x16 _x9 _x17 _x11 _x7 _x4 _x3 _x2
theorem c3581 (_x27 : ¬ p true 0 6) (_x23 : ¬ p true 0 2) (_x22 : ¬ p true 0 1) (_x40 : ¬ p true 4 5) (_x32 : p true 1 6) (_x30 : p true 1 4) (_x31 : ¬ p true 1 5) (_x33 : p true 2 3) (_x42 : ¬ p true 5 6) (_x38 : ¬ p true 3 5) (_x36 : p true 2 6) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c1098 h _x22 _x23 t _x27 _x31 _x38 _x40 _x42)
  have h1 : p true 0 3 := Classical.byContradiction (fun t => c1103 h _x22 _x23 t _x27 _x31 _x38 _x40 _x42)
  exact c241 h h0 h1 _x33 _x36 _x32 _x30
theorem c3582 (_x23 : ¬ p true 0 2) (_x22 : ¬ p true 0 1) (_x40 : ¬ p true 4 5) (_x32 : p true 1 6) (_x30 : p true 1 4) (_x31 : ¬ p true 1 5) (_x29 : p true 1 3) (_x33 : p true 2 3) (_x37 : p true 3 4) (_x42 : ¬ p true 5 6) (_x38 : ¬ p true 3 5) (_x36 : p true 2 6) (_x28 : p true 1 2) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c3581 h t _x23 _x22 _x40 _x32 _x30 _x31 _x33 _x42 _x38 _x36)
  have h1 : ¬ p true 0 4 := fun t => c259 h h0 t _x37 _x29 _x28 _x36
  have h2 : ¬ p true 0 3 := fun t => c243 h h0 t _x37 _x30 _x28 _x36
  exact c1108 h _x22 _x23 h2 h1 _x31 _x38 _x40 _x42
theorem c3583 (_x22 : ¬ p true 0 1) (_x39 : p true 3 6) (_x40 : ¬ p true 4 5) (_x32 : p true 1 6) (_x30 : p true 1 4) (_x31 : ¬ p true 1 5) (_x29 : p true 1 3) (_x33 : p true 2 3) (_x41 : p true 4 6) (_x37 : p true 3 4) (_x42 : ¬ p true 5 6) (_x38 : ¬ p true 3 5) (_x36 : p true 2 6) (_x28 : p true 1 2) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c3582 h t _x22 _x40 _x32 _x30 _x31 _x29 _x33 _x37 _x42 _x38 _x36 _x28)
  have h1 : ¬ p true 0 6 := fun t => c203 h t h0 _x33 _x29 _x30 _x41
  have h2 : ¬ p true 0 3 := fun t => c225 h t h0 _x36 _x41 _x30 _x29
  have h3 : ¬ p true 0 4 := fun t => c209 h t h0 _x33 _x39 _x32 _x30
  exact c1093 h _x22 h2 h3 h1 _x31 _x38 _x40 _x42
theorem c3584 (_x39 : p true 3 6) (_x40 : ¬ p true 4 5) (_x28 : p true 1 2) (_x32 : p true 1 6) (_x30 : p true 1 4) (_x31 : ¬ p true 1 5) (_x29 : p true 1 3) (_x33 : p true 2 3) (_x41 : p true 4 6) (_x37 : p true 3 4) (_x42 : ¬ p true 5 6) (_x38 : ¬ p true 3 5) (_x36 : p true 2 6) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c3583 h t _x39 _x40 _x32 _x30 _x31 _x29 _x33 _x41 _x37 _x42 _x38 _x36 _x28)
  have h1 : ¬ p true 0 2 := fun t => c161 h t h0 _x29 _x37 _x41 _x36
  have h2 : ¬ p true 0 6 := fun t => c143 h t h0 _x28 _x33 _x37 _x41
  have h3 : ¬ p true 0 3 := fun t => c153 h t h0 _x28 _x36 _x41 _x37
  have h4 : ¬ p true 0 4 := fun t => c179 h t h0 _x32 _x36 _x33 _x37
  exact c1088 h h1 h3 h4 h2 _x31 _x38 _x40 _x42
theorem c3585 (_x42 : ¬ p true 5 6) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x6 : p false 0 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p true 3 5 := fun t => c3578 h t _x36 _x35 _x6 _x5 _x4 _x3 _x2 _x1
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h0)
  have h2 : ¬ p true 2 4 := fun t => c3466 h t _x36 _x35 _x6 _x5 _x4 _x3 _x2 _x1
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h2)
  have h4 : ¬ p false 1 2 := fun t => c3285 h t _x6 _x1 _x5 _x4 _x3 _x2
  have h5 : p true 1 2 := Classical.byContradiction (fun t => c7 h h4 t)
  have h6 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h7 : ¬ p false 3 4 := fun t => c634 h _x6 _x2 h3 t h1 h6
  have h8 : ¬ p false 4 6 := fun t => c644 h _x3 _x2 h3 t h6 h1
  have h9 : ¬ p false 2 3 := fun t => c706 h _x6 _x4 h3 t h1 h6
  have h10 : ¬ p false 2 6 := fun t => c696 h _x4 _x3 h1 h6 t h3
  have h11 : p true 3 4 := Classical.byContradiction (fun t => c16 h h7 t)
  have h12 : p true 4 6 := Classical.byContradiction (fun t => c20 h h8 t)
  have h13 : p true 2 3 := Classical.byContradiction (fun t => c12 h h9 t)
  have h14 : ¬ p false 1 3 := fun t => c3579 h t h10 h9 h8 h7 h1 h3 h4 _x5 _x4 _x2 _x1
  have h15 : p true 1 3 := Classical.byContradiction (fun t => c8 h h14 t)
  have h16 : ¬ p true 1 5 := fun t => c809 h t h15 h11 h12 _x36 _x35
  have h17 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h16)
  have h18 : ¬ p false 1 4 := fun t => c442 h _x6 _x2 h3 t h17 h6
  have h19 : p true 1 4 := Classical.byContradiction (fun t => c9 h h18 t)
  have h20 : ¬ p false 1 6 := fun t => c3580 h t h18 h17 h9 h7 h6 h1 h3 h4 _x4 _x3 _x2 _x1
  have h21 : p true 1 6 := Classical.byContradiction (fun t => c11 h h20 t)
  have h22 : ¬ p true 4 5 := fun t => c807 h h21 h15 h11 t _x35 _x36
  have h23 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h22)
  have h24 : ¬ p false 3 6 := fun t => c640 h _x3 _x2 h3 h23 h6 t
  have h25 : p true 3 6 := Classical.byContradiction (fun t => c18 h h24 t)
  exact c3584 h h25 h22 h5 h21 h19 h16 h15 h13 h12 h11 _x42 h0 _x36
theorem c3586 (_x11 : p false 1 6) (_x18 : p false 3 6) (_x8 : p false 1 3) (_x17 : p false 3 5) (_x13 : p false 2 4) (_x7 : ¬ p false 1 2) (_x6 : p false 0 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 2 6 := fun t => c162 h _x4 _x1 _x8 _x18 t _x13
  have h1 : ¬ p false 4 6 := fun t => c164 h _x2 _x1 _x8 _x18 t _x13
  have h2 : ¬ p false 2 3 := fun t => c256 h _x6 _x4 _x13 t _x8 _x11
  have h3 : ¬ p false 3 4 := fun t => c214 h _x6 _x2 _x13 t _x8 _x11
  exact c3579 h _x8 h0 h2 h1 h3 _x17 _x13 _x7 _x5 _x4 _x2 _x1
theorem c3587 (_x27 : ¬ p true 0 6) (_x23 : ¬ p true 0 2) (_x22 : ¬ p true 0 1) (_x33 : ¬ p true 2 3) (_x32 : p true 1 6) (_x39 : ¬ p true 3 6) (_x30 : p true 1 4) (_x29 : ¬ p true 1 3) (_x38 : ¬ p true 3 5) (_x36 : p true 2 6) (_x35 : p true 2 5) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c1004 h _x22 _x23 t _x27 _x29 _x33 _x38 _x39)
  have h1 : p true 0 5 := Classical.byContradiction (fun t => c999 h _x22 _x23 t _x27 _x29 _x33 _x38 _x39)
  exact c473 h h1 h0 _x30 _x32 _x36 _x35
theorem c3588 (_x27 : p true 0 6) (_x22 : ¬ p true 0 1) (_x31 : p true 1 5) (_x33 : ¬ p true 2 3) (_x41 : p true 4 6) (_x39 : ¬ p true 3 6) (_x40 : p true 4 5) (_x30 : p true 1 4) (_x29 : ¬ p true 1 3) (_x38 : ¬ p true 3 5) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 0 4 := fun t => c471 h _x27 t _x30 _x31 _x35 _x36
  have h1 : ¬ p true 0 5 := fun t => c495 h _x27 t _x35 _x28 _x30 _x41
  exact c3305 h h1 h0 _x22 _x33 _x31 _x39 _x30 _x41 _x40 _x38 _x29 _x36 _x35
theorem c3589 (_x22 : ¬ p true 0 1) (_x31 : p true 1 5) (_x33 : ¬ p true 2 3) (_x32 : p true 1 6) (_x41 : p true 4 6) (_x39 : ¬ p true 3 6) (_x40 : p true 4 5) (_x30 : p true 1 4) (_x29 : ¬ p true 1 3) (_x42 : p true 5 6) (_x38 : ¬ p true 3 5) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 0 6 := fun t => c3588 h t _x22 _x31 _x33 _x41 _x39 _x40 _x30 _x29 _x38 _x36 _x35 _x28
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c3587 h h0 t _x22 _x33 _x32 _x39 _x30 _x29 _x38 _x36 _x35)
  have h2 : ¬ p true 0 5 := fun t => c459 h t h1 _x36 _x32 _x30 _x40
  have h3 : ¬ p true 0 4 := fun t => c457 h t h1 _x35 _x42 _x32 _x30
  exact c3305 h h2 h3 _x22 _x33 _x31 _x39 _x30 _x41 _x40 _x38 _x29 _x36 _x35
theorem c3590 (_x31 : p true 1 5) (_x33 : ¬ p true 2 3) (_x28 : p true 1 2) (_x32 : p true 1 6) (_x41 : p true 4 6) (_x39 : ¬ p true 3 6) (_x40 : p true 4 5) (_x30 : p true 1 4) (_x29 : ¬ p true 1 3) (_x42 : p true 5 6) (_x38 : ¬ p true 3 5) (_x36 : p true 2 6) (_x35 : p true 2 5) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c3589 h t _x31 _x33 _x32 _x41 _x39 _x40 _x30 _x29 _x42 _x38 _x36 _x35 _x28)
  have h1 : ¬ p true 0 2 := fun t => c401 h t h0 _x30 _x40 _x42 _x36
  have h2 : ¬ p true 0 6 := fun t => c399 h t h0 _x30 _x40 _x35 _x36
  have h3 : ¬ p true 0 4 := fun t => c421 h t h0 _x32 _x36 _x35 _x40
  have h4 : ¬ p true 0 5 := fun t => c391 h t h0 _x28 _x36 _x41 _x40
  exact c989 h h1 h3 h4 h2 _x29 _x33 _x38 _x39
theorem c3591 (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) (_x42 : p true 5 6) (_x38 : ¬ p true 3 5) (_x13 : p false 2 4) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x7 : ¬ p false 1 2) (_x6 : p false 0 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : ¬ p false 4 5 := fun t => c44 h _x2 _x1 h1 h0 t _x13
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c19 h h2 t)
  have h4 : ¬ p false 1 4 := fun t => c90 h _x5 _x2 _x13 t h1 h0
  have h5 : p true 1 4 := Classical.byContradiction (fun t => c9 h h4 t)
  have h6 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h7 : ¬ p true 3 6 := fun t => c775 h h5 h6 _x35 _x42 t _x37
  have h8 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h7)
  have h9 : ¬ p false 4 6 := fun t => c164 h _x2 _x1 h1 h8 t _x13
  have h10 : p true 4 6 := Classical.byContradiction (fun t => c20 h h9 t)
  have h11 : ¬ p false 1 6 := fun t => c3586 h t h8 h1 h0 _x13 _x7 _x6 _x5 _x4 _x2 _x1
  have h12 : p true 1 6 := Classical.byContradiction (fun t => c11 h h11 t)
  have h13 : ¬ p true 2 3 := fun t => c835 h h12 h5 _x37 t _x35 _x42
  have h14 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h13)
  have h15 : ¬ p false 1 5 := fun t => c62 h _x4 _x1 t h0 h14 _x13
  have h16 : p true 1 5 := Classical.byContradiction (fun t => c10 h h15 t)
  exact c3590 h h16 h13 h6 h12 h10 h7 h3 h5 _x29 _x42 _x38 _x36 _x35
theorem c3592 (_x23 : ¬ p true 0 2) (_x22 : ¬ p true 0 1) (_x33 : ¬ p true 2 3) (_x41 : p true 4 6) (_x32 : p true 1 6) (_x37 : ¬ p true 3 4) (_x30 : p true 1 4) (_x29 : ¬ p true 1 3) (_x42 : p true 5 6) (_x38 : ¬ p true 3 5) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x28 : p true 1 2) : False := by
  have h0 : p true 0 5 := Classical.byContradiction (fun t => c3439 h t _x23 _x22 _x30 _x33 _x29 _x37 _x38 _x42 _x35 _x28)
  have h1 : ¬ p true 0 4 := fun t => c473 h h0 t _x30 _x32 _x36 _x35
  have h2 : ¬ p true 0 6 := fun t => c495 h t h0 _x35 _x28 _x30 _x41
  exact c1006 h _x22 _x23 h1 h2 _x29 _x33 _x37 _x38
theorem c3593 (_x22 : ¬ p true 0 1) (_x33 : ¬ p true 2 3) (_x41 : p true 4 6) (_x32 : p true 1 6) (_x37 : ¬ p true 3 4) (_x40 : p true 4 5) (_x30 : p true 1 4) (_x29 : ¬ p true 1 3) (_x42 : p true 5 6) (_x38 : ¬ p true 3 5) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x28 : p true 1 2) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c3592 h t _x22 _x33 _x41 _x32 _x37 _x30 _x29 _x42 _x38 _x36 _x35 _x28)
  have h1 : ¬ p true 0 5 := fun t => c459 h t h0 _x36 _x32 _x30 _x40
  have h2 : ¬ p true 0 4 := fun t => c457 h t h0 _x35 _x42 _x32 _x30
  have h3 : ¬ p true 0 6 := fun t => c455 h t h0 _x35 _x40 _x30 _x32
  exact c996 h _x22 h2 h1 h3 _x29 _x33 _x37 _x38
theorem c3594 (_x33 : ¬ p true 2 3) (_x41 : p true 4 6) (_x28 : p true 1 2) (_x32 : p true 1 6) (_x37 : ¬ p true 3 4) (_x40 : p true 4 5) (_x30 : p true 1 4) (_x29 : ¬ p true 1 3) (_x42 : p true 5 6) (_x38 : ¬ p true 3 5) (_x36 : p true 2 6) (_x35 : p true 2 5) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c3593 h t _x33 _x41 _x32 _x37 _x40 _x30 _x29 _x42 _x38 _x36 _x35 _x28)
  have h1 : ¬ p true 0 2 := fun t => c401 h t h0 _x30 _x40 _x42 _x36
  have h2 : ¬ p true 0 6 := fun t => c399 h t h0 _x30 _x40 _x35 _x36
  have h3 : ¬ p true 0 4 := fun t => c421 h t h0 _x32 _x36 _x35 _x40
  have h4 : ¬ p true 0 5 := fun t => c391 h t h0 _x28 _x36 _x41 _x40
  exact c991 h h1 h3 h4 h2 _x29 _x33 _x37 _x38
theorem c3595 (_x27 : ¬ p true 0 6) (_x23 : ¬ p true 0 2) (_x22 : ¬ p true 0 1) (_x39 : ¬ p true 3 6) (_x32 : p true 1 6) (_x37 : ¬ p true 3 4) (_x30 : p true 1 4) (_x29 : ¬ p true 1 3) (_x38 : ¬ p true 3 5) (_x36 : p true 2 6) (_x35 : p true 2 5) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c1003 h _x22 _x23 t _x27 _x29 _x37 _x38 _x39)
  have h1 : p true 0 5 := Classical.byContradiction (fun t => c998 h _x22 _x23 t _x27 _x29 _x37 _x38 _x39)
  exact c473 h h1 h0 _x30 _x32 _x36 _x35
theorem c3596 (_x23 : ¬ p true 0 2) (_x22 : ¬ p true 0 1) (_x39 : ¬ p true 3 6) (_x41 : p true 4 6) (_x31 : p true 1 5) (_x32 : p true 1 6) (_x37 : ¬ p true 3 4) (_x30 : p true 1 4) (_x29 : ¬ p true 1 3) (_x38 : ¬ p true 3 5) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x28 : p true 1 2) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c3595 h t _x23 _x22 _x39 _x32 _x37 _x30 _x29 _x38 _x36 _x35)
  have h1 : ¬ p true 0 4 := fun t => c471 h h0 t _x30 _x31 _x35 _x36
  have h2 : ¬ p true 0 5 := fun t => c495 h h0 t _x35 _x28 _x30 _x41
  exact c1008 h _x22 _x23 h1 h2 _x29 _x37 _x38 _x39
theorem c3597 (_x22 : ¬ p true 0 1) (_x41 : p true 4 6) (_x31 : p true 1 5) (_x32 : p true 1 6) (_x37 : ¬ p true 3 4) (_x40 : p true 4 5) (_x30 : p true 1 4) (_x29 : ¬ p true 1 3) (_x42 : p true 5 6) (_x38 : ¬ p true 3 5) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x28 : p true 1 2) : False := by
  have h0 : p true 2 3 := Classical.byContradiction (fun t => c3594 h t _x41 _x28 _x32 _x37 _x40 _x30 _x29 _x42 _x38 _x36 _x35)
  have h1 : ¬ p true 3 6 := fun t => c753 h _x30 _x28 h0 t _x42 _x40
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c3596 h t _x22 h1 _x41 _x31 _x32 _x37 _x30 _x29 _x38 _x36 _x35 _x28)
  have h3 : ¬ p true 0 5 := fun t => c459 h t h2 _x36 _x32 _x30 _x40
  have h4 : ¬ p true 0 4 := fun t => c457 h t h2 _x35 _x42 _x32 _x30
  exact c3314 h h3 h4 _x22 h1 _x30 _x31 _x37 _x41 _x38 _x29 _x35
theorem c3598 (_x41 : p true 4 6) (_x31 : p true 1 5) (_x32 : p true 1 6) (_x37 : ¬ p true 3 4) (_x40 : p true 4 5) (_x30 : p true 1 4) (_x29 : ¬ p true 1 3) (_x42 : p true 5 6) (_x38 : ¬ p true 3 5) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x28 : p true 1 2) : False := by
  have h0 : p true 2 3 := Classical.byContradiction (fun t => c3594 h t _x41 _x28 _x32 _x37 _x40 _x30 _x29 _x42 _x38 _x36 _x35)
  have h1 : ¬ p true 3 6 := fun t => c753 h _x30 _x28 h0 t _x42 _x40
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c3597 h t _x41 _x31 _x32 _x37 _x40 _x30 _x29 _x42 _x38 _x36 _x35 _x28)
  have h3 : ¬ p true 0 2 := fun t => c401 h t h2 _x30 _x40 _x42 _x36
  have h4 : ¬ p true 0 6 := fun t => c399 h t h2 _x30 _x40 _x35 _x36
  have h5 : ¬ p true 0 4 := fun t => c421 h t h2 _x32 _x36 _x35 _x40
  have h6 : ¬ p true 0 5 := fun t => c391 h t h2 _x28 _x36 _x41 _x40
  exact c988 h h3 h5 h6 h4 _x29 _x37 _x38 h1
theorem c3599 (_x29 : ¬ p true 1 3) (_x42 : p true 5 6) (_x38 : ¬ p true 3 5) (_x13 : p false 2 4) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x7 : ¬ p false 1 2) (_x6 : p false 0 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : ¬ p false 1 4 := fun t => c90 h _x5 _x2 _x13 t h2 h0
  have h4 : ¬ p false 4 5 := fun t => c44 h _x2 _x1 h2 h0 t _x13
  have h5 : p true 1 4 := Classical.byContradiction (fun t => c9 h h3 t)
  have h6 : p true 4 5 := Classical.byContradiction (fun t => c19 h h4 t)
  have h7 : ¬ p true 3 4 := fun t => c3591 h t _x29 _x42 _x38 _x13 _x36 _x35 _x7 _x6 _x5 _x4 _x2 _x1
  have h8 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h7)
  have h9 : ¬ p false 1 6 := fun t => c214 h _x6 _x2 _x13 h8 h2 t
  have h10 : ¬ p false 1 5 := fun t => c64 h _x2 _x1 t h0 h8 _x13
  have h11 : p true 1 6 := Classical.byContradiction (fun t => c11 h h9 t)
  have h12 : p true 1 5 := Classical.byContradiction (fun t => c10 h h10 t)
  have h13 : ¬ p true 4 6 := fun t => c3598 h t h12 h11 h7 h6 h5 _x29 _x42 _x38 _x36 _x35 h1
  have h14 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h13)
  have h15 : ¬ p false 2 3 := fun t => c154 h _x6 _x1 h2 t _x13 h14
  have h16 : ¬ p false 3 6 := fun t => c642 h _x5 _x2 _x13 h14 t h0
  have h17 : p true 2 3 := Classical.byContradiction (fun t => c12 h h15 t)
  have h18 : p true 3 6 := Classical.byContradiction (fun t => c18 h h16 t)
  exact c753 h h5 h1 h17 h18 _x42 h6
theorem c3600 (_x37 : p true 3 4) (_x11 : p false 1 6) (_x29 : p true 1 3) (_x42 : p true 5 6) (_x17 : p false 3 5) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x28 : p true 1 2) (_x3 : p false 0 3) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p true 4 6 := fun t => c777 h _x29 _x28 _x35 _x42 t _x37
  have h1 : ¬ p true 4 5 := fun t => c789 h _x29 _x28 _x36 _x42 t _x37
  have h2 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h0)
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h1)
  exact c544 h _x3 _x1 _x11 h2 h3 _x17
theorem c3601 (_x11 : p false 1 6) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x6 : p false 0 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 1 2 := fun t => c3285 h t _x6 _x1 _x5 _x4 _x3 _x2
  have h1 : ¬ p true 2 4 := fun t => c3466 h t _x36 _x35 _x6 _x5 _x4 _x3 _x2 _x1
  have h2 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h1)
  have h3 : ¬ p true 3 5 := fun t => c3578 h t _x36 _x35 _x6 _x5 _x4 _x3 _x2 _x1
  have h4 : p true 5 6 := Classical.byContradiction (fun t => c3585 h t _x36 _x35 _x6 _x5 _x4 _x3 _x2 _x1)
  have h5 : p true 1 3 := Classical.byContradiction (fun t => c3599 h t h4 h3 h2 _x36 _x35 h0 _x6 _x5 _x4 _x2 _x1)
  have h6 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h3)
  have h7 : p true 1 2 := Classical.byContradiction (fun t => c7 h h0 t)
  have h8 : ¬ p true 3 4 := fun t => c3600 h t _x11 h5 h4 h6 _x36 _x35 h7 _x3 _x1
  have h9 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h8)
  have h10 : ¬ p false 1 3 := fun t => c214 h _x6 _x2 h2 h9 t _x11
  have h11 : ¬ p false 3 6 := fun t => c184 h _x2 _x1 _x11 t h9 h2
  have h12 : ¬ p false 2 6 := fun t => c180 h _x3 _x1 _x11 t h2 h9
  have h13 : ¬ p false 1 5 := fun t => c598 h _x6 _x4 h9 h6 t _x11
  have h14 : ¬ p false 5 6 := fun t => c634 h _x6 _x2 h2 h9 h6 t
  have h15 : ¬ p false 4 6 := fun t => c542 h _x5 _x1 _x11 t h9 h6
  have h16 : ¬ p false 1 4 := fun t => c616 h _x6 _x5 h6 h9 t _x11
  exact c1362 h h0 h10 h16 h13 h12 h11 h15 h14
theorem c3602 (_x37 : p true 3 4) (_x32 : p true 1 6) (_x29 : p true 1 3) (_x42 : p true 5 6) (_x17 : p false 3 5) (_x13 : p false 2 4) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x28 : p true 1 2) (_x6 : p false 0 6) (_x3 : p false 0 3) (_x2 : p false 0 2) : False := by
  have h0 : ¬ p true 4 5 := fun t => c807 h _x32 _x29 _x37 t _x35 _x36
  have h1 : ¬ p true 4 6 := fun t => c777 h _x29 _x28 _x35 _x42 t _x37
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h0)
  have h3 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h1)
  have h4 : ¬ p false 3 6 := fun t => c638 h _x6 _x2 _x13 h2 _x17 t
  have h5 : ¬ p false 2 3 := fun t => c626 h _x6 _x2 t _x17 h2 h3
  have h6 : p true 3 6 := Classical.byContradiction (fun t => c18 h h4 t)
  have h7 : p true 2 3 := Classical.byContradiction (fun t => c12 h h5 t)
  have h8 : ¬ p true 1 4 := fun t => c775 h t _x28 _x35 _x42 h6 _x37
  have h9 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h8)
  have h10 : ¬ p true 1 5 := fun t => c3142 h h8 h7 _x32 h0 _x42 t h6 _x36 h1 _x35 _x29
  have h11 : ¬ p false 1 5 := fun t => c92 h _x3 _x2 _x13 h9 t _x17
  exact c10 h h11 h10
theorem c3603 (_x30 : ¬ p true 1 4) (_x41 : p true 4 6) (_x37 : ¬ p true 3 4) (_x32 : p true 1 6) (_x29 : p true 1 3) (_x42 : p true 5 6) (_x17 : p false 3 5) (_x34 : ¬ p true 2 4) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x6 : p false 0 6) (_x5 : p false 0 5) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h2 : ¬ p false 1 5 := fun t => c64 h _x2 _x1 t _x17 h1 h0
  have h3 : p true 1 5 := Classical.byContradiction (fun t => c10 h h2 t)
  have h4 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h5 : ¬ p false 2 3 := fun t => c46 h _x5 _x1 h4 h0 t _x17
  have h6 : p true 2 3 := Classical.byContradiction (fun t => c12 h h5 t)
  have h7 : ¬ p true 4 5 := fun t => c795 h _x32 _x29 h6 _x35 t _x41
  have h8 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h7)
  have h9 : p true 0 1 := Classical.byContradiction (fun t => c3118 h t _x37 _x29 h3 h6 _x30 _x36 _x42 _x32 _x34 h7 _x35)
  have h10 : ¬ p false 3 6 := fun t => c638 h _x6 _x2 h0 h8 _x17 t
  have h11 : ¬ p true 0 3 := fun t => c307 h t h9 _x32 _x42 _x35 h6
  have h12 : ¬ p true 0 5 := fun t => c277 h t h9 _x29 h6 _x36 _x42
  have h13 : ¬ p true 0 6 := fun t => c275 h t h9 _x29 h6 _x35 _x42
  have h14 : p true 3 6 := Classical.byContradiction (fun t => c18 h h10 t)
  have h15 : p true 0 2 := Classical.byContradiction (fun t => c1041 h t h11 h12 h13 _x30 _x34 _x37 h7)
  exact c285 h h15 h9 _x29 h14 _x42 _x35
theorem c3604 (_x39 : ¬ p true 3 6) (_x40 : p true 4 5) (_x30 : p true 1 4) (_x41 : p true 4 6) (_x33 : ¬ p true 2 3) (_x28 : p true 1 2) (_x37 : ¬ p true 3 4) (_x38 : ¬ p true 3 5) (_x42 : p true 5 6) (_x32 : p true 1 6) (_x36 : p true 2 6) (_x35 : p true 2 5) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c3463 h t _x41 _x30 _x40 _x33 _x39 _x37 _x38 _x42 _x32 _x36 _x35 _x28)
  have h1 : ¬ p true 0 2 := fun t => c401 h t h0 _x30 _x40 _x42 _x36
  have h2 : ¬ p true 0 6 := fun t => c399 h t h0 _x30 _x40 _x35 _x36
  have h3 : ¬ p true 0 4 := fun t => c421 h t h0 _x32 _x36 _x35 _x40
  have h4 : ¬ p true 0 5 := fun t => c391 h t h0 _x28 _x36 _x41 _x40
  exact c987 h h1 h3 h4 h2 _x33 _x37 _x38 _x39
theorem c3605 (_x40 : p true 4 5) (_x30 : p true 1 4) (_x41 : p true 4 6) (_x37 : ¬ p true 3 4) (_x32 : p true 1 6) (_x29 : p true 1 3) (_x42 : p true 5 6) (_x38 : ¬ p true 3 5) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 2 3 := fun t => c797 h _x30 _x29 t _x35 _x42 _x41
  have h1 : ¬ p true 3 6 := fun t => c821 h _x30 _x29 t _x36 _x35 _x40
  exact c3604 h h1 _x40 _x30 _x41 h0 _x28 _x37 _x38 _x42 _x32 _x36 _x35
theorem c3606 (_x41 : p true 4 6) (_x37 : ¬ p true 3 4) (_x32 : p true 1 6) (_x29 : p true 1 3) (_x42 : p true 5 6) (_x38 : ¬ p true 3 5) (_x34 : ¬ p true 2 4) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x7 : ¬ p false 1 2) (_x6 : p false 0 6) (_x5 : p false 0 5) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h3 : ¬ p false 2 6 := fun t => c736 h _x6 _x5 h0 h2 h1 t
  have h4 : ¬ p false 5 6 := fun t => c634 h _x6 _x2 h1 h2 h0 t
  have h5 : ¬ p false 1 5 := fun t => c64 h _x2 _x1 t h0 h2 h1
  have h6 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h7 : p true 1 4 := Classical.byContradiction (fun t => c3603 h t _x41 _x37 _x32 _x29 _x42 h0 _x34 _x36 _x35 _x6 _x5 _x2 _x1)
  have h8 : ¬ p true 2 3 := fun t => c797 h h7 _x29 t _x35 _x42 _x41
  have h9 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h8)
  have h10 : ¬ p false 4 6 := fun t => c734 h _x6 _x5 h0 h9 h1 t
  have h11 : ¬ p false 1 4 := fun t => c46 h _x5 _x1 t h1 h9 h0
  have h12 : ¬ p true 4 5 := fun t => c3605 h t h7 _x41 _x37 _x32 _x29 _x42 _x38 _x36 _x35 h6
  have h13 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h12)
  have h14 : ¬ p false 1 3 := fun t => c44 h _x2 _x1 t h0 h13 h1
  have h15 : ¬ p false 3 6 := fun t => c638 h _x6 _x2 h1 h13 h0 t
  exact c1362 h _x7 h14 h11 h5 h3 h15 h10 h4
theorem c3607 (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) (_x33 : p true 2 3) (_x41 : ¬ p true 4 6) (_x31 : p true 1 5) (_x37 : ¬ p true 3 4) (_x32 : p true 1 6) (_x29 : p true 1 3) (_x42 : p true 5 6) (_x34 : ¬ p true 2 4) (_x36 : p true 2 6) (_x35 : p true 2 5) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c3136 h t _x37 _x29 _x32 _x33 _x34 _x30 _x42 _x31 _x36 _x41 _x35)
  have h1 : ¬ p true 0 3 := fun t => c307 h t h0 _x32 _x42 _x35 _x33
  have h2 : ¬ p true 0 5 := fun t => c277 h t h0 _x29 _x33 _x36 _x42
  have h3 : ¬ p true 0 6 := fun t => c275 h t h0 _x29 _x33 _x35 _x42
  have h4 : ¬ p true 0 2 := fun t => c285 h t h0 _x29 _x39 _x42 _x35
  exact c1040 h h4 h1 h2 h3 _x30 _x34 _x37 _x41
theorem c3608 (_x39 : p true 3 6) (_x33 : p true 2 3) (_x35 : p true 2 5) (_x41 : ¬ p true 4 6) (_x31 : p true 1 5) (_x37 : ¬ p true 3 4) (_x32 : p true 1 6) (_x29 : p true 1 3) (_x42 : p true 5 6) (_x34 : ¬ p true 2 4) (_x36 : p true 2 6) : False := by
  have h0 : p true 1 4 := Classical.byContradiction (fun t => c3607 h t _x39 _x33 _x41 _x31 _x37 _x32 _x29 _x42 _x34 _x36 _x35)
  have h1 : ¬ p true 4 5 := fun t => c801 h h0 _x29 _x33 _x36 _x42 t
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c3145 h t _x37 _x29 _x34 _x33 _x32 h1 _x42 _x31 _x36 _x41 _x35)
  have h3 : ¬ p true 0 3 := fun t => c307 h t h2 _x32 _x42 _x35 _x33
  have h4 : ¬ p true 0 5 := fun t => c277 h t h2 _x29 _x33 _x36 _x42
  have h5 : ¬ p true 0 6 := fun t => c275 h t h2 _x29 _x33 _x35 _x42
  have h6 : ¬ p true 0 2 := fun t => c285 h t h2 _x29 _x39 _x42 _x35
  exact c1037 h h6 h3 h4 h5 _x34 _x37 h1 _x41
theorem c3609 (_x36 : p true 2 6) (_x35 : p true 2 5) (_x6 : p false 0 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 1 2 := fun t => c3285 h t _x6 _x1 _x5 _x4 _x3 _x2
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h h0 t)
  have h2 : ¬ p true 2 4 := fun t => c3466 h t _x36 _x35 _x6 _x5 _x4 _x3 _x2 _x1
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h2)
  have h4 : ¬ p true 3 5 := fun t => c3578 h t _x36 _x35 _x6 _x5 _x4 _x3 _x2 _x1
  have h5 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h4)
  have h6 : p true 5 6 := Classical.byContradiction (fun t => c3585 h t _x36 _x35 _x6 _x5 _x4 _x3 _x2 _x1)
  have h7 : p true 1 3 := Classical.byContradiction (fun t => c3599 h t h6 h4 h3 _x36 _x35 h0 _x6 _x5 _x4 _x2 _x1)
  have h8 : ¬ p false 1 6 := fun t => c3601 h t _x36 _x35 _x6 _x5 _x4 _x3 _x2 _x1
  have h9 : p true 1 6 := Classical.byContradiction (fun t => c11 h h8 t)
  have h10 : ¬ p true 3 4 := fun t => c3602 h t h9 h7 h6 h5 h3 _x36 _x35 h1 _x6 _x3 _x2
  have h11 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h10)
  have h12 : ¬ p false 1 5 := fun t => c64 h _x2 _x1 t h5 h11 h3
  have h13 : p true 1 5 := Classical.byContradiction (fun t => c10 h h12 t)
  have h14 : ¬ p true 4 6 := fun t => c3606 h t h10 h9 h7 h6 h4 h2 _x36 _x35 h0 _x6 _x5 _x2 _x1
  have h15 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h14)
  have h16 : ¬ p false 2 3 := fun t => c734 h _x6 _x5 h5 t h3 h15
  have h17 : ¬ p false 3 6 := fun t => c642 h _x5 _x2 h3 h15 t h5
  have h18 : p true 2 3 := Classical.byContradiction (fun t => c12 h h16 t)
  have h19 : p true 3 6 := Classical.byContradiction (fun t => c18 h h17 t)
  exact c3608 h h19 h18 _x35 h14 h13 h10 h9 h7 h6 h2 _x36
theorem c3610 (_x26 : ¬ p true 0 5) (_x23 : ¬ p true 0 2) (_x22 : ¬ p true 0 1) (_x30 : p true 1 4) (_x39 : ¬ p true 3 6) (_x32 : ¬ p true 1 6) (_x31 : p true 1 5) (_x33 : p true 2 3) (_x42 : ¬ p true 5 6) (_x36 : ¬ p true 2 6) (_x35 : p true 2 5) : False := by
  have h0 : p true 0 3 := Classical.byContradiction (fun t => c1155 h _x22 _x23 t _x26 _x32 _x36 _x39 _x42)
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c1150 h _x22 _x23 t _x26 _x32 _x36 _x39 _x42)
  exact c121 h h1 h0 _x33 _x35 _x31 _x30
theorem c3611 (_x23 : ¬ p true 0 2) (_x22 : ¬ p true 0 1) (_x30 : p true 1 4) (_x39 : ¬ p true 3 6) (_x37 : p true 3 4) (_x34 : p true 2 4) (_x32 : ¬ p true 1 6) (_x31 : p true 1 5) (_x33 : p true 2 3) (_x42 : ¬ p true 5 6) (_x36 : ¬ p true 2 6) (_x35 : p true 2 5) (_x28 : p true 1 2) : False := by
  have h0 : p true 0 5 := Classical.byContradiction (fun t => c3610 h t _x23 _x22 _x30 _x39 _x32 _x31 _x33 _x42 _x36 _x35)
  have h1 : ¬ p true 0 4 := fun t => c141 h h0 t _x37 _x33 _x28 _x31
  have h2 : ¬ p true 0 3 := fun t => c119 h h0 t _x33 _x34 _x30 _x31
  exact c1160 h _x22 _x23 h2 h1 _x32 _x36 _x39 _x42
theorem c3612 (_x22 : ¬ p true 0 1) (_x30 : p true 1 4) (_x39 : ¬ p true 3 6) (_x37 : p true 3 4) (_x34 : p true 2 4) (_x32 : ¬ p true 1 6) (_x31 : p true 1 5) (_x33 : p true 2 3) (_x38 : p true 3 5) (_x42 : ¬ p true 5 6) (_x36 : ¬ p true 2 6) (_x35 : p true 2 5) (_x28 : p true 1 2) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c3611 h t _x22 _x30 _x39 _x37 _x34 _x32 _x31 _x33 _x42 _x36 _x35 _x28)
  have h1 : ¬ p true 0 4 := fun t => c89 h t h0 _x33 _x38 _x31 _x30
  have h2 : ¬ p true 0 3 := fun t => c101 h t h0 _x35 _x31 _x30 _x37
  have h3 : ¬ p true 0 5 := fun t => c87 h t h0 _x33 _x37 _x30 _x31
  exact c1145 h _x22 h2 h1 h3 _x32 _x36 _x39 _x42
theorem c3613 (_x39 : ¬ p true 3 6) (_x37 : p true 3 4) (_x40 : p true 4 5) (_x34 : p true 2 4) (_x32 : ¬ p true 1 6) (_x31 : p true 1 5) (_x33 : p true 2 3) (_x38 : p true 3 5) (_x8 : p false 1 3) (_x42 : ¬ p true 5 6) (_x36 : ¬ p true 2 6) (_x35 : p true 2 5) (_x28 : p true 1 2) (_x5 : p false 0 5) (_x4 : p false 0 4) : False := by
  have h0 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h1 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h2 : ¬ p false 1 4 := fun t => c588 h _x5 _x4 t _x8 h1 h0
  have h3 : p true 1 4 := Classical.byContradiction (fun t => c9 h h2 t)
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c3612 h t h3 _x39 _x37 _x34 _x32 _x31 _x33 _x38 _x42 _x36 _x35 _x28)
  have h5 : ¬ p true 0 3 := fun t => c55 h t h4 h3 _x40 _x35 _x33
  have h6 : ¬ p true 0 4 := fun t => c59 h t h4 _x31 _x35 _x33 _x37
  have h7 : ¬ p true 0 5 := fun t => c51 h t h4 h3 _x37 _x33 _x35
  have h8 : ¬ p true 0 2 := fun t => c57 h t h4 h3 _x40 _x38 _x33
  exact c1140 h h8 h5 h6 h7 _x32 _x36 _x39 _x42
theorem c3614 (_x26 : ¬ p true 0 5) (_x23 : ¬ p true 0 2) (_x22 : ¬ p true 0 1) (_x30 : p true 1 4) (_x41 : ¬ p true 4 6) (_x32 : ¬ p true 1 6) (_x31 : p true 1 5) (_x33 : p true 2 3) (_x42 : ¬ p true 5 6) (_x36 : ¬ p true 2 6) (_x35 : p true 2 5) : False := by
  have h0 : p true 0 3 := Classical.byContradiction (fun t => c1154 h _x22 _x23 t _x26 _x32 _x36 _x41 _x42)
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c1149 h _x22 _x23 t _x26 _x32 _x36 _x41 _x42)
  exact c121 h h1 h0 _x33 _x35 _x31 _x30
theorem c3615 (_x23 : ¬ p true 0 2) (_x22 : ¬ p true 0 1) (_x30 : p true 1 4) (_x41 : ¬ p true 4 6) (_x37 : p true 3 4) (_x34 : p true 2 4) (_x32 : ¬ p true 1 6) (_x31 : p true 1 5) (_x33 : p true 2 3) (_x42 : ¬ p true 5 6) (_x36 : ¬ p true 2 6) (_x35 : p true 2 5) (_x28 : p true 1 2) : False := by
  have h0 : p true 0 5 := Classical.byContradiction (fun t => c3614 h t _x23 _x22 _x30 _x41 _x32 _x31 _x33 _x42 _x36 _x35)
  have h1 : ¬ p true 0 4 := fun t => c141 h h0 t _x37 _x33 _x28 _x31
  have h2 : ¬ p true 0 3 := fun t => c119 h h0 t _x33 _x34 _x30 _x31
  exact c1159 h _x22 _x23 h2 h1 _x32 _x36 _x41 _x42
theorem c3616 (_x22 : ¬ p true 0 1) (_x30 : p true 1 4) (_x41 : ¬ p true 4 6) (_x37 : p true 3 4) (_x34 : p true 2 4) (_x32 : ¬ p true 1 6) (_x31 : p true 1 5) (_x33 : p true 2 3) (_x38 : p true 3 5) (_x42 : ¬ p true 5 6) (_x36 : ¬ p true 2 6) (_x35 : p true 2 5) (_x28 : p true 1 2) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c3615 h t _x22 _x30 _x41 _x37 _x34 _x32 _x31 _x33 _x42 _x36 _x35 _x28)
  have h1 : ¬ p true 0 4 := fun t => c89 h t h0 _x33 _x38 _x31 _x30
  have h2 : ¬ p true 0 3 := fun t => c101 h t h0 _x35 _x31 _x30 _x37
  have h3 : ¬ p true 0 5 := fun t => c87 h t h0 _x33 _x37 _x30 _x31
  exact c1144 h _x22 h2 h1 h3 _x32 _x36 _x41 _x42
theorem c3617 (_x32 : ¬ p true 1 6) (_x33 : p true 2 3) (_x38 : p true 3 5) (_x8 : p false 1 3) (_x42 : ¬ p true 5 6) (_x36 : ¬ p true 2 6) (_x35 : p true 2 5) (_x28 : p true 1 2) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) : False := by
  have h0 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h2 : ¬ p false 1 5 := fun t => c344 h _x3 _x2 h1 h0 t _x8
  have h3 : p true 1 5 := Classical.byContradiction (fun t => c10 h h2 t)
  have h4 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h5 : ¬ p false 2 4 := fun t => c232 h _x4 _x3 _x8 h4 h1 t
  have h6 : ¬ p false 4 5 := fun t => c560 h _x4 _x3 _x8 h4 h0 t
  have h7 : ¬ p false 3 4 := fun t => c218 h _x4 _x2 h1 h4 _x8 t
  have h8 : p true 2 4 := Classical.byContradiction (fun t => c13 h h5 t)
  have h9 : p true 4 5 := Classical.byContradiction (fun t => c19 h h6 t)
  have h10 : p true 3 4 := Classical.byContradiction (fun t => c16 h h7 t)
  have h11 : p true 3 6 := Classical.byContradiction (fun t => c3613 h t h10 h9 h8 _x32 h3 _x33 _x38 _x8 _x42 _x36 _x35 _x28 _x5 _x4)
  have h12 : ¬ p true 4 6 := fun t => c763 h h3 _x28 h8 t h11 _x38
  have h13 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h12)
  have h14 : ¬ p false 1 4 := fun t => c224 h _x3 _x2 h1 h13 t _x8
  have h15 : p true 1 4 := Classical.byContradiction (fun t => c9 h h14 t)
  have h16 : p true 0 1 := Classical.byContradiction (fun t => c3616 h t h15 h12 h10 h8 _x32 h3 _x33 _x38 _x42 _x36 _x35 _x28)
  have h17 : ¬ p true 0 3 := fun t => c55 h t h16 h15 h9 _x35 _x33
  have h18 : ¬ p true 0 4 := fun t => c59 h t h16 h3 _x35 _x33 h10
  have h19 : ¬ p true 0 5 := fun t => c51 h t h16 h15 h10 _x33 _x35
  have h20 : ¬ p true 0 2 := fun t => c57 h t h16 h15 h9 _x38 _x33
  exact c1139 h h20 h17 h18 h19 _x32 _x36 h12 _x42
theorem c3618 (_x41 : p true 4 6) (_x32 : p true 1 6) (_x31 : p true 1 5) (_x33 : p true 2 3) (_x38 : p true 3 5) (_x21 : p false 5 6) (_x15 : p false 2 6) (_x35 : p true 2 5) (_x28 : p true 1 2) (_x5 : p false 0 5) (_x3 : p false 0 3) : False := by
  have h0 : ¬ p true 3 4 := fun t => c767 h _x32 _x28 _x35 _x38 t _x41
  have h1 : ¬ p true 2 4 := fun t => c855 h _x32 _x31 _x38 _x33 t _x41
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h0)
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h1)
  exact c684 h _x5 _x3 h2 h3 _x15 _x21
theorem c3619 (_x26 : ¬ p true 0 5) (_x23 : ¬ p true 0 2) (_x22 : ¬ p true 0 1) (_x39 : ¬ p true 3 6) (_x30 : p true 1 4) (_x41 : ¬ p true 4 6) (_x31 : p true 1 5) (_x33 : p true 2 3) (_x42 : ¬ p true 5 6) (_x36 : ¬ p true 2 6) (_x35 : p true 2 5) : False := by
  have h0 : p true 0 3 := Classical.byContradiction (fun t => c1152 h _x22 _x23 t _x26 _x36 _x39 _x41 _x42)
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c1147 h _x22 _x23 t _x26 _x36 _x39 _x41 _x42)
  exact c121 h h1 h0 _x33 _x35 _x31 _x30
theorem c3620 (_x23 : ¬ p true 0 2) (_x22 : ¬ p true 0 1) (_x39 : ¬ p true 3 6) (_x34 : p true 2 4) (_x30 : p true 1 4) (_x37 : p true 3 4) (_x41 : ¬ p true 4 6) (_x31 : p true 1 5) (_x33 : p true 2 3) (_x42 : ¬ p true 5 6) (_x36 : ¬ p true 2 6) (_x35 : p true 2 5) (_x28 : p true 1 2) : False := by
  have h0 : p true 0 5 := Classical.byContradiction (fun t => c3619 h t _x23 _x22 _x39 _x30 _x41 _x31 _x33 _x42 _x36 _x35)
  have h1 : ¬ p true 0 4 := fun t => c141 h h0 t _x37 _x33 _x28 _x31
  have h2 : ¬ p true 0 3 := fun t => c119 h h0 t _x33 _x34 _x30 _x31
  exact c1157 h _x22 _x23 h2 h1 _x36 _x39 _x41 _x42
theorem c3621 (_x22 : ¬ p true 0 1) (_x39 : ¬ p true 3 6) (_x34 : p true 2 4) (_x30 : p true 1 4) (_x37 : p true 3 4) (_x41 : ¬ p true 4 6) (_x31 : p true 1 5) (_x33 : p true 2 3) (_x38 : p true 3 5) (_x42 : ¬ p true 5 6) (_x36 : ¬ p true 2 6) (_x35 : p true 2 5) (_x28 : p true 1 2) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c3620 h t _x22 _x39 _x34 _x30 _x37 _x41 _x31 _x33 _x42 _x36 _x35 _x28)
  have h1 : ¬ p true 0 4 := fun t => c89 h t h0 _x33 _x38 _x31 _x30
  have h2 : ¬ p true 0 3 := fun t => c101 h t h0 _x35 _x31 _x30 _x37
  have h3 : ¬ p true 0 5 := fun t => c87 h t h0 _x33 _x37 _x30 _x31
  exact c1142 h _x22 h2 h1 h3 _x36 _x39 _x41 _x42
theorem c3622 (_x34 : p true 2 4) (_x30 : p true 1 4) (_x41 : ¬ p true 4 6) (_x32 : p true 1 6) (_x31 : p true 1 5) (_x38 : p true 3 5) (_x8 : p false 1 3) (_x42 : ¬ p true 5 6) (_x36 : ¬ p true 2 6) (_x35 : p true 2 5) (_x28 : p true 1 2) (_x5 : p false 0 5) (_x1 : p false 0 1) : False := by
  have h0 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h2 : ¬ p false 3 4 := fun t => c504 h _x5 _x1 _x8 t h1 h0
  have h3 : p true 3 4 := Classical.byContradiction (fun t => c16 h h2 t)
  have h4 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h5 : ¬ p false 2 3 := fun t => c276 h _x5 _x1 _x8 t h4 h0
  have h6 : p true 2 3 := Classical.byContradiction (fun t => c12 h h5 t)
  have h7 : ¬ p true 3 6 := fun t => c853 h _x32 _x31 _x35 _x34 h3 t
  have h8 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h7)
  have h9 : ¬ p false 4 5 := fun t => c510 h _x5 _x1 _x8 h8 h1 t
  have h10 : p true 4 5 := Classical.byContradiction (fun t => c19 h h9 t)
  have h11 : p true 0 1 := Classical.byContradiction (fun t => c3621 h t h7 _x34 _x30 h3 _x41 _x31 h6 _x38 _x42 _x36 _x35 _x28)
  have h12 : ¬ p true 0 3 := fun t => c55 h t h11 _x30 h10 _x35 h6
  have h13 : ¬ p true 0 4 := fun t => c59 h t h11 _x31 _x35 h6 h3
  have h14 : ¬ p true 0 5 := fun t => c51 h t h11 _x30 h3 h6 _x35
  have h15 : ¬ p true 0 2 := fun t => c57 h t h11 _x30 h10 _x38 h6
  exact c1137 h h15 h12 h13 h14 _x36 h7 _x41 _x42
theorem c3623 (_x8 : p false 1 3) (_x42 : ¬ p true 5 6) (_x36 : ¬ p true 2 6) (_x35 : p true 2 5) (_x7 : ¬ p false 1 2) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : ¬ p false 3 5 := fun t => c280 h _x2 _x1 _x8 t h0 h1
  have h4 : ¬ p false 2 3 := fun t => c276 h _x5 _x1 _x8 t h1 h0
  have h5 : ¬ p false 1 5 := fun t => c344 h _x3 _x2 h1 h0 t _x8
  have h6 : p true 3 5 := Classical.byContradiction (fun t => c17 h h3 t)
  have h7 : p true 2 3 := Classical.byContradiction (fun t => c12 h h4 t)
  have h8 : p true 1 5 := Classical.byContradiction (fun t => c10 h h5 t)
  have h9 : p true 1 6 := Classical.byContradiction (fun t => c3617 h t h7 h6 _x8 _x42 _x36 _x35 h2 _x5 _x4 _x3 _x2)
  have h10 : ¬ p true 4 6 := fun t => c3618 h t h9 h8 h7 h6 h0 h1 _x35 h2 _x5 _x3
  have h11 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h10)
  have h12 : ¬ p false 3 4 := fun t => c504 h _x5 _x1 _x8 t h11 h0
  have h13 : ¬ p false 1 4 := fun t => c224 h _x3 _x2 h1 h11 t _x8
  have h14 : p true 1 4 := Classical.byContradiction (fun t => c9 h h13 t)
  have h15 : ¬ p true 2 4 := fun t => c3622 h t h14 h10 h9 h8 h6 _x8 _x42 _x36 _x35 h2 _x5 _x1
  have h16 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h15)
  have h17 : ¬ p false 1 6 := fun t => c3467 h t _x8 h0 h16 _x7 _x5 _x4 _x3 _x2
  have h18 : ¬ p false 3 6 := fun t => c162 h _x4 _x1 _x8 t h1 h16
  exact c1212 h _x7 h13 h5 h17 h4 h12 h3 h18
theorem c3624 (_x26 : ¬ p true 0 5) (_x23 : ¬ p true 0 2) (_x22 : ¬ p true 0 1) (_x39 : ¬ p true 3 6) (_x31 : p true 1 5) (_x40 : p true 4 5) (_x34 : p true 2 4) (_x32 : ¬ p true 1 6) (_x29 : p true 1 3) (_x42 : ¬ p true 5 6) (_x36 : ¬ p true 2 6) (_x35 : p true 2 5) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c3100 h _x22 _x26 t _x42 _x39 _x31 _x32 _x36 _x34 _x40 _x29)
  have h1 : p true 0 3 := Classical.byContradiction (fun t => c1155 h _x22 _x23 t _x26 _x32 _x36 _x39 _x42)
  exact c113 h h0 h1 _x29 _x31 _x35 _x34
theorem c3625 (_x23 : ¬ p true 0 2) (_x22 : ¬ p true 0 1) (_x39 : ¬ p true 3 6) (_x31 : p true 1 5) (_x40 : p true 4 5) (_x33 : p true 2 3) (_x34 : p true 2 4) (_x37 : p true 3 4) (_x32 : ¬ p true 1 6) (_x29 : p true 1 3) (_x42 : ¬ p true 5 6) (_x36 : ¬ p true 2 6) (_x35 : p true 2 5) (_x28 : p true 1 2) : False := by
  have h0 : p true 0 5 := Classical.byContradiction (fun t => c3624 h t _x23 _x22 _x39 _x31 _x40 _x34 _x32 _x29 _x42 _x36 _x35)
  have h1 : ¬ p true 0 4 := fun t => c141 h h0 t _x37 _x33 _x28 _x31
  have h2 : ¬ p true 0 3 := fun t => c107 h h0 t _x29 _x28 _x34 _x40
  exact c1160 h _x22 _x23 h2 h1 _x32 _x36 _x39 _x42
theorem c3626 (_x22 : ¬ p true 0 1) (_x39 : ¬ p true 3 6) (_x28 : p true 1 2) (_x31 : p true 1 5) (_x40 : p true 4 5) (_x33 : p true 2 3) (_x34 : p true 2 4) (_x37 : p true 3 4) (_x32 : ¬ p true 1 6) (_x29 : p true 1 3) (_x42 : ¬ p true 5 6) (_x36 : ¬ p true 2 6) (_x35 : p true 2 5) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c3625 h t _x22 _x39 _x31 _x40 _x33 _x34 _x37 _x32 _x29 _x42 _x36 _x35 _x28)
  have h1 : ¬ p true 0 4 := fun t => c85 h t h0 _x33 _x29 _x31 _x40
  have h2 : ¬ p true 0 5 := fun t => c95 h t h0 _x34 _x37 _x29 _x31
  exact c3100 h _x22 h2 h1 _x42 _x39 _x31 _x32 _x36 _x34 _x40 _x29
theorem c3627 (_x39 : ¬ p true 3 6) (_x31 : p true 1 5) (_x28 : p true 1 2) (_x35 : p true 2 5) (_x40 : p true 4 5) (_x33 : p true 2 3) (_x34 : p true 2 4) (_x37 : p true 3 4) (_x32 : ¬ p true 1 6) (_x29 : p true 1 3) (_x42 : ¬ p true 5 6) (_x36 : ¬ p true 2 6) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c3626 h t _x39 _x28 _x31 _x40 _x33 _x34 _x37 _x32 _x29 _x42 _x36 _x35)
  have h1 : ¬ p true 0 3 := fun t => c61 h t h0 _x31 _x35 _x34 _x37
  have h2 : ¬ p true 0 4 := fun t => c59 h t h0 _x31 _x35 _x33 _x37
  have h3 : ¬ p true 0 5 := fun t => c39 h t h0 _x29 _x37 _x34 _x35
  have h4 : ¬ p true 0 2 := fun t => c41 h t h0 _x29 _x37 _x40 _x35
  exact c1140 h h4 h1 h2 h3 _x32 _x36 _x39 _x42
theorem c3628 (_x9 : p false 1 4) (_x33 : p true 2 3) (_x34 : p true 2 4) (_x37 : p true 3 4) (_x41 : p true 4 6) (_x32 : ¬ p true 1 6) (_x29 : p true 1 3) (_x42 : ¬ p true 5 6) (_x36 : ¬ p true 2 6) (_x35 : p true 2 5) (_x28 : p true 1 2) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x2 : p false 0 2) : False := by
  have h0 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h1 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h2 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h3 : ¬ p false 4 5 := fun t => c458 h _x5 _x2 h2 h0 _x9 t
  have h4 : ¬ p false 1 5 := fun t => c464 h _x4 _x2 h2 h1 t _x9
  have h5 : p true 4 5 := Classical.byContradiction (fun t => c19 h h3 t)
  have h6 : p true 1 5 := Classical.byContradiction (fun t => c10 h h4 t)
  have h7 : ¬ p true 3 6 := fun t => c773 h _x29 _x28 _x35 h5 _x41 t
  exact c3627 h h7 h6 _x28 _x35 h5 _x33 _x34 _x37 _x32 _x29 _x42 _x36
theorem c3629 (_x26 : ¬ p true 0 5) (_x23 : ¬ p true 0 2) (_x22 : ¬ p true 0 1) (_x39 : ¬ p true 3 6) (_x30 : p true 1 4) (_x38 : p true 3 5) (_x32 : ¬ p true 1 6) (_x42 : ¬ p true 5 6) (_x36 : ¬ p true 2 6) (_x35 : p true 2 5) (_x28 : p true 1 2) : False := by
  have h0 : p true 0 3 := Classical.byContradiction (fun t => c1155 h _x22 _x23 t _x26 _x32 _x36 _x39 _x42)
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c1150 h _x22 _x23 t _x26 _x32 _x36 _x39 _x42)
  exact c129 h h1 h0 _x38 _x35 _x28 _x30
theorem c3630 (_x23 : ¬ p true 0 2) (_x22 : ¬ p true 0 1) (_x39 : ¬ p true 3 6) (_x30 : p true 1 4) (_x33 : p true 2 3) (_x34 : p true 2 4) (_x38 : p true 3 5) (_x32 : ¬ p true 1 6) (_x29 : p true 1 3) (_x42 : ¬ p true 5 6) (_x36 : ¬ p true 2 6) (_x35 : p true 2 5) (_x28 : p true 1 2) : False := by
  have h0 : p true 0 5 := Classical.byContradiction (fun t => c3629 h t _x23 _x22 _x39 _x30 _x38 _x32 _x42 _x36 _x35 _x28)
  have h1 : ¬ p true 0 4 := fun t => c133 h h0 t _x30 _x29 _x33 _x35
  have h2 : ¬ p true 0 3 := fun t => c111 h h0 t _x29 _x30 _x34 _x35
  exact c1160 h _x22 _x23 h2 h1 _x32 _x36 _x39 _x42
theorem c3631 (_x22 : ¬ p true 0 1) (_x40 : p true 4 5) (_x39 : ¬ p true 3 6) (_x30 : p true 1 4) (_x33 : p true 2 3) (_x34 : p true 2 4) (_x38 : p true 3 5) (_x32 : ¬ p true 1 6) (_x29 : p true 1 3) (_x42 : ¬ p true 5 6) (_x36 : ¬ p true 2 6) (_x35 : p true 2 5) (_x28 : p true 1 2) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c3630 h t _x22 _x39 _x30 _x33 _x34 _x38 _x32 _x29 _x42 _x36 _x35 _x28)
  have h1 : ¬ p true 0 3 := fun t => c105 h t h0 _x35 _x40 _x30 _x29
  have h2 : ¬ p true 0 5 := fun t => c91 h t h0 _x34 _x30 _x29 _x38
  have h3 : ¬ p true 0 4 := fun t => c103 h t h0 _x35 _x38 _x29 _x30
  exact c1145 h _x22 h1 h3 h2 _x32 _x36 _x39 _x42
theorem c3632 (_x40 : p true 4 5) (_x39 : ¬ p true 3 6) (_x30 : p true 1 4) (_x33 : p true 2 3) (_x34 : p true 2 4) (_x37 : p true 3 4) (_x38 : p true 3 5) (_x32 : ¬ p true 1 6) (_x29 : p true 1 3) (_x42 : ¬ p true 5 6) (_x36 : ¬ p true 2 6) (_x35 : p true 2 5) (_x28 : p true 1 2) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c3631 h t _x40 _x39 _x30 _x33 _x34 _x38 _x32 _x29 _x42 _x36 _x35 _x28)
  have h1 : ¬ p true 0 3 := fun t => c55 h t h0 _x30 _x40 _x35 _x33
  have h2 : ¬ p true 0 4 := fun t => c37 h t h0 _x29 _x33 _x35 _x40
  have h3 : ¬ p true 0 5 := fun t => c39 h t h0 _x29 _x37 _x34 _x35
  have h4 : ¬ p true 0 2 := fun t => c57 h t h0 _x30 _x40 _x38 _x33
  exact c1140 h h4 h1 h2 h3 _x32 _x36 _x39 _x42
theorem c3633 (_x33 : p true 2 3) (_x34 : p true 2 4) (_x37 : p true 3 4) (_x41 : p true 4 6) (_x38 : p true 3 5) (_x32 : ¬ p true 1 6) (_x29 : p true 1 3) (_x42 : ¬ p true 5 6) (_x36 : ¬ p true 2 6) (_x35 : p true 2 5) (_x28 : p true 1 2) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) : False := by
  have h0 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h1 : ¬ p false 1 4 := fun t => c3628 h t _x33 _x34 _x37 _x41 _x32 _x29 _x42 _x36 _x35 _x28 _x5 _x4 _x2
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c9 h h1 t)
  have h3 : ¬ p true 3 6 := fun t => c769 h h2 _x28 _x35 _x38 t _x41
  have h4 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h3)
  have h5 : ¬ p true 4 5 := fun t => c3632 h t h3 h2 _x33 _x34 _x37 _x38 _x32 _x29 _x42 _x36 _x35 _x28
  have h6 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h5)
  have h7 : ¬ p false 1 5 := fun t => c580 h _x4 _x3 h4 h0 t h6
  have h8 : p true 1 5 := Classical.byContradiction (fun t => c10 h h7 t)
  have h9 : p true 0 1 := Classical.byContradiction (fun t => c3612 h t h2 h3 _x37 _x34 _x32 h8 _x33 _x38 _x42 _x36 _x35 _x28)
  have h10 : ¬ p true 0 3 := fun t => c61 h t h9 h8 _x35 _x34 _x37
  have h11 : ¬ p true 0 4 := fun t => c59 h t h9 h8 _x35 _x33 _x37
  have h12 : ¬ p true 0 5 := fun t => c39 h t h9 _x29 _x37 _x34 _x35
  have h13 : ¬ p true 0 2 := fun t => c53 h t h9 h2 _x37 _x38 _x35
  exact c1140 h h13 h10 h11 h12 _x32 _x36 h3 _x42
theorem c3634 (_x23 : ¬ p true 0 2) (_x22 : ¬ p true 0 1) (_x39 : ¬ p true 3 6) (_x30 : p true 1 4) (_x31 : p true 1 5) (_x40 : p true 4 5) (_x34 : p true 2 4) (_x37 : p true 3 4) (_x32 : ¬ p true 1 6) (_x29 : p true 1 3) (_x42 : ¬ p true 5 6) (_x36 : ¬ p true 2 6) (_x35 : p true 2 5) (_x28 : p true 1 2) : False := by
  have h0 : p true 0 5 := Classical.byContradiction (fun t => c3624 h t _x23 _x22 _x39 _x31 _x40 _x34 _x32 _x29 _x42 _x36 _x35)
  have h1 : ¬ p true 0 3 := fun t => c111 h h0 t _x29 _x30 _x34 _x35
  have h2 : ¬ p true 0 4 := fun t => c139 h h0 t _x37 _x29 _x28 _x35
  exact c1160 h _x22 _x23 h1 h2 _x32 _x36 _x39 _x42
theorem c3635 (_x22 : ¬ p true 0 1) (_x39 : ¬ p true 3 6) (_x28 : p true 1 2) (_x30 : p true 1 4) (_x31 : p true 1 5) (_x40 : p true 4 5) (_x34 : p true 2 4) (_x37 : p true 3 4) (_x32 : ¬ p true 1 6) (_x29 : p true 1 3) (_x42 : ¬ p true 5 6) (_x36 : ¬ p true 2 6) (_x35 : p true 2 5) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c3634 h t _x22 _x39 _x30 _x31 _x40 _x34 _x37 _x32 _x29 _x42 _x36 _x35 _x28)
  have h1 : ¬ p true 0 4 := fun t => c99 h t h0 _x35 _x31 _x29 _x37
  have h2 : ¬ p true 0 5 := fun t => c95 h t h0 _x34 _x37 _x29 _x31
  exact c3100 h _x22 h2 h1 _x42 _x39 _x31 _x32 _x36 _x34 _x40 _x29
theorem c3636 (_x34 : p true 2 4) (_x37 : p true 3 4) (_x41 : p true 4 6) (_x38 : p true 3 5) (_x32 : ¬ p true 1 6) (_x29 : p true 1 3) (_x42 : ¬ p true 5 6) (_x36 : ¬ p true 2 6) (_x35 : p true 2 5) (_x28 : p true 1 2) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h1 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h2 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h3 : ¬ p true 2 3 := fun t => c3633 h t _x34 _x37 _x41 _x38 _x32 _x29 _x42 _x36 _x35 _x28 _x5 _x4 _x3 _x2
  have h4 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h3)
  have h5 : ¬ p false 4 5 := fun t => c680 h _x4 _x3 h4 h2 h1 t
  have h6 : ¬ p false 1 5 := fun t => c294 h _x3 _x1 t h1 h2 h4
  have h7 : ¬ p false 1 4 := fun t => c240 h _x4 _x3 h4 h2 h0 t
  have h8 : p true 4 5 := Classical.byContradiction (fun t => c19 h h5 t)
  have h9 : p true 1 5 := Classical.byContradiction (fun t => c10 h h6 t)
  have h10 : p true 1 4 := Classical.byContradiction (fun t => c9 h h7 t)
  have h11 : ¬ p true 3 6 := fun t => c773 h _x29 _x28 _x35 h8 _x41 t
  have h12 : p true 0 1 := Classical.byContradiction (fun t => c3635 h t h11 _x28 h10 h9 h8 _x34 _x37 _x32 _x29 _x42 _x36 _x35)
  have h13 : ¬ p true 0 3 := fun t => c61 h t h12 h9 _x35 _x34 _x37
  have h14 : ¬ p true 0 4 := fun t => c43 h t h12 _x29 _x38 _x35 _x34
  have h15 : ¬ p true 0 5 := fun t => c39 h t h12 _x29 _x37 _x34 _x35
  have h16 : ¬ p true 0 2 := fun t => c41 h t h12 _x29 _x37 h8 _x35
  exact c1140 h h16 h13 h14 h15 _x32 _x36 h11 _x42
theorem c3637 (_x23 : ¬ p true 0 2) (_x22 : ¬ p true 0 1) (_x33 : p true 2 3) (_x39 : ¬ p true 3 6) (_x40 : p true 4 5) (_x30 : p true 1 4) (_x31 : p true 1 5) (_x32 : ¬ p true 1 6) (_x29 : p true 1 3) (_x42 : ¬ p true 5 6) (_x36 : ¬ p true 2 6) (_x35 : p true 2 5) (_x28 : p true 1 2) : False := by
  have h0 : p true 0 5 := Classical.byContradiction (fun t => c3610 h t _x23 _x22 _x30 _x39 _x32 _x31 _x33 _x42 _x36 _x35)
  have h1 : ¬ p true 0 4 := fun t => c133 h h0 t _x30 _x29 _x33 _x35
  have h2 : ¬ p true 0 3 := fun t => c115 h h0 t _x33 _x28 _x30 _x40
  exact c1160 h _x22 _x23 h2 h1 _x32 _x36 _x39 _x42
theorem c3638 (_x22 : ¬ p true 0 1) (_x33 : p true 2 3) (_x39 : ¬ p true 3 6) (_x40 : p true 4 5) (_x30 : p true 1 4) (_x31 : p true 1 5) (_x37 : p true 3 4) (_x32 : ¬ p true 1 6) (_x29 : p true 1 3) (_x42 : ¬ p true 5 6) (_x36 : ¬ p true 2 6) (_x35 : p true 2 5) (_x28 : p true 1 2) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c3637 h t _x22 _x33 _x39 _x40 _x30 _x31 _x32 _x29 _x42 _x36 _x35 _x28)
  have h1 : ¬ p true 0 4 := fun t => c85 h t h0 _x33 _x29 _x31 _x40
  have h2 : ¬ p true 0 3 := fun t => c101 h t h0 _x35 _x31 _x30 _x37
  have h3 : ¬ p true 0 5 := fun t => c87 h t h0 _x33 _x37 _x30 _x31
  exact c1145 h _x22 h2 h1 h3 _x32 _x36 _x39 _x42
theorem c3639 (_x37 : p true 3 4) (_x41 : p true 4 6) (_x38 : p true 3 5) (_x32 : ¬ p true 1 6) (_x29 : p true 1 3) (_x42 : ¬ p true 5 6) (_x36 : ¬ p true 2 6) (_x35 : p true 2 5) (_x28 : p true 1 2) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h1 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h2 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h3 : ¬ p true 2 4 := fun t => c3636 h t _x37 _x41 _x38 _x32 _x29 _x42 _x36 _x35 _x28 _x5 _x4 _x3 _x2 _x1
  have h4 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h3)
  have h5 : ¬ p false 1 5 := fun t => c414 h _x4 _x1 t h1 h2 h4
  have h6 : ¬ p false 1 4 := fun t => c396 h _x5 _x1 t h4 h2 h1
  have h7 : ¬ p false 4 5 := fun t => c418 h _x5 _x1 h0 h2 h4 t
  have h8 : p true 1 5 := Classical.byContradiction (fun t => c10 h h5 t)
  have h9 : p true 1 4 := Classical.byContradiction (fun t => c9 h h6 t)
  have h10 : p true 4 5 := Classical.byContradiction (fun t => c19 h h7 t)
  have h11 : ¬ p true 3 6 := fun t => c769 h h9 _x28 _x35 _x38 t _x41
  have h12 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h11)
  have h13 : ¬ p false 2 3 := fun t => c182 h _x4 _x1 h0 h12 t h4
  have h14 : p true 2 3 := Classical.byContradiction (fun t => c12 h h13 t)
  have h15 : p true 0 1 := Classical.byContradiction (fun t => c3638 h t h14 h11 h10 h9 h8 _x37 _x32 _x29 _x42 _x36 _x35 _x28)
  have h16 : ¬ p true 0 3 := fun t => c55 h t h15 h9 h10 _x35 h14
  have h17 : ¬ p true 0 4 := fun t => c59 h t h15 h8 _x35 h14 _x37
  have h18 : ¬ p true 0 5 := fun t => c51 h t h15 h9 _x37 h14 _x35
  have h19 : ¬ p true 0 2 := fun t => c57 h t h15 h9 h10 _x38 h14
  exact c1140 h h19 h16 h17 h18 _x32 _x36 h11 _x42
theorem c3640 (_x39 : ¬ p true 3 6) (_x33 : p true 2 3) (_x28 : p true 1 2) (_x30 : p true 1 4) (_x40 : p true 4 5) (_x34 : p true 2 4) (_x38 : p true 3 5) (_x32 : ¬ p true 1 6) (_x29 : p true 1 3) (_x42 : ¬ p true 5 6) (_x36 : ¬ p true 2 6) (_x35 : p true 2 5) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c3631 h t _x40 _x39 _x30 _x33 _x34 _x38 _x32 _x29 _x42 _x36 _x35 _x28)
  have h1 : ¬ p true 0 3 := fun t => c55 h t h0 _x30 _x40 _x35 _x33
  have h2 : ¬ p true 0 4 := fun t => c37 h t h0 _x29 _x33 _x35 _x40
  have h3 : ¬ p true 0 5 := fun t => c35 h t h0 _x29 _x33 _x34 _x40
  have h4 : ¬ p true 0 2 := fun t => c57 h t h0 _x30 _x40 _x38 _x33
  exact c1140 h h4 h1 h2 h3 _x32 _x36 _x39 _x42
theorem c3641 (_x41 : p true 4 6) (_x38 : p true 3 5) (_x32 : ¬ p true 1 6) (_x29 : p true 1 3) (_x42 : ¬ p true 5 6) (_x36 : ¬ p true 2 6) (_x35 : p true 2 5) (_x28 : p true 1 2) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h1 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h2 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h3 : ¬ p true 3 4 := fun t => c3639 h t _x41 _x38 _x32 _x29 _x42 _x36 _x35 _x28 _x5 _x4 _x3 _x2 _x1
  have h4 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h3)
  have h5 : ¬ p false 2 4 := fun t => c180 h _x3 _x1 h0 h2 t h4
  have h6 : ¬ p false 2 3 := fun t => c178 h _x4 _x1 h0 h2 t h4
  have h7 : ¬ p false 4 5 := fun t => c668 h _x3 _x2 h2 h1 t h4
  have h8 : ¬ p false 1 4 := fun t => c220 h _x3 _x2 h2 h0 t h4
  have h9 : p true 2 4 := Classical.byContradiction (fun t => c13 h h5 t)
  have h10 : p true 2 3 := Classical.byContradiction (fun t => c12 h h6 t)
  have h11 : p true 4 5 := Classical.byContradiction (fun t => c19 h h7 t)
  have h12 : p true 1 4 := Classical.byContradiction (fun t => c9 h h8 t)
  have h13 : ¬ p true 3 6 := fun t => c773 h _x29 _x28 _x35 h11 _x41 t
  exact c3640 h h13 h10 _x28 h12 h11 h9 _x38 _x32 _x29 _x42 _x36 _x35
theorem c3642 (_x26 : ¬ p true 0 5) (_x23 : ¬ p true 0 2) (_x22 : ¬ p true 0 1) (_x31 : p true 1 5) (_x34 : p true 2 4) (_x41 : ¬ p true 4 6) (_x32 : ¬ p true 1 6) (_x29 : p true 1 3) (_x42 : ¬ p true 5 6) (_x36 : ¬ p true 2 6) (_x35 : p true 2 5) : False := by
  have h0 : p true 0 3 := Classical.byContradiction (fun t => c1154 h _x22 _x23 t _x26 _x32 _x36 _x41 _x42)
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c1149 h _x22 _x23 t _x26 _x32 _x36 _x41 _x42)
  exact c113 h h1 h0 _x29 _x31 _x35 _x34
theorem c3643 (_x23 : ¬ p true 0 2) (_x22 : ¬ p true 0 1) (_x31 : p true 1 5) (_x40 : p true 4 5) (_x37 : p true 3 4) (_x33 : p true 2 3) (_x34 : p true 2 4) (_x41 : ¬ p true 4 6) (_x32 : ¬ p true 1 6) (_x29 : p true 1 3) (_x42 : ¬ p true 5 6) (_x36 : ¬ p true 2 6) (_x35 : p true 2 5) (_x28 : p true 1 2) : False := by
  have h0 : p true 0 5 := Classical.byContradiction (fun t => c3642 h t _x23 _x22 _x31 _x34 _x41 _x32 _x29 _x42 _x36 _x35)
  have h1 : ¬ p true 0 4 := fun t => c141 h h0 t _x37 _x33 _x28 _x31
  have h2 : ¬ p true 0 3 := fun t => c107 h h0 t _x29 _x28 _x34 _x40
  exact c1159 h _x22 _x23 h2 h1 _x32 _x36 _x41 _x42
theorem c3644 (_x22 : ¬ p true 0 1) (_x31 : p true 1 5) (_x28 : p true 1 2) (_x40 : p true 4 5) (_x37 : p true 3 4) (_x33 : p true 2 3) (_x34 : p true 2 4) (_x41 : ¬ p true 4 6) (_x32 : ¬ p true 1 6) (_x29 : p true 1 3) (_x42 : ¬ p true 5 6) (_x36 : ¬ p true 2 6) (_x35 : p true 2 5) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c3643 h t _x22 _x31 _x40 _x37 _x33 _x34 _x41 _x32 _x29 _x42 _x36 _x35 _x28)
  have h1 : ¬ p true 0 4 := fun t => c85 h t h0 _x33 _x29 _x31 _x40
  have h2 : ¬ p true 0 3 := fun t => c97 h t h0 _x34 _x40 _x31 _x29
  have h3 : ¬ p true 0 5 := fun t => c95 h t h0 _x34 _x37 _x29 _x31
  exact c1144 h _x22 h2 h1 h3 _x32 _x36 _x41 _x42
theorem c3645 (_x31 : p true 1 5) (_x40 : p true 4 5) (_x28 : p true 1 2) (_x35 : p true 2 5) (_x37 : p true 3 4) (_x33 : p true 2 3) (_x34 : p true 2 4) (_x41 : ¬ p true 4 6) (_x32 : ¬ p true 1 6) (_x29 : p true 1 3) (_x42 : ¬ p true 5 6) (_x36 : ¬ p true 2 6) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c3644 h t _x31 _x28 _x40 _x37 _x33 _x34 _x41 _x32 _x29 _x42 _x36 _x35)
  have h1 : ¬ p true 0 3 := fun t => c61 h t h0 _x31 _x35 _x34 _x37
  have h2 : ¬ p true 0 4 := fun t => c37 h t h0 _x29 _x33 _x35 _x40
  have h3 : ¬ p true 0 5 := fun t => c39 h t h0 _x29 _x37 _x34 _x35
  have h4 : ¬ p true 0 2 := fun t => c41 h t h0 _x29 _x37 _x40 _x35
  exact c1139 h h4 h1 h2 h3 _x32 _x36 _x41 _x42
theorem c3646 (_x9 : p false 1 4) (_x33 : p true 2 3) (_x34 : p true 2 4) (_x41 : ¬ p true 4 6) (_x32 : ¬ p true 1 6) (_x29 : p true 1 3) (_x42 : ¬ p true 5 6) (_x36 : ¬ p true 2 6) (_x35 : p true 2 5) (_x28 : p true 1 2) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) : False := by
  have h0 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h1 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h2 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h3 : ¬ p false 3 4 := fun t => c564 h _x5 _x3 t _x9 h0 h1
  have h4 : ¬ p false 4 5 := fun t => c458 h _x5 _x2 h2 h0 _x9 t
  have h5 : ¬ p false 1 5 := fun t => c464 h _x4 _x2 h2 h1 t _x9
  have h6 : p true 3 4 := Classical.byContradiction (fun t => c16 h h3 t)
  have h7 : p true 4 5 := Classical.byContradiction (fun t => c19 h h4 t)
  have h8 : p true 1 5 := Classical.byContradiction (fun t => c10 h h5 t)
  exact c3645 h h8 h7 _x28 _x35 h6 _x33 _x34 _x41 _x32 _x29 _x42 _x36
theorem c3647 (_x26 : ¬ p true 0 5) (_x23 : ¬ p true 0 2) (_x22 : ¬ p true 0 1) (_x30 : p true 1 4) (_x41 : ¬ p true 4 6) (_x38 : p true 3 5) (_x32 : ¬ p true 1 6) (_x42 : ¬ p true 5 6) (_x36 : ¬ p true 2 6) (_x35 : p true 2 5) (_x28 : p true 1 2) : False := by
  have h0 : p true 0 3 := Classical.byContradiction (fun t => c1154 h _x22 _x23 t _x26 _x32 _x36 _x41 _x42)
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c1149 h _x22 _x23 t _x26 _x32 _x36 _x41 _x42)
  exact c129 h h1 h0 _x38 _x35 _x28 _x30
theorem c3648 (_x23 : ¬ p true 0 2) (_x22 : ¬ p true 0 1) (_x30 : p true 1 4) (_x33 : p true 2 3) (_x34 : p true 2 4) (_x41 : ¬ p true 4 6) (_x38 : p true 3 5) (_x32 : ¬ p true 1 6) (_x29 : p true 1 3) (_x42 : ¬ p true 5 6) (_x36 : ¬ p true 2 6) (_x35 : p true 2 5) (_x28 : p true 1 2) : False := by
  have h0 : p true 0 5 := Classical.byContradiction (fun t => c3647 h t _x23 _x22 _x30 _x41 _x38 _x32 _x42 _x36 _x35 _x28)
  have h1 : ¬ p true 0 4 := fun t => c133 h h0 t _x30 _x29 _x33 _x35
  have h2 : ¬ p true 0 3 := fun t => c111 h h0 t _x29 _x30 _x34 _x35
  exact c1159 h _x22 _x23 h2 h1 _x32 _x36 _x41 _x42
theorem c3649 (_x22 : ¬ p true 0 1) (_x37 : p true 3 4) (_x30 : p true 1 4) (_x33 : p true 2 3) (_x34 : p true 2 4) (_x41 : ¬ p true 4 6) (_x38 : p true 3 5) (_x32 : ¬ p true 1 6) (_x29 : p true 1 3) (_x42 : ¬ p true 5 6) (_x36 : ¬ p true 2 6) (_x35 : p true 2 5) (_x28 : p true 1 2) (_x4 : p false 0 4) (_x2 : p false 0 2) : False := by
  have h0 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h2 : ¬ p true 1 5 := fun t => c3616 h _x22 _x30 _x41 _x37 _x34 _x32 t _x33 _x38 _x42 _x36 _x35 _x28
  have h3 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h2)
  have h4 : ¬ p false 4 5 := fun t => c460 h _x4 _x2 h1 h0 h3 t
  have h5 : p true 4 5 := Classical.byContradiction (fun t => c19 h h4 t)
  have h6 : p true 0 2 := Classical.byContradiction (fun t => c3648 h t _x22 _x30 _x33 _x34 _x41 _x38 _x32 _x29 _x42 _x36 _x35 _x28)
  have h7 : ¬ p true 0 3 := fun t => c105 h t h6 _x35 h5 _x30 _x29
  have h8 : ¬ p true 0 5 := fun t => c91 h t h6 _x34 _x30 _x29 _x38
  have h9 : ¬ p true 0 4 := fun t => c103 h t h6 _x35 _x38 _x29 _x30
  exact c1144 h _x22 h7 h9 h8 _x32 _x36 _x41 _x42
theorem c3650 (_x37 : p true 3 4) (_x30 : p true 1 4) (_x2 : p false 0 2) (_x33 : p true 2 3) (_x34 : p true 2 4) (_x41 : ¬ p true 4 6) (_x38 : p true 3 5) (_x32 : ¬ p true 1 6) (_x29 : p true 1 3) (_x42 : ¬ p true 5 6) (_x36 : ¬ p true 2 6) (_x35 : p true 2 5) (_x28 : p true 1 2) (_x4 : p false 0 4) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c3649 h t _x37 _x30 _x33 _x34 _x41 _x38 _x32 _x29 _x42 _x36 _x35 _x28 _x4 _x2)
  have h1 : ¬ p true 0 3 := fun t => c49 h t h0 _x30 _x34 _x35 _x38
  have h2 : ¬ p true 0 4 := fun t => c43 h t h0 _x29 _x38 _x35 _x34
  have h3 : ¬ p true 0 5 := fun t => c39 h t h0 _x29 _x37 _x34 _x35
  have h4 : ¬ p true 0 2 := fun t => c53 h t h0 _x30 _x37 _x38 _x35
  exact c1139 h h4 h1 h2 h3 _x32 _x36 _x41 _x42
theorem c3651 (_x31 : p true 1 5) (_x30 : p true 1 4) (_x32 : ¬ p true 1 6) (_x38 : p true 3 5) (_x41 : ¬ p true 4 6) (_x42 : ¬ p true 5 6) (_x34 : p true 2 4) (_x29 : p true 1 3) (_x40 : p true 4 5) (_x36 : ¬ p true 2 6) (_x33 : p true 2 3) (_x35 : p true 2 5) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c3157 h t _x42 _x38 _x30 _x33 _x32 _x34 _x31 _x40 _x36 _x41 _x35 _x29)
  have h1 : ¬ p true 0 3 := fun t => c49 h t h0 _x30 _x34 _x35 _x38
  have h2 : ¬ p true 0 4 := fun t => c43 h t h0 _x29 _x38 _x35 _x34
  have h3 : ¬ p true 0 5 := fun t => c35 h t h0 _x29 _x33 _x34 _x40
  have h4 : ¬ p true 0 2 := fun t => c45 h t h0 _x29 _x38 _x40 _x34
  exact c1139 h h4 h1 h2 h3 _x32 _x36 _x41 _x42
theorem c3652 (_x33 : p true 2 3) (_x34 : p true 2 4) (_x41 : ¬ p true 4 6) (_x38 : p true 3 5) (_x32 : ¬ p true 1 6) (_x29 : p true 1 3) (_x42 : ¬ p true 5 6) (_x36 : ¬ p true 2 6) (_x35 : p true 2 5) (_x28 : p true 1 2) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) : False := by
  have h0 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h1 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h2 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h3 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h4 : ¬ p false 1 4 := fun t => c3646 h t _x33 _x34 _x41 _x32 _x29 _x42 _x36 _x35 _x28 _x5 _x4 _x3 _x2
  have h5 : p true 1 4 := Classical.byContradiction (fun t => c9 h h4 t)
  have h6 : ¬ p true 3 4 := fun t => c3650 h t h5 _x2 _x33 _x34 _x41 _x38 _x32 _x29 _x42 _x36 _x35 _x28 _x4
  have h7 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h6)
  have h8 : ¬ p false 4 5 := fun t => c668 h _x3 _x2 h3 h2 t h7
  have h9 : ¬ p false 1 5 := fun t => c568 h _x5 _x3 h7 h0 h1 t
  have h10 : p true 4 5 := Classical.byContradiction (fun t => c19 h h8 t)
  have h11 : p true 1 5 := Classical.byContradiction (fun t => c10 h h9 t)
  exact c3651 h h11 h5 _x32 _x38 _x41 _x42 _x34 _x29 h10 _x36 _x33 _x35
theorem c3653 (_x23 : ¬ p true 0 2) (_x24 : ¬ p true 0 3) (_x22 : ¬ p true 0 1) (_x31 : p true 1 5) (_x37 : p true 3 4) (_x34 : p true 2 4) (_x41 : ¬ p true 4 6) (_x32 : ¬ p true 1 6) (_x29 : p true 1 3) (_x42 : ¬ p true 5 6) (_x36 : ¬ p true 2 6) (_x35 : p true 2 5) (_x28 : p true 1 2) : False := by
  have h0 : p true 0 5 := Classical.byContradiction (fun t => c3642 h t _x23 _x22 _x31 _x34 _x41 _x32 _x29 _x42 _x36 _x35)
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c1159 h _x22 _x23 _x24 t _x32 _x36 _x41 _x42)
  exact c139 h h0 h1 _x37 _x29 _x28 _x35
theorem c3654 (_x24 : ¬ p true 0 3) (_x22 : ¬ p true 0 1) (_x28 : p true 1 2) (_x31 : p true 1 5) (_x37 : p true 3 4) (_x34 : p true 2 4) (_x41 : ¬ p true 4 6) (_x32 : ¬ p true 1 6) (_x29 : p true 1 3) (_x42 : ¬ p true 5 6) (_x36 : ¬ p true 2 6) (_x35 : p true 2 5) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c3653 h t _x24 _x22 _x31 _x37 _x34 _x41 _x32 _x29 _x42 _x36 _x35 _x28)
  have h1 : ¬ p true 0 4 := fun t => c99 h t h0 _x35 _x31 _x29 _x37
  have h2 : ¬ p true 0 5 := fun t => c95 h t h0 _x34 _x37 _x29 _x31
  exact c1144 h _x22 _x24 h1 h2 _x32 _x36 _x41 _x42
theorem c3655 (_x22 : ¬ p true 0 1) (_x30 : p true 1 4) (_x31 : p true 1 5) (_x37 : p true 3 4) (_x34 : p true 2 4) (_x41 : ¬ p true 4 6) (_x38 : p true 3 5) (_x32 : ¬ p true 1 6) (_x29 : p true 1 3) (_x42 : ¬ p true 5 6) (_x36 : ¬ p true 2 6) (_x35 : p true 2 5) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 0 3 := fun t => c3155 h t _x22 _x42 _x38 _x30 _x32 _x34 _x31 _x36 _x41 _x35 _x29
  exact c3654 h h0 _x22 _x28 _x31 _x37 _x34 _x41 _x32 _x29 _x42 _x36 _x35
theorem c3656 (_x30 : p true 1 4) (_x31 : p true 1 5) (_x28 : p true 1 2) (_x37 : p true 3 4) (_x34 : p true 2 4) (_x41 : ¬ p true 4 6) (_x38 : p true 3 5) (_x32 : ¬ p true 1 6) (_x29 : p true 1 3) (_x42 : ¬ p true 5 6) (_x36 : ¬ p true 2 6) (_x35 : p true 2 5) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c3655 h t _x30 _x31 _x37 _x34 _x41 _x38 _x32 _x29 _x42 _x36 _x35 _x28)
  have h1 : ¬ p true 0 3 := fun t => c49 h t h0 _x30 _x34 _x35 _x38
  have h2 : ¬ p true 0 4 := fun t => c43 h t h0 _x29 _x38 _x35 _x34
  have h3 : ¬ p true 0 5 := fun t => c39 h t h0 _x29 _x37 _x34 _x35
  have h4 : ¬ p true 0 2 := fun t => c53 h t h0 _x30 _x37 _x38 _x35
  exact c1139 h h4 h1 h2 h3 _x32 _x36 _x41 _x42
theorem c3657 (_x34 : p true 2 4) (_x38 : p true 3 5) (_x32 : ¬ p true 1 6) (_x29 : p true 1 3) (_x42 : ¬ p true 5 6) (_x36 : ¬ p true 2 6) (_x35 : p true 2 5) (_x28 : p true 1 2) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p true 4 6 := fun t => c3641 h t _x38 _x32 _x29 _x42 _x36 _x35 _x28 _x5 _x4 _x3 _x2 _x1
  have h1 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h2 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h3 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h4 : ¬ p true 2 3 := fun t => c3652 h t _x34 h0 _x38 _x32 _x29 _x42 _x36 _x35 _x28 _x5 _x4 _x3 _x2
  have h5 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h4)
  have h6 : ¬ p false 3 4 := fun t => c716 h _x5 _x4 t h5 h3 h2
  have h7 : ¬ p false 1 5 := fun t => c294 h _x3 _x1 t h2 h3 h5
  have h8 : ¬ p false 1 4 := fun t => c240 h _x4 _x3 h5 h3 h1 t
  have h9 : p true 3 4 := Classical.byContradiction (fun t => c16 h h6 t)
  have h10 : p true 1 5 := Classical.byContradiction (fun t => c10 h h7 t)
  have h11 : p true 1 4 := Classical.byContradiction (fun t => c9 h h8 t)
  exact c3656 h h11 h10 _x28 h9 _x34 h0 _x38 _x32 _x29 _x42 _x36 _x35
theorem c3658 (_x23 : ¬ p true 0 2) (_x22 : ¬ p true 0 1) (_x33 : p true 2 3) (_x40 : p true 4 5) (_x30 : p true 1 4) (_x31 : p true 1 5) (_x41 : ¬ p true 4 6) (_x32 : ¬ p true 1 6) (_x29 : p true 1 3) (_x42 : ¬ p true 5 6) (_x36 : ¬ p true 2 6) (_x35 : p true 2 5) (_x28 : p true 1 2) : False := by
  have h0 : p true 0 5 := Classical.byContradiction (fun t => c3614 h t _x23 _x22 _x30 _x41 _x32 _x31 _x33 _x42 _x36 _x35)
  have h1 : ¬ p true 0 4 := fun t => c133 h h0 t _x30 _x29 _x33 _x35
  have h2 : ¬ p true 0 3 := fun t => c115 h h0 t _x33 _x28 _x30 _x40
  exact c1159 h _x22 _x23 h2 h1 _x32 _x36 _x41 _x42
theorem c3659 (_x22 : ¬ p true 0 1) (_x33 : p true 2 3) (_x40 : p true 4 5) (_x30 : p true 1 4) (_x37 : p true 3 4) (_x31 : p true 1 5) (_x41 : ¬ p true 4 6) (_x32 : ¬ p true 1 6) (_x29 : p true 1 3) (_x42 : ¬ p true 5 6) (_x36 : ¬ p true 2 6) (_x35 : p true 2 5) (_x28 : p true 1 2) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c3658 h t _x22 _x33 _x40 _x30 _x31 _x41 _x32 _x29 _x42 _x36 _x35 _x28)
  have h1 : ¬ p true 0 4 := fun t => c85 h t h0 _x33 _x29 _x31 _x40
  have h2 : ¬ p true 0 3 := fun t => c101 h t h0 _x35 _x31 _x30 _x37
  have h3 : ¬ p true 0 5 := fun t => c87 h t h0 _x33 _x37 _x30 _x31
  exact c1144 h _x22 h2 h1 h3 _x32 _x36 _x41 _x42
theorem c3660 (_x38 : p true 3 5) (_x32 : ¬ p true 1 6) (_x29 : p true 1 3) (_x42 : ¬ p true 5 6) (_x36 : ¬ p true 2 6) (_x35 : p true 2 5) (_x28 : p true 1 2) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h1 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h2 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h3 : ¬ p true 4 6 := fun t => c3641 h t _x38 _x32 _x29 _x42 _x36 _x35 _x28 _x5 _x4 _x3 _x2 _x1
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h3)
  have h5 : ¬ p true 2 4 := fun t => c3657 h t _x38 _x32 _x29 _x42 _x36 _x35 _x28 _x5 _x4 _x3 _x2 _x1
  have h6 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h5)
  have h7 : ¬ p false 1 5 := fun t => c414 h _x4 _x1 t h1 h2 h6
  have h8 : ¬ p false 3 4 := fun t => c684 h _x5 _x3 t h6 h2 h1
  have h9 : ¬ p false 1 4 := fun t => c396 h _x5 _x1 t h6 h2 h1
  have h10 : ¬ p false 4 5 := fun t => c418 h _x5 _x1 h0 h2 h6 t
  have h11 : ¬ p false 2 3 := fun t => c186 h _x3 _x1 h0 h4 h6 t
  have h12 : p true 1 5 := Classical.byContradiction (fun t => c10 h h7 t)
  have h13 : p true 3 4 := Classical.byContradiction (fun t => c16 h h8 t)
  have h14 : p true 1 4 := Classical.byContradiction (fun t => c9 h h9 t)
  have h15 : p true 4 5 := Classical.byContradiction (fun t => c19 h h10 t)
  have h16 : p true 2 3 := Classical.byContradiction (fun t => c12 h h11 t)
  have h17 : p true 0 1 := Classical.byContradiction (fun t => c3659 h t h16 h15 h14 h13 h12 h3 _x32 _x29 _x42 _x36 _x35 _x28)
  have h18 : ¬ p true 0 5 := fun t => c51 h t h17 h14 h13 h16 _x35
  have h19 : ¬ p true 0 2 := fun t => c53 h t h17 h14 h13 _x38 _x35
  have h20 : ¬ p true 0 3 := fun t => c33 h t h17 _x28 _x35 h15 h13
  have h21 : ¬ p true 0 4 := fun t => c31 h t h17 _x28 _x35 _x38 h13
  exact c1139 h h19 h20 h21 h18 _x32 _x36 h3 _x42
theorem c3661 (_x39 : ¬ p true 3 6) (_x31 : p true 1 5) (_x33 : p true 2 3) (_x34 : p true 2 4) (_x17 : p false 3 5) (_x32 : ¬ p true 1 6) (_x29 : p true 1 3) (_x42 : ¬ p true 5 6) (_x36 : ¬ p true 2 6) (_x35 : p true 2 5) (_x28 : p true 1 2) (_x4 : p false 0 4) (_x1 : p false 0 1) : False := by
  have h0 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h1 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h2 : ¬ p false 3 4 := fun t => c546 h _x4 _x1 h0 h1 _x17 t
  have h3 : p true 3 4 := Classical.byContradiction (fun t => c16 h h2 t)
  have h4 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h5 : ¬ p true 4 5 := fun t => c3627 h _x39 _x31 _x28 _x35 t _x33 _x34 h3 _x32 _x29 _x42 _x36
  have h6 : ¬ p false 4 5 := fun t => c540 h _x4 _x1 h0 h4 _x17 t
  exact c19 h h6 h5
theorem c3662 (_x32 : ¬ p true 1 6) (_x29 : p true 1 3) (_x42 : ¬ p true 5 6) (_x36 : ¬ p true 2 6) (_x35 : p true 2 5) (_x28 : p true 1 2) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h2 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h3 : ¬ p true 3 5 := fun t => c3660 h t _x32 _x29 _x42 _x36 _x35 _x28 _x5 _x4 _x3 _x2 _x1
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h3)
  have h5 : ¬ p false 2 4 := fun t => c696 h _x4 _x3 h4 h0 h1 t
  have h6 : ¬ p false 2 3 := fun t => c298 h _x5 _x1 h2 h1 t h4
  have h7 : ¬ p false 3 4 := fun t => c546 h _x4 _x1 h2 h0 h4 t
  have h8 : ¬ p false 1 5 := fun t => c340 h _x3 _x2 h1 h2 t h4
  have h9 : ¬ p false 1 4 := fun t => c576 h _x4 _x3 h4 h0 h2 t
  have h10 : p true 2 4 := Classical.byContradiction (fun t => c13 h h5 t)
  have h11 : p true 2 3 := Classical.byContradiction (fun t => c12 h h6 t)
  have h12 : p true 3 4 := Classical.byContradiction (fun t => c16 h h7 t)
  have h13 : p true 1 5 := Classical.byContradiction (fun t => c10 h h8 t)
  have h14 : p true 1 4 := Classical.byContradiction (fun t => c9 h h9 t)
  have h15 : p true 3 6 := Classical.byContradiction (fun t => c3661 h t h13 h11 h10 h4 _x32 _x29 _x42 _x36 _x35 _x28 _x4 _x1)
  have h16 : ¬ p true 4 6 := fun t => c849 h h13 h14 t h15 h11 _x35
  have h17 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h16)
  have h18 : ¬ p true 4 5 := fun t => c3645 h h13 t _x28 _x35 h12 h11 h10 h16 _x32 _x29 _x42 _x36
  have h19 : ¬ p false 4 5 := fun t => c664 h _x3 _x2 h1 h17 t h4
  exact c19 h h19 h18
theorem c3663 (_x38 : p true 3 5) (_x41 : p true 4 6) (_x32 : p true 1 6) (_x29 : p true 1 3) (_x21 : p false 5 6) (_x15 : p false 2 6) (_x35 : p true 2 5) (_x28 : p true 1 2) (_x5 : p false 0 5) (_x3 : p false 0 3) : False := by
  have h0 : ¬ p true 3 4 := fun t => c767 h _x32 _x28 _x35 _x38 t _x41
  have h1 : ¬ p true 2 4 := fun t => c811 h _x32 _x29 _x38 _x35 t _x41
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h0)
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h1)
  exact c684 h _x5 _x3 h2 h3 _x15 _x21
theorem c3664 (_x23 : ¬ p true 0 2) (_x22 : ¬ p true 0 1) (_x40 : ¬ p true 4 5) (_x39 : p true 3 6) (_x30 : p true 1 4) (_x33 : p true 2 3) (_x31 : ¬ p true 1 5) (_x34 : p true 2 4) (_x38 : ¬ p true 3 5) (_x32 : p true 1 6) (_x29 : p true 1 3) (_x42 : ¬ p true 5 6) (_x28 : p true 1 2) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c3358 h t _x23 _x22 _x33 _x40 _x31 _x30 _x38 _x42 _x32 _x34)
  have h1 : ¬ p true 0 6 := fun t => c257 h t h0 _x34 _x33 _x29 _x32
  have h2 : ¬ p true 0 3 := fun t => c247 h h0 t _x39 _x32 _x28 _x34
  exact c1103 h _x22 _x23 h2 h1 _x31 _x38 _x40 _x42
theorem c3665 (_x22 : ¬ p true 0 1) (_x40 : ¬ p true 4 5) (_x39 : p true 3 6) (_x30 : p true 1 4) (_x33 : p true 2 3) (_x31 : ¬ p true 1 5) (_x34 : p true 2 4) (_x38 : ¬ p true 3 5) (_x41 : p true 4 6) (_x32 : p true 1 6) (_x29 : p true 1 3) (_x42 : ¬ p true 5 6) (_x28 : p true 1 2) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c3664 h t _x22 _x40 _x39 _x30 _x33 _x31 _x34 _x38 _x32 _x29 _x42 _x28)
  have h1 : ¬ p true 0 6 := fun t => c203 h t h0 _x33 _x29 _x30 _x41
  have h2 : ¬ p true 0 4 := fun t => c209 h t h0 _x33 _x39 _x32 _x30
  exact c3110 h h1 _x22 h2 _x32 _x42 _x38 _x31 _x34 _x40 _x41 _x29
theorem c3666 (_x31 : ¬ p true 1 5) (_x34 : p true 2 4) (_x38 : ¬ p true 3 5) (_x41 : p true 4 6) (_x32 : p true 1 6) (_x29 : p true 1 3) (_x42 : ¬ p true 5 6) (_x15 : p false 2 6) (_x35 : p true 2 5) (_x28 : p true 1 2) (_x6 : p false 0 6) (_x4 : p false 0 4) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h2 : ¬ p false 3 4 := fun t => c666 h _x4 _x2 _x15 h0 h1 t
  have h3 : p true 3 4 := Classical.byContradiction (fun t => c16 h h2 t)
  have h4 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h5 : ¬ p false 2 3 := fun t => c290 h _x6 _x1 h4 h1 t _x15
  have h6 : ¬ p false 1 4 := fun t => c464 h _x4 _x2 _x15 h0 h4 t
  have h7 : ¬ p false 3 6 := fun t => c292 h _x2 _x1 h4 h1 t _x15
  have h8 : p true 2 3 := Classical.byContradiction (fun t => c12 h h5 t)
  have h9 : p true 1 4 := Classical.byContradiction (fun t => c9 h h6 t)
  have h10 : p true 3 6 := Classical.byContradiction (fun t => c18 h h7 t)
  have h11 : ¬ p true 4 5 := fun t => c795 h _x32 _x29 h8 _x35 t _x41
  have h12 : p true 0 1 := Classical.byContradiction (fun t => c3665 h t h11 h10 h9 h8 _x31 _x34 _x38 _x41 _x32 _x29 _x42 _x28)
  have h13 : ¬ p true 0 6 := fun t => c155 h t h12 _x29 h8 _x34 _x41
  have h14 : ¬ p true 0 2 := fun t => c185 h t h12 _x32 h10 h3 _x34
  have h15 : ¬ p true 0 3 := fun t => c149 h t h12 _x28 _x34 _x41 h10
  have h16 : ¬ p true 0 4 := fun t => c183 h t h12 _x32 h10 h8 _x34
  exact c1088 h h14 h15 h16 h13 _x31 _x38 h11 _x42
theorem c3667 (_x41 : p true 4 6) (_x42 : ¬ p true 5 6) (_x35 : p true 2 5) (_x6 : p false 0 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 1 2 := fun t => c3285 h t _x6 _x1 _x5 _x4 _x3 _x2
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h h0 t)
  have h2 : ¬ p true 2 6 := fun t => c3609 h t _x35 _x6 _x5 _x4 _x3 _x2 _x1
  have h3 : ¬ p false 1 3 := fun t => c3623 h t _x42 h2 _x35 h0 _x5 _x4 _x3 _x2 _x1
  have h4 : p true 1 3 := Classical.byContradiction (fun t => c8 h h3 t)
  have h5 : p true 1 6 := Classical.byContradiction (fun t => c3662 h t h4 _x42 h2 _x35 h1 _x5 _x4 _x3 _x2 _x1)
  have h6 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h7 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h2)
  have h8 : ¬ p true 3 5 := fun t => c3663 h t _x41 h5 h4 h6 h7 _x35 h1 _x5 _x3
  have h9 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h8)
  have h10 : ¬ p false 2 4 := fun t => c696 h _x4 _x3 h9 h6 h7 t
  have h11 : ¬ p false 3 4 := fun t => c666 h _x4 _x2 h7 h6 h9 t
  have h12 : p true 2 4 := Classical.byContradiction (fun t => c13 h h10 t)
  have h13 : p true 3 4 := Classical.byContradiction (fun t => c16 h h11 t)
  have h14 : p true 1 5 := Classical.byContradiction (fun t => c3666 h t h12 h8 _x41 h5 h4 _x42 h7 _x35 h1 _x6 _x4 _x2 _x1)
  have h15 : ¬ p true 2 3 := fun t => c851 h h5 h14 _x35 t h13 _x41
  have h16 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h15)
  have h17 : ¬ p false 1 6 := fun t => c308 h _x2 _x1 t h6 h9 h16
  have h18 : ¬ p false 4 5 := fun t => c680 h _x4 _x3 h16 h7 h6 t
  have h19 : ¬ p false 4 6 := fun t => c628 h _x4 _x2 h16 h9 h6 t
  have h20 : ¬ p false 1 5 := fun t => c294 h _x3 _x1 t h6 h7 h16
  exact c1262 h h0 h3 h20 h17 h10 h11 h18 h19
theorem c3668 (_x25 : ¬ p true 0 4) (_x23 : ¬ p true 0 2) (_x22 : ¬ p true 0 1) (_x39 : ¬ p true 3 6) (_x30 : p true 1 4) (_x34 : p true 2 4) (_x41 : ¬ p true 4 6) (_x29 : p true 1 3) (_x42 : ¬ p true 5 6) (_x36 : ¬ p true 2 6) (_x35 : p true 2 5) : False := by
  have h0 : p true 0 3 := Classical.byContradiction (fun t => c1157 h _x22 _x23 t _x25 _x36 _x39 _x41 _x42)
  have h1 : p true 0 5 := Classical.byContradiction (fun t => c1147 h _x22 _x23 _x25 t _x36 _x39 _x41 _x42)
  exact c111 h h1 h0 _x29 _x30 _x34 _x35
theorem c3669 (_x23 : ¬ p true 0 2) (_x22 : ¬ p true 0 1) (_x39 : ¬ p true 3 6) (_x40 : p true 4 5) (_x30 : p true 1 4) (_x33 : p true 2 3) (_x34 : p true 2 4) (_x41 : ¬ p true 4 6) (_x29 : p true 1 3) (_x42 : ¬ p true 5 6) (_x36 : ¬ p true 2 6) (_x35 : p true 2 5) (_x28 : p true 1 2) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c3668 h t _x23 _x22 _x39 _x30 _x34 _x41 _x29 _x42 _x36 _x35)
  have h1 : ¬ p true 0 5 := fun t => c133 h t h0 _x30 _x29 _x33 _x35
  have h2 : ¬ p true 0 3 := fun t => c109 h h0 t _x29 _x28 _x35 _x40
  exact c1152 h _x22 _x23 h2 h1 _x36 _x39 _x41 _x42
theorem c3670 (_x22 : ¬ p true 0 1) (_x39 : ¬ p true 3 6) (_x40 : p true 4 5) (_x30 : p true 1 4) (_x33 : p true 2 3) (_x34 : p true 2 4) (_x38 : p true 3 5) (_x41 : ¬ p true 4 6) (_x29 : p true 1 3) (_x42 : ¬ p true 5 6) (_x36 : ¬ p true 2 6) (_x35 : p true 2 5) (_x28 : p true 1 2) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c3669 h t _x22 _x39 _x40 _x30 _x33 _x34 _x41 _x29 _x42 _x36 _x35 _x28)
  have h1 : ¬ p true 0 3 := fun t => c105 h t h0 _x35 _x40 _x30 _x29
  have h2 : ¬ p true 0 5 := fun t => c91 h t h0 _x34 _x30 _x29 _x38
  have h3 : ¬ p true 0 4 := fun t => c103 h t h0 _x35 _x38 _x29 _x30
  exact c1142 h _x22 h1 h3 h2 _x36 _x39 _x41 _x42
theorem c3671 (_x10 : p false 1 5) (_x34 : p true 2 4) (_x38 : p true 3 5) (_x41 : ¬ p true 4 6) (_x32 : p true 1 6) (_x29 : p true 1 3) (_x42 : ¬ p true 5 6) (_x36 : ¬ p true 2 6) (_x35 : p true 2 5) (_x28 : p true 1 2) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h1 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h2 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h3 : ¬ p false 2 3 := fun t => c294 h _x3 _x1 _x10 h1 h2 t
  have h4 : ¬ p false 1 4 := fun t => c464 h _x4 _x2 h2 h1 _x10 t
  have h5 : ¬ p false 3 4 := fun t => c536 h _x3 _x1 _x10 h1 h0 t
  have h6 : ¬ p false 4 5 := fun t => c412 h _x2 _x1 _x10 t h0 h2
  have h7 : p true 2 3 := Classical.byContradiction (fun t => c12 h h3 t)
  have h8 : p true 1 4 := Classical.byContradiction (fun t => c9 h h4 t)
  have h9 : p true 3 4 := Classical.byContradiction (fun t => c16 h h5 t)
  have h10 : p true 4 5 := Classical.byContradiction (fun t => c19 h h6 t)
  have h11 : ¬ p true 3 6 := fun t => c831 h _x32 h8 _x34 _x35 _x38 t
  have h12 : p true 0 1 := Classical.byContradiction (fun t => c3670 h t h11 h10 h8 h7 _x34 _x38 _x41 _x29 _x42 _x36 _x35 _x28)
  have h13 : ¬ p true 0 3 := fun t => c49 h t h12 h8 _x34 _x35 _x38
  have h14 : ¬ p true 0 4 := fun t => c43 h t h12 _x29 _x38 _x35 _x34
  have h15 : ¬ p true 0 5 := fun t => c39 h t h12 _x29 h9 _x34 _x35
  have h16 : ¬ p true 0 2 := fun t => c53 h t h12 h8 h9 _x38 _x35
  exact c1137 h h16 h13 h14 h15 _x36 h11 _x41 _x42
theorem c3672 (_x25 : ¬ p true 0 4) (_x23 : ¬ p true 0 2) (_x22 : ¬ p true 0 1) (_x37 : p true 3 4) (_x39 : ¬ p true 3 6) (_x31 : p true 1 5) (_x34 : p true 2 4) (_x41 : ¬ p true 4 6) (_x42 : ¬ p true 5 6) (_x36 : ¬ p true 2 6) (_x28 : p true 1 2) : False := by
  have h0 : p true 0 3 := Classical.byContradiction (fun t => c1157 h _x22 _x23 t _x25 _x36 _x39 _x41 _x42)
  have h1 : p true 0 5 := Classical.byContradiction (fun t => c1147 h _x22 _x23 _x25 t _x36 _x39 _x41 _x42)
  exact c125 h h1 h0 _x37 _x34 _x28 _x31
theorem c3673 (_x25 : p true 0 4) (_x22 : ¬ p true 0 1) (_x39 : ¬ p true 3 6) (_x40 : p true 4 5) (_x33 : p true 2 3) (_x31 : p true 1 5) (_x34 : p true 2 4) (_x41 : ¬ p true 4 6) (_x29 : p true 1 3) (_x42 : ¬ p true 5 6) (_x36 : ¬ p true 2 6) (_x35 : p true 2 5) : False := by
  have h0 : ¬ p true 0 3 := fun t => c113 h _x25 t _x29 _x31 _x35 _x34
  have h1 : ¬ p true 0 5 := fun t => c137 h t _x25 _x34 _x33 _x29 _x31
  exact c3171 h _x22 h1 h0 _x42 _x39 _x33 _x31 _x40 _x36 _x41 _x29
theorem c3674 (_x22 : ¬ p true 0 1) (_x37 : p true 3 4) (_x39 : ¬ p true 3 6) (_x40 : p true 4 5) (_x33 : p true 2 3) (_x31 : p true 1 5) (_x34 : p true 2 4) (_x41 : ¬ p true 4 6) (_x29 : p true 1 3) (_x42 : ¬ p true 5 6) (_x36 : ¬ p true 2 6) (_x35 : p true 2 5) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 0 4 := fun t => c3673 h t _x22 _x39 _x40 _x33 _x31 _x34 _x41 _x29 _x42 _x36 _x35
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c3672 h h0 t _x22 _x37 _x39 _x31 _x34 _x41 _x42 _x36 _x28)
  have h2 : ¬ p true 0 3 := fun t => c97 h t h1 _x34 _x40 _x31 _x29
  have h3 : ¬ p true 0 5 := fun t => c95 h t h1 _x34 _x37 _x29 _x31
  exact c3171 h _x22 h3 h2 _x42 _x39 _x33 _x31 _x40 _x36 _x41 _x29
theorem c3675 (_x9 : p false 1 4) (_x33 : p true 2 3) (_x31 : p true 1 5) (_x34 : p true 2 4) (_x38 : p true 3 5) (_x41 : ¬ p true 4 6) (_x32 : p true 1 6) (_x29 : p true 1 3) (_x42 : ¬ p true 5 6) (_x36 : ¬ p true 2 6) (_x35 : p true 2 5) (_x28 : p true 1 2) (_x5 : p false 0 5) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h2 : ¬ p false 4 5 := fun t => c400 h _x2 _x1 _x9 t h0 h1
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c19 h h2 t)
  have h4 : ¬ p true 3 6 := fun t => c759 h _x32 _x28 _x34 h3 _x38 t
  have h5 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h4)
  have h6 : ¬ p false 3 4 := fun t => c516 h _x5 _x1 _x9 t h5 h0
  have h7 : p true 3 4 := Classical.byContradiction (fun t => c16 h h6 t)
  have h8 : p true 0 1 := Classical.byContradiction (fun t => c3674 h t h7 h4 h3 _x33 _x31 _x34 _x41 _x29 _x42 _x36 _x35 _x28)
  have h9 : ¬ p true 0 3 := fun t => c67 h t h8 _x31 h3 _x34 _x33
  have h10 : ¬ p true 0 4 := fun t => c43 h t h8 _x29 _x38 _x35 _x34
  have h11 : ¬ p true 0 5 := fun t => c39 h t h8 _x29 h7 _x34 _x35
  have h12 : ¬ p true 0 2 := fun t => c45 h t h8 _x29 _x38 h3 _x34
  exact c1137 h h12 h9 h10 h11 _x36 h4 _x41 _x42
theorem c3676 (_x22 : ¬ p true 0 1) (_x39 : ¬ p true 3 6) (_x30 : p true 1 4) (_x33 : p true 2 3) (_x31 : p true 1 5) (_x34 : p true 2 4) (_x38 : p true 3 5) (_x41 : ¬ p true 4 6) (_x29 : p true 1 3) (_x42 : ¬ p true 5 6) (_x36 : ¬ p true 2 6) (_x35 : p true 2 5) (_x28 : p true 1 2) (_x3 : p false 0 3) (_x2 : p false 0 2) : False := by
  have h0 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h2 : ¬ p true 3 4 := fun t => c3621 h _x22 _x39 _x34 _x30 t _x41 _x31 _x33 _x38 _x42 _x36 _x35 _x28
  have h3 : ¬ p true 4 5 := fun t => c3670 h _x22 _x39 t _x30 _x33 _x34 _x38 _x41 _x29 _x42 _x36 _x35 _x28
  have h4 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h2)
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h3)
  exact c668 h _x3 _x2 h1 h0 h5 h4
theorem c3677 (_x33 : p true 2 3) (_x31 : p true 1 5) (_x34 : p true 2 4) (_x38 : p true 3 5) (_x41 : ¬ p true 4 6) (_x32 : p true 1 6) (_x29 : p true 1 3) (_x42 : ¬ p true 5 6) (_x36 : ¬ p true 2 6) (_x35 : p true 2 5) (_x28 : p true 1 2) (_x5 : p false 0 5) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h1 : ¬ p false 1 4 := fun t => c3675 h t _x33 _x31 _x34 _x38 _x41 _x32 _x29 _x42 _x36 _x35 _x28 _x5 _x2 _x1
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c9 h h1 t)
  have h3 : ¬ p true 3 6 := fun t => c831 h _x32 h2 _x34 _x35 _x38 t
  have h4 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h3)
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c3676 h t h3 h2 _x33 _x31 _x34 _x38 _x41 _x29 _x42 _x36 _x35 _x28 _x3 _x2)
  have h6 : ¬ p true 0 3 := fun t => c49 h t h5 h2 _x34 _x35 _x38
  have h7 : ¬ p true 0 4 := fun t => c43 h t h5 _x29 _x38 _x35 _x34
  have h8 : ¬ p true 0 5 := fun t => c47 h t h5 h2 _x34 _x33 _x38
  have h9 : p true 0 2 := Classical.byContradiction (fun t => c1137 h t h6 h7 h8 _x36 h3 _x41 _x42)
  have h10 : ¬ p true 4 5 := fun t => c3172 h h8 h6 _x42 h3 _x38 _x34 h2 _x33 _x31 t _x36 _x41 _x29
  have h11 : ¬ p true 3 4 := fun t => c65 h h9 h5 _x31 _x38 t _x34
  have h12 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h10)
  have h13 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h11)
  exact c658 h _x5 _x2 h0 h4 h13 h12
theorem c3678 (_x23 : ¬ p true 0 2) (_x22 : ¬ p true 0 1) (_x39 : ¬ p true 3 6) (_x30 : p true 1 4) (_x31 : p true 1 5) (_x34 : p true 2 4) (_x38 : p true 3 5) (_x41 : ¬ p true 4 6) (_x29 : p true 1 3) (_x42 : ¬ p true 5 6) (_x36 : ¬ p true 2 6) (_x35 : p true 2 5) (_x28 : p true 1 2) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c3668 h t _x23 _x22 _x39 _x30 _x34 _x41 _x29 _x42 _x36 _x35)
  have h1 : ¬ p true 0 3 := fun t => c113 h h0 t _x29 _x31 _x35 _x34
  have h2 : ¬ p true 0 5 := fun t => c135 h t h0 _x34 _x28 _x29 _x38
  exact c1152 h _x22 _x23 h1 h2 _x36 _x39 _x41 _x42
theorem c3679 (_x22 : ¬ p true 0 1) (_x39 : ¬ p true 3 6) (_x30 : p true 1 4) (_x37 : p true 3 4) (_x40 : p true 4 5) (_x31 : p true 1 5) (_x34 : p true 2 4) (_x38 : p true 3 5) (_x41 : ¬ p true 4 6) (_x29 : p true 1 3) (_x42 : ¬ p true 5 6) (_x36 : ¬ p true 2 6) (_x35 : p true 2 5) (_x28 : p true 1 2) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c3678 h t _x22 _x39 _x30 _x31 _x34 _x38 _x41 _x29 _x42 _x36 _x35 _x28)
  have h1 : ¬ p true 0 4 := fun t => c99 h t h0 _x35 _x31 _x29 _x37
  have h2 : ¬ p true 0 3 := fun t => c97 h t h0 _x34 _x40 _x31 _x29
  have h3 : ¬ p true 0 5 := fun t => c95 h t h0 _x34 _x37 _x29 _x31
  exact c1142 h _x22 h2 h1 h3 _x36 _x39 _x41 _x42
theorem c3680 (_x39 : ¬ p true 3 6) (_x30 : p true 1 4) (_x28 : p true 1 2) (_x37 : p true 3 4) (_x40 : p true 4 5) (_x31 : p true 1 5) (_x34 : p true 2 4) (_x38 : p true 3 5) (_x41 : ¬ p true 4 6) (_x29 : p true 1 3) (_x42 : ¬ p true 5 6) (_x36 : ¬ p true 2 6) (_x35 : p true 2 5) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c3679 h t _x39 _x30 _x37 _x40 _x31 _x34 _x38 _x41 _x29 _x42 _x36 _x35 _x28)
  have h1 : ¬ p true 0 3 := fun t => c49 h t h0 _x30 _x34 _x35 _x38
  have h2 : ¬ p true 0 4 := fun t => c43 h t h0 _x29 _x38 _x35 _x34
  have h3 : ¬ p true 0 5 := fun t => c27 h t h0 _x28 _x34 _x37 _x38
  have h4 : ¬ p true 0 2 := fun t => c45 h t h0 _x29 _x38 _x40 _x34
  exact c1137 h h4 h1 h2 h3 _x36 _x39 _x41 _x42
theorem c3681 (_x34 : p true 2 4) (_x38 : p true 3 5) (_x41 : ¬ p true 4 6) (_x29 : p true 1 3) (_x42 : ¬ p true 5 6) (_x36 : ¬ p true 2 6) (_x35 : p true 2 5) (_x28 : p true 1 2) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h1 : p true 1 6 := Classical.byContradiction (fun t => c3662 h t _x29 _x42 _x36 _x35 _x28 _x5 _x4 _x3 _x2 _x1)
  have h2 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h3 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h4 : ¬ p false 1 5 := fun t => c3671 h t _x34 _x38 _x41 h1 _x29 _x42 _x36 _x35 _x28 _x4 _x3 _x2 _x1
  have h5 : p true 1 5 := Classical.byContradiction (fun t => c10 h h4 t)
  have h6 : ¬ p true 2 3 := fun t => c3677 h t h5 _x34 _x38 _x41 h1 _x29 _x42 _x36 _x35 _x28 _x5 _x3 _x2 _x1
  have h7 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h6)
  have h8 : ¬ p false 4 5 := fun t => c680 h _x4 _x3 h7 h3 h2 t
  have h9 : ¬ p false 3 4 := fun t => c716 h _x5 _x4 t h7 h3 h2
  have h10 : ¬ p false 1 4 := fun t => c174 h _x3 _x1 t h0 h3 h7
  have h11 : p true 4 5 := Classical.byContradiction (fun t => c19 h h8 t)
  have h12 : p true 3 4 := Classical.byContradiction (fun t => c16 h h9 t)
  have h13 : p true 1 4 := Classical.byContradiction (fun t => c9 h h10 t)
  have h14 : ¬ p true 3 6 := fun t => c759 h h1 _x28 _x34 h11 _x38 t
  exact c3680 h h14 h13 _x28 h12 h11 h5 _x34 _x38 _x41 _x29 _x42 _x36 _x35
theorem c3682 (_x23 : ¬ p true 0 2) (_x39 : ¬ p true 3 6) (_x40 : p true 4 5) (_x22 : ¬ p true 0 1) (_x33 : p true 2 3) (_x30 : p true 1 4) (_x31 : p true 1 5) (_x41 : ¬ p true 4 6) (_x29 : p true 1 3) (_x42 : ¬ p true 5 6) (_x36 : ¬ p true 2 6) (_x35 : p true 2 5) (_x28 : p true 1 2) : False := by
  have h0 : p true 0 5 := Classical.byContradiction (fun t => c3619 h t _x23 _x22 _x39 _x30 _x41 _x31 _x33 _x42 _x36 _x35)
  have h1 : ¬ p true 0 4 := fun t => c133 h h0 t _x30 _x29 _x33 _x35
  have h2 : ¬ p true 0 3 := fun t => c115 h h0 t _x33 _x28 _x30 _x40
  exact c1157 h _x22 _x23 h2 h1 _x36 _x39 _x41 _x42
theorem c3683 (_x40 : p true 4 5) (_x22 : ¬ p true 0 1) (_x33 : p true 2 3) (_x30 : p true 1 4) (_x37 : p true 3 4) (_x31 : p true 1 5) (_x41 : ¬ p true 4 6) (_x32 : p true 1 6) (_x29 : p true 1 3) (_x42 : ¬ p true 5 6) (_x36 : ¬ p true 2 6) (_x35 : p true 2 5) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 3 6 := fun t => c771 h _x32 _x28 _x35 _x40 _x37 t
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c3682 h t h0 _x40 _x22 _x33 _x30 _x31 _x41 _x29 _x42 _x36 _x35 _x28)
  have h2 : ¬ p true 0 3 := fun t => c101 h t h1 _x35 _x31 _x30 _x37
  have h3 : ¬ p true 0 5 := fun t => c87 h t h1 _x33 _x37 _x30 _x31
  exact c3171 h _x22 h3 h2 _x42 h0 _x33 _x31 _x40 _x36 _x41 _x29
theorem c3684 (_x19 : p false 4 5) (_x12 : ¬ p false 2 3) (_x10 : ¬ p false 1 5) (_x17 : ¬ p false 3 5) (_x13 : p false 2 4) (_x21 : p false 5 6) (_x15 : p false 2 6) (_x7 : ¬ p false 1 2) (_x5 : p false 0 5) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 1 4 := fun t => c396 h _x5 _x1 t _x13 _x15 _x21
  have h1 : ¬ p false 3 4 := fun t => c684 h _x5 _x3 t _x13 _x15 _x21
  have h2 : ¬ p false 1 6 := fun t => c428 h _x2 _x1 t _x21 _x19 _x13
  have h3 : ¬ p false 3 6 := fun t => c698 h _x5 _x3 t _x15 _x13 _x19
  exact c1212 h _x7 h0 _x10 h2 _x12 h1 _x17 h3
theorem c3685 (_x38 : p true 3 5) (_x41 : ¬ p true 4 6) (_x42 : ¬ p true 5 6) (_x36 : ¬ p true 2 6) (_x35 : p true 2 5) (_x7 : ¬ p false 1 2) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : ¬ p false 1 3 := fun t => c3623 h t _x42 _x36 _x35 _x7 _x5 _x4 _x3 _x2 _x1
  have h3 : p true 1 3 := Classical.byContradiction (fun t => c8 h h2 t)
  have h4 : p true 1 6 := Classical.byContradiction (fun t => c3662 h t h3 _x42 _x36 _x35 h1 _x5 _x4 _x3 _x2 _x1)
  have h5 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h6 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h7 : ¬ p true 2 4 := fun t => c3681 h t _x38 _x41 h3 _x42 _x36 _x35 h1 _x5 _x4 _x3 _x2 _x1
  have h8 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h7)
  have h9 : ¬ p false 3 5 := fun t => c696 h _x4 _x3 t h5 h6 h8
  have h10 : ¬ p false 1 5 := fun t => c414 h _x4 _x1 t h5 h6 h8
  have h11 : ¬ p false 3 4 := fun t => c684 h _x5 _x3 t h8 h6 h5
  have h12 : ¬ p false 1 4 := fun t => c396 h _x5 _x1 t h8 h6 h5
  have h13 : ¬ p false 2 3 := fun t => c672 h _x5 _x3 t h8 h0 h5
  have h14 : p true 1 5 := Classical.byContradiction (fun t => c10 h h10 t)
  have h15 : p true 3 4 := Classical.byContradiction (fun t => c16 h h11 t)
  have h16 : p true 1 4 := Classical.byContradiction (fun t => c9 h h12 t)
  have h17 : p true 2 3 := Classical.byContradiction (fun t => c12 h h13 t)
  have h18 : ¬ p false 4 5 := fun t => c3684 h t h13 h10 h9 h8 h5 h6 _x7 _x5 _x3 _x2 _x1
  have h19 : p true 4 5 := Classical.byContradiction (fun t => c19 h h18 t)
  have h20 : ¬ p true 3 6 := fun t => c771 h h4 h1 _x35 h19 h15 t
  have h21 : p true 0 1 := Classical.byContradiction (fun t => c3683 h h19 t h17 h16 h15 h14 _x41 h4 h3 _x42 _x36 _x35 h1)
  have h22 : ¬ p true 0 3 := fun t => c33 h t h21 h1 _x35 h19 h15
  have h23 : ¬ p true 0 4 := fun t => c31 h t h21 h1 _x35 _x38 h15
  have h24 : ¬ p true 0 5 := fun t => c23 h t h21 h1 h17 h15 h19
  have h25 : ¬ p true 0 2 := fun t => c57 h t h21 h16 h19 _x38 h17
  exact c1137 h h25 h22 h23 h24 _x36 h20 _x41 _x42
theorem c3686 (_x42 : ¬ p true 5 6) (_x35 : p true 2 5) (_x6 : p false 0 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p true 2 6 := fun t => c3609 h t _x35 _x6 _x5 _x4 _x3 _x2 _x1
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h0)
  have h2 : ¬ p false 1 2 := fun t => c3285 h t _x6 _x1 _x5 _x4 _x3 _x2
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h h2 t)
  have h4 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h5 : ¬ p false 1 3 := fun t => c3623 h t _x42 h0 _x35 h2 _x5 _x4 _x3 _x2 _x1
  have h6 : p true 1 3 := Classical.byContradiction (fun t => c8 h h5 t)
  have h7 : p true 1 6 := Classical.byContradiction (fun t => c3662 h t h6 _x42 h0 _x35 h3 _x5 _x4 _x3 _x2 _x1)
  have h8 : ¬ p true 4 6 := fun t => c3667 h t _x42 _x35 _x6 _x5 _x4 _x3 _x2 _x1
  have h9 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h8)
  have h10 : ¬ p true 3 5 := fun t => c3685 h t h8 _x42 h0 _x35 h2 _x5 _x4 _x3 _x2 _x1
  have h11 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h10)
  have h12 : ¬ p false 2 4 := fun t => c696 h _x4 _x3 h11 h4 h1 t
  have h13 : ¬ p false 3 4 := fun t => c666 h _x4 _x2 h1 h4 h11 t
  have h14 : ¬ p false 2 3 := fun t => c726 h _x5 _x4 h9 h1 t h11
  have h15 : ¬ p false 4 5 := fun t => c664 h _x3 _x2 h1 h9 t h11
  have h16 : ¬ p false 1 4 := fun t => c524 h _x3 _x1 t h9 h4 h11
  have h17 : p true 2 4 := Classical.byContradiction (fun t => c13 h h12 t)
  have h18 : p true 3 4 := Classical.byContradiction (fun t => c16 h h13 t)
  have h19 : p true 2 3 := Classical.byContradiction (fun t => c12 h h14 t)
  have h20 : p true 4 5 := Classical.byContradiction (fun t => c19 h h15 t)
  have h21 : p true 1 4 := Classical.byContradiction (fun t => c9 h h16 t)
  have h22 : ¬ p true 3 6 := fun t => c771 h h7 h3 _x35 h20 h18 t
  have h23 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h22)
  have h24 : ¬ p false 1 5 := fun t => c528 h _x4 _x1 t h11 h23 h9
  have h25 : p true 1 5 := Classical.byContradiction (fun t => c10 h h24 t)
  have h26 : p true 0 1 := Classical.byContradiction (fun t => c3683 h h20 t h19 h21 h18 h25 h8 h7 h6 _x42 h0 _x35 h3)
  have h27 : ¬ p true 0 3 := fun t => c67 h t h26 h25 h20 h17 h19
  have h28 : ¬ p true 0 5 := fun t => c23 h t h26 h3 h19 h18 h20
  have h29 : ¬ p true 0 4 := fun t => c59 h t h26 h25 _x35 h19 h18
  have h30 : ¬ p true 0 2 := fun t => c41 h t h26 h6 h18 h20 _x35
  exact c1137 h h30 h27 h29 h28 h0 h22 h8 _x42
theorem c3687 (_x10 : p false 1 5) (_x34 : p true 2 4) (_x11 : p false 1 6) (_x8 : p false 1 3) (_x41 : p true 4 6) (_x42 : p true 5 6) (_x15 : p false 2 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x2 : p false 0 2) : False := by
  have h0 : ¬ p false 3 4 := fun t => c218 h _x4 _x2 _x15 _x11 _x8 t
  have h1 : p true 3 4 := Classical.byContradiction (fun t => c16 h h0 t)
  have h2 : ¬ p false 3 5 := fun t => c338 h _x5 _x2 _x15 _x11 _x8 t
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h h2 t)
  have h4 : ¬ p false 3 6 := fun t => c342 h _x5 _x2 _x15 t _x8 _x10
  have h5 : ¬ p false 4 5 := fun t => c460 h _x4 _x2 _x15 _x11 _x10 t
  have h6 : p true 3 6 := Classical.byContradiction (fun t => c18 h h4 t)
  have h7 : p true 4 5 := Classical.byContradiction (fun t => c19 h h5 t)
  exact c2322 h _x34 h1 h3 h6 h7 _x41 _x42
theorem c3688 (_x11 : p false 1 6) (_x8 : p false 1 3) (_x41 : p true 4 6) (_x42 : p true 5 6) (_x15 : p false 2 6) (_x28 : p true 1 2) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) : False := by
  have h0 : ¬ p false 2 4 := fun t => c232 h _x4 _x3 _x8 _x11 _x15 t
  have h1 : ¬ p false 3 5 := fun t => c338 h _x5 _x2 _x15 _x11 _x8 t
  have h2 : ¬ p false 2 5 := fun t => c352 h _x5 _x3 _x8 _x11 _x15 t
  have h3 : ¬ p false 3 4 := fun t => c218 h _x4 _x2 _x15 _x11 _x8 t
  have h4 : p true 2 4 := Classical.byContradiction (fun t => c13 h h0 t)
  have h5 : p true 3 5 := Classical.byContradiction (fun t => c17 h h1 t)
  have h6 : p true 3 4 := Classical.byContradiction (fun t => c16 h h3 t)
  have h7 : ¬ p false 1 5 := fun t => c3687 h t h4 _x11 _x8 _x41 _x42 _x15 _x5 _x4 _x2
  have h8 : p true 1 5 := Classical.byContradiction (fun t => c10 h h7 t)
  have h9 : ¬ p true 3 6 := fun t => c763 h h8 _x28 h4 _x41 t h5
  have h10 : ¬ p true 2 3 := fun t => c745 h h8 _x28 t h6 _x41 _x42
  have h11 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h9)
  have h12 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h10)
  have h13 : ¬ p false 1 4 := fun t => c222 h _x4 _x2 _x15 h11 _x8 t
  have h14 : ¬ p false 5 6 := fun t => c324 h _x5 _x2 h12 _x8 _x11 t
  have h15 : ¬ p false 4 6 := fun t => c204 h _x4 _x2 h12 _x8 _x11 t
  exact c1762 h h13 h0 h3 h15 h7 h2 h1 h14
theorem c3689 (_x10 : p false 1 5) (_x20 : ¬ p false 4 6) (_x16 : p false 3 4) (_x13 : ¬ p false 2 4) (_x11 : ¬ p false 1 6) (_x8 : p false 1 3) (_x15 : p false 2 6) (_x7 : ¬ p false 1 2) (_x6 : p false 0 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x2 : p false 0 2) : False := by
  have h0 : ¬ p false 2 3 := fun t => c372 h _x6 _x5 _x10 _x8 t _x15
  have h1 : ¬ p false 5 6 := fun t => c594 h _x6 _x4 _x16 _x8 _x10 t
  have h2 : ¬ p false 2 5 := fun t => c98 h _x4 _x2 t _x10 _x8 _x16
  have h3 : ¬ p false 3 6 := fun t => c342 h _x5 _x2 _x15 t _x8 _x10
  exact c1562 h _x7 h0 _x13 h2 _x11 h3 _x20 h1
theorem c3690 (_x23 : ¬ p true 0 2) (_x22 : ¬ p true 0 1) (_x40 : p true 4 5) (_x33 : ¬ p true 2 3) (_x39 : ¬ p true 3 6) (_x31 : p true 1 5) (_x37 : ¬ p true 3 4) (_x34 : p true 2 4) (_x32 : p true 1 6) (_x29 : ¬ p true 1 3) (_x42 : p true 5 6) (_x35 : p true 2 5) (_x28 : p true 1 2) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c3394 h t _x23 _x22 _x33 _x39 _x40 _x29 _x37 _x32 _x34 _x28)
  have h1 : ¬ p true 0 6 := fun t => c479 h t h0 _x34 _x35 _x31 _x32
  have h2 : ¬ p true 0 5 := fun t => c477 h t h0 _x34 _x28 _x32 _x42
  exact c1000 h _x22 _x23 h2 h1 _x29 _x33 _x37 _x39
theorem c3691 (_x22 : ¬ p true 0 1) (_x40 : p true 4 5) (_x30 : p true 1 4) (_x33 : ¬ p true 2 3) (_x39 : ¬ p true 3 6) (_x31 : p true 1 5) (_x37 : ¬ p true 3 4) (_x34 : p true 2 4) (_x32 : p true 1 6) (_x29 : ¬ p true 1 3) (_x41 : p true 4 6) (_x42 : p true 5 6) (_x35 : p true 2 5) (_x28 : p true 1 2) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c3690 h t _x22 _x40 _x33 _x39 _x31 _x37 _x34 _x32 _x29 _x42 _x35 _x28)
  have h1 : ¬ p true 0 4 := fun t => c457 h t h0 _x35 _x42 _x32 _x30
  have h2 : ¬ p true 0 5 := fun t => c439 h t h0 _x28 _x32 _x41 _x40
  exact c3298 h h2 h1 _x22 _x33 _x41 _x31 _x39 _x30 _x37 _x29 _x35
theorem c3692 (_x40 : p true 4 5) (_x30 : p true 1 4) (_x28 : p true 1 2) (_x33 : ¬ p true 2 3) (_x39 : ¬ p true 3 6) (_x31 : p true 1 5) (_x37 : ¬ p true 3 4) (_x34 : p true 2 4) (_x32 : p true 1 6) (_x29 : ¬ p true 1 3) (_x41 : p true 4 6) (_x42 : p true 5 6) (_x35 : p true 2 5) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c3691 h t _x40 _x30 _x33 _x39 _x31 _x37 _x34 _x32 _x29 _x41 _x42 _x35 _x28)
  have h1 : ¬ p true 0 6 := fun t => c395 h t h0 _x30 _x34 _x35 _x42
  have h2 : ¬ p true 0 4 := fun t => c427 h t h0 _x32 _x42 _x35 _x34
  have h3 : ¬ p true 0 5 := fun t => c423 h t h0 _x32 _x41 _x34 _x35
  have h4 : ¬ p true 0 2 := fun t => c417 h t h0 _x31 _x42 _x41 _x34
  exact c990 h h4 h2 h3 h1 _x29 _x33 _x37 _x39
theorem c3693 (_x38 : p true 3 5) (_x13 : ¬ p false 2 4) (_x11 : ¬ p false 1 6) (_x29 : ¬ p true 1 3) (_x41 : p true 4 6) (_x42 : p true 5 6) (_x15 : p false 2 6) (_x35 : p true 2 5) (_x7 : ¬ p false 1 2) (_x6 : p false 0 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h1 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h4 : ¬ p true 3 4 := fun t => c767 h h1 h3 _x35 _x38 t _x41
  have h5 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h4)
  have h6 : ¬ p false 4 6 := fun t => c160 h _x2 _x1 h2 h5 t _x15
  have h7 : ¬ p false 1 5 := fun t => c3689 h t h6 h5 _x13 _x11 h2 _x15 _x7 _x6 _x5 _x4 _x2
  have h8 : p true 1 5 := Classical.byContradiction (fun t => c10 h h7 t)
  have h9 : ¬ p true 3 6 := fun t => c763 h h8 h3 h0 _x41 t _x38
  have h10 : ¬ p true 2 3 := fun t => c855 h h1 h8 _x38 t h0 _x41
  have h11 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h9)
  have h12 : ¬ p false 1 4 := fun t => c172 h _x2 _x1 t h5 h11 _x15
  have h13 : ¬ p false 4 5 := fun t => c658 h _x5 _x2 _x15 h11 h5 t
  have h14 : p true 1 4 := Classical.byContradiction (fun t => c9 h h12 t)
  have h15 : p true 4 5 := Classical.byContradiction (fun t => c19 h h13 t)
  exact c3692 h h15 h14 h3 h10 h9 h8 h4 h0 h1 _x29 _x41 _x42 _x35
theorem c3694 (_x10 : p false 1 5) (_x37 : p true 3 4) (_x21 : ¬ p false 5 6) (_x14 : ¬ p false 2 5) (_x17 : p false 3 5) (_x11 : ¬ p false 1 6) (_x8 : p false 1 3) (_x42 : p true 5 6) (_x15 : p false 2 6) (_x35 : p true 2 5) (_x7 : ¬ p false 1 2) (_x6 : p false 0 6) (_x5 : p false 0 5) (_x3 : p false 0 3) (_x2 : p false 0 2) : False := by
  have h0 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h1 : ¬ p false 2 3 := fun t => c372 h _x6 _x5 _x10 _x8 t _x15
  have h2 : ¬ p false 3 6 := fun t => c342 h _x5 _x2 _x15 t _x8 _x10
  have h3 : ¬ p false 1 4 := fun t => c3454 h _x10 h2 h1 _x21 _x14 _x11 t _x17 _x7 _x6 _x3 _x2
  have h4 : p true 2 3 := Classical.byContradiction (fun t => c12 h h1 t)
  have h5 : p true 1 4 := Classical.byContradiction (fun t => c9 h h3 t)
  exact c835 h h0 h5 _x37 h4 _x35 _x42
theorem c3695 (_x25 : ¬ p true 0 4) (_x23 : ¬ p true 0 2) (_x22 : ¬ p true 0 1) (_x30 : p true 1 4) (_x39 : ¬ p true 3 6) (_x33 : ¬ p true 2 3) (_x38 : ¬ p true 3 5) (_x29 : ¬ p true 1 3) (_x41 : p true 4 6) (_x35 : p true 2 5) (_x28 : p true 1 2) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c1004 h _x22 _x23 _x25 t _x29 _x33 _x38 _x39)
  have h1 : p true 0 5 := Classical.byContradiction (fun t => c1009 h _x22 _x23 _x25 t _x29 _x33 _x38 _x39)
  exact c495 h h0 h1 _x35 _x28 _x30 _x41
theorem c3696 (_x23 : ¬ p true 0 2) (_x22 : ¬ p true 0 1) (_x30 : p true 1 4) (_x39 : ¬ p true 3 6) (_x33 : ¬ p true 2 3) (_x31 : p true 1 5) (_x38 : ¬ p true 3 5) (_x34 : p true 2 4) (_x32 : p true 1 6) (_x29 : ¬ p true 1 3) (_x41 : p true 4 6) (_x42 : p true 5 6) (_x35 : p true 2 5) (_x28 : p true 1 2) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c3695 h t _x23 _x22 _x30 _x39 _x33 _x38 _x29 _x41 _x35 _x28)
  have h1 : ¬ p true 0 6 := fun t => c479 h t h0 _x34 _x35 _x31 _x32
  have h2 : ¬ p true 0 5 := fun t => c477 h t h0 _x34 _x28 _x32 _x42
  exact c999 h _x22 _x23 h2 h1 _x29 _x33 _x38 _x39
theorem c3697 (_x22 : ¬ p true 0 1) (_x30 : p true 1 4) (_x40 : p true 4 5) (_x39 : ¬ p true 3 6) (_x33 : ¬ p true 2 3) (_x31 : p true 1 5) (_x38 : ¬ p true 3 5) (_x34 : p true 2 4) (_x32 : p true 1 6) (_x29 : ¬ p true 1 3) (_x41 : p true 4 6) (_x42 : p true 5 6) (_x35 : p true 2 5) (_x28 : p true 1 2) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c3696 h t _x22 _x30 _x39 _x33 _x31 _x38 _x34 _x32 _x29 _x41 _x42 _x35 _x28)
  have h1 : ¬ p true 0 4 := fun t => c457 h t h0 _x35 _x42 _x32 _x30
  have h2 : ¬ p true 0 5 := fun t => c439 h t h0 _x28 _x32 _x41 _x40
  have h3 : ¬ p true 0 6 := fun t => c455 h t h0 _x35 _x40 _x30 _x32
  exact c994 h _x22 h1 h2 h3 _x29 _x33 _x38 _x39
theorem c3698 (_x30 : p true 1 4) (_x40 : p true 4 5) (_x28 : p true 1 2) (_x39 : ¬ p true 3 6) (_x33 : ¬ p true 2 3) (_x31 : p true 1 5) (_x38 : ¬ p true 3 5) (_x34 : p true 2 4) (_x32 : p true 1 6) (_x29 : ¬ p true 1 3) (_x41 : p true 4 6) (_x42 : p true 5 6) (_x35 : p true 2 5) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c3697 h t _x30 _x40 _x39 _x33 _x31 _x38 _x34 _x32 _x29 _x41 _x42 _x35 _x28)
  have h1 : ¬ p true 0 6 := fun t => c395 h t h0 _x30 _x34 _x35 _x42
  have h2 : ¬ p true 0 4 := fun t => c427 h t h0 _x32 _x42 _x35 _x34
  have h3 : ¬ p true 0 5 := fun t => c423 h t h0 _x32 _x41 _x34 _x35
  have h4 : ¬ p true 0 2 := fun t => c417 h t h0 _x31 _x42 _x41 _x34
  exact c989 h h4 h2 h3 h1 _x29 _x33 _x38 _x39
theorem c3699 (_x37 : p true 3 4) (_x21 : ¬ p false 5 6) (_x14 : ¬ p false 2 5) (_x38 : ¬ p true 3 5) (_x34 : p true 2 4) (_x29 : ¬ p true 1 3) (_x41 : p true 4 6) (_x42 : p true 5 6) (_x15 : p false 2 6) (_x35 : p true 2 5) (_x7 : ¬ p false 1 2) (_x6 : p false 0 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) : False := by
  have h0 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : ¬ p false 1 6 := fun t => c3688 h t h2 _x41 _x42 _x15 h1 _x5 _x4 _x3 _x2
  have h4 : p true 1 6 := Classical.byContradiction (fun t => c11 h h3 t)
  have h5 : ¬ p false 1 5 := fun t => c3694 h t _x37 _x21 _x14 h0 h3 h2 _x42 _x15 _x35 _x7 _x6 _x5 _x3 _x2
  have h6 : p true 1 5 := Classical.byContradiction (fun t => c10 h h5 t)
  have h7 : ¬ p true 2 3 := fun t => c851 h h4 h6 _x35 t _x37 _x41
  have h8 : ¬ p true 3 6 := fun t => c853 h h4 h6 _x35 _x34 _x37 t
  have h9 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h7)
  have h10 : ¬ p false 4 5 := fun t => c724 h _x6 _x4 t h0 h9 _x15
  have h11 : ¬ p false 1 4 := fun t => c252 h _x6 _x4 t h2 h9 _x15
  have h12 : p true 4 5 := Classical.byContradiction (fun t => c19 h h10 t)
  have h13 : p true 1 4 := Classical.byContradiction (fun t => c9 h h11 t)
  exact c3698 h h13 h12 h1 h8 h7 h6 _x38 _x34 h4 _x29 _x41 _x42 _x35
theorem c3700 (_x23 : ¬ p true 0 2) (_x22 : ¬ p true 0 1) (_x30 : p true 1 4) (_x39 : ¬ p true 3 6) (_x31 : p true 1 5) (_x37 : ¬ p true 3 4) (_x38 : ¬ p true 3 5) (_x34 : p true 2 4) (_x32 : p true 1 6) (_x29 : ¬ p true 1 3) (_x41 : p true 4 6) (_x35 : p true 2 5) (_x28 : p true 1 2) : False := by
  have h0 : p true 0 5 := Classical.byContradiction (fun t => c3446 h t _x23 _x22 _x31 _x39 _x29 _x37 _x38 _x32 _x34 _x35)
  have h1 : ¬ p true 0 4 := fun t => c487 h h0 t _x41 _x32 _x28 _x35
  have h2 : ¬ p true 0 6 := fun t => c497 h t h0 _x35 _x34 _x30 _x32
  exact c1003 h _x22 _x23 h1 h2 _x29 _x37 _x38 _x39
theorem c3701 (_x22 : ¬ p true 0 1) (_x40 : p true 4 5) (_x30 : p true 1 4) (_x39 : ¬ p true 3 6) (_x31 : p true 1 5) (_x37 : ¬ p true 3 4) (_x38 : ¬ p true 3 5) (_x34 : p true 2 4) (_x32 : p true 1 6) (_x29 : ¬ p true 1 3) (_x41 : p true 4 6) (_x42 : p true 5 6) (_x35 : p true 2 5) (_x28 : p true 1 2) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c3700 h t _x22 _x30 _x39 _x31 _x37 _x38 _x34 _x32 _x29 _x41 _x35 _x28)
  have h1 : ¬ p true 0 4 := fun t => c457 h t h0 _x35 _x42 _x32 _x30
  have h2 : ¬ p true 0 5 := fun t => c439 h t h0 _x28 _x32 _x41 _x40
  exact c3314 h h2 h1 _x22 _x39 _x30 _x31 _x37 _x41 _x38 _x29 _x35
theorem c3702 (_x40 : p true 4 5) (_x30 : p true 1 4) (_x28 : p true 1 2) (_x39 : ¬ p true 3 6) (_x31 : p true 1 5) (_x37 : ¬ p true 3 4) (_x38 : ¬ p true 3 5) (_x34 : p true 2 4) (_x32 : p true 1 6) (_x29 : ¬ p true 1 3) (_x41 : p true 4 6) (_x42 : p true 5 6) (_x35 : p true 2 5) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c3701 h t _x40 _x30 _x39 _x31 _x37 _x38 _x34 _x32 _x29 _x41 _x42 _x35 _x28)
  have h1 : ¬ p true 0 6 := fun t => c395 h t h0 _x30 _x34 _x35 _x42
  have h2 : ¬ p true 0 4 := fun t => c427 h t h0 _x32 _x42 _x35 _x34
  have h3 : ¬ p true 0 5 := fun t => c423 h t h0 _x32 _x41 _x34 _x35
  have h4 : ¬ p true 0 2 := fun t => c417 h t h0 _x31 _x42 _x41 _x34
  exact c988 h h4 h2 h3 h1 _x29 _x37 _x38 _x39
theorem c3703 (_x39 : ¬ p true 3 6) (_x31 : p true 1 5) (_x37 : ¬ p true 3 4) (_x38 : ¬ p true 3 5) (_x34 : p true 2 4) (_x32 : p true 1 6) (_x29 : ¬ p true 1 3) (_x41 : p true 4 6) (_x42 : p true 5 6) (_x15 : p false 2 6) (_x35 : p true 2 5) (_x28 : p true 1 2) (_x5 : p false 0 5) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h1 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h2 : ¬ p false 1 4 := fun t => c172 h _x2 _x1 t h0 h1 _x15
  have h3 : ¬ p false 4 5 := fun t => c658 h _x5 _x2 _x15 h1 h0 t
  have h4 : p true 1 4 := Classical.byContradiction (fun t => c9 h h2 t)
  have h5 : p true 4 5 := Classical.byContradiction (fun t => c19 h h3 t)
  exact c3702 h h5 h4 _x28 _x39 _x31 _x37 _x38 _x34 _x32 _x29 _x41 _x42 _x35
theorem c3704 (_x23 : ¬ p true 0 2) (_x22 : ¬ p true 0 1) (_x30 : p true 1 4) (_x33 : ¬ p true 2 3) (_x37 : ¬ p true 3 4) (_x38 : ¬ p true 3 5) (_x34 : p true 2 4) (_x32 : p true 1 6) (_x29 : ¬ p true 1 3) (_x41 : p true 4 6) (_x42 : p true 5 6) (_x35 : p true 2 5) (_x28 : p true 1 2) : False := by
  have h0 : p true 0 5 := Classical.byContradiction (fun t => c3439 h t _x23 _x22 _x30 _x33 _x29 _x37 _x38 _x42 _x35 _x28)
  have h1 : ¬ p true 0 4 := fun t => c487 h h0 t _x41 _x32 _x28 _x35
  have h2 : ¬ p true 0 6 := fun t => c497 h t h0 _x35 _x34 _x30 _x32
  exact c1006 h _x22 _x23 h1 h2 _x29 _x33 _x37 _x38
theorem c3705 (_x22 : ¬ p true 0 1) (_x30 : p true 1 4) (_x40 : p true 4 5) (_x33 : ¬ p true 2 3) (_x31 : p true 1 5) (_x37 : ¬ p true 3 4) (_x38 : ¬ p true 3 5) (_x34 : p true 2 4) (_x32 : p true 1 6) (_x29 : ¬ p true 1 3) (_x41 : p true 4 6) (_x42 : p true 5 6) (_x35 : p true 2 5) (_x28 : p true 1 2) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c3704 h t _x22 _x30 _x33 _x37 _x38 _x34 _x32 _x29 _x41 _x42 _x35 _x28)
  have h1 : ¬ p true 0 4 := fun t => c457 h t h0 _x35 _x42 _x32 _x30
  have h2 : ¬ p true 0 5 := fun t => c439 h t h0 _x28 _x32 _x41 _x40
  exact c3310 h h2 h1 _x22 _x33 _x30 _x31 _x37 _x41 _x38 _x29 _x35
theorem c3706 (_x30 : p true 1 4) (_x40 : p true 4 5) (_x28 : p true 1 2) (_x33 : ¬ p true 2 3) (_x31 : p true 1 5) (_x37 : ¬ p true 3 4) (_x38 : ¬ p true 3 5) (_x34 : p true 2 4) (_x32 : p true 1 6) (_x29 : ¬ p true 1 3) (_x41 : p true 4 6) (_x42 : p true 5 6) (_x35 : p true 2 5) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c3705 h t _x30 _x40 _x33 _x31 _x37 _x38 _x34 _x32 _x29 _x41 _x42 _x35 _x28)
  have h1 : ¬ p true 0 6 := fun t => c395 h t h0 _x30 _x34 _x35 _x42
  have h2 : ¬ p true 0 4 := fun t => c427 h t h0 _x32 _x42 _x35 _x34
  have h3 : ¬ p true 0 5 := fun t => c423 h t h0 _x32 _x41 _x34 _x35
  have h4 : ¬ p true 0 2 := fun t => c417 h t h0 _x31 _x42 _x41 _x34
  exact c991 h h4 h2 h3 h1 _x29 _x33 _x37 _x38
theorem c3707 (_x13 : ¬ p false 2 4) (_x29 : ¬ p true 1 3) (_x41 : p true 4 6) (_x35 : p true 2 5) (_x6 : p false 0 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 1 2 := fun t => c3285 h t _x6 _x1 _x5 _x4 _x3 _x2
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h h0 t)
  have h2 : ¬ p true 2 6 := fun t => c3609 h t _x35 _x6 _x5 _x4 _x3 _x2 _x1
  have h3 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h2)
  have h4 : p true 5 6 := Classical.byContradiction (fun t => c3686 h t _x35 _x6 _x5 _x4 _x3 _x2 _x1)
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h6 : ¬ p false 1 6 := fun t => c3688 h t h5 _x41 h4 h3 h1 _x5 _x4 _x3 _x2
  have h7 : p true 1 6 := Classical.byContradiction (fun t => c11 h h6 t)
  have h8 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h9 : ¬ p true 3 5 := fun t => c3693 h t _x13 h6 _x29 _x41 h4 h3 _x35 h0 _x6 _x5 _x4 _x2 _x1
  have h10 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h9)
  have h11 : ¬ p false 2 5 := fun t => c278 h _x6 _x1 h5 h10 t h3
  have h12 : ¬ p false 5 6 := fun t => c280 h _x2 _x1 h5 h10 t h3
  have h13 : ¬ p true 3 4 := fun t => c3699 h t h12 h11 h9 h8 _x29 _x41 h4 h3 _x35 h0 _x6 _x5 _x4 _x3 _x2
  have h14 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h13)
  have h15 : ¬ p false 4 6 := fun t => c160 h _x2 _x1 h5 h14 t h3
  have h16 : ¬ p false 1 5 := fun t => c3689 h t h15 h14 _x13 h6 h5 h3 h0 _x6 _x5 _x4 _x2
  have h17 : p true 1 5 := Classical.byContradiction (fun t => c10 h h16 t)
  have h18 : p true 3 6 := Classical.byContradiction (fun t => c3703 h t h17 h13 h9 h8 h7 _x29 _x41 h4 h3 _x35 h1 _x5 _x2 _x1)
  have h19 : ¬ p true 2 3 := fun t => c3434 h t h18 h5 h14 h10 h4 h7 h8 _x35 _x6 _x5 _x4 _x3 _x2 _x1
  have h20 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h19)
  have h21 : ¬ p false 4 5 := fun t => c724 h _x6 _x4 t h10 h20 h3
  have h22 : ¬ p false 1 4 := fun t => c252 h _x6 _x4 t h5 h20 h3
  have h23 : p true 4 5 := Classical.byContradiction (fun t => c19 h h21 t)
  have h24 : p true 1 4 := Classical.byContradiction (fun t => c9 h h22 t)
  exact c3706 h h24 h23 h1 h19 h17 h13 h9 h8 h7 _x29 _x41 h4 _x35
theorem c3708 (_x29 : ¬ p true 1 3) (_x41 : p true 4 6) (_x35 : p true 2 5) (_x6 : p false 0 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p true 5 6 := Classical.byContradiction (fun t => c3686 h t _x35 _x6 _x5 _x4 _x3 _x2 _x1)
  have h1 : ¬ p true 2 6 := fun t => c3609 h t _x35 _x6 _x5 _x4 _x3 _x2 _x1
  have h2 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h1)
  have h3 : ¬ p false 1 2 := fun t => c3285 h t _x6 _x1 _x5 _x4 _x3 _x2
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h h3 t)
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h6 : p false 2 4 := Classical.byContradiction (fun t => c3707 h t _x29 _x41 _x35 _x6 _x5 _x4 _x3 _x2 _x1)
  have h7 : ¬ p false 1 4 := fun t => c230 h _x6 _x3 h5 t h6 h2
  have h8 : ¬ p false 3 6 := fun t => c162 h _x4 _x1 h5 t h2 h6
  have h9 : ¬ p false 3 4 := fun t => c158 h _x6 _x1 h5 t h6 h2
  have h10 : p true 1 4 := Classical.byContradiction (fun t => c9 h h7 t)
  have h11 : p true 3 6 := Classical.byContradiction (fun t => c18 h h8 t)
  have h12 : p true 3 4 := Classical.byContradiction (fun t => c16 h h9 t)
  exact c775 h h10 h4 _x35 h0 h11 h12
theorem c3709 (_x23 : ¬ p true 0 2) (_x22 : ¬ p true 0 1) (_x30 : p true 1 4) (_x33 : ¬ p true 2 3) (_x39 : ¬ p true 3 6) (_x31 : p true 1 5) (_x38 : ¬ p true 3 5) (_x34 : p true 2 4) (_x32 : p true 1 6) (_x37 : ¬ p true 3 4) (_x41 : p true 4 6) (_x35 : p true 2 5) (_x28 : p true 1 2) : False := by
  have h0 : p true 0 5 := Classical.byContradiction (fun t => c3457 h t _x23 _x22 _x31 _x33 _x39 _x37 _x38 _x32 _x34 _x35)
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c3350 h t _x23 _x22 _x33 _x39 _x30 _x37 _x41 _x38 _x35 _x28)
  exact c487 h h0 h1 _x41 _x32 _x28 _x35
theorem c3710 (_x22 : ¬ p true 0 1) (_x40 : p true 4 5) (_x30 : p true 1 4) (_x33 : ¬ p true 2 3) (_x39 : ¬ p true 3 6) (_x31 : p true 1 5) (_x38 : ¬ p true 3 5) (_x34 : p true 2 4) (_x32 : p true 1 6) (_x37 : ¬ p true 3 4) (_x41 : p true 4 6) (_x42 : p true 5 6) (_x35 : p true 2 5) (_x28 : p true 1 2) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c3709 h t _x22 _x30 _x33 _x39 _x31 _x38 _x34 _x32 _x37 _x41 _x35 _x28)
  have h1 : ¬ p true 0 4 := fun t => c457 h t h0 _x35 _x42 _x32 _x30
  have h2 : ¬ p true 0 5 := fun t => c439 h t h0 _x28 _x32 _x41 _x40
  have h3 : ¬ p true 0 6 := fun t => c455 h t h0 _x35 _x40 _x30 _x32
  exact c992 h _x22 h1 h2 h3 _x33 _x37 _x38 _x39
theorem c3711 (_x40 : p true 4 5) (_x30 : p true 1 4) (_x28 : p true 1 2) (_x33 : ¬ p true 2 3) (_x39 : ¬ p true 3 6) (_x31 : p true 1 5) (_x38 : ¬ p true 3 5) (_x34 : p true 2 4) (_x32 : p true 1 6) (_x37 : ¬ p true 3 4) (_x41 : p true 4 6) (_x42 : p true 5 6) (_x35 : p true 2 5) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c3710 h t _x40 _x30 _x33 _x39 _x31 _x38 _x34 _x32 _x37 _x41 _x42 _x35 _x28)
  have h1 : ¬ p true 0 6 := fun t => c395 h t h0 _x30 _x34 _x35 _x42
  have h2 : ¬ p true 0 4 := fun t => c427 h t h0 _x32 _x42 _x35 _x34
  have h3 : ¬ p true 0 5 := fun t => c423 h t h0 _x32 _x41 _x34 _x35
  have h4 : ¬ p true 0 2 := fun t => c417 h t h0 _x31 _x42 _x41 _x34
  exact c987 h h4 h2 h3 h1 _x33 _x37 _x38 _x39
theorem c3712 (_x8 : p false 1 3) (_x41 : p true 4 6) (_x35 : p true 2 5) (_x6 : p false 0 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 1 2 := fun t => c3285 h t _x6 _x1 _x5 _x4 _x3 _x2
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h h0 t)
  have h2 : p true 5 6 := Classical.byContradiction (fun t => c3686 h t _x35 _x6 _x5 _x4 _x3 _x2 _x1)
  have h3 : p true 1 3 := Classical.byContradiction (fun t => c3708 h t _x41 _x35 _x6 _x5 _x4 _x3 _x2 _x1)
  have h4 : ¬ p true 3 4 := fun t => c777 h h3 h1 _x35 h2 _x41 t
  have h5 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h4)
  have h6 : ¬ p true 2 6 := fun t => c3609 h t _x35 _x6 _x5 _x4 _x3 _x2 _x1
  have h7 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h6)
  have h8 : ¬ p false 1 6 := fun t => c3688 h t _x8 _x41 h2 h7 h1 _x5 _x4 _x3 _x2
  have h9 : ¬ p false 2 4 := fun t => c158 h _x6 _x1 _x8 h5 t h7
  have h10 : ¬ p false 4 6 := fun t => c160 h _x2 _x1 _x8 h5 t h7
  have h11 : p true 1 6 := Classical.byContradiction (fun t => c11 h h8 t)
  have h12 : p true 2 4 := Classical.byContradiction (fun t => c13 h h9 t)
  have h13 : ¬ p false 1 5 := fun t => c3689 h t h10 h5 h9 h8 _x8 h7 h0 _x6 _x5 _x4 _x2
  have h14 : ¬ p true 3 5 := fun t => c811 h h11 h3 t _x35 h12 _x41
  have h15 : p true 1 5 := Classical.byContradiction (fun t => c10 h h13 t)
  have h16 : ¬ p true 3 6 := fun t => c823 h h15 h3 t _x41 h12 _x35
  have h17 : ¬ p true 2 3 := fun t => c793 h h15 h3 t h12 _x41 h2
  have h18 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h16)
  have h19 : ¬ p false 1 4 := fun t => c172 h _x2 _x1 t h5 h18 h7
  have h20 : ¬ p false 4 5 := fun t => c658 h _x5 _x2 h7 h18 h5 t
  have h21 : p true 1 4 := Classical.byContradiction (fun t => c9 h h19 t)
  have h22 : p true 4 5 := Classical.byContradiction (fun t => c19 h h20 t)
  exact c3711 h h22 h21 h1 h17 h16 h15 h14 h12 h11 h4 _x41 h2 _x35
theorem c3713 (_x11 : p false 1 6) (_x16 : p false 3 4) (_x29 : p true 1 3) (_x41 : p true 4 6) (_x42 : p true 5 6) (_x15 : p false 2 6) (_x35 : p true 2 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 2 3 := fun t => c178 h _x4 _x1 _x11 _x15 t _x16
  have h1 : ¬ p false 1 4 := fun t => c220 h _x3 _x2 _x15 _x11 t _x16
  have h2 : p true 2 3 := Classical.byContradiction (fun t => c12 h h0 t)
  have h3 : p true 1 4 := Classical.byContradiction (fun t => c9 h h1 t)
  exact c797 h h3 _x29 h2 _x35 _x42 _x41
theorem c3714 (_x22 : ¬ p true 0 1) (_x31 : p true 1 5) (_x34 : ¬ p true 2 4) (_x38 : p true 3 5) (_x40 : ¬ p true 4 5) (_x33 : p true 2 3) (_x30 : ¬ p true 1 4) (_x32 : p true 1 6) (_x37 : ¬ p true 3 4) (_x29 : p true 1 3) (_x42 : p true 5 6) (_x35 : p true 2 5) (_x28 : p true 1 2) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c3504 h t _x22 _x30 _x40 _x33 _x31 _x37 _x32 _x42 _x38 _x34 _x35 _x28)
  have h1 : ¬ p true 0 5 := fun t => c325 h t h0 _x33 _x29 _x32 _x42
  have h2 : ¬ p true 0 6 := fun t => c335 h t h0 _x35 _x38 _x29 _x32
  have h3 : ¬ p true 0 3 := fun t => c337 h t h0 _x35 _x42 _x32 _x29
  exact c1046 h _x22 h3 h1 h2 _x30 _x34 _x37 _x40
theorem c3715 (_x38 : p true 3 5) (_x39 : p true 3 6) (_x33 : p true 2 3) (_x30 : ¬ p true 1 4) (_x32 : p true 1 6) (_x29 : p true 1 3) (_x41 : p true 4 6) (_x42 : p true 5 6) (_x15 : p false 2 6) (_x35 : p true 2 5) (_x28 : p true 1 2) (_x6 : p false 0 6) (_x5 : p false 0 5) : False := by
  have h0 : ¬ p true 4 5 := fun t => c795 h _x32 _x29 _x33 _x35 t _x41
  have h1 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h2 : ¬ p true 3 4 := fun t => c777 h _x29 _x28 _x35 _x42 _x41 t
  have h3 : ¬ p true 2 4 := fun t => c811 h _x32 _x29 _x38 _x35 t _x41
  have h4 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h3)
  have h5 : ¬ p false 1 5 := fun t => c492 h _x6 _x5 t h1 h4 _x15
  have h6 : p true 1 5 := Classical.byContradiction (fun t => c10 h h5 t)
  have h7 : p true 0 1 := Classical.byContradiction (fun t => c3714 h t h6 h3 _x38 h0 _x33 _x30 _x32 h2 _x29 _x42 _x35 _x28)
  have h8 : ¬ p true 0 3 := fun t => c307 h t h7 _x32 _x42 _x35 _x33
  have h9 : ¬ p true 0 2 := fun t => c309 h t h7 _x32 _x42 _x38 _x33
  have h10 : ¬ p true 0 6 := fun t => c275 h t h7 _x29 _x33 _x35 _x42
  have h11 : ¬ p true 0 5 := fun t => c303 h t h7 _x32 _x39 _x33 _x35
  exact c1041 h h9 h8 h11 h10 _x30 h3 h2 h0
theorem c3716 (_x30 : ¬ p true 1 4) (_x11 : ¬ p false 1 6) (_x29 : p true 1 3) (_x41 : p true 4 6) (_x42 : p true 5 6) (_x15 : p false 2 6) (_x35 : p true 2 5) (_x7 : ¬ p false 1 2) (_x6 : p false 0 6) (_x5 : p false 0 5) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : ¬ p true 3 4 := fun t => c777 h _x29 h1 _x35 _x42 _x41 t
  have h3 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h2)
  have h4 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h5 : ¬ p false 2 3 := fun t => c170 h _x6 _x1 h4 h3 t _x15
  have h6 : ¬ p false 3 6 := fun t => c172 h _x2 _x1 h4 h3 t _x15
  have h7 : p true 2 3 := Classical.byContradiction (fun t => c12 h h5 t)
  have h8 : p true 3 6 := Classical.byContradiction (fun t => c18 h h6 t)
  have h9 : ¬ p true 4 5 := fun t => c795 h h0 _x29 h7 _x35 t _x41
  have h10 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h9)
  have h11 : ¬ p false 5 6 := fun t => c668 h _x3 _x2 _x15 t h10 h3
  have h12 : ¬ p false 2 5 := fun t => c686 h _x6 _x3 h3 h10 t _x15
  have h13 : ¬ p true 3 5 := fun t => c3715 h t h8 h7 _x30 h0 _x29 _x41 _x42 _x15 _x35 h1 _x6 _x5
  have h14 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h13)
  have h15 : ¬ p false 2 4 := fun t => c736 h _x6 _x5 h14 h3 t _x15
  have h16 : ¬ p false 4 6 := fun t => c662 h _x5 _x2 _x15 t h3 h14
  exact c1562 h _x7 h5 h15 h12 _x11 h6 h16 h11
theorem c3717 (_x41 : p true 4 6) (_x35 : p true 2 5) (_x6 : p false 0 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p true 5 6 := Classical.byContradiction (fun t => c3686 h t _x35 _x6 _x5 _x4 _x3 _x2 _x1)
  have h1 : ¬ p true 2 6 := fun t => c3609 h t _x35 _x6 _x5 _x4 _x3 _x2 _x1
  have h2 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h1)
  have h3 : ¬ p false 1 2 := fun t => c3285 h t _x6 _x1 _x5 _x4 _x3 _x2
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h h3 t)
  have h5 : p true 1 3 := Classical.byContradiction (fun t => c3708 h t _x41 _x35 _x6 _x5 _x4 _x3 _x2 _x1)
  have h6 : ¬ p true 3 4 := fun t => c777 h h5 h4 _x35 h0 _x41 t
  have h7 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h6)
  have h8 : ¬ p false 1 3 := fun t => c3712 h t _x41 _x35 _x6 _x5 _x4 _x3 _x2 _x1
  have h9 : ¬ p false 1 6 := fun t => c3713 h t h7 h5 _x41 h0 h2 _x35 _x4 _x3 _x2 _x1
  have h10 : p true 1 6 := Classical.byContradiction (fun t => c11 h h9 t)
  have h11 : p true 1 4 := Classical.byContradiction (fun t => c3716 h t h9 h5 _x41 h0 h2 _x35 h3 _x6 _x5 _x3 _x2 _x1)
  have h12 : ¬ p true 2 3 := fun t => c797 h h11 h5 t _x35 h0 _x41
  have h13 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h12)
  have h14 : ¬ p false 5 6 := fun t => c716 h _x5 _x4 h7 h13 h2 t
  have h15 : ¬ p false 1 4 := fun t => c170 h _x6 _x1 t h7 h13 h2
  have h16 : ¬ p false 4 5 := fun t => c740 h _x6 _x5 t h7 h13 h2
  have h17 : p true 4 5 := Classical.byContradiction (fun t => c19 h h16 t)
  have h18 : ¬ p true 3 6 := fun t => c773 h h5 h4 _x35 h17 _x41 t
  have h19 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h18)
  have h20 : ¬ p false 2 5 := fun t => c720 h _x5 _x4 h7 h19 h2 t
  have h21 : p false 3 5 := Classical.byContradiction (fun t => c1312 h h3 h8 h15 h9 h20 t h16 h14)
  have h22 : ¬ p false 2 4 := fun t => c712 h _x5 _x4 t h2 h19 h21
  have h23 : ¬ p false 1 5 := fun t => c290 h _x6 _x1 t h21 h13 h2
  have h24 : p true 2 4 := Classical.byContradiction (fun t => c13 h h22 t)
  have h25 : p true 1 5 := Classical.byContradiction (fun t => c10 h h23 t)
  have h26 : ¬ p true 3 5 := fun t => c811 h h10 h5 t _x35 h24 _x41
  exact c3711 h h17 h11 h4 h12 h18 h25 h26 h24 h10 h6 _x41 h0 _x35
theorem c3718 (_x26 : ¬ p true 0 5) (_x23 : ¬ p true 0 2) (_x22 : ¬ p true 0 1) (_x31 : p true 1 5) (_x32 : ¬ p true 1 6) (_x39 : ¬ p true 3 6) (_x30 : p true 1 4) (_x33 : p true 2 3) (_x41 : ¬ p true 4 6) (_x36 : ¬ p true 2 6) (_x35 : p true 2 5) : False := by
  have h0 : p true 0 3 := Classical.byContradiction (fun t => c1156 h _x22 _x23 t _x26 _x32 _x36 _x39 _x41)
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c1151 h _x22 _x23 t _x26 _x32 _x36 _x39 _x41)
  exact c121 h h1 h0 _x33 _x35 _x31 _x30
theorem c3719 (_x23 : ¬ p true 0 2) (_x22 : ¬ p true 0 1) (_x31 : p true 1 5) (_x34 : p true 2 4) (_x32 : ¬ p true 1 6) (_x39 : ¬ p true 3 6) (_x30 : p true 1 4) (_x33 : p true 2 3) (_x37 : p true 3 4) (_x41 : ¬ p true 4 6) (_x36 : ¬ p true 2 6) (_x35 : p true 2 5) (_x28 : p true 1 2) : False := by
  have h0 : p true 0 5 := Classical.byContradiction (fun t => c3718 h t _x23 _x22 _x31 _x32 _x39 _x30 _x33 _x41 _x36 _x35)
  have h1 : ¬ p true 0 4 := fun t => c141 h h0 t _x37 _x33 _x28 _x31
  have h2 : ¬ p true 0 3 := fun t => c119 h h0 t _x33 _x34 _x30 _x31
  exact c1161 h _x22 _x23 h2 h1 _x32 _x36 _x39 _x41
theorem c3720 (_x22 : ¬ p true 0 1) (_x38 : p true 3 5) (_x31 : p true 1 5) (_x34 : p true 2 4) (_x32 : ¬ p true 1 6) (_x39 : ¬ p true 3 6) (_x30 : p true 1 4) (_x33 : p true 2 3) (_x37 : p true 3 4) (_x41 : ¬ p true 4 6) (_x36 : ¬ p true 2 6) (_x35 : p true 2 5) (_x28 : p true 1 2) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c3719 h t _x22 _x31 _x34 _x32 _x39 _x30 _x33 _x37 _x41 _x36 _x35 _x28)
  have h1 : ¬ p true 0 4 := fun t => c89 h t h0 _x33 _x38 _x31 _x30
  have h2 : ¬ p true 0 3 := fun t => c101 h t h0 _x35 _x31 _x30 _x37
  have h3 : ¬ p true 0 5 := fun t => c87 h t h0 _x33 _x37 _x30 _x31
  exact c1146 h _x22 h2 h1 h3 _x32 _x36 _x39 _x41
theorem c3721 (_x8 : p false 1 3) (_x41 : ¬ p true 4 6) (_x42 : p true 5 6) (_x36 : ¬ p true 2 6) (_x35 : p true 2 5) (_x28 : p true 1 2) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h2 : ¬ p false 3 4 := fun t => c160 h _x2 _x1 _x8 t h0 h1
  have h3 : ¬ p false 2 3 := fun t => c156 h _x4 _x1 _x8 t h1 h0
  have h4 : ¬ p false 1 4 := fun t => c224 h _x3 _x2 h1 h0 t _x8
  have h5 : p true 3 4 := Classical.byContradiction (fun t => c16 h h2 t)
  have h6 : p true 2 3 := Classical.byContradiction (fun t => c12 h h3 t)
  have h7 : p true 1 4 := Classical.byContradiction (fun t => c9 h h4 t)
  have h8 : ¬ p true 3 6 := fun t => c775 h h7 _x28 _x35 _x42 t h5
  have h9 : ¬ p true 1 6 := fun t => c835 h t h7 h5 h6 _x35 _x42
  have h10 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h8)
  have h11 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h9)
  have h12 : ¬ p false 2 4 := fun t => c162 h _x4 _x1 _x8 h10 h1 t
  have h13 : ¬ p false 1 5 := fun t => c342 h _x5 _x2 h1 h10 _x8 t
  have h14 : ¬ p false 4 5 := fun t => c510 h _x5 _x1 _x8 h10 h0 t
  have h15 : ¬ p false 3 5 := fun t => c338 h _x5 _x2 h1 h11 _x8 t
  have h16 : p true 2 4 := Classical.byContradiction (fun t => c13 h h12 t)
  have h17 : p true 1 5 := Classical.byContradiction (fun t => c10 h h13 t)
  have h18 : p true 4 5 := Classical.byContradiction (fun t => c19 h h14 t)
  have h19 : p true 3 5 := Classical.byContradiction (fun t => c17 h h15 t)
  have h20 : p true 0 1 := Classical.byContradiction (fun t => c3720 h t h19 h17 h16 h9 h8 h7 h6 h5 _x41 _x36 _x35 _x28)
  have h21 : ¬ p true 0 3 := fun t => c49 h t h20 h7 h16 _x35 h19
  have h22 : ¬ p true 0 5 := fun t => c47 h t h20 h7 h16 h6 h19
  have h23 : ¬ p true 0 4 := fun t => c31 h t h20 _x28 _x35 h19 h5
  have h24 : ¬ p true 0 2 := fun t => c57 h t h20 h7 h18 h19 h6
  exact c1141 h h24 h21 h23 h22 h9 _x36 h8 _x41
theorem c3722 (_x26 : ¬ p true 0 5) (_x23 : ¬ p true 0 2) (_x22 : ¬ p true 0 1) (_x39 : ¬ p true 3 6) (_x34 : p true 2 4) (_x31 : p true 1 5) (_x37 : p true 3 4) (_x32 : ¬ p true 1 6) (_x29 : p true 1 3) (_x41 : ¬ p true 4 6) (_x36 : ¬ p true 2 6) (_x35 : p true 2 5) : False := by
  have h0 : p true 0 3 := Classical.byContradiction (fun t => c3167 h _x22 _x26 t _x32 _x39 _x37 _x31 _x36 _x41 _x35 _x29)
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c1151 h _x22 _x23 t _x26 _x32 _x36 _x39 _x41)
  exact c113 h h1 h0 _x29 _x31 _x35 _x34
theorem c3723 (_x23 : ¬ p true 0 2) (_x22 : ¬ p true 0 1) (_x39 : ¬ p true 3 6) (_x34 : p true 2 4) (_x31 : p true 1 5) (_x37 : p true 3 4) (_x40 : p true 4 5) (_x33 : p true 2 3) (_x32 : ¬ p true 1 6) (_x29 : p true 1 3) (_x41 : ¬ p true 4 6) (_x36 : ¬ p true 2 6) (_x35 : p true 2 5) (_x28 : p true 1 2) : False := by
  have h0 : p true 0 5 := Classical.byContradiction (fun t => c3722 h t _x23 _x22 _x39 _x34 _x31 _x37 _x32 _x29 _x41 _x36 _x35)
  have h1 : ¬ p true 0 4 := fun t => c141 h h0 t _x37 _x33 _x28 _x31
  have h2 : ¬ p true 0 3 := fun t => c107 h h0 t _x29 _x28 _x34 _x40
  exact c1161 h _x22 _x23 h2 h1 _x32 _x36 _x39 _x41
theorem c3724 (_x22 : ¬ p true 0 1) (_x39 : ¬ p true 3 6) (_x28 : p true 1 2) (_x34 : p true 2 4) (_x31 : p true 1 5) (_x37 : p true 3 4) (_x40 : p true 4 5) (_x33 : p true 2 3) (_x32 : ¬ p true 1 6) (_x29 : p true 1 3) (_x41 : ¬ p true 4 6) (_x36 : ¬ p true 2 6) (_x35 : p true 2 5) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c3723 h t _x22 _x39 _x34 _x31 _x37 _x40 _x33 _x32 _x29 _x41 _x36 _x35 _x28)
  have h1 : ¬ p true 0 4 := fun t => c85 h t h0 _x33 _x29 _x31 _x40
  have h2 : ¬ p true 0 3 := fun t => c97 h t h0 _x34 _x40 _x31 _x29
  have h3 : ¬ p true 0 5 := fun t => c95 h t h0 _x34 _x37 _x29 _x31
  exact c1146 h _x22 h2 h1 h3 _x32 _x36 _x39 _x41
theorem c3725 (_x34 : p true 2 4) (_x31 : p true 1 5) (_x37 : p true 3 4) (_x40 : p true 4 5) (_x33 : p true 2 3) (_x9 : p false 1 4) (_x32 : ¬ p true 1 6) (_x29 : p true 1 3) (_x41 : ¬ p true 4 6) (_x42 : p true 5 6) (_x36 : ¬ p true 2 6) (_x35 : p true 2 5) (_x28 : p true 1 2) (_x5 : p false 0 5) (_x1 : p false 0 1) : False := by
  have h0 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h1 : ¬ p true 3 6 := fun t => c761 h _x29 _x28 _x34 _x40 _x42 t
  have h2 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h1)
  have h3 : ¬ p false 3 5 := fun t => c522 h _x5 _x1 _x9 h0 h2 t
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c17 h h3 t)
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c3724 h t h1 _x28 _x34 _x31 _x37 _x40 _x33 _x32 _x29 _x41 _x36 _x35)
  have h6 : ¬ p true 0 3 := fun t => c67 h t h5 _x31 _x40 _x34 _x33
  have h7 : ¬ p true 0 4 := fun t => c43 h t h5 _x29 h4 _x35 _x34
  have h8 : ¬ p true 0 5 := fun t => c23 h t h5 _x28 _x33 _x37 _x40
  have h9 : ¬ p true 0 2 := fun t => c45 h t h5 _x29 h4 _x40 _x34
  exact c1141 h h9 h6 h7 h8 _x32 _x36 h1 _x41
theorem c3726 (_x9 : p false 1 4) (_x32 : ¬ p true 1 6) (_x41 : ¬ p true 4 6) (_x42 : p true 5 6) (_x36 : ¬ p true 2 6) (_x35 : p true 2 5) (_x28 : p true 1 2) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h1 : ¬ p false 1 3 := fun t => c3721 h t _x41 _x42 _x36 _x35 _x28 _x5 _x4 _x3 _x2 _x1
  have h2 : p true 1 3 := Classical.byContradiction (fun t => c8 h h1 t)
  have h3 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h4 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h5 : ¬ p false 2 5 := fun t => c472 h _x5 _x4 _x9 h0 h4 t
  have h6 : ¬ p false 2 3 := fun t => c240 h _x4 _x3 t h4 h0 _x9
  have h7 : ¬ p false 4 5 := fun t => c458 h _x5 _x2 h4 h0 _x9 t
  have h8 : ¬ p false 3 4 := fun t => c220 h _x3 _x2 h4 h0 _x9 t
  have h9 : ¬ p false 1 5 := fun t => c462 h _x5 _x2 h4 h3 _x9 t
  have h10 : p true 2 3 := Classical.byContradiction (fun t => c12 h h6 t)
  have h11 : p true 4 5 := Classical.byContradiction (fun t => c19 h h7 t)
  have h12 : p true 3 4 := Classical.byContradiction (fun t => c16 h h8 t)
  have h13 : p true 1 5 := Classical.byContradiction (fun t => c10 h h9 t)
  have h14 : ¬ p true 2 4 := fun t => c3725 h t h13 h12 h11 h10 _x9 _x32 h2 _x41 _x42 _x36 _x35 _x28 _x5 _x1
  have h15 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h14)
  have h16 : ¬ p false 5 6 := fun t => c444 h _x5 _x2 h15 _x9 h0 t
  have h17 : ¬ p false 3 6 := fun t => c212 h _x3 _x2 h15 _x9 h0 t
  exact c1662 h h1 h6 h8 h17 h9 h5 h7 h16
end A5.SevenCert
