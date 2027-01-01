import A5Gap4S02
namespace A5.Gap4
variable {p : P} (h : Bad p)
include h
theorem c575 (_x9 : p 1 2) (_x11 : ¬ p 1 4) (_x7 : ¬ p 1 0) (_x12 : p 1 5) (_x23 : p 3 4) : False := by
  have h0 : p 2 0 := Classical.byContradiction (fun t => c562 h t _x12 _x23)
  have h1 : ¬ p 3 5 := fun t => c428 h _x23 t
  have h2 : p 2 5 := Classical.byContradiction (fun t => c572 h t _x7 h0 _x12 h1)
  have h3 : ¬ p 2 3 := fun t => c49 h h0 t h2
  have h4 : ¬ p 2 2 := fun t => c47 h h0 t h2
  have h5 : ¬ p 2 4 := fun t => c50 h h0 t h2
  have h6 : ¬ p 2 1 := fun t => c566 h t h0 _x12 h1
  have h7 : ¬ p 1 1 := fun t => c33 h t _x9 _x12
  have h8 : ¬ p 1 3 := fun t => c38 h _x9 t _x12
  have h9 : p 0 1 := Classical.byContradiction (fun t => c573 h t h8 h7 _x11 h3 h4 h5 h6 _x23)
  have h10 : p 0 3 := Classical.byContradiction (fun t => c574 h t h8 h7 h3 h4 _x7 h6 _x23)
  have h11 : ¬ p 0 0 := fun t => c2 h t h9 h10
  have h12 : p 3 3 := Classical.byContradiction (fun t => c82 h h11 _x7 h7 h6 h3 t)
  have h13 : p 3 2 := Classical.byContradiction (fun t => c94 h h11 _x7 _x11 h5 h4 t)
  exact c77 h h13 h12 _x23
theorem c576 (_x1 : ¬ p 0 0) (_x11 : ¬ p 1 4) (_x15 : ¬ p 2 2) (_x17 : ¬ p 2 4) (_x7 : ¬ p 1 0) (_x14 : ¬ p 2 1) (_x23 : p 3 4) : False := by
  have h0 : p 3 2 := Classical.byContradiction (fun t => c94 h _x1 _x7 _x11 _x17 _x15 t)
  have h1 : p 3 1 := Classical.byContradiction (fun t => c93 h _x1 _x7 _x11 _x17 _x14 t)
  exact c72 h h1 h0 _x23
theorem c577 (_x21 : p 3 2) (_x9 : ¬ p 1 2) (_x11 : ¬ p 1 4) (_x15 : ¬ p 2 2) (_x17 : ¬ p 2 4) (_x7 : ¬ p 1 0) (_x14 : ¬ p 2 1) (_x23 : p 3 4) : False := by
  have h0 : ¬ p 3 0 := fun t => c66 h t _x21 _x23
  have h1 : ¬ p 3 1 := fun t => c72 h t _x21 _x23
  have h2 : p 0 1 := Classical.byContradiction (fun t => c233 h t _x14 _x17 _x11 _x7 h0)
  have h3 : p 0 4 := Classical.byContradiction (fun t => c289 h t _x17 _x15 _x9 _x7 h0)
  exact c337 h h3 h2 _x11 _x14 _x15 _x17 h1
theorem c578 (_x11 : ¬ p 1 4) (_x7 : ¬ p 1 0) (_x12 : p 1 5) (_x23 : p 3 4) : False := by
  have h0 : p 2 0 := Classical.byContradiction (fun t => c562 h t _x12 _x23)
  have h1 : ¬ p 3 5 := fun t => c428 h _x23 t
  have h2 : p 2 5 := Classical.byContradiction (fun t => c572 h t _x7 h0 _x12 h1)
  have h3 : ¬ p 2 3 := fun t => c49 h h0 t h2
  have h4 : ¬ p 2 2 := fun t => c47 h h0 t h2
  have h5 : ¬ p 2 4 := fun t => c50 h h0 t h2
  have h6 : ¬ p 2 1 := fun t => c566 h t h0 _x12 h1
  have h7 : ¬ p 1 2 := fun t => c575 h t _x11 _x7 _x12 _x23
  have h8 : p 0 0 := Classical.byContradiction (fun t => c576 h t _x11 h4 h5 _x7 h6 _x23)
  have h9 : ¬ p 3 2 := fun t => c577 h t h7 _x11 h4 h5 _x7 h6 _x23
  have h10 : p 0 1 := Classical.byContradiction (fun t => c234 h t h6 h5 _x11 h7 h9)
  have h11 : p 0 3 := Classical.byContradiction (fun t => c275 h t h3 h5 _x11 h7 h9)
  exact c2 h h8 h10 h11
theorem c579 (_x7 : ¬ p 1 0) (_x12 : p 1 5) (_x23 : p 3 4) : False := by
  have h0 : ¬ p 3 5 := fun t => c428 h _x23 t
  have h1 : p 2 0 := Classical.byContradiction (fun t => c562 h t _x12 _x23)
  have h2 : ¬ p 2 1 := fun t => c566 h t h1 _x12 h0
  have h3 : p 2 5 := Classical.byContradiction (fun t => c572 h t _x7 h1 _x12 h0)
  have h4 : ¬ p 2 4 := fun t => c50 h h1 t h3
  have h5 : ¬ p 2 2 := fun t => c47 h h1 t h3
  have h6 : ¬ p 2 3 := fun t => c49 h h1 t h3
  have h7 : p 1 4 := Classical.byContradiction (fun t => c578 h t _x7 _x12 _x23)
  have h8 : ¬ p 1 2 := fun t => c39 h t h7 _x12
  have h9 : ¬ p 1 1 := fun t => c36 h t h7 _x12
  have h10 : ¬ p 1 3 := fun t => c40 h t h7 _x12
  have h11 : p 0 1 := Classical.byContradiction (fun t => c468 h h10 h8 t _x7 h4 h6 h2 h9)
  have h12 : p 0 3 := Classical.byContradiction (fun t => c574 h t h10 h9 h6 h5 _x7 h2 _x23)
  have h13 : p 3 3 := Classical.byContradiction (fun t => c465 h t h11 h10 h8 h4 h6 h2 h9)
  have h14 : ¬ p 0 0 := fun t => c2 h t h11 h12
  have h15 : ¬ p 3 2 := fun t => c77 h t h13 _x23
  exact c90 h h14 _x7 h10 h6 h5 h15
theorem c580 (_x21 : ¬ p 3 2) (_x15 : ¬ p 2 2) (_x10 : ¬ p 1 3) (_x8 : ¬ p 1 1) (_x11 : ¬ p 1 4) (_x9 : ¬ p 1 2) (_x14 : ¬ p 2 1) (_x13 : p 2 0) (_x24 : ¬ p 3 5) : False := by
  have h0 : p 0 3 := Classical.byContradiction (fun t => c146 h t _x10 _x8 _x14 _x15 _x21)
  have h1 : p 0 4 := Classical.byContradiction (fun t => c166 h t _x11 _x8 _x14 _x15 _x21)
  have h2 : ¬ p 0 2 := fun t => c17 h t h0 h1
  have h3 : ¬ p 0 1 := fun t => c14 h t h0 h1
  have h4 : p 2 5 := Classical.byContradiction (fun t => c128 h h2 _x9 _x8 _x14 t _x24)
  have h5 : p 2 4 := Classical.byContradiction (fun t => c234 h h3 _x14 t _x11 _x9 _x21)
  exact c50 h _x13 h5 h4
theorem c581 (_x15 : ¬ p 2 2) (_x12 : p 1 5) (_x23 : p 3 4) : False := by
  have h0 : p 1 0 := Classical.byContradiction (fun t => c579 h t _x12 _x23)
  have h1 : ¬ p 1 3 := fun t => c29 h h0 t _x12
  have h2 : ¬ p 1 1 := fun t => c24 h h0 t _x12
  have h3 : ¬ p 1 4 := fun t => c30 h h0 t _x12
  have h4 : ¬ p 1 2 := fun t => c27 h h0 t _x12
  have h5 : ¬ p 3 5 := fun t => c428 h _x23 t
  have h6 : p 2 0 := Classical.byContradiction (fun t => c562 h t _x12 _x23)
  have h7 : ¬ p 2 1 := fun t => c566 h t h6 _x12 h5
  have h8 : p 3 2 := Classical.byContradiction (fun t => c580 h t _x15 h1 h2 h3 h4 h7 h6 h5)
  have h9 : ¬ p 3 1 := fun t => c72 h t h8 _x23
  have h10 : ¬ p 3 3 := fun t => c77 h h8 t _x23
  have h11 : p 0 4 := Classical.byContradiction (fun t => c170 h t h3 h4 _x15 h7 h9)
  have h12 : p 0 3 := Classical.byContradiction (fun t => c150 h t h1 h4 _x15 h7 h9)
  have h13 : p 0 1 := Classical.byContradiction (fun t => c226 h t h7 _x15 h4 h1 h10)
  exact c14 h h13 h12 h11
theorem c582 (_x12 : p 1 5) (_x23 : p 3 4) : False := by
  have h0 : ¬ p 3 5 := fun t => c428 h _x23 t
  have h1 : p 2 0 := Classical.byContradiction (fun t => c562 h t _x12 _x23)
  have h2 : ¬ p 2 1 := fun t => c566 h t h1 _x12 h0
  have h3 : p 1 0 := Classical.byContradiction (fun t => c579 h t _x12 _x23)
  have h4 : ¬ p 1 2 := fun t => c27 h h3 t _x12
  have h5 : ¬ p 1 4 := fun t => c30 h h3 t _x12
  have h6 : ¬ p 1 1 := fun t => c24 h h3 t _x12
  have h7 : ¬ p 1 3 := fun t => c29 h h3 t _x12
  have h8 : p 2 2 := Classical.byContradiction (fun t => c581 h t _x12 _x23)
  have h9 : ¬ p 2 3 := fun t => c45 h h1 h8 t
  have h10 : ¬ p 2 4 := fun t => c46 h h1 h8 t
  have h11 : ¬ p 2 5 := fun t => c47 h h1 h8 t
  have h12 : p 3 2 := Classical.byContradiction (fun t => c450 h h4 h5 h10 h9 h2 h6 t)
  have h13 : p 3 1 := Classical.byContradiction (fun t => c560 h h10 t h11 h7 h6 h5 h4 h0)
  exact c72 h h13 h12 _x23
theorem c583 (_x17 : p 2 4) (_x21 : p 3 2) (_x15 : p 2 2) (_x14 : ¬ p 2 1) (_x23 : p 3 4) : False := by
  have h0 : ¬ p 3 3 := fun t => c77 h _x21 t _x23
  have h1 : ¬ p 3 0 := fun t => c66 h t _x21 _x23
  have h2 : ¬ p 1 5 := fun t => c582 h t _x23
  have h3 : ¬ p 0 1 := fun t => c509 h h2 _x23 t
  have h4 : ¬ p 2 5 := fun t => c59 h _x15 _x17 t
  have h5 : ¬ p 2 0 := fun t => c46 h t _x15 _x17
  have h6 : p 1 1 := Classical.byContradiction (fun t => c117 h h3 t h2 h4 h5 h1)
  have h7 : p 1 0 := Classical.byContradiction (fun t => c237 h h3 _x14 h4 h2 t h1)
  have h8 : p 1 3 := Classical.byContradiction (fun t => c239 h h3 _x14 h4 h2 t h0)
  exact c22 h h7 h6 h8
theorem c584 (_x13 : ¬ p 2 0) (_x11 : p 1 4) (_x19 : ¬ p 3 0) (_x14 : ¬ p 2 1) (_x23 : p 3 4) : False := by
  have h0 : ¬ p 1 5 := fun t => c582 h t _x23
  have h1 : ¬ p 0 1 := fun t => c509 h h0 _x23 t
  have h2 : ¬ p 3 5 := fun t => c428 h _x23 t
  have h3 : p 1 0 := Classical.byContradiction (fun t => c224 h h1 _x14 _x13 t h0 h2)
  have h4 : ¬ p 1 1 := fun t => c23 h h3 t _x11
  have h5 : ¬ p 1 3 := fun t => c28 h h3 t _x11
  have h6 : ¬ p 1 2 := fun t => c26 h h3 t _x11
  have h7 : p 0 0 := Classical.byContradiction (fun t => c204 h t _x13 _x14 h4 h0 h2)
  have h8 : p 0 3 := Classical.byContradiction (fun t => c145 h t h5 h4 _x14 _x13 _x19)
  have h9 : p 0 2 := Classical.byContradiction (fun t => c125 h t h6 h4 _x14 _x13 _x19)
  exact c5 h h7 h9 h8
theorem c585 (_x21 : p 3 2) (_x15 : p 2 2) (_x14 : ¬ p 2 1) (_x23 : p 3 4) : False := by
  have h0 : ¬ p 1 5 := fun t => c582 h t _x23
  have h1 : ¬ p 0 1 := fun t => c509 h h0 _x23 t
  have h2 : ¬ p 3 5 := fun t => c428 h _x23 t
  have h3 : ¬ p 3 0 := fun t => c66 h t _x21 _x23
  have h4 : ¬ p 2 4 := fun t => c583 h t _x21 _x15 _x14 _x23
  have h5 : p 1 4 := Classical.byContradiction (fun t => c236 h h1 _x14 h4 t h0 h2)
  have h6 : p 2 0 := Classical.byContradiction (fun t => c584 h t h5 h3 _x14 _x23)
  have h7 : ¬ p 2 3 := fun t => c45 h h6 _x15 t
  have h8 : ¬ p 2 5 := fun t => c47 h h6 _x15 t
  have h9 : p 1 3 := Classical.byContradiction (fun t => c232 h h1 _x14 h7 t h0 h2)
  have h10 : p 1 0 := Classical.byContradiction (fun t => c237 h h1 _x14 h8 h0 t h3)
  exact c28 h h10 h9 h5
theorem c586 (_x13 : p 2 0) (_x11 : p 1 4) (_x15 : p 2 2) (_x14 : ¬ p 2 1) (_x23 : p 3 4) : False := by
  have h0 : ¬ p 3 2 := fun t => c585 h t _x15 _x14 _x23
  have h1 : ¬ p 1 5 := fun t => c582 h t _x23
  have h2 : ¬ p 0 1 := fun t => c509 h h1 _x23 t
  have h3 : ¬ p 3 5 := fun t => c428 h _x23 t
  have h4 : ¬ p 2 3 := fun t => c45 h _x13 _x15 t
  have h5 : ¬ p 2 5 := fun t => c47 h _x13 _x15 t
  have h6 : p 1 3 := Classical.byContradiction (fun t => c232 h h2 _x14 h4 t h1 h3)
  have h7 : p 1 2 := Classical.byContradiction (fun t => c238 h h2 _x14 h5 h1 t h0)
  exact c37 h h7 h6 _x11
theorem c587 (_x11 : p 1 4) (_x15 : p 2 2) (_x14 : ¬ p 2 1) (_x23 : p 3 4) : False := by
  have h0 : ¬ p 3 2 := fun t => c585 h t _x15 _x14 _x23
  have h1 : ¬ p 1 5 := fun t => c582 h t _x23
  have h2 : ¬ p 0 1 := fun t => c509 h h1 _x23 t
  have h3 : ¬ p 3 5 := fun t => c428 h _x23 t
  have h4 : ¬ p 2 0 := fun t => c586 h t _x11 _x15 _x14 _x23
  have h5 : p 1 0 := Classical.byContradiction (fun t => c224 h h2 _x14 h4 t h1 h3)
  have h6 : p 3 0 := Classical.byContradiction (fun t => c584 h h4 _x11 t _x14 _x23)
  have h7 : ¬ p 1 1 := fun t => c23 h h5 t _x11
  have h8 : ¬ p 1 3 := fun t => c28 h h5 t _x11
  have h9 : ¬ p 3 3 := fun t => c68 h h6 t _x23
  have h10 : ¬ p 2 5 := fun t => c456 h _x15 h7 h5 t h4 h0
  exact c239 h h2 _x14 h10 h1 h8 h9
theorem c588 (_x15 : p 2 2) (_x14 : ¬ p 2 1) (_x23 : p 3 4) : False := by
  have h0 : ¬ p 1 5 := fun t => c582 h t _x23
  have h1 : ¬ p 0 1 := fun t => c509 h h0 _x23 t
  have h2 : ¬ p 3 5 := fun t => c428 h _x23 t
  have h3 : ¬ p 3 2 := fun t => c585 h t _x15 _x14 _x23
  have h4 : ¬ p 1 4 := fun t => c587 h t _x15 _x14 _x23
  have h5 : p 2 4 := Classical.byContradiction (fun t => c236 h h1 _x14 t h4 h0 h2)
  have h6 : ¬ p 2 5 := fun t => c59 h _x15 h5 t
  have h7 : ¬ p 2 0 := fun t => c46 h t _x15 h5
  have h8 : ¬ p 2 3 := fun t => c57 h _x15 t h5
  have h9 : p 1 2 := Classical.byContradiction (fun t => c238 h h1 _x14 h6 h0 t h3)
  have h10 : p 1 0 := Classical.byContradiction (fun t => c224 h h1 _x14 h7 t h0 h2)
  have h11 : p 1 3 := Classical.byContradiction (fun t => c232 h h1 _x14 h8 t h0 h2)
  exact c25 h h10 h9 h11
theorem c589 (_x7 : p 1 0) (_x17 : p 2 4) (_x21 : ¬ p 3 2) (_x14 : ¬ p 2 1) (_x23 : p 3 4) : False := by
  have h0 : ¬ p 1 5 := fun t => c582 h t _x23
  have h1 : ¬ p 0 1 := fun t => c509 h h0 _x23 t
  have h2 : ¬ p 3 5 := fun t => c428 h _x23 t
  have h3 : ¬ p 2 2 := fun t => c588 h t _x14 _x23
  have h4 : p 1 2 := Classical.byContradiction (fun t => c228 h h1 _x14 h3 t h0 h2)
  have h5 : ¬ p 1 3 := fun t => c25 h _x7 h4 t
  have h6 : ¬ p 1 1 := fun t => c21 h _x7 t h4
  have h7 : p 2 3 := Classical.byContradiction (fun t => c232 h h1 _x14 t h5 h0 h2)
  have h8 : p 2 5 := Classical.byContradiction (fun t => c118 h h1 h6 h0 t h3 _x21)
  exact c60 h h7 _x17 h8
theorem c590 (_x17 : p 2 4) (_x21 : ¬ p 3 2) (_x14 : ¬ p 2 1) (_x23 : p 3 4) : False := by
  have h0 : ¬ p 1 5 := fun t => c582 h t _x23
  have h1 : ¬ p 0 1 := fun t => c509 h h0 _x23 t
  have h2 : ¬ p 3 5 := fun t => c428 h _x23 t
  have h3 : ¬ p 2 2 := fun t => c588 h t _x14 _x23
  have h4 : p 1 2 := Classical.byContradiction (fun t => c228 h h1 _x14 h3 t h0 h2)
  have h5 : ¬ p 1 0 := fun t => c589 h t _x17 _x21 _x14 _x23
  have h6 : p 2 0 := Classical.byContradiction (fun t => c224 h h1 _x14 t h5 h0 h2)
  have h7 : ¬ p 2 5 := fun t => c50 h h6 _x17 t
  have h8 : ¬ p 2 3 := fun t => c48 h h6 t _x17
  have h9 : p 1 1 := Classical.byContradiction (fun t => c118 h h1 t h0 h7 h3 _x21)
  have h10 : p 1 3 := Classical.byContradiction (fun t => c232 h h1 _x14 h8 t h0 h2)
  exact c31 h h9 h4 h10
theorem c591 (_x21 : ¬ p 3 2) (_x14 : ¬ p 2 1) (_x23 : p 3 4) : False := by
  have h0 : ¬ p 1 5 := fun t => c582 h t _x23
  have h1 : ¬ p 0 1 := fun t => c509 h h0 _x23 t
  have h2 : ¬ p 3 5 := fun t => c428 h _x23 t
  have h3 : ¬ p 2 2 := fun t => c588 h t _x14 _x23
  have h4 : p 1 2 := Classical.byContradiction (fun t => c228 h h1 _x14 h3 t h0 h2)
  have h5 : ¬ p 2 4 := fun t => c590 h t _x21 _x14 _x23
  have h6 : p 1 4 := Classical.byContradiction (fun t => c236 h h1 _x14 h5 t h0 h2)
  have h7 : ¬ p 1 1 := fun t => c32 h t h4 h6
  have h8 : ¬ p 1 0 := fun t => c26 h t h4 h6
  have h9 : ¬ p 1 3 := fun t => c37 h h4 t h6
  have h10 : p 0 2 := Classical.byContradiction (fun t => c248 h t h3 _x14 h7 h0 h2)
  have h11 : p 0 0 := Classical.byContradiction (fun t => c81 h t h8 h7 _x14 h3 _x21)
  have h12 : p 0 3 := Classical.byContradiction (fun t => c146 h t h9 h7 _x14 h3 _x21)
  exact c5 h h11 h10 h12
theorem c592 (_x11 : p 1 4) (_x14 : ¬ p 2 1) (_x23 : p 3 4) : False := by
  have h0 : p 3 2 := Classical.byContradiction (fun t => c591 h t _x14 _x23)
  have h1 : ¬ p 3 0 := fun t => c66 h t h0 _x23
  have h2 : ¬ p 1 5 := fun t => c582 h t _x23
  have h3 : ¬ p 0 1 := fun t => c509 h h2 _x23 t
  have h4 : ¬ p 3 5 := fun t => c428 h _x23 t
  have h5 : ¬ p 2 2 := fun t => c588 h t _x14 _x23
  have h6 : p 1 2 := Classical.byContradiction (fun t => c228 h h3 _x14 h5 t h2 h4)
  have h7 : ¬ p 1 0 := fun t => c26 h t h6 _x11
  have h8 : ¬ p 1 3 := fun t => c37 h h6 t _x11
  have h9 : p 2 0 := Classical.byContradiction (fun t => c584 h t _x11 h1 _x14 _x23)
  have h10 : p 2 5 := Classical.byContradiction (fun t => c237 h h3 _x14 t h2 h7 h1)
  have h11 : p 2 3 := Classical.byContradiction (fun t => c232 h h3 _x14 t h8 h2 h4)
  exact c49 h h9 h11 h10
theorem c593 (_x10 : ¬ p 1 3) (_x14 : ¬ p 2 1) (_x23 : p 3 4) : False := by
  have h0 : ¬ p 1 5 := fun t => c582 h t _x23
  have h1 : ¬ p 3 5 := fun t => c428 h _x23 t
  have h2 : ¬ p 0 1 := fun t => c509 h h0 _x23 t
  have h3 : ¬ p 1 4 := fun t => c592 h t _x14 _x23
  have h4 : p 2 4 := Classical.byContradiction (fun t => c236 h h2 _x14 t h3 h0 h1)
  have h5 : p 3 2 := Classical.byContradiction (fun t => c591 h t _x14 _x23)
  have h6 : ¬ p 3 3 := fun t => c77 h h5 t _x23
  have h7 : p 2 3 := Classical.byContradiction (fun t => c232 h h2 _x14 t _x10 h0 h1)
  have h8 : p 2 5 := Classical.byContradiction (fun t => c239 h h2 _x14 t h0 _x10 h6)
  exact c60 h h7 h4 h8
theorem c594 (_x14 : ¬ p 2 1) (_x23 : p 3 4) : False := by
  have h0 : ¬ p 1 5 := fun t => c582 h t _x23
  have h1 : ¬ p 0 1 := fun t => c509 h h0 _x23 t
  have h2 : ¬ p 3 5 := fun t => c428 h _x23 t
  have h3 : ¬ p 2 2 := fun t => c588 h t _x14 _x23
  have h4 : p 1 2 := Classical.byContradiction (fun t => c228 h h1 _x14 h3 t h0 h2)
  have h5 : p 3 2 := Classical.byContradiction (fun t => c591 h t _x14 _x23)
  have h6 : ¬ p 3 0 := fun t => c66 h t h5 _x23
  have h7 : ¬ p 1 4 := fun t => c592 h t _x14 _x23
  have h8 : p 2 4 := Classical.byContradiction (fun t => c236 h h1 _x14 t h7 h0 h2)
  have h9 : p 1 3 := Classical.byContradiction (fun t => c593 h t _x14 _x23)
  have h10 : ¬ p 1 0 := fun t => c25 h t h4 h9
  have h11 : p 2 0 := Classical.byContradiction (fun t => c224 h h1 _x14 t h10 h0 h2)
  have h12 : p 2 5 := Classical.byContradiction (fun t => c237 h h1 _x14 t h0 h10 h6)
  exact c50 h h11 h8 h12
theorem c595 (_x11 : ¬ p 1 4) (_x18 : p 2 5) (_x23 : p 3 4) : False := by
  have h0 : p 2 1 := Classical.byContradiction (fun t => c594 h t _x23)
  have h1 : ¬ p 2 0 := fun t => c44 h t h0 _x18
  have h2 : ¬ p 2 2 := fun t => c53 h h0 t _x18
  have h3 : ¬ p 2 4 := fun t => c56 h h0 t _x18
  have h4 : ¬ p 2 3 := fun t => c55 h h0 t _x18
  have h5 : ¬ p 1 5 := fun t => c582 h t _x23
  have h6 : ¬ p 3 5 := fun t => c428 h _x23 t
  have h7 : p 0 3 := Classical.byContradiction (fun t => c276 h t h4 h3 _x11 h5 h6)
  have h8 : p 0 0 := Classical.byContradiction (fun t => c216 h t h1 h3 _x11 h5 h6)
  have h9 : p 0 2 := Classical.byContradiction (fun t => c256 h t h2 h3 _x11 h5 h6)
  exact c5 h h8 h9 h7
theorem c596 (_x18 : p 2 5) (_x10 : p 1 3) (_x23 : p 3 4) : False := by
  have h0 : p 2 1 := Classical.byContradiction (fun t => c594 h t _x23)
  have h1 : ¬ p 1 5 := fun t => c582 h t _x23
  have h2 : ¬ p 3 5 := fun t => c428 h _x23 t
  have h3 : ¬ p 2 3 := fun t => c55 h h0 t _x18
  have h4 : ¬ p 2 4 := fun t => c56 h h0 t _x18
  have h5 : ¬ p 2 2 := fun t => c53 h h0 t _x18
  have h6 : ¬ p 2 0 := fun t => c44 h t h0 _x18
  have h7 : p 1 4 := Classical.byContradiction (fun t => c595 h t _x18 _x23)
  have h8 : ¬ p 1 2 := fun t => c37 h t _x10 h7
  have h9 : ¬ p 1 0 := fun t => c28 h t _x10 h7
  have h10 : p 0 3 := Classical.byContradiction (fun t => c272 h t h3 h5 h8 h1 h2)
  have h11 : p 0 4 := Classical.byContradiction (fun t => c292 h t h4 h5 h8 h1 h2)
  have h12 : p 0 2 := Classical.byContradiction (fun t => c244 h t h5 h6 h9 h1 h2)
  exact c17 h h12 h10 h11
theorem c597 (_x11 : p 1 4) (_x10 : p 1 3) (_x23 : p 3 4) : False := by
  have h0 : ¬ p 2 5 := fun t => c596 h t _x10 _x23
  have h1 : p 2 1 := Classical.byContradiction (fun t => c594 h t _x23)
  have h2 : ¬ p 1 5 := fun t => c582 h t _x23
  have h3 : ¬ p 0 1 := fun t => c509 h h2 _x23 t
  have h4 : ¬ p 3 5 := fun t => c428 h _x23 t
  have h5 : ¬ p 1 2 := fun t => c37 h t _x10 _x11
  have h6 : ¬ p 1 0 := fun t => c28 h t _x10 _x11
  have h7 : ¬ p 1 1 := fun t => c34 h t _x10 _x11
  have h8 : p 2 2 := Classical.byContradiction (fun t => c108 h h3 h7 h5 t h0 h4)
  have h9 : p 2 0 := Classical.byContradiction (fun t => c104 h h3 h7 h6 t h0 h4)
  exact c41 h h9 h1 h8
theorem c598 (_x17 : ¬ p 2 4) (_x10 : p 1 3) (_x23 : p 3 4) : False := by
  have h0 : ¬ p 1 4 := fun t => c597 h t _x10 _x23
  have h1 : ¬ p 2 5 := fun t => c596 h t _x10 _x23
  have h2 : p 2 1 := Classical.byContradiction (fun t => c594 h t _x23)
  have h3 : ¬ p 1 5 := fun t => c582 h t _x23
  have h4 : ¬ p 0 1 := fun t => c509 h h3 _x23 t
  have h5 : ¬ p 3 5 := fun t => c428 h _x23 t
  have h6 : p 1 1 := Classical.byContradiction (fun t => c116 h h4 t h0 _x17 h1 h5)
  have h7 : ¬ p 1 2 := fun t => c31 h h6 t _x10
  have h8 : ¬ p 1 0 := fun t => c22 h t h6 _x10
  have h9 : p 0 2 := Classical.byContradiction (fun t => c136 h t h7 h0 _x17 h1 h5)
  have h10 : p 0 0 := Classical.byContradiction (fun t => c96 h t h8 h0 _x17 h1 h5)
  have h11 : p 2 2 := Classical.byContradiction (fun t => c564 h h7 h10 h0 t h1 _x17 h5)
  have h12 : ¬ p 0 3 := fun t => c5 h h10 h9 t
  have h13 : ¬ p 2 0 := fun t => c41 h t h2 h11
  have h14 : ¬ p 2 3 := fun t => c51 h h2 h11 t
  exact c264 h h12 h14 h13 h8 h3 h5
theorem c599 (_x7 : ¬ p 1 0) (_x10 : p 1 3) (_x23 : p 3 4) : False := by
  have h0 : p 2 1 := Classical.byContradiction (fun t => c594 h t _x23)
  have h1 : p 2 4 := Classical.byContradiction (fun t => c598 h t _x10 _x23)
  have h2 : ¬ p 2 0 := fun t => c43 h t h0 h1
  have h3 : ¬ p 2 2 := fun t => c52 h h0 t h1
  have h4 : ¬ p 2 3 := fun t => c54 h h0 t h1
  have h5 : ¬ p 1 4 := fun t => c597 h t _x10 _x23
  have h6 : ¬ p 2 5 := fun t => c596 h t _x10 _x23
  have h7 : ¬ p 1 5 := fun t => c582 h t _x23
  have h8 : ¬ p 3 5 := fun t => c428 h _x23 t
  have h9 : p 0 4 := Classical.byContradiction (fun t => c164 h t h5 _x7 h2 h6 h8)
  have h10 : p 0 2 := Classical.byContradiction (fun t => c244 h t h3 h2 _x7 h7 h8)
  have h11 : p 0 3 := Classical.byContradiction (fun t => c264 h t h4 h2 _x7 h7 h8)
  exact c17 h h10 h11 h9
theorem c600 (_x10 : p 1 3) (_x23 : p 3 4) : False := by
  have h0 : p 2 1 := Classical.byContradiction (fun t => c594 h t _x23)
  have h1 : ¬ p 1 5 := fun t => c582 h t _x23
  have h2 : ¬ p 0 1 := fun t => c509 h h1 _x23 t
  have h3 : ¬ p 3 5 := fun t => c428 h _x23 t
  have h4 : ¬ p 2 5 := fun t => c596 h t _x10 _x23
  have h5 : p 2 4 := Classical.byContradiction (fun t => c598 h t _x10 _x23)
  have h6 : ¬ p 2 2 := fun t => c52 h h0 t h5
  have h7 : p 1 0 := Classical.byContradiction (fun t => c599 h t _x10 _x23)
  have h8 : ¬ p 1 2 := fun t => c25 h h7 t _x10
  have h9 : ¬ p 1 1 := fun t => c22 h h7 t _x10
  exact c108 h h2 h9 h8 h6 h4 h3
theorem c601 (_x9 : ¬ p 1 2) (_x7 : p 1 0) (_x15 : ¬ p 2 2) (_x18 : ¬ p 2 5) (_x23 : p 3 4) : False := by
  have h0 : ¬ p 1 3 := fun t => c600 h t _x23
  have h1 : ¬ p 1 5 := fun t => c582 h t _x23
  have h2 : ¬ p 0 1 := fun t => c509 h h1 _x23 t
  have h3 : ¬ p 3 5 := fun t => c428 h _x23 t
  have h4 : p 1 1 := Classical.byContradiction (fun t => c108 h h2 t _x9 _x15 _x18 h3)
  have h5 : p 0 3 := Classical.byContradiction (fun t => c152 h t h0 _x9 _x15 _x18 h3)
  have h6 : ¬ p 1 4 := fun t => c23 h _x7 h4 t
  have h7 : p 0 4 := Classical.byContradiction (fun t => c172 h t h6 _x9 _x15 _x18 h3)
  have h8 : ¬ p 0 2 := fun t => c17 h t h5 h7
  have h9 : ¬ p 0 0 := fun t => c8 h t h5 h7
  have h10 : p 2 3 := Classical.byContradiction (fun t => c252 h h8 _x15 t h0 h1 h3)
  have h11 : p 2 4 := Classical.byContradiction (fun t => c136 h h8 _x9 h6 t _x18 h3)
  have h12 : p 2 0 := Classical.byContradiction (fun t => c208 h h9 t _x15 _x9 h1 h3)
  exact c48 h h12 h10 h11
theorem c602 (_x7 : p 1 0) (_x15 : ¬ p 2 2) (_x18 : ¬ p 2 5) (_x23 : p 3 4) : False := by
  have h0 : ¬ p 1 3 := fun t => c600 h t _x23
  have h1 : p 2 1 := Classical.byContradiction (fun t => c594 h t _x23)
  have h2 : ¬ p 1 5 := fun t => c582 h t _x23
  have h3 : ¬ p 0 1 := fun t => c509 h h2 _x23 t
  have h4 : ¬ p 3 5 := fun t => c428 h _x23 t
  have h5 : p 1 2 := Classical.byContradiction (fun t => c601 h t _x7 _x15 _x18 _x23)
  have h6 : ¬ p 1 4 := fun t => c26 h _x7 h5 t
  have h7 : ¬ p 1 1 := fun t => c21 h _x7 t h5
  have h8 : p 2 4 := Classical.byContradiction (fun t => c116 h h3 h7 h6 t _x18 h4)
  have h9 : p 2 3 := Classical.byContradiction (fun t => c112 h h3 h7 h0 t _x18 h4)
  exact c54 h h1 h9 h8
theorem c603 (_x8 : ¬ p 1 1) (_x7 : ¬ p 1 0) (_x18 : ¬ p 2 5) (_x23 : p 3 4) : False := by
  have h0 : ¬ p 1 3 := fun t => c600 h t _x23
  have h1 : p 2 1 := Classical.byContradiction (fun t => c594 h t _x23)
  have h2 : ¬ p 1 5 := fun t => c582 h t _x23
  have h3 : ¬ p 0 1 := fun t => c509 h h2 _x23 t
  have h4 : ¬ p 3 5 := fun t => c428 h _x23 t
  have h5 : p 2 3 := Classical.byContradiction (fun t => c112 h h3 _x8 h0 t _x18 h4)
  have h6 : p 2 0 := Classical.byContradiction (fun t => c104 h h3 _x8 _x7 t _x18 h4)
  exact c42 h h6 h1 h5
theorem c604 (_x16 : p 2 3) (_x11 : ¬ p 1 4) (_x15 : ¬ p 2 2) (_x18 : ¬ p 2 5) (_x23 : p 3 4) : False := by
  have h0 : ¬ p 1 0 := fun t => c602 h t _x15 _x18 _x23
  have h1 : ¬ p 1 3 := fun t => c600 h t _x23
  have h2 : p 2 1 := Classical.byContradiction (fun t => c594 h t _x23)
  have h3 : ¬ p 1 5 := fun t => c582 h t _x23
  have h4 : ¬ p 3 5 := fun t => c428 h _x23 t
  have h5 : ¬ p 2 4 := fun t => c54 h h2 _x16 t
  have h6 : ¬ p 2 0 := fun t => c42 h t h2 _x16
  have h7 : p 0 3 := Classical.byContradiction (fun t => c156 h t h1 _x11 h5 _x18 h4)
  have h8 : p 0 2 := Classical.byContradiction (fun t => c256 h t _x15 h5 _x11 h3 h4)
  have h9 : p 0 4 := Classical.byContradiction (fun t => c284 h t h5 h6 h0 h3 h4)
  exact c17 h h8 h7 h9
theorem c605 (_x11 : ¬ p 1 4) (_x15 : ¬ p 2 2) (_x18 : ¬ p 2 5) (_x23 : p 3 4) : False := by
  have h0 : ¬ p 1 0 := fun t => c602 h t _x15 _x18 _x23
  have h1 : ¬ p 1 3 := fun t => c600 h t _x23
  have h2 : ¬ p 1 5 := fun t => c582 h t _x23
  have h3 : ¬ p 3 5 := fun t => c428 h _x23 t
  have h4 : ¬ p 2 3 := fun t => c604 h t _x11 _x15 _x18 _x23
  have h5 : p 0 2 := Classical.byContradiction (fun t => c252 h t _x15 h4 h1 h2 h3)
  have h6 : p 0 4 := Classical.byContradiction (fun t => c176 h t _x11 h1 h4 _x18 h3)
  have h7 : p 0 0 := Classical.byContradiction (fun t => c92 h t h0 h1 h4 _x18 h3)
  exact c6 h h7 h5 h6
theorem c606 (_x15 : ¬ p 2 2) (_x18 : ¬ p 2 5) (_x23 : p 3 4) : False := by
  have h0 : ¬ p 1 3 := fun t => c600 h t _x23
  have h1 : p 2 1 := Classical.byContradiction (fun t => c594 h t _x23)
  have h2 : ¬ p 1 5 := fun t => c582 h t _x23
  have h3 : ¬ p 3 5 := fun t => c428 h _x23 t
  have h4 : ¬ p 1 0 := fun t => c602 h t _x15 _x18 _x23
  have h5 : p 1 1 := Classical.byContradiction (fun t => c603 h t h4 _x18 _x23)
  have h6 : p 1 4 := Classical.byContradiction (fun t => c605 h t _x15 _x18 _x23)
  have h7 : ¬ p 1 2 := fun t => c32 h h5 t h6
  have h8 : p 0 0 := Classical.byContradiction (fun t => c88 h t h4 h7 _x15 _x18 h3)
  have h9 : p 0 3 := Classical.byContradiction (fun t => c152 h t h0 h7 _x15 _x18 h3)
  have h10 : ¬ p 0 4 := fun t => c8 h h8 h9 t
  have h11 : ¬ p 0 2 := fun t => c5 h h8 t h9
  have h12 : p 2 4 := Classical.byContradiction (fun t => c292 h h10 t _x15 h7 h2 h3)
  have h13 : p 2 3 := Classical.byContradiction (fun t => c252 h h11 _x15 t h0 h2 h3)
  exact c54 h h1 h13 h12
theorem c607 (_x18 : ¬ p 2 5) (_x23 : p 3 4) : False := by
  have h0 : ¬ p 1 3 := fun t => c600 h t _x23
  have h1 : p 2 1 := Classical.byContradiction (fun t => c594 h t _x23)
  have h2 : ¬ p 1 5 := fun t => c582 h t _x23
  have h3 : ¬ p 0 1 := fun t => c509 h h2 _x23 t
  have h4 : ¬ p 3 5 := fun t => c428 h _x23 t
  have h5 : p 2 2 := Classical.byContradiction (fun t => c606 h t _x18 _x23)
  have h6 : ¬ p 2 0 := fun t => c41 h t h1 h5
  have h7 : ¬ p 2 3 := fun t => c51 h h1 h5 t
  have h8 : ¬ p 2 4 := fun t => c52 h h1 h5 t
  have h9 : p 0 0 := Classical.byContradiction (fun t => c212 h t h6 h7 h0 h2 h4)
  have h10 : p 1 1 := Classical.byContradiction (fun t => c112 h h3 t h0 h7 _x18 h4)
  have h11 : p 0 4 := Classical.byContradiction (fun t => c296 h t h8 h7 h0 h2 h4)
  have h12 : ¬ p 0 3 := fun t => c8 h h9 t h11
  have h13 : p 1 0 := Classical.byContradiction (fun t => c264 h h12 h7 h6 t h2 h4)
  have h14 : p 1 4 := Classical.byContradiction (fun t => c156 h h12 h0 t h8 _x18 h4)
  exact c23 h h13 h10 h14
theorem c608 (_x23 : p 3 4) : False := by
  have h0 : ¬ p 3 5 := fun t => c428 h _x23 t
  have h1 : ¬ p 1 5 := fun t => c582 h t _x23
  have h2 : p 2 1 := Classical.byContradiction (fun t => c594 h t _x23)
  have h3 : ¬ p 1 3 := fun t => c600 h t _x23
  have h4 : p 2 5 := Classical.byContradiction (fun t => c607 h t _x23)
  have h5 : ¬ p 2 3 := fun t => c55 h h2 t h4
  have h6 : ¬ p 2 4 := fun t => c56 h h2 t h4
  have h7 : ¬ p 2 2 := fun t => c53 h h2 t h4
  have h8 : ¬ p 2 0 := fun t => c44 h t h2 h4
  have h9 : p 0 2 := Classical.byContradiction (fun t => c252 h t h7 h5 h3 h1 h0)
  have h10 : p 0 4 := Classical.byContradiction (fun t => c296 h t h6 h5 h3 h1 h0)
  have h11 : p 0 0 := Classical.byContradiction (fun t => c212 h t h8 h5 h3 h1 h0)
  exact c6 h h11 h9 h10
theorem c609 (_x8 : p 1 1) (_x7 : p 1 0) (_x10 : ¬ p 1 3) (_x15 : ¬ p 2 2) (_x18 : p 2 5) (_x24 : ¬ p 3 5) : False := by
  have h0 : ¬ p 3 4 := fun t => c608 h t
  have h1 : ¬ p 1 5 := fun t => c24 h _x7 _x8 t
  have h2 : ¬ p 0 1 := fun t => c496 h _x8 h1 t _x24
  have h3 : ¬ p 1 4 := fun t => c23 h _x7 _x8 t
  have h4 : ¬ p 1 2 := fun t => c21 h _x7 _x8 t
  have h5 : p 2 1 := Classical.byContradiction (fun t => c228 h h2 t _x15 h4 h1 _x24)
  have h6 : ¬ p 2 3 := fun t => c55 h h5 t _x18
  have h7 : ¬ p 2 4 := fun t => c56 h h5 t _x18
  have h8 : ¬ p 2 0 := fun t => c44 h t h5 _x18
  have h9 : p 0 2 := Classical.byContradiction (fun t => c252 h t _x15 h6 _x10 h1 _x24)
  have h10 : p 0 0 := Classical.byContradiction (fun t => c211 h t h8 h6 _x10 h3 h0)
  have h11 : p 0 4 := Classical.byContradiction (fun t => c296 h t h7 h6 _x10 h1 _x24)
  exact c6 h h10 h9 h11
theorem c610 (_x2 : ¬ p 0 1) (_x11 : ¬ p 1 4) (_x16 : ¬ p 2 3) (_x8 : ¬ p 1 1) (_x10 : ¬ p 1 3) (_x18 : p 2 5) : False := by
  have h0 : ¬ p 3 4 := fun t => c608 h t
  have h1 : p 2 4 := Classical.byContradiction (fun t => c111 h _x2 _x8 _x10 _x16 t h0)
  have h2 : p 2 1 := Classical.byContradiction (fun t => c231 h _x2 t _x16 _x10 _x11 h0)
  exact c56 h h2 h1 _x18
theorem c611 (_x11 : ¬ p 1 4) (_x16 : ¬ p 2 3) (_x8 : ¬ p 1 1) (_x10 : ¬ p 1 3) (_x15 : ¬ p 2 2) (_x18 : p 2 5) : False := by
  have h0 : ¬ p 3 4 := fun t => c608 h t
  have h1 : p 0 2 := Classical.byContradiction (fun t => c251 h t _x15 _x16 _x10 _x11 h0)
  have h2 : p 0 1 := Classical.byContradiction (fun t => c610 h t _x11 _x16 _x8 _x10 _x18)
  have h3 : ¬ p 0 3 := fun t => c11 h h2 h1 t
  have h4 : ¬ p 0 0 := fun t => c1 h t h2 h1
  have h5 : p 2 1 := Classical.byContradiction (fun t => c267 h h3 _x16 t _x8 _x11 h0)
  have h6 : p 2 0 := Classical.byContradiction (fun t => c211 h h4 t _x16 _x10 _x11 h0)
  exact c44 h h6 h5 _x18
theorem c612 (_x16 : ¬ p 2 3) (_x7 : p 1 0) (_x10 : ¬ p 1 3) (_x15 : ¬ p 2 2) (_x18 : p 2 5) (_x24 : ¬ p 3 5) : False := by
  have h0 : ¬ p 1 1 := fun t => c609 h t _x7 _x10 _x15 _x18 _x24
  have h1 : p 1 4 := Classical.byContradiction (fun t => c611 h t _x16 h0 _x10 _x15 _x18)
  have h2 : ¬ p 1 5 := fun t => c30 h _x7 h1 t
  have h3 : ¬ p 1 2 := fun t => c26 h _x7 t h1
  have h4 : p 0 2 := Classical.byContradiction (fun t => c252 h t _x15 _x16 _x10 h2 _x24)
  have h5 : p 0 3 := Classical.byContradiction (fun t => c272 h t _x16 _x15 h3 h2 _x24)
  have h6 : ¬ p 0 4 := fun t => c17 h h4 h5 t
  have h7 : ¬ p 0 1 := fun t => c11 h t h4 h5
  have h8 : p 2 4 := Classical.byContradiction (fun t => c292 h h6 t _x15 h3 h2 _x24)
  have h9 : p 2 1 := Classical.byContradiction (fun t => c232 h h7 t _x16 _x10 h2 _x24)
  exact c56 h h9 h8 _x18
theorem c613 (_x11 : p 1 4) (_x14 : ¬ p 2 1) (_x17 : ¬ p 2 4) (_x16 : p 2 3) (_x8 : ¬ p 1 1) (_x7 : p 1 0) (_x15 : ¬ p 2 2) (_x24 : ¬ p 3 5) : False := by
  have h0 : ¬ p 3 4 := fun t => c608 h t
  have h1 : ¬ p 1 5 := fun t => c30 h _x7 _x11 t
  have h2 : ¬ p 1 2 := fun t => c26 h _x7 t _x11
  have h3 : ¬ p 0 1 := fun t => c474 h _x16 h1 _x8 _x24 t _x14
  exact c107 h h3 _x8 h2 _x15 _x17 h0
theorem c614 (_x7 : p 1 0) (_x10 : ¬ p 1 3) (_x24 : ¬ p 3 5) (_x15 : ¬ p 2 2) (_x18 : p 2 5) : False := by
  have h0 : ¬ p 3 4 := fun t => c608 h t
  have h1 : ¬ p 1 1 := fun t => c609 h t _x7 _x10 _x15 _x18 _x24
  have h2 : p 2 3 := Classical.byContradiction (fun t => c612 h t _x7 _x10 _x15 _x18 _x24)
  have h3 : ¬ p 2 4 := fun t => c60 h h2 t _x18
  have h4 : ¬ p 2 1 := fun t => c55 h t h2 _x18
  have h5 : ¬ p 2 0 := fun t => c49 h t h2 _x18
  have h6 : p 0 3 := Classical.byContradiction (fun t => c147 h t _x10 h1 h4 h3 h0)
  have h7 : ¬ p 1 4 := fun t => c613 h t h4 h3 h2 h1 _x7 _x15 _x24
  have h8 : p 0 0 := Classical.byContradiction (fun t => c203 h t h5 h4 h1 h7 h0)
  have h9 : p 0 2 := Classical.byContradiction (fun t => c247 h t _x15 h4 h1 h7 h0)
  exact c5 h h8 h9 h6
theorem c615 (_x16 : p 2 3) (_x8 : ¬ p 1 1) (_x7 : ¬ p 1 0) (_x10 : ¬ p 1 3) (_x18 : p 2 5) : False := by
  have h0 : ¬ p 3 4 := fun t => c608 h t
  have h1 : ¬ p 2 4 := fun t => c60 h _x16 t _x18
  have h2 : ¬ p 2 1 := fun t => c55 h t _x16 _x18
  have h3 : ¬ p 2 0 := fun t => c49 h t _x16 _x18
  have h4 : p 0 0 := Classical.byContradiction (fun t => c83 h t _x7 _x8 h2 h1 h0)
  have h5 : p 0 3 := Classical.byContradiction (fun t => c147 h t _x10 _x8 h2 h1 h0)
  have h6 : p 0 1 := Classical.byContradiction (fun t => c103 h t _x8 _x7 h3 h1 h0)
  exact c2 h h4 h6 h5
theorem c616 (_x17 : ¬ p 2 4) (_x14 : ¬ p 2 1) (_x16 : ¬ p 2 3) (_x8 : ¬ p 1 1) (_x7 : ¬ p 1 0) (_x10 : ¬ p 1 3) : False := by
  have h0 : ¬ p 3 4 := fun t => c608 h t
  have h1 : p 0 1 := Classical.byContradiction (fun t => c111 h t _x8 _x10 _x16 _x17 h0)
  have h2 : p 0 0 := Classical.byContradiction (fun t => c83 h t _x7 _x8 _x14 _x17 h0)
  have h3 : p 0 3 := Classical.byContradiction (fun t => c147 h t _x10 _x8 _x14 _x17 h0)
  exact c2 h h2 h1 h3
theorem c617 (_x1 : p 0 0) (_x4 : p 0 3) (_x13 : ¬ p 2 0) (_x14 : ¬ p 2 1) (_x16 : ¬ p 2 3) (_x8 : ¬ p 1 1) (_x7 : ¬ p 1 0) (_x10 : ¬ p 1 3) (_x15 : ¬ p 2 2) : False := by
  have h0 : ¬ p 0 1 := fun t => c2 h _x1 t _x4
  have h1 : ¬ p 0 2 := fun t => c5 h _x1 t _x4
  have h2 : p 3 2 := Classical.byContradiction (fun t => c110 h h0 _x8 _x10 _x16 _x15 t)
  have h3 : p 3 0 := Classical.byContradiction (fun t => c229 h h0 _x14 _x16 _x10 _x7 t)
  have h4 : p 3 1 := Classical.byContradiction (fun t => c241 h h1 _x15 _x13 _x7 _x8 t)
  exact c61 h h3 h4 h2
theorem c618 (_x1 : ¬ p 0 0) (_x13 : ¬ p 2 0) (_x14 : ¬ p 2 1) (_x16 : ¬ p 2 3) (_x8 : ¬ p 1 1) (_x7 : ¬ p 1 0) (_x10 : ¬ p 1 3) (_x15 : ¬ p 2 2) : False := by
  have h0 : p 3 3 := Classical.byContradiction (fun t => c202 h _x1 _x13 _x14 _x8 _x10 t)
  have h1 : p 3 2 := Classical.byContradiction (fun t => c90 h _x1 _x7 _x10 _x16 _x15 t)
  have h2 : p 3 1 := Classical.byContradiction (fun t => c209 h _x1 _x13 _x16 _x10 _x8 t)
  exact c71 h h2 h1 h0
theorem c619 (_x1 : p 0 0) (_x13 : ¬ p 2 0) (_x15 : ¬ p 2 2) (_x14 : ¬ p 2 1) (_x16 : ¬ p 2 3) (_x8 : ¬ p 1 1) (_x7 : ¬ p 1 0) (_x10 : ¬ p 1 3) : False := by
  have h0 : ¬ p 0 3 := fun t => c617 h _x1 t _x13 _x14 _x16 _x8 _x7 _x10 _x15
  have h1 : p 3 1 := Classical.byContradiction (fun t => c141 h h0 _x10 _x7 _x13 _x14 t)
  have h2 : p 3 0 := Classical.byContradiction (fun t => c145 h h0 _x10 _x8 _x14 _x13 t)
  have h3 : p 3 2 := Classical.byContradiction (fun t => c146 h h0 _x10 _x8 _x14 _x15 t)
  exact c61 h h2 h1 h3
theorem c620 (_x13 : ¬ p 2 0) (_x14 : ¬ p 2 1) (_x15 : ¬ p 2 2) (_x16 : ¬ p 2 3) (_x8 : ¬ p 1 1) (_x7 : ¬ p 1 0) (_x10 : ¬ p 1 3) : False := by
  have h0 : p 0 0 := Classical.byContradiction (fun t => c618 h t _x13 _x14 _x16 _x8 _x7 _x10 _x15)
  exact c619 h h0 _x13 _x15 _x14 _x16 _x8 _x7 _x10
theorem c621 (_x14 : ¬ p 2 1) (_x8 : ¬ p 1 1) (_x7 : ¬ p 1 0) (_x10 : ¬ p 1 3) (_x15 : ¬ p 2 2) (_x18 : p 2 5) : False := by
  have h0 : ¬ p 2 3 := fun t => c615 h t _x8 _x7 _x10 _x18
  have h1 : p 2 4 := Classical.byContradiction (fun t => c616 h t _x14 h0 _x8 _x7 _x10)
  have h2 : ¬ p 2 0 := fun t => c50 h t h1 _x18
  exact c620 h h2 _x14 _x15 h0 _x8 _x7 _x10
theorem c622 (_x8 : ¬ p 1 1) (_x7 : ¬ p 1 0) (_x10 : ¬ p 1 3) (_x15 : ¬ p 2 2) (_x18 : p 2 5) : False := by
  have h0 : ¬ p 3 4 := fun t => c608 h t
  have h1 : ¬ p 2 3 := fun t => c615 h t _x8 _x7 _x10 _x18
  have h2 : p 2 1 := Classical.byContradiction (fun t => c621 h t _x8 _x7 _x10 _x15 _x18)
  have h3 : ¬ p 2 4 := fun t => c56 h h2 t _x18
  have h4 : ¬ p 2 0 := fun t => c44 h t h2 _x18
  have h5 : p 0 1 := Classical.byContradiction (fun t => c111 h t _x8 _x10 h1 h3 h0)
  have h6 : p 0 0 := Classical.byContradiction (fun t => c91 h t _x7 _x10 h1 h3 h0)
  have h7 : p 0 3 := Classical.byContradiction (fun t => c143 h t _x10 _x7 h4 h3 h0)
  exact c2 h h6 h5 h7
theorem c623 (_x14 : p 2 1) (_x16 : ¬ p 2 3) (_x10 : ¬ p 1 3) (_x15 : ¬ p 2 2) (_x18 : p 2 5) (_x24 : ¬ p 3 5) : False := by
  have h0 : ¬ p 3 4 := fun t => c608 h t
  have h1 : ¬ p 1 0 := fun t => c614 h t _x10 _x24 _x15 _x18
  have h2 : ¬ p 2 4 := fun t => c56 h _x14 t _x18
  have h3 : ¬ p 2 0 := fun t => c44 h t _x14 _x18
  have h4 : p 0 0 := Classical.byContradiction (fun t => c91 h t h1 _x10 _x16 h2 h0)
  have h5 : p 0 3 := Classical.byContradiction (fun t => c143 h t _x10 h1 h3 h2 h0)
  have h6 : ¬ p 0 2 := fun t => c5 h h4 t h5
  have h7 : p 1 2 := Classical.byContradiction (fun t => c131 h h6 t _x10 _x16 h2 h0)
  have h8 : p 1 4 := Classical.byContradiction (fun t => c251 h h6 _x15 _x16 _x10 t h0)
  have h9 : p 1 5 := Classical.byContradiction (fun t => c252 h h6 _x15 _x16 _x10 t _x24)
  exact c39 h h7 h8 h9
theorem c624 (_x2 : ¬ p 0 1) (_x14 : ¬ p 2 1) (_x16 : ¬ p 2 3) (_x8 : p 1 1) (_x10 : ¬ p 1 3) (_x24 : ¬ p 3 5) : False := by
  have h0 : ¬ p 3 4 := fun t => c608 h t
  have h1 : p 1 4 := Classical.byContradiction (fun t => c231 h _x2 _x14 _x16 _x10 t h0)
  have h2 : p 1 5 := Classical.byContradiction (fun t => c232 h _x2 _x14 _x16 _x10 t _x24)
  exact c36 h _x8 h1 h2
theorem c625 (_x13 : ¬ p 2 0) (_x3 : p 0 2) (_x9 : ¬ p 1 2) (_x11 : ¬ p 1 4) (_x16 : ¬ p 2 3) (_x7 : ¬ p 1 0) (_x15 : ¬ p 2 2) : False := by
  have h0 : ¬ p 3 4 := fun t => c608 h t
  have h1 : p 0 0 := Classical.byContradiction (fun t => c207 h t _x13 _x15 _x9 _x11 h0)
  have h2 : p 0 3 := Classical.byContradiction (fun t => c263 h t _x16 _x13 _x7 _x11 h0)
  exact c5 h h1 _x3 h2
theorem c626 (_x16 : ¬ p 2 3) (_x10 : ¬ p 1 3) (_x15 : ¬ p 2 2) (_x18 : p 2 5) (_x24 : ¬ p 3 5) : False := by
  have h0 : ¬ p 3 4 := fun t => c608 h t
  have h1 : ¬ p 1 0 := fun t => c614 h t _x10 _x24 _x15 _x18
  have h2 : p 1 1 := Classical.byContradiction (fun t => c622 h t h1 _x10 _x15 _x18)
  have h3 : ¬ p 2 1 := fun t => c623 h t _x16 _x10 _x15 _x18 _x24
  have h4 : p 0 1 := Classical.byContradiction (fun t => c624 h t h3 _x16 h2 _x10 _x24)
  have h5 : p 1 5 := Classical.byContradiction (fun t => c496 h h2 t h4 _x24)
  have h6 : ¬ p 1 4 := fun t => c36 h h2 t h5
  have h7 : ¬ p 1 2 := fun t => c33 h h2 t h5
  have h8 : p 0 2 := Classical.byContradiction (fun t => c251 h t _x15 _x16 _x10 h6 h0)
  have h9 : p 0 3 := Classical.byContradiction (fun t => c271 h t _x16 _x15 h7 h6 h0)
  exact c11 h h4 h8 h9
theorem c627 (_x1 : ¬ p 0 0) (_x17 : ¬ p 2 4) (_x7 : ¬ p 1 0) (_x14 : ¬ p 2 1) (_x8 : ¬ p 1 1) : False := by
  have h0 : ¬ p 3 4 := fun t => c608 h t
  exact c83 h _x1 _x7 _x8 _x14 _x17 h0
theorem c628 (_x1 : ¬ p 0 0) (_x9 : ¬ p 1 2) (_x7 : ¬ p 1 0) (_x15 : ¬ p 2 2) (_x17 : ¬ p 2 4) : False := by
  have h0 : ¬ p 3 4 := fun t => c608 h t
  exact c87 h _x1 _x7 _x9 _x15 _x17 h0
theorem c629 (_x1 : ¬ p 0 0) (_x17 : ¬ p 2 4) (_x10 : ¬ p 1 3) (_x7 : ¬ p 1 0) (_x16 : ¬ p 2 3) : False := by
  have h0 : ¬ p 3 4 := fun t => c608 h t
  exact c91 h _x1 _x7 _x10 _x16 _x17 h0
theorem c630 (_x1 : ¬ p 0 0) (_x18 : ¬ p 2 5) (_x17 : ¬ p 2 4) (_x7 : ¬ p 1 0) (_x12 : ¬ p 1 5) : False := by
  have h0 : ¬ p 3 4 := fun t => c608 h t
  exact c100 h _x1 _x7 _x12 _x18 _x17 h0
theorem c631 (_x13 : ¬ p 2 0) (_x2 : ¬ p 0 1) (_x7 : ¬ p 1 0) (_x8 : ¬ p 1 1) (_x17 : ¬ p 2 4) : False := by
  have h0 : ¬ p 3 4 := fun t => c608 h t
  exact c103 h _x2 _x8 _x7 _x13 _x17 h0
theorem c632 (_x2 : ¬ p 0 1) (_x9 : ¬ p 1 2) (_x15 : ¬ p 2 2) (_x8 : ¬ p 1 1) (_x17 : ¬ p 2 4) : False := by
  have h0 : ¬ p 3 4 := fun t => c608 h t
  exact c107 h _x2 _x8 _x9 _x15 _x17 h0
theorem c633 (_x2 : ¬ p 0 1) (_x17 : ¬ p 2 4) (_x10 : ¬ p 1 3) (_x8 : ¬ p 1 1) (_x16 : ¬ p 2 3) : False := by
  have h0 : ¬ p 3 4 := fun t => c608 h t
  exact c111 h _x2 _x8 _x10 _x16 _x17 h0
theorem c634 (_x18 : ¬ p 2 5) (_x2 : ¬ p 0 1) (_x12 : ¬ p 1 5) (_x8 : ¬ p 1 1) (_x17 : ¬ p 2 4) : False := by
  have h0 : ¬ p 3 4 := fun t => c608 h t
  exact c120 h _x2 _x8 _x12 _x18 _x17 h0
theorem c635 (_x3 : ¬ p 0 2) (_x9 : ¬ p 1 2) (_x17 : ¬ p 2 4) (_x13 : ¬ p 2 0) (_x7 : ¬ p 1 0) : False := by
  have h0 : ¬ p 3 4 := fun t => c608 h t
  exact c123 h _x3 _x9 _x7 _x13 _x17 h0
theorem c636 (_x3 : ¬ p 0 2) (_x9 : ¬ p 1 2) (_x14 : ¬ p 2 1) (_x17 : ¬ p 2 4) (_x8 : ¬ p 1 1) : False := by
  have h0 : ¬ p 3 4 := fun t => c608 h t
  exact c127 h _x3 _x9 _x8 _x14 _x17 h0
theorem c637 (_x3 : ¬ p 0 2) (_x9 : ¬ p 1 2) (_x10 : ¬ p 1 3) (_x16 : ¬ p 2 3) (_x17 : ¬ p 2 4) : False := by
  have h0 : ¬ p 3 4 := fun t => c608 h t
  exact c131 h _x3 _x9 _x10 _x16 _x17 h0
theorem c638 (_x3 : ¬ p 0 2) (_x9 : ¬ p 1 2) (_x18 : ¬ p 2 5) (_x12 : ¬ p 1 5) (_x17 : ¬ p 2 4) : False := by
  have h0 : ¬ p 3 4 := fun t => c608 h t
  exact c140 h _x3 _x9 _x12 _x18 _x17 h0
theorem c639 (_x4 : ¬ p 0 3) (_x17 : ¬ p 2 4) (_x10 : ¬ p 1 3) (_x13 : ¬ p 2 0) (_x7 : ¬ p 1 0) : False := by
  have h0 : ¬ p 3 4 := fun t => c608 h t
  exact c143 h _x4 _x10 _x7 _x13 _x17 h0
theorem c640 (_x4 : ¬ p 0 3) (_x17 : ¬ p 2 4) (_x10 : ¬ p 1 3) (_x14 : ¬ p 2 1) (_x8 : ¬ p 1 1) : False := by
  have h0 : ¬ p 3 4 := fun t => c608 h t
  exact c147 h _x4 _x10 _x8 _x14 _x17 h0
theorem c641 (_x9 : ¬ p 1 2) (_x4 : ¬ p 0 3) (_x10 : ¬ p 1 3) (_x17 : ¬ p 2 4) (_x15 : ¬ p 2 2) : False := by
  have h0 : ¬ p 3 4 := fun t => c608 h t
  exact c151 h _x4 _x10 _x9 _x15 _x17 h0
theorem c642 (_x4 : ¬ p 0 3) (_x18 : ¬ p 2 5) (_x12 : ¬ p 1 5) (_x17 : ¬ p 2 4) (_x10 : ¬ p 1 3) : False := by
  have h0 : ¬ p 3 4 := fun t => c608 h t
  exact c160 h _x4 _x10 _x12 _x18 _x17 h0
theorem c643 (_x6 : ¬ p 0 5) (_x12 : ¬ p 1 5) (_x17 : ¬ p 2 4) (_x13 : ¬ p 2 0) (_x7 : ¬ p 1 0) : False := by
  have h0 : ¬ p 3 4 := fun t => c608 h t
  exact c184 h _x6 _x12 _x7 _x13 _x17 h0
theorem c644 (_x6 : ¬ p 0 5) (_x12 : ¬ p 1 5) (_x8 : ¬ p 1 1) (_x14 : ¬ p 2 1) (_x17 : ¬ p 2 4) : False := by
  have h0 : ¬ p 3 4 := fun t => c608 h t
  exact c188 h _x6 _x12 _x8 _x14 _x17 h0
theorem c645 (_x6 : ¬ p 0 5) (_x12 : ¬ p 1 5) (_x17 : ¬ p 2 4) (_x15 : ¬ p 2 2) (_x9 : ¬ p 1 2) : False := by
  have h0 : ¬ p 3 4 := fun t => c608 h t
  exact c192 h _x6 _x12 _x9 _x15 _x17 h0
theorem c646 (_x6 : ¬ p 0 5) (_x12 : ¬ p 1 5) (_x17 : ¬ p 2 4) (_x16 : ¬ p 2 3) (_x10 : ¬ p 1 3) : False := by
  have h0 : ¬ p 3 4 := fun t => c608 h t
  exact c196 h _x6 _x12 _x10 _x16 _x17 h0
theorem c647 (_x1 : ¬ p 0 0) (_x11 : ¬ p 1 4) (_x8 : ¬ p 1 1) (_x13 : ¬ p 2 0) (_x14 : ¬ p 2 1) : False := by
  have h0 : ¬ p 3 4 := fun t => c608 h t
  exact c203 h _x1 _x13 _x14 _x8 _x11 h0
theorem c648 (_x1 : ¬ p 0 0) (_x11 : ¬ p 1 4) (_x15 : ¬ p 2 2) (_x9 : ¬ p 1 2) (_x13 : ¬ p 2 0) : False := by
  have h0 : ¬ p 3 4 := fun t => c608 h t
  exact c207 h _x1 _x13 _x15 _x9 _x11 h0
theorem c649 (_x1 : ¬ p 0 0) (_x11 : ¬ p 1 4) (_x10 : ¬ p 1 3) (_x13 : ¬ p 2 0) (_x16 : ¬ p 2 3) : False := by
  have h0 : ¬ p 3 4 := fun t => c608 h t
  exact c211 h _x1 _x13 _x16 _x10 _x11 h0
theorem c650 (_x1 : ¬ p 0 0) (_x18 : ¬ p 2 5) (_x13 : ¬ p 2 0) (_x11 : ¬ p 1 4) (_x12 : ¬ p 1 5) : False := by
  have h0 : ¬ p 3 4 := fun t => c608 h t
  exact c220 h _x1 _x13 _x18 _x12 _x11 h0
theorem c651 (_x11 : ¬ p 1 4) (_x2 : ¬ p 0 1) (_x13 : ¬ p 2 0) (_x14 : ¬ p 2 1) (_x7 : ¬ p 1 0) : False := by
  have h0 : ¬ p 3 4 := fun t => c608 h t
  exact c223 h _x2 _x14 _x13 _x7 _x11 h0
theorem c652 (_x9 : ¬ p 1 2) (_x11 : ¬ p 1 4) (_x15 : ¬ p 2 2) (_x14 : ¬ p 2 1) (_x2 : ¬ p 0 1) : False := by
  have h0 : ¬ p 3 4 := fun t => c608 h t
  exact c227 h _x2 _x14 _x15 _x9 _x11 h0
theorem c653 (_x2 : ¬ p 0 1) (_x11 : ¬ p 1 4) (_x14 : ¬ p 2 1) (_x16 : ¬ p 2 3) (_x10 : ¬ p 1 3) : False := by
  have h0 : ¬ p 3 4 := fun t => c608 h t
  exact c231 h _x2 _x14 _x16 _x10 _x11 h0
theorem c654 (_x18 : ¬ p 2 5) (_x2 : ¬ p 0 1) (_x14 : ¬ p 2 1) (_x11 : ¬ p 1 4) (_x12 : ¬ p 1 5) : False := by
  have h0 : ¬ p 3 4 := fun t => c608 h t
  exact c240 h _x2 _x14 _x18 _x12 _x11 h0
theorem c655 (_x3 : ¬ p 0 2) (_x11 : ¬ p 1 4) (_x15 : ¬ p 2 2) (_x7 : ¬ p 1 0) (_x13 : ¬ p 2 0) : False := by
  have h0 : ¬ p 3 4 := fun t => c608 h t
  exact c243 h _x3 _x15 _x13 _x7 _x11 h0
theorem c656 (_x3 : ¬ p 0 2) (_x11 : ¬ p 1 4) (_x15 : ¬ p 2 2) (_x14 : ¬ p 2 1) (_x8 : ¬ p 1 1) : False := by
  have h0 : ¬ p 3 4 := fun t => c608 h t
  exact c247 h _x3 _x15 _x14 _x8 _x11 h0
theorem c657 (_x3 : ¬ p 0 2) (_x11 : ¬ p 1 4) (_x10 : ¬ p 1 3) (_x15 : ¬ p 2 2) (_x16 : ¬ p 2 3) : False := by
  have h0 : ¬ p 3 4 := fun t => c608 h t
  exact c251 h _x3 _x15 _x16 _x10 _x11 h0
theorem c658 (_x18 : ¬ p 2 5) (_x3 : ¬ p 0 2) (_x15 : ¬ p 2 2) (_x12 : ¬ p 1 5) (_x11 : ¬ p 1 4) : False := by
  have h0 : ¬ p 3 4 := fun t => c608 h t
  exact c260 h _x3 _x15 _x18 _x12 _x11 h0
theorem c659 (_x4 : ¬ p 0 3) (_x11 : ¬ p 1 4) (_x16 : ¬ p 2 3) (_x13 : ¬ p 2 0) (_x7 : ¬ p 1 0) : False := by
  have h0 : ¬ p 3 4 := fun t => c608 h t
  exact c263 h _x4 _x16 _x13 _x7 _x11 h0
theorem c660 (_x4 : ¬ p 0 3) (_x11 : ¬ p 1 4) (_x14 : ¬ p 2 1) (_x16 : ¬ p 2 3) (_x8 : ¬ p 1 1) : False := by
  have h0 : ¬ p 3 4 := fun t => c608 h t
  exact c267 h _x4 _x16 _x14 _x8 _x11 h0
theorem c661 (_x4 : ¬ p 0 3) (_x9 : ¬ p 1 2) (_x16 : ¬ p 2 3) (_x15 : ¬ p 2 2) (_x11 : ¬ p 1 4) : False := by
  have h0 : ¬ p 3 4 := fun t => c608 h t
  exact c271 h _x4 _x16 _x15 _x9 _x11 h0
theorem c662 (_x4 : ¬ p 0 3) (_x18 : ¬ p 2 5) (_x12 : ¬ p 1 5) (_x11 : ¬ p 1 4) (_x16 : ¬ p 2 3) : False := by
  have h0 : ¬ p 3 4 := fun t => c608 h t
  exact c280 h _x4 _x16 _x18 _x12 _x11 h0
theorem c663 (_x6 : ¬ p 0 5) (_x11 : ¬ p 1 4) (_x18 : ¬ p 2 5) (_x13 : ¬ p 2 0) (_x7 : ¬ p 1 0) : False := by
  have h0 : ¬ p 3 4 := fun t => c608 h t
  exact c304 h _x6 _x18 _x13 _x7 _x11 h0
theorem c664 (_x6 : ¬ p 0 5) (_x18 : ¬ p 2 5) (_x11 : ¬ p 1 4) (_x8 : ¬ p 1 1) (_x14 : ¬ p 2 1) : False := by
  have h0 : ¬ p 3 4 := fun t => c608 h t
  exact c308 h _x6 _x18 _x14 _x8 _x11 h0
theorem c665 (_x6 : ¬ p 0 5) (_x9 : ¬ p 1 2) (_x18 : ¬ p 2 5) (_x15 : ¬ p 2 2) (_x11 : ¬ p 1 4) : False := by
  have h0 : ¬ p 3 4 := fun t => c608 h t
  exact c312 h _x6 _x18 _x15 _x9 _x11 h0
theorem c666 (_x6 : ¬ p 0 5) (_x18 : ¬ p 2 5) (_x16 : ¬ p 2 3) (_x11 : ¬ p 1 4) (_x10 : ¬ p 1 3) : False := by
  have h0 : ¬ p 3 4 := fun t => c608 h t
  exact c316 h _x6 _x18 _x16 _x10 _x11 h0
theorem c667 (_x18 : ¬ p 2 5) (_x5 : p 0 4) (_x11 : ¬ p 1 4) (_x12 : ¬ p 1 5) (_x15 : ¬ p 2 2) (_x16 : ¬ p 2 3) : False := by
  have h0 : ¬ p 3 4 := fun t => c608 h t
  exact c429 h _x12 _x5 _x11 _x16 _x15 _x18 h0
theorem c672 (_x18 : ¬ p 2 5) (_x21 : ¬ p 3 2) (_x13 : ¬ p 2 0) (_x20 : ¬ p 3 1) (_x19 : ¬ p 3 0) : False := by
  have h0 : ¬ p 3 4 := fun t => c608 h t
  exact c446 h _x18 _x13 h0 _x20 _x21 _x19
theorem c676 (_x12 : ¬ p 1 5) (_x9 : ¬ p 1 2) (_x2 : ¬ p 0 1) (_x7 : ¬ p 1 0) (_x17 : ¬ p 2 4) (_x8 : ¬ p 1 1) : False := by
  have h0 : ¬ p 3 4 := fun t => c608 h t
  exact c470 h h0 _x12 _x9 _x2 _x7 _x17 _x8
theorem c677 (_x11 : ¬ p 1 4) (_x4 : p 0 3) (_x13 : ¬ p 2 0) (_x14 : ¬ p 2 1) (_x7 : ¬ p 1 0) (_x15 : ¬ p 2 2) : False := by
  have h0 : p 0 1 := Classical.byContradiction (fun t => c651 h _x11 t _x13 _x14 _x7)
  have h1 : p 0 2 := Classical.byContradiction (fun t => c655 h t _x11 _x15 _x7 _x13)
  exact c11 h h0 h1 _x4
theorem c678 (_x10 : ¬ p 1 3) (_x15 : ¬ p 2 2) (_x24 : ¬ p 3 5) (_x18 : p 2 5) : False := by
  have h0 : ¬ p 1 0 := fun t => c614 h t _x10 _x24 _x15 _x18
  have h1 : p 1 1 := Classical.byContradiction (fun t => c622 h t h0 _x10 _x15 _x18)
  have h2 : p 2 3 := Classical.byContradiction (fun t => c626 h t _x10 _x15 _x18 _x24)
  have h3 : ¬ p 2 4 := fun t => c60 h h2 t _x18
  have h4 : ¬ p 2 1 := fun t => c55 h t h2 _x18
  have h5 : ¬ p 2 0 := fun t => c49 h t h2 _x18
  have h6 : p 0 3 := Classical.byContradiction (fun t => c639 h t h3 _x10 h5 h0)
  have h7 : p 1 4 := Classical.byContradiction (fun t => c677 h t h6 h5 h4 h0 _x15)
  have h8 : ¬ p 1 5 := fun t => c36 h h1 h7 t
  have h9 : p 0 1 := Classical.byContradiction (fun t => c224 h t h4 h5 h0 h8 _x24)
  exact c496 h h1 h8 h9 _x24
theorem c679 (_x11 : p 1 4) (_x13 : ¬ p 2 0) (_x14 : ¬ p 2 1) (_x16 : p 2 3) (_x10 : p 1 3) (_x24 : ¬ p 3 5) : False := by
  have h0 : ¬ p 1 5 := fun t => c40 h _x10 _x11 t
  have h1 : ¬ p 1 0 := fun t => c28 h t _x10 _x11
  have h2 : ¬ p 1 1 := fun t => c34 h t _x10 _x11
  have h3 : ¬ p 0 1 := fun t => c474 h _x16 h0 h2 _x24 t _x14
  exact c224 h h3 _x14 _x13 h1 h0 _x24
theorem c680 (_x7 : p 1 0) (_x11 : ¬ p 1 4) (_x14 : ¬ p 2 1) (_x17 : ¬ p 2 4) (_x16 : p 2 3) (_x10 : p 1 3) (_x24 : ¬ p 3 5) : False := by
  have h0 : ¬ p 1 5 := fun t => c29 h _x7 _x10 t
  have h1 : ¬ p 1 1 := fun t => c22 h _x7 t _x10
  have h2 : p 0 1 := Classical.byContradiction (fun t => c236 h t _x14 _x17 _x11 h0 _x24)
  exact c474 h _x16 h0 h1 _x24 h2 _x14
theorem c681 (_x16 : p 2 3) (_x15 : ¬ p 2 2) (_x18 : p 2 5) (_x24 : ¬ p 3 5) : False := by
  have h0 : p 1 3 := Classical.byContradiction (fun t => c678 h t _x15 _x24 _x18)
  have h1 : ¬ p 2 4 := fun t => c60 h _x16 t _x18
  have h2 : ¬ p 2 1 := fun t => c55 h t _x16 _x18
  have h3 : ¬ p 2 0 := fun t => c49 h t _x16 _x18
  have h4 : ¬ p 1 4 := fun t => c679 h t h3 h2 _x16 h0 _x24
  have h5 : ¬ p 1 0 := fun t => c680 h t h4 h2 h1 _x16 h0 _x24
  have h6 : p 0 1 := Classical.byContradiction (fun t => c651 h h4 t h3 h2 h5)
  have h7 : p 0 2 := Classical.byContradiction (fun t => c655 h t h4 _x15 h5 h3)
  have h8 : ¬ p 0 0 := fun t => c1 h t h6 h7
  have h9 : p 1 1 := Classical.byContradiction (fun t => c627 h h8 h1 h5 h2 t)
  have h10 : p 1 5 := Classical.byContradiction (fun t => c216 h h8 h3 h1 h4 t _x24)
  exact c35 h h9 h0 h10
theorem c682 (_x13 : ¬ p 2 0) (_x7 : ¬ p 1 0) (_x14 : ¬ p 2 1) (_x11 : ¬ p 1 4) (_x16 : ¬ p 2 3) (_x15 : ¬ p 2 2) : False := by
  have h0 : p 0 3 := Classical.byContradiction (fun t => c659 h t _x11 _x16 _x13 _x7)
  exact c677 h _x11 h0 _x13 _x14 _x7 _x15
theorem c683 (_x4 : p 0 3) (_x17 : ¬ p 2 4) (_x7 : ¬ p 1 0) (_x2 : p 0 1) (_x14 : ¬ p 2 1) (_x11 : ¬ p 1 4) (_x10 : p 1 3) (_x15 : ¬ p 2 2) (_x24 : ¬ p 3 5) : False := by
  have h0 : ¬ p 0 0 := fun t => c2 h t _x2 _x4
  have h1 : ¬ p 0 2 := fun t => c11 h _x2 t _x4
  have h2 : p 1 1 := Classical.byContradiction (fun t => c627 h h0 _x17 _x7 _x14 t)
  have h3 : p 1 5 := Classical.byContradiction (fun t => c256 h h1 _x15 _x17 _x11 t _x24)
  exact c35 h h2 _x10 h3
theorem c684 (_x7 : ¬ p 1 0) (_x2 : p 0 1) (_x14 : ¬ p 2 1) (_x11 : ¬ p 1 4) (_x15 : ¬ p 2 2) (_x18 : p 2 5) (_x24 : ¬ p 3 5) : False := by
  have h0 : ¬ p 2 3 := fun t => c681 h t _x15 _x18 _x24
  have h1 : p 1 3 := Classical.byContradiction (fun t => c678 h t _x15 _x24 _x18)
  have h2 : p 2 0 := Classical.byContradiction (fun t => c682 h t _x7 _x14 _x11 h0 _x15)
  have h3 : ¬ p 2 4 := fun t => c50 h h2 t _x18
  have h4 : ¬ p 0 3 := fun t => c683 h t h3 _x7 _x2 _x14 _x11 h1 _x15 _x24
  have h5 : p 1 2 := Classical.byContradiction (fun t => c661 h h4 t h0 _x15 _x11)
  have h6 : p 1 1 := Classical.byContradiction (fun t => c660 h h4 _x11 _x14 h0 t)
  have h7 : p 1 5 := Classical.byContradiction (fun t => c276 h h4 h0 h3 _x11 t _x24)
  exact c33 h h6 h5 h7
theorem c685 (_x2 : p 0 1) (_x14 : ¬ p 2 1) (_x11 : ¬ p 1 4) (_x15 : ¬ p 2 2) (_x18 : p 2 5) (_x24 : ¬ p 3 5) : False := by
  have h0 : ¬ p 2 3 := fun t => c681 h t _x15 _x18 _x24
  have h1 : p 1 3 := Classical.byContradiction (fun t => c678 h t _x15 _x24 _x18)
  have h2 : p 1 0 := Classical.byContradiction (fun t => c684 h t _x2 _x14 _x11 _x15 _x18 _x24)
  have h3 : ¬ p 1 5 := fun t => c29 h h2 h1 t
  have h4 : ¬ p 1 2 := fun t => c25 h h2 t h1
  have h5 : ¬ p 1 1 := fun t => c22 h h2 t h1
  have h6 : p 2 0 := Classical.byContradiction (fun t => c507 h _x14 t h0 h3 _x24 _x2)
  have h7 : ¬ p 0 4 := fun t => c473 h t h3 h5 _x24 _x2 _x14
  have h8 : ¬ p 2 4 := fun t => c506 h h6 t h0 h3 _x24 _x2
  exact c292 h h7 h8 _x15 h4 h3 _x24
theorem c686 (_x14 : ¬ p 2 1) (_x11 : ¬ p 1 4) (_x15 : ¬ p 2 2) (_x18 : p 2 5) (_x24 : ¬ p 3 5) : False := by
  have h0 : p 1 3 := Classical.byContradiction (fun t => c678 h t _x15 _x24 _x18)
  have h1 : ¬ p 0 1 := fun t => c685 h t _x14 _x11 _x15 _x18 _x24
  have h2 : p 1 2 := Classical.byContradiction (fun t => c652 h t _x11 _x15 _x14 h1)
  have h3 : ¬ p 1 5 := fun t => c38 h h2 h0 t
  have h4 : ¬ p 1 0 := fun t => c25 h t h2 h0
  have h5 : p 2 4 := Classical.byContradiction (fun t => c236 h h1 _x14 t _x11 h3 _x24)
  have h6 : p 2 0 := Classical.byContradiction (fun t => c224 h h1 _x14 t h4 h3 _x24)
  exact c50 h h6 h5 _x18
theorem c687 (_x7 : ¬ p 1 0) (_x13 : ¬ p 2 0) (_x17 : ¬ p 2 4) (_x11 : ¬ p 1 4) (_x16 : ¬ p 2 3) (_x10 : p 1 3) (_x15 : ¬ p 2 2) (_x24 : ¬ p 3 5) : False := by
  have h0 : p 0 3 := Classical.byContradiction (fun t => c659 h t _x11 _x16 _x13 _x7)
  have h1 : p 0 2 := Classical.byContradiction (fun t => c655 h t _x11 _x15 _x7 _x13)
  have h2 : ¬ p 0 4 := fun t => c17 h h1 h0 t
  have h3 : p 1 2 := Classical.byContradiction (fun t => c625 h _x13 h1 t _x11 _x16 _x7 _x15)
  have h4 : p 1 5 := Classical.byContradiction (fun t => c284 h h2 _x17 _x13 _x7 t _x24)
  exact c38 h h3 _x10 h4
theorem c688 (_x13 : ¬ p 2 0) (_x17 : ¬ p 2 4) (_x24 : ¬ p 3 5) (_x11 : ¬ p 1 4) (_x16 : ¬ p 2 3) (_x10 : p 1 3) (_x15 : ¬ p 2 2) : False := by
  have h0 : p 1 0 := Classical.byContradiction (fun t => c687 h t _x13 _x17 _x11 _x16 _x10 _x15 _x24)
  have h1 : ¬ p 1 5 := fun t => c29 h h0 _x10 t
  have h2 : ¬ p 1 2 := fun t => c25 h h0 t _x10
  have h3 : ¬ p 1 1 := fun t => c22 h h0 t _x10
  have h4 : ¬ p 0 1 := fun t => c503 h _x13 _x17 t _x16 h1 _x24
  exact c632 h h4 h2 _x15 h3 _x17
theorem c689 (_x11 : ¬ p 1 4) (_x15 : ¬ p 2 2) (_x18 : p 2 5) (_x24 : ¬ p 3 5) : False := by
  have h0 : ¬ p 2 3 := fun t => c681 h t _x15 _x18 _x24
  have h1 : p 1 3 := Classical.byContradiction (fun t => c678 h t _x15 _x24 _x18)
  have h2 : p 2 1 := Classical.byContradiction (fun t => c686 h t _x11 _x15 _x18 _x24)
  have h3 : ¬ p 2 4 := fun t => c56 h h2 t _x18
  have h4 : ¬ p 2 0 := fun t => c44 h t h2 _x18
  exact c688 h h4 h3 _x24 _x11 h0 h1 _x15
theorem c690 (_x13 : ¬ p 2 0) (_x4 : p 0 3) (_x7 : ¬ p 1 0) (_x9 : ¬ p 1 2) (_x12 : ¬ p 1 5) (_x15 : ¬ p 2 2) (_x24 : ¬ p 3 5) : False := by
  have h0 : p 0 2 := Classical.byContradiction (fun t => c244 h t _x15 _x13 _x7 _x12 _x24)
  have h1 : p 0 0 := Classical.byContradiction (fun t => c208 h t _x13 _x15 _x9 _x12 _x24)
  exact c5 h h1 h0 _x4
theorem c691 (_x15 : ¬ p 2 2) (_x18 : p 2 5) (_x24 : ¬ p 3 5) : False := by
  have h0 : p 1 3 := Classical.byContradiction (fun t => c678 h t _x15 _x24 _x18)
  have h1 : ¬ p 2 3 := fun t => c681 h t _x15 _x18 _x24
  have h2 : p 1 4 := Classical.byContradiction (fun t => c689 h t _x15 _x18 _x24)
  have h3 : ¬ p 1 5 := fun t => c40 h h0 h2 t
  have h4 : ¬ p 1 2 := fun t => c37 h t h0 h2
  have h5 : ¬ p 1 0 := fun t => c28 h t h0 h2
  have h6 : ¬ p 1 1 := fun t => c34 h t h0 h2
  have h7 : p 0 3 := Classical.byContradiction (fun t => c272 h t h1 _x15 h4 h3 _x24)
  have h8 : p 2 0 := Classical.byContradiction (fun t => c690 h t h7 h5 h4 h3 _x15 _x24)
  have h9 : ¬ p 2 4 := fun t => c50 h h8 t _x18
  have h10 : p 0 5 := Classical.byContradiction (fun t => c645 h t h3 h9 _x15 h4)
  have h11 : p 0 1 := Classical.byContradiction (fun t => c676 h h3 h4 t h5 h9 h6)
  have h12 : p 0 4 := Classical.byContradiction (fun t => c292 h t h9 _x15 h4 h3 _x24)
  exact c16 h h11 h12 h10
theorem c692 (_x10 : p 1 3) (_x11 : p 1 4) (_x18 : p 2 5) (_x24 : ¬ p 3 5) : False := by
  have h0 : p 2 2 := Classical.byContradiction (fun t => c691 h t _x18 _x24)
  have h1 : ¬ p 2 3 := fun t => c58 h h0 t _x18
  have h2 : ¬ p 2 0 := fun t => c47 h t h0 _x18
  have h3 : ¬ p 2 1 := fun t => c53 h t h0 _x18
  have h4 : ¬ p 1 5 := fun t => c40 h _x10 _x11 t
  have h5 : ¬ p 1 0 := fun t => c28 h t _x10 _x11
  have h6 : p 0 1 := Classical.byContradiction (fun t => c224 h t h3 h2 h5 h4 _x24)
  exact c507 h h3 h2 h1 h4 _x24 h6
theorem c693 (_x7 : ¬ p 1 0) (_x10 : ¬ p 1 3) (_x18 : p 2 5) (_x24 : ¬ p 3 5) : False := by
  have h0 : p 2 2 := Classical.byContradiction (fun t => c691 h t _x18 _x24)
  have h1 : ¬ p 2 4 := fun t => c59 h h0 t _x18
  have h2 : ¬ p 2 3 := fun t => c58 h h0 t _x18
  have h3 : ¬ p 2 0 := fun t => c47 h t h0 _x18
  have h4 : ¬ p 2 1 := fun t => c53 h t h0 _x18
  have h5 : p 0 3 := Classical.byContradiction (fun t => c639 h t h1 _x10 h3 _x7)
  have h6 : p 1 1 := Classical.byContradiction (fun t => c616 h h1 h4 h2 t _x7 _x10)
  have h7 : p 0 0 := Classical.byContradiction (fun t => c629 h t h1 _x10 _x7 h2)
  have h8 : p 0 1 := Classical.byContradiction (fun t => c624 h t h4 h2 h6 _x10 _x24)
  exact c2 h h7 h8 h5
theorem c694 (_x11 : p 1 4) (_x18 : p 2 5) (_x24 : ¬ p 3 5) : False := by
  have h0 : p 2 2 := Classical.byContradiction (fun t => c691 h t _x18 _x24)
  have h1 : ¬ p 2 4 := fun t => c59 h h0 t _x18
  have h2 : ¬ p 2 3 := fun t => c58 h h0 t _x18
  have h3 : ¬ p 2 0 := fun t => c47 h t h0 _x18
  have h4 : ¬ p 2 1 := fun t => c53 h t h0 _x18
  have h5 : ¬ p 1 3 := fun t => c692 h t _x11 _x18 _x24
  have h6 : p 1 0 := Classical.byContradiction (fun t => c693 h t h5 _x18 _x24)
  have h7 : p 1 1 := Classical.byContradiction (fun t => c467 h h6 h3 h2 h4 t h1)
  exact c23 h h6 h7 _x11
theorem c695 (_x10 : ¬ p 1 3) (_x18 : p 2 5) (_x24 : ¬ p 3 5) : False := by
  have h0 : ¬ p 1 4 := fun t => c694 h t _x18 _x24
  have h1 : p 2 2 := Classical.byContradiction (fun t => c691 h t _x18 _x24)
  have h2 : ¬ p 2 4 := fun t => c59 h h1 t _x18
  have h3 : ¬ p 2 3 := fun t => c58 h h1 t _x18
  have h4 : ¬ p 2 0 := fun t => c47 h t h1 _x18
  have h5 : ¬ p 2 1 := fun t => c53 h t h1 _x18
  have h6 : p 1 0 := Classical.byContradiction (fun t => c693 h t _x10 _x18 _x24)
  have h7 : p 0 1 := Classical.byContradiction (fun t => c653 h t h0 h5 h3 _x10)
  have h8 : p 1 1 := Classical.byContradiction (fun t => c467 h h6 h4 h3 h5 t h2)
  have h9 : p 1 5 := Classical.byContradiction (fun t => c507 h h5 h4 h3 t _x24 h7)
  exact c24 h h6 h8 h9
theorem c696 (_x7 : p 1 0) (_x10 : p 1 3) (_x17 : ¬ p 2 4) (_x16 : ¬ p 2 3) (_x13 : ¬ p 2 0) (_x14 : ¬ p 2 1) : False := by
  have h0 : ¬ p 1 1 := fun t => c22 h _x7 t _x10
  exact c467 h _x7 _x13 _x16 _x14 h0 _x17
theorem c697 (_x18 : p 2 5) (_x24 : ¬ p 3 5) : False := by
  have h0 : p 2 2 := Classical.byContradiction (fun t => c691 h t _x18 _x24)
  have h1 : ¬ p 2 1 := fun t => c53 h t h0 _x18
  have h2 : ¬ p 2 0 := fun t => c47 h t h0 _x18
  have h3 : ¬ p 2 3 := fun t => c58 h h0 t _x18
  have h4 : ¬ p 2 4 := fun t => c59 h h0 t _x18
  have h5 : ¬ p 1 4 := fun t => c694 h t _x18 _x24
  have h6 : p 1 3 := Classical.byContradiction (fun t => c695 h t _x18 _x24)
  have h7 : ¬ p 1 0 := fun t => c696 h t h6 h4 h3 h2 h1
  have h8 : p 0 3 := Classical.byContradiction (fun t => c659 h t h5 h3 h2 h7)
  have h9 : p 0 1 := Classical.byContradiction (fun t => c651 h h5 t h2 h1 h7)
  have h10 : ¬ p 0 0 := fun t => c2 h t h9 h8
  have h11 : ¬ p 0 2 := fun t => c11 h h9 t h8
  have h12 : p 1 5 := Classical.byContradiction (fun t => c507 h h1 h2 h3 t _x24 h9)
  have h13 : p 1 1 := Classical.byContradiction (fun t => c627 h h10 h4 h7 h1 t)
  have h14 : p 1 2 := Classical.byContradiction (fun t => c635 h h11 t h4 h2 h7)
  exact c33 h h13 h14 h12
theorem c700 (_x8 : ¬ p 1 1) (_x14 : ¬ p 2 1) (_x7 : ¬ p 1 0) (_x16 : ¬ p 2 3) (_x13 : ¬ p 2 0) (_x24 : ¬ p 3 5) : False := by
  have h0 : ¬ p 2 5 := fun t => c697 h t _x24
  have h1 : p 0 1 := Classical.byContradiction (fun t => c104 h t _x8 _x7 _x13 h0 _x24)
  have h2 : ¬ p 0 3 := fun t => c531 h h0 _x8 _x7 t _x14 _x13 _x24
  have h3 : p 0 0 := Classical.byContradiction (fun t => c84 h t _x7 _x8 _x14 h0 _x24)
  have h4 : p 1 5 := Classical.byContradiction (fun t => c507 h _x14 _x13 _x16 t _x24 h1)
  exact c525 h h0 _x8 h3 _x7 h2 _x13 h4 _x24
theorem c701 (_x14 : ¬ p 2 1) (_x7 : ¬ p 1 0) (_x16 : ¬ p 2 3) (_x10 : p 1 3) (_x13 : ¬ p 2 0) (_x24 : ¬ p 3 5) : False := by
  have h0 : p 1 1 := Classical.byContradiction (fun t => c700 h t _x14 _x7 _x16 _x13 _x24)
  have h1 : ¬ p 1 5 := fun t => c35 h h0 _x10 t
  have h2 : ¬ p 0 1 := fun t => c496 h h0 h1 t _x24
  exact c224 h h2 _x14 _x13 _x7 h1 _x24
theorem c702 (_x8 : p 1 1) (_x7 : ¬ p 1 0) (_x10 : p 1 3) (_x13 : ¬ p 2 0) (_x24 : ¬ p 3 5) : False := by
  have h0 : ¬ p 2 5 := fun t => c697 h t _x24
  have h1 : ¬ p 1 5 := fun t => c35 h _x8 _x10 t
  have h2 : ¬ p 1 4 := fun t => c34 h _x8 _x10 t
  have h3 : p 0 5 := Classical.byContradiction (fun t => c663 h t h2 h0 _x13 _x7)
  have h4 : p 0 0 := Classical.byContradiction (fun t => c650 h t h0 _x13 h2 h1)
  have h5 : p 0 4 := Classical.byContradiction (fun t => c164 h t h2 _x7 _x13 h0 _x24)
  exact c10 h h4 h5 h3
theorem c703 (_x12 : ¬ p 1 5) (_x2 : p 0 1) (_x14 : p 2 1) (_x7 : ¬ p 1 0) (_x16 : ¬ p 2 3) (_x13 : ¬ p 2 0) (_x24 : ¬ p 3 5) : False := by
  have h0 : p 0 3 := Classical.byContradiction (fun t => c264 h t _x16 _x13 _x7 _x12 _x24)
  have h1 : p 2 4 := Classical.byContradiction (fun t => c503 h _x13 t _x2 _x16 _x12 _x24)
  have h2 : p 2 2 := Classical.byContradiction (fun t => c508 h h0 t _x13 _x16 _x12 _x24 _x2)
  exact c52 h _x14 h2 h1
theorem c704 (_x7 : ¬ p 1 0) (_x16 : ¬ p 2 3) (_x10 : p 1 3) (_x13 : ¬ p 2 0) (_x24 : ¬ p 3 5) : False := by
  have h0 : ¬ p 2 5 := fun t => c697 h t _x24
  have h1 : p 2 1 := Classical.byContradiction (fun t => c701 h t _x7 _x16 _x10 _x13 _x24)
  have h2 : ¬ p 1 1 := fun t => c702 h t _x7 _x10 _x13 _x24
  have h3 : p 0 1 := Classical.byContradiction (fun t => c104 h t h2 _x7 _x13 h0 _x24)
  have h4 : p 1 5 := Classical.byContradiction (fun t => c703 h t h3 h1 _x7 _x16 _x13 _x24)
  have h5 : ¬ p 1 4 := fun t => c40 h _x10 t h4
  have h6 : ¬ p 1 2 := fun t => c38 h t _x10 h4
  exact c555 h h0 h6 h5 h2 _x7 _x13 _x24
theorem c705 (_x16 : ¬ p 2 3) (_x10 : p 1 3) (_x13 : ¬ p 2 0) (_x24 : ¬ p 3 5) : False := by
  have h0 : ¬ p 2 5 := fun t => c697 h t _x24
  have h1 : p 1 0 := Classical.byContradiction (fun t => c704 h t _x16 _x10 _x13 _x24)
  have h2 : ¬ p 1 5 := fun t => c29 h h1 _x10 t
  have h3 : ¬ p 1 4 := fun t => c28 h h1 _x10 t
  have h4 : ¬ p 1 2 := fun t => c25 h h1 t _x10
  have h5 : ¬ p 1 1 := fun t => c22 h h1 t _x10
  have h6 : p 0 3 := Classical.byContradiction (fun t => c662 h t h0 h2 h3 _x16)
  have h7 : p 0 0 := Classical.byContradiction (fun t => c650 h t h0 _x13 h3 h2)
  have h8 : ¬ p 0 1 := fun t => c2 h h7 t h6
  have h9 : p 2 4 := Classical.byContradiction (fun t => c634 h h0 h8 h2 h5 t)
  have h10 : p 2 1 := Classical.byContradiction (fun t => c654 h h0 h8 t h3 h2)
  have h11 : p 2 2 := Classical.byContradiction (fun t => c108 h h8 h5 h4 t h0 _x24)
  exact c52 h h10 h11 h9
theorem c706 (_x7 : p 1 0) (_x12 : ¬ p 1 5) (_x8 : ¬ p 1 1) (_x16 : p 2 3) (_x10 : p 1 3) (_x24 : ¬ p 3 5) : False := by
  have h0 : ¬ p 2 5 := fun t => c697 h t _x24
  have h1 : ¬ p 1 4 := fun t => c28 h _x7 _x10 t
  have h2 : ¬ p 1 2 := fun t => c25 h _x7 t _x10
  have h3 : ¬ p 0 1 := fun t => c497 h h2 _x16 _x12 _x24 t
  have h4 : p 2 4 := Classical.byContradiction (fun t => c634 h h0 h3 _x12 _x8 t)
  have h5 : p 2 1 := Classical.byContradiction (fun t => c654 h h0 h3 t h1 _x12)
  exact c54 h h5 _x16 h4
theorem c707 (_x12 : ¬ p 1 5) (_x8 : ¬ p 1 1) (_x10 : p 1 3) (_x13 : ¬ p 2 0) (_x24 : ¬ p 3 5) : False := by
  have h0 : p 2 3 := Classical.byContradiction (fun t => c705 h t _x10 _x13 _x24)
  have h1 : ¬ p 2 5 := fun t => c697 h t _x24
  have h2 : ¬ p 1 0 := fun t => c706 h t _x12 _x8 h0 _x10 _x24
  have h3 : p 0 1 := Classical.byContradiction (fun t => c104 h t _x8 h2 _x13 h1 _x24)
  have h4 : p 1 2 := Classical.byContradiction (fun t => c497 h t h0 _x12 _x24 h3)
  have h5 : ¬ p 0 4 := fun t => c498 h t h0 _x12 _x24 h3
  have h6 : ¬ p 1 4 := fun t => c37 h h4 _x10 t
  exact c164 h h5 h6 h2 _x13 h1 _x24
theorem c708 (_x8 : ¬ p 1 1) (_x10 : p 1 3) (_x13 : ¬ p 2 0) (_x24 : ¬ p 3 5) : False := by
  have h0 : ¬ p 2 5 := fun t => c697 h t _x24
  have h1 : p 1 5 := Classical.byContradiction (fun t => c707 h t _x8 _x10 _x13 _x24)
  have h2 : ¬ p 1 4 := fun t => c40 h _x10 t h1
  have h3 : ¬ p 1 2 := fun t => c38 h t _x10 h1
  have h4 : ¬ p 1 0 := fun t => c29 h t _x10 h1
  exact c555 h h0 h3 h2 _x8 h4 _x13 _x24
theorem c709 (_x10 : p 1 3) (_x13 : ¬ p 2 0) (_x24 : ¬ p 3 5) : False := by
  have h0 : p 1 1 := Classical.byContradiction (fun t => c708 h t _x10 _x13 _x24)
  have h1 : ¬ p 1 0 := fun t => c22 h t h0 _x10
  exact c702 h h0 h1 _x10 _x13 _x24
theorem c710 (_x11 : ¬ p 1 4) (_x12 : ¬ p 1 5) (_x7 : ¬ p 1 0) (_x13 : ¬ p 2 0) (_x24 : ¬ p 3 5) : False := by
  have h0 : ¬ p 2 5 := fun t => c697 h t _x24
  have h1 : p 0 5 := Classical.byContradiction (fun t => c663 h t _x11 h0 _x13 _x7)
  have h2 : p 0 0 := Classical.byContradiction (fun t => c650 h t h0 _x13 _x11 _x12)
  have h3 : p 0 4 := Classical.byContradiction (fun t => c164 h t _x11 _x7 _x13 h0 _x24)
  exact c10 h h2 h3 h1
theorem c711 (_x12 : ¬ p 1 5) (_x7 : ¬ p 1 0) (_x8 : p 1 1) (_x13 : ¬ p 2 0) (_x24 : ¬ p 3 5) : False := by
  have h0 : ¬ p 2 5 := fun t => c697 h t _x24
  have h1 : ¬ p 1 3 := fun t => c709 h t _x13 _x24
  have h2 : p 0 3 := Classical.byContradiction (fun t => c144 h t h1 _x7 _x13 h0 _x24)
  have h3 : ¬ p 0 1 := fun t => c496 h _x8 _x12 t _x24
  have h4 : p 2 1 := Classical.byContradiction (fun t => c224 h h3 t _x13 _x7 _x12 _x24)
  have h5 : p 1 4 := Classical.byContradiction (fun t => c710 h t _x12 _x7 _x13 _x24)
  have h6 : ¬ p 1 2 := fun t => c32 h _x8 t h5
  have h7 : p 0 2 := Classical.byContradiction (fun t => c124 h t h6 _x7 _x13 h0 _x24)
  have h8 : p 2 2 := Classical.byContradiction (fun t => c690 h _x13 h2 _x7 h6 _x12 t _x24)
  have h9 : ¬ p 0 4 := fun t => c17 h h7 h2 t
  have h10 : ¬ p 2 4 := fun t => c52 h h4 h8 t
  exact c284 h h9 h10 _x13 _x7 _x12 _x24
theorem c712 (_x7 : ¬ p 1 0) (_x8 : p 1 1) (_x13 : ¬ p 2 0) (_x24 : ¬ p 3 5) : False := by
  have h0 : ¬ p 2 5 := fun t => c697 h t _x24
  have h1 : p 1 5 := Classical.byContradiction (fun t => c711 h t _x7 _x8 _x13 _x24)
  have h2 : ¬ p 1 4 := fun t => c36 h _x8 t h1
  have h3 : ¬ p 1 2 := fun t => c33 h _x8 t h1
  have h4 : p 0 5 := Classical.byContradiction (fun t => c663 h t h2 h0 _x13 _x7)
  have h5 : p 0 4 := Classical.byContradiction (fun t => c164 h t h2 _x7 _x13 h0 _x24)
  have h6 : p 0 2 := Classical.byContradiction (fun t => c124 h t h3 _x7 _x13 h0 _x24)
  exact c19 h h6 h5 h4
theorem c713 (_x3 : ¬ p 0 2) (_x14 : p 2 1) (_x9 : ¬ p 1 2) (_x12 : ¬ p 1 5) (_x10 : ¬ p 1 3) (_x24 : ¬ p 3 5) : False := by
  have h0 : ¬ p 2 5 := fun t => c697 h t _x24
  have h1 : p 2 4 := Classical.byContradiction (fun t => c638 h _x3 _x9 h0 _x12 t)
  have h2 : p 2 3 := Classical.byContradiction (fun t => c132 h _x3 _x9 _x10 t h0 _x24)
  exact c54 h _x14 h2 h1
theorem c714 (_x8 : p 1 1) (_x13 : ¬ p 2 0) (_x24 : ¬ p 3 5) : False := by
  have h0 : ¬ p 1 3 := fun t => c709 h t _x13 _x24
  have h1 : ¬ p 2 5 := fun t => c697 h t _x24
  have h2 : p 1 0 := Classical.byContradiction (fun t => c712 h t _x8 _x13 _x24)
  have h3 : ¬ p 1 4 := fun t => c23 h h2 _x8 t
  have h4 : ¬ p 1 5 := fun t => c24 h h2 _x8 t
  have h5 : ¬ p 1 2 := fun t => c21 h h2 _x8 t
  have h6 : p 0 0 := Classical.byContradiction (fun t => c650 h t h1 _x13 h3 h4)
  have h7 : ¬ p 0 1 := fun t => c496 h _x8 h4 t _x24
  have h8 : p 2 1 := Classical.byContradiction (fun t => c654 h h1 h7 t h3 h4)
  have h9 : p 0 2 := Classical.byContradiction (fun t => c713 h t h8 h5 h4 h0 _x24)
  have h10 : ¬ p 0 5 := fun t => c7 h h6 h9 t
  have h11 : ¬ p 0 3 := fun t => c5 h h6 h9 t
  have h12 : p 2 2 := Classical.byContradiction (fun t => c665 h h10 h5 h1 t h3)
  have h13 : p 2 4 := Classical.byContradiction (fun t => c642 h h11 h1 h4 t h0)
  exact c52 h h8 h12 h13
theorem c715 (_x2 : ¬ p 0 1) (_x11 : ¬ p 1 4) (_x12 : ¬ p 1 5) (_x13 : ¬ p 2 0) (_x24 : ¬ p 3 5) : False := by
  have h0 : ¬ p 1 1 := fun t => c714 h t _x13 _x24
  have h1 : ¬ p 1 3 := fun t => c709 h t _x13 _x24
  have h2 : ¬ p 2 5 := fun t => c697 h t _x24
  have h3 : p 2 4 := Classical.byContradiction (fun t => c634 h h2 _x2 _x12 h0 t)
  have h4 : p 2 3 := Classical.byContradiction (fun t => c112 h _x2 h0 h1 t h2 _x24)
  have h5 : p 2 1 := Classical.byContradiction (fun t => c654 h h2 _x2 t _x11 _x12)
  exact c54 h h5 h4 h3
theorem c716 (_x11 : ¬ p 1 4) (_x12 : ¬ p 1 5) (_x13 : ¬ p 2 0) (_x24 : ¬ p 3 5) : False := by
  have h0 : ¬ p 1 1 := fun t => c714 h t _x13 _x24
  have h1 : ¬ p 1 3 := fun t => c709 h t _x13 _x24
  have h2 : ¬ p 2 5 := fun t => c697 h t _x24
  have h3 : p 0 0 := Classical.byContradiction (fun t => c650 h t h2 _x13 _x11 _x12)
  have h4 : p 0 1 := Classical.byContradiction (fun t => c715 h t _x11 _x12 _x13 _x24)
  have h5 : ¬ p 0 3 := fun t => c2 h h3 h4 t
  have h6 : ¬ p 0 4 := fun t => c3 h h3 h4 t
  have h7 : p 2 3 := Classical.byContradiction (fun t => c176 h h6 _x11 h1 t h2 _x24)
  have h8 : p 2 4 := Classical.byContradiction (fun t => c642 h h5 h2 _x12 t h1)
  have h9 : p 2 1 := Classical.byContradiction (fun t => c148 h h5 h1 h0 t h2 _x24)
  exact c54 h h9 h7 h8
theorem c717 (_x2 : p 0 1) (_x9 : ¬ p 1 2) (_x12 : ¬ p 1 5) (_x13 : ¬ p 2 0) (_x24 : ¬ p 3 5) : False := by
  have h0 : ¬ p 1 3 := fun t => c709 h t _x13 _x24
  have h1 : ¬ p 2 5 := fun t => c697 h t _x24
  have h2 : ¬ p 2 3 := fun t => c497 h _x9 t _x12 _x24 _x2
  have h3 : p 0 0 := Classical.byContradiction (fun t => c212 h t _x13 h2 h0 _x12 _x24)
  have h4 : p 0 2 := Classical.byContradiction (fun t => c132 h t _x9 h0 h2 h1 _x24)
  exact c1 h h3 _x2 h4
theorem c718 (_x12 : ¬ p 1 5) (_x7 : p 1 0) (_x13 : ¬ p 2 0) (_x24 : ¬ p 3 5) : False := by
  have h0 : ¬ p 1 1 := fun t => c714 h t _x13 _x24
  have h1 : ¬ p 1 3 := fun t => c709 h t _x13 _x24
  have h2 : ¬ p 2 5 := fun t => c697 h t _x24
  have h3 : p 1 4 := Classical.byContradiction (fun t => c716 h t _x12 _x13 _x24)
  have h4 : ¬ p 1 2 := fun t => c26 h _x7 t h3
  have h5 : ¬ p 0 1 := fun t => c717 h t h4 _x12 _x13 _x24
  have h6 : p 2 4 := Classical.byContradiction (fun t => c634 h h2 h5 _x12 h0 t)
  have h7 : p 2 3 := Classical.byContradiction (fun t => c112 h h5 h0 h1 t h2 _x24)
  have h8 : p 2 2 := Classical.byContradiction (fun t => c108 h h5 h0 h4 t h2 _x24)
  exact c57 h h8 h7 h6
theorem c719 (_x2 : ¬ p 0 1) (_x7 : p 1 0) (_x13 : ¬ p 2 0) (_x24 : ¬ p 3 5) : False := by
  have h0 : p 1 5 := Classical.byContradiction (fun t => c718 h t _x7 _x13 _x24)
  have h1 : ¬ p 1 2 := fun t => c27 h _x7 t h0
  have h2 : ¬ p 1 4 := fun t => c30 h _x7 t h0
  have h3 : ¬ p 1 1 := fun t => c714 h t _x13 _x24
  have h4 : ¬ p 1 3 := fun t => c709 h t _x13 _x24
  have h5 : ¬ p 2 5 := fun t => c697 h t _x24
  have h6 : p 2 3 := Classical.byContradiction (fun t => c112 h _x2 h3 h4 t h5 _x24)
  have h7 : p 2 2 := Classical.byContradiction (fun t => c108 h _x2 h3 h1 t h5 _x24)
  have h8 : p 2 4 := Classical.byContradiction (fun t => c116 h _x2 h3 h2 t h5 _x24)
  exact c57 h h7 h6 h8
theorem c720 (_x17 : p 2 4) (_x16 : p 2 3) (_x7 : p 1 0) (_x13 : ¬ p 2 0) (_x24 : ¬ p 3 5) : False := by
  have h0 : p 1 5 := Classical.byContradiction (fun t => c718 h t _x7 _x13 _x24)
  have h1 : ¬ p 1 2 := fun t => c27 h _x7 t h0
  have h2 : ¬ p 1 4 := fun t => c30 h _x7 t h0
  have h3 : ¬ p 1 1 := fun t => c714 h t _x13 _x24
  have h4 : ¬ p 1 3 := fun t => c709 h t _x13 _x24
  have h5 : ¬ p 2 5 := fun t => c697 h t _x24
  have h6 : ¬ p 2 2 := fun t => c57 h t _x16 _x17
  have h7 : ¬ p 2 1 := fun t => c54 h t _x16 _x17
  have h8 : p 0 3 := Classical.byContradiction (fun t => c510 h h4 t h6 h5 _x13 h0 _x24)
  have h9 : p 0 2 := Classical.byContradiction (fun t => c656 h t h2 h6 h7 h3)
  have h10 : p 0 0 := Classical.byContradiction (fun t => c648 h t h2 h6 h1 _x13)
  exact c5 h h10 h9 h8
theorem c721 (_x17 : ¬ p 2 4) (_x2 : p 0 1) (_x9 : ¬ p 1 2) (_x11 : ¬ p 1 4) (_x10 : ¬ p 1 3) (_x24 : ¬ p 3 5) : False := by
  have h0 : ¬ p 2 5 := fun t => c697 h t _x24
  have h1 : p 0 2 := Classical.byContradiction (fun t => c136 h t _x9 _x11 _x17 h0 _x24)
  have h2 : p 0 3 := Classical.byContradiction (fun t => c156 h t _x10 _x11 _x17 h0 _x24)
  exact c11 h _x2 h1 h2
theorem c722 (_x7 : p 1 0) (_x13 : ¬ p 2 0) (_x24 : ¬ p 3 5) : False := by
  have h0 : ¬ p 1 3 := fun t => c709 h t _x13 _x24
  have h1 : ¬ p 2 5 := fun t => c697 h t _x24
  have h2 : p 1 5 := Classical.byContradiction (fun t => c718 h t _x7 _x13 _x24)
  have h3 : ¬ p 1 4 := fun t => c30 h _x7 t h2
  have h4 : ¬ p 1 2 := fun t => c27 h _x7 t h2
  have h5 : p 0 1 := Classical.byContradiction (fun t => c719 h t _x7 _x13 _x24)
  have h6 : p 2 4 := Classical.byContradiction (fun t => c721 h t h5 h4 h3 h0 _x24)
  have h7 : ¬ p 2 3 := fun t => c720 h h6 t _x7 _x13 _x24
  have h8 : p 0 4 := Classical.byContradiction (fun t => c176 h t h3 h0 h7 h1 _x24)
  have h9 : p 0 2 := Classical.byContradiction (fun t => c132 h t h4 h0 h7 h1 _x24)
  exact c12 h h5 h9 h8
theorem c723 (_x13 : ¬ p 2 0) (_x24 : ¬ p 3 5) : False := by
  have h0 : ¬ p 2 5 := fun t => c697 h t _x24
  have h1 : ¬ p 1 3 := fun t => c709 h t _x13 _x24
  have h2 : ¬ p 1 1 := fun t => c714 h t _x13 _x24
  have h3 : ¬ p 1 0 := fun t => c722 h t _x13 _x24
  have h4 : p 0 3 := Classical.byContradiction (fun t => c144 h t h1 h3 _x13 h0 _x24)
  have h5 : p 0 1 := Classical.byContradiction (fun t => c104 h t h2 h3 _x13 h0 _x24)
  have h6 : ¬ p 0 4 := fun t => c551 h h0 t h1 h2 h3 _x13 _x24
  have h7 : p 2 1 := Classical.byContradiction (fun t => c531 h h0 h2 h3 h4 t _x13 _x24)
  have h8 : ¬ p 0 0 := fun t => c2 h t h5 h4
  have h9 : ¬ p 0 2 := fun t => c11 h h5 t h4
  have h10 : ¬ p 0 5 := fun t => c15 h h5 h4 t
  have h11 : p 1 4 := Classical.byContradiction (fun t => c164 h h6 t h3 _x13 h0 _x24)
  have h12 : p 2 3 := Classical.byContradiction (fun t => c92 h h8 h3 h1 t h0 _x24)
  have h13 : p 1 2 := Classical.byContradiction (fun t => c124 h h9 t h3 _x13 h0 _x24)
  have h14 : ¬ p 2 4 := fun t => c54 h h7 h12 t
  have h15 : ¬ p 1 5 := fun t => c39 h h13 h11 t
  exact c643 h h10 h15 h14 _x13 h3
theorem c724 (_x7 : ¬ p 1 0) (_x16 : p 2 3) (_x10 : ¬ p 1 3) (_x11 : p 1 4) (_x24 : ¬ p 3 5) : False := by
  have h0 : p 2 0 := Classical.byContradiction (fun t => c723 h t _x24)
  have h1 : ¬ p 2 4 := fun t => c48 h h0 _x16 t
  have h2 : ¬ p 2 1 := fun t => c42 h h0 t _x16
  have h3 : ¬ p 2 2 := fun t => c45 h h0 t _x16
  have h4 : ¬ p 2 5 := fun t => c697 h t _x24
  have h5 : ¬ p 1 5 := fun t => c572 h h4 _x7 h0 t _x24
  have h6 : p 0 0 := Classical.byContradiction (fun t => c630 h t h4 h1 _x7 h5)
  have h7 : p 0 3 := Classical.byContradiction (fun t => c642 h t h4 h5 h1 _x10)
  have h8 : ¬ p 0 2 := fun t => c5 h h6 t h7
  have h9 : p 1 1 := Classical.byContradiction (fun t => c248 h h8 h3 h2 t h5 _x24)
  have h10 : p 1 2 := Classical.byContradiction (fun t => c638 h h8 t h4 h5 h1)
  exact c32 h h9 h10 _x11
theorem c725 (_x16 : p 2 3) (_x10 : ¬ p 1 3) (_x11 : p 1 4) (_x24 : ¬ p 3 5) : False := by
  have h0 : p 2 0 := Classical.byContradiction (fun t => c723 h t _x24)
  have h1 : ¬ p 2 2 := fun t => c45 h h0 t _x16
  have h2 : ¬ p 2 1 := fun t => c42 h h0 t _x16
  have h3 : ¬ p 2 4 := fun t => c48 h h0 _x16 t
  have h4 : p 1 0 := Classical.byContradiction (fun t => c724 h t _x16 _x10 _x11 _x24)
  have h5 : ¬ p 1 1 := fun t => c23 h h4 t _x11
  exact c613 h _x11 h2 h3 _x16 h5 h4 h1 _x24
theorem c726 (_x7 : p 1 0) (_x10 : ¬ p 1 3) (_x11 : p 1 4) (_x24 : ¬ p 3 5) : False := by
  have h0 : ¬ p 2 3 := fun t => c725 h t _x10 _x11 _x24
  have h1 : p 2 0 := Classical.byContradiction (fun t => c723 h t _x24)
  have h2 : ¬ p 2 5 := fun t => c697 h t _x24
  have h3 : ¬ p 1 1 := fun t => c23 h _x7 t _x11
  have h4 : ¬ p 1 5 := fun t => c30 h _x7 _x11 t
  have h5 : ¬ p 1 2 := fun t => c26 h _x7 t _x11
  have h6 : p 0 1 := Classical.byContradiction (fun t => c112 h t h3 _x10 h0 h2 _x24)
  have h7 : ¬ p 2 4 := fun t => c506 h h1 t h0 h4 _x24 h6
  have h8 : p 0 3 := Classical.byContradiction (fun t => c642 h t h2 h4 h7 _x10)
  have h9 : p 0 2 := Classical.byContradiction (fun t => c638 h t h5 h2 h4 h7)
  have h10 : p 0 4 := Classical.byContradiction (fun t => c296 h t h7 h0 _x10 h4 _x24)
  exact c17 h h9 h8 h10
theorem c727 (_x17 : ¬ p 2 4) (_x12 : ¬ p 1 5) (_x16 : ¬ p 2 3) (_x10 : ¬ p 1 3) (_x24 : ¬ p 3 5) : False := by
  have h0 : ¬ p 2 5 := fun t => c697 h t _x24
  have h1 : p 0 5 := Classical.byContradiction (fun t => c646 h t _x12 _x17 _x16 _x10)
  have h2 : p 0 4 := Classical.byContradiction (fun t => c296 h t _x17 _x16 _x10 _x12 _x24)
  have h3 : p 0 3 := Classical.byContradiction (fun t => c642 h t h0 _x12 _x17 _x10)
  exact c20 h h3 h2 h1
theorem c728 (_x10 : ¬ p 1 3) (_x11 : p 1 4) (_x24 : ¬ p 3 5) : False := by
  have h0 : p 2 0 := Classical.byContradiction (fun t => c723 h t _x24)
  have h1 : ¬ p 2 5 := fun t => c697 h t _x24
  have h2 : ¬ p 2 3 := fun t => c725 h t _x10 _x11 _x24
  have h3 : ¬ p 1 0 := fun t => c726 h t _x10 _x11 _x24
  have h4 : ¬ p 1 5 := fun t => c572 h h1 h3 h0 t _x24
  have h5 : p 2 4 := Classical.byContradiction (fun t => c727 h t h4 h2 _x10 _x24)
  have h6 : ¬ p 2 1 := fun t => c43 h h0 t h5
  have h7 : ¬ p 0 1 := fun t => c506 h h0 h5 h2 h4 _x24 t
  exact c232 h h7 h6 h2 _x10 h4 _x24
theorem c729 (_x17 : p 2 4) (_x16 : ¬ p 2 3) (_x11 : p 1 4) (_x24 : ¬ p 3 5) : False := by
  have h0 : p 1 3 := Classical.byContradiction (fun t => c728 h t _x11 _x24)
  have h1 : ¬ p 1 2 := fun t => c37 h t h0 _x11
  have h2 : ¬ p 1 5 := fun t => c40 h h0 _x11 t
  have h3 : p 2 0 := Classical.byContradiction (fun t => c723 h t _x24)
  have h4 : ¬ p 2 1 := fun t => c43 h h3 t _x17
  have h5 : ¬ p 2 2 := fun t => c46 h h3 t _x17
  have h6 : ¬ p 0 1 := fun t => c506 h h3 _x17 _x16 h2 _x24 t
  exact c228 h h6 h4 h5 h1 h2 _x24
theorem c730 (_x17 : ¬ p 2 4) (_x8 : ¬ p 1 1) (_x7 : ¬ p 1 0) (_x9 : ¬ p 1 2) (_x12 : ¬ p 1 5) (_x18 : ¬ p 2 5) : False := by
  have h0 : p 0 0 := Classical.byContradiction (fun t => c630 h t _x18 _x17 _x7 _x12)
  have h1 : p 0 2 := Classical.byContradiction (fun t => c638 h t _x9 _x18 _x12 _x17)
  have h2 : p 0 1 := Classical.byContradiction (fun t => c676 h _x12 _x9 t _x7 _x17 _x8)
  exact c1 h h0 h2 h1
theorem c731 (_x11 : p 1 4) (_x24 : ¬ p 3 5) : False := by
  have h0 : p 2 0 := Classical.byContradiction (fun t => c723 h t _x24)
  have h1 : ¬ p 2 5 := fun t => c697 h t _x24
  have h2 : p 1 3 := Classical.byContradiction (fun t => c728 h t _x11 _x24)
  have h3 : ¬ p 1 5 := fun t => c40 h h2 _x11 t
  have h4 : ¬ p 1 2 := fun t => c37 h t h2 _x11
  have h5 : ¬ p 1 0 := fun t => c28 h t h2 _x11
  have h6 : ¬ p 1 1 := fun t => c34 h t h2 _x11
  have h7 : p 2 4 := Classical.byContradiction (fun t => c730 h t h6 h5 h4 h3 h1)
  have h8 : ¬ p 2 3 := fun t => c48 h h0 t h7
  exact c729 h h7 h8 _x11 _x24
theorem c732 (_x12 : ¬ p 1 5) (_x17 : p 2 4) (_x16 : ¬ p 2 3) (_x24 : ¬ p 3 5) : False := by
  have h0 : p 2 0 := Classical.byContradiction (fun t => c723 h t _x24)
  have h1 : ¬ p 2 1 := fun t => c43 h h0 t _x17
  have h2 : ¬ p 1 4 := fun t => c731 h t _x24
  have h3 : ¬ p 2 5 := fun t => c697 h t _x24
  have h4 : p 0 1 := Classical.byContradiction (fun t => c654 h h3 t h1 h2 _x12)
  exact c506 h h0 _x17 _x16 _x12 _x24 h4
theorem c733 (_x17 : p 2 4) (_x16 : ¬ p 2 3) (_x24 : ¬ p 3 5) : False := by
  have h0 : ¬ p 1 4 := fun t => c731 h t _x24
  have h1 : p 2 0 := Classical.byContradiction (fun t => c723 h t _x24)
  have h2 : ¬ p 2 5 := fun t => c697 h t _x24
  have h3 : ¬ p 2 1 := fun t => c43 h h1 t _x17
  have h4 : ¬ p 2 2 := fun t => c46 h h1 t _x17
  have h5 : p 1 5 := Classical.byContradiction (fun t => c732 h t _x17 _x16 _x24)
  have h6 : p 1 0 := Classical.byContradiction (fun t => c572 h h2 t h1 h5 _x24)
  have h7 : ¬ p 1 2 := fun t => c27 h h6 t h5
  have h8 : ¬ p 1 3 := fun t => c29 h h6 t h5
  have h9 : ¬ p 1 1 := fun t => c24 h h6 t h5
  have h10 : p 0 4 := Classical.byContradiction (fun t => c568 h t h8 h7 h0 h2 h1 _x24)
  have h11 : p 0 1 := Classical.byContradiction (fun t => c652 h h7 h0 h4 h3 t)
  have h12 : p 0 2 := Classical.byContradiction (fun t => c128 h t h7 h9 h3 h2 _x24)
  exact c12 h h11 h12 h10
theorem c734 (_x12 : p 1 5) (_x16 : ¬ p 2 3) (_x24 : ¬ p 3 5) : False := by
  have h0 : ¬ p 2 4 := fun t => c733 h t _x16 _x24
  have h1 : ¬ p 1 4 := fun t => c731 h t _x24
  have h2 : p 2 0 := Classical.byContradiction (fun t => c723 h t _x24)
  have h3 : ¬ p 2 5 := fun t => c697 h t _x24
  have h4 : p 1 0 := Classical.byContradiction (fun t => c572 h h3 t h2 _x12 _x24)
  have h5 : ¬ p 1 2 := fun t => c27 h h4 t _x12
  have h6 : ¬ p 1 3 := fun t => c29 h h4 t _x12
  have h7 : ¬ p 1 1 := fun t => c24 h h4 t _x12
  have h8 : ¬ p 0 1 := fun t => c721 h h0 t h5 h1 h6 _x24
  exact c112 h h8 h7 h6 _x16 h3 _x24
theorem c735 (_x2 : ¬ p 0 1) (_x16 : ¬ p 2 3) (_x24 : ¬ p 3 5) : False := by
  have h0 : ¬ p 2 4 := fun t => c733 h t _x16 _x24
  have h1 : ¬ p 1 5 := fun t => c734 h t _x16 _x24
  have h2 : p 1 3 := Classical.byContradiction (fun t => c727 h h0 h1 _x16 t _x24)
  have h3 : ¬ p 1 4 := fun t => c731 h t _x24
  have h4 : p 2 0 := Classical.byContradiction (fun t => c723 h t _x24)
  have h5 : ¬ p 2 5 := fun t => c697 h t _x24
  have h6 : p 1 1 := Classical.byContradiction (fun t => c634 h h5 _x2 h1 t h0)
  have h7 : p 2 1 := Classical.byContradiction (fun t => c654 h h5 _x2 t h3 h1)
  have h8 : ¬ p 1 2 := fun t => c31 h h6 t h2
  have h9 : ¬ p 1 0 := fun t => c22 h t h6 h2
  have h10 : ¬ p 2 2 := fun t => c41 h h4 h7 t
  have h11 : p 0 0 := Classical.byContradiction (fun t => c628 h t h8 h9 h10 h0)
  exact c564 h h8 h11 h3 h10 h5 h0 _x24
theorem c736 (_x16 : ¬ p 2 3) (_x24 : ¬ p 3 5) : False := by
  have h0 : ¬ p 1 4 := fun t => c731 h t _x24
  have h1 : ¬ p 2 5 := fun t => c697 h t _x24
  have h2 : ¬ p 2 4 := fun t => c733 h t _x16 _x24
  have h3 : ¬ p 1 5 := fun t => c734 h t _x16 _x24
  have h4 : p 0 3 := Classical.byContradiction (fun t => c276 h t _x16 h2 h0 h3 _x24)
  have h5 : p 1 3 := Classical.byContradiction (fun t => c727 h h2 h3 _x16 t _x24)
  have h6 : p 0 1 := Classical.byContradiction (fun t => c735 h t _x16 _x24)
  have h7 : ¬ p 0 0 := fun t => c2 h t h6 h4
  have h8 : ¬ p 0 2 := fun t => c11 h h6 t h4
  have h9 : p 1 0 := Classical.byContradiction (fun t => c96 h h7 t h0 h2 h1 _x24)
  have h10 : p 1 2 := Classical.byContradiction (fun t => c136 h h8 t h0 h2 h1 _x24)
  exact c25 h h9 h10 h5
theorem c737 (_x12 : ¬ p 1 5) (_x24 : ¬ p 3 5) : False := by
  have h0 : p 2 0 := Classical.byContradiction (fun t => c723 h t _x24)
  have h1 : p 2 3 := Classical.byContradiction (fun t => c736 h t _x24)
  have h2 : ¬ p 2 1 := fun t => c42 h h0 t h1
  have h3 : ¬ p 1 4 := fun t => c731 h t _x24
  have h4 : ¬ p 2 5 := fun t => c697 h t _x24
  have h5 : p 0 1 := Classical.byContradiction (fun t => c654 h h4 t h2 h3 _x12)
  have h6 : ¬ p 1 1 := fun t => c496 h t _x12 h5 _x24
  exact c474 h h1 _x12 h6 _x24 h5 h2
theorem c738 (_x24 : ¬ p 3 5) : False := by
  have h0 : ¬ p 2 5 := fun t => c697 h t _x24
  have h1 : p 2 0 := Classical.byContradiction (fun t => c723 h t _x24)
  have h2 : p 2 3 := Classical.byContradiction (fun t => c736 h t _x24)
  have h3 : ¬ p 2 2 := fun t => c45 h h1 t h2
  have h4 : ¬ p 2 4 := fun t => c48 h h1 h2 t
  have h5 : p 1 5 := Classical.byContradiction (fun t => c737 h t _x24)
  have h6 : p 1 0 := Classical.byContradiction (fun t => c572 h h0 t h1 h5 _x24)
  exact c563 h h6 h3 h0 h4 h5 _x24
theorem c739 (_x14 : ¬ p 2 1) (_x8 : ¬ p 1 1) (_x2 : p 0 1) (_x18 : ¬ p 2 5) (_x16 : p 2 3) (_x11 : ¬ p 1 4) : False := by
  have h0 : p 0 5 := Classical.byContradiction (fun t => c664 h t _x18 _x11 _x8 _x14)
  have h1 : ¬ p 0 2 := fun t => c13 h _x2 t h0
  have h2 : ¬ p 0 0 := fun t => c4 h t _x2 h0
  have h3 : p 2 2 := Classical.byContradiction (fun t => c656 h h1 _x11 t _x14 _x8)
  have h4 : p 2 0 := Classical.byContradiction (fun t => c647 h h2 _x11 _x8 t _x14)
  exact c45 h h4 h3 _x16
theorem c740 (_x1 : ¬ p 0 0) (_x15 : ¬ p 2 2) (_x17 : ¬ p 2 4) (_x13 : ¬ p 2 0) (_x8 : ¬ p 1 1) (_x12 : p 1 5) (_x11 : ¬ p 1 4) : False := by
  have h0 : p 3 5 := Classical.byContradiction (fun t => c738 h t)
  have h1 : p 3 1 := Classical.byContradiction (fun t => c213 h _x1 _x13 _x17 _x11 _x8 t)
  have h2 : p 1 2 := Classical.byContradiction (fun t => c648 h _x1 _x11 _x15 t _x13)
  have h3 : ¬ p 3 2 := fun t => c73 h h1 t h0
  have h4 : ¬ p 1 0 := fun t => c27 h t h2 _x12
  exact c94 h _x1 h4 _x11 _x17 _x15 h3
theorem c741 (_x8 : ¬ p 1 1) (_x2 : p 0 1) (_x18 : ¬ p 2 5) (_x12 : p 1 5) (_x16 : p 2 3) (_x11 : ¬ p 1 4) : False := by
  have h0 : p 2 1 := Classical.byContradiction (fun t => c739 h t _x8 _x2 _x18 _x16 _x11)
  have h1 : ¬ p 2 0 := fun t => c42 h t h0 _x16
  have h2 : ¬ p 2 4 := fun t => c54 h h0 _x16 t
  have h3 : ¬ p 2 2 := fun t => c51 h h0 t _x16
  have h4 : p 0 0 := Classical.byContradiction (fun t => c740 h t h3 h2 h1 _x8 _x12 _x11)
  have h5 : ¬ p 0 2 := fun t => c1 h h4 _x2 t
  have h6 : ¬ p 0 5 := fun t => c4 h h4 _x2 t
  have h7 : p 1 0 := Classical.byContradiction (fun t => c655 h h5 _x11 h3 t h1)
  have h8 : p 1 2 := Classical.byContradiction (fun t => c665 h h6 t _x18 h3 _x11)
  exact c27 h h7 h8 _x12
theorem c742 (_x14 : p 2 1) (_x9 : ¬ p 1 2) (_x7 : ¬ p 1 0) (_x10 : ¬ p 1 3) (_x16 : p 2 3) (_x11 : ¬ p 1 4) : False := by
  have h0 : ¬ p 2 0 := fun t => c42 h t _x14 _x16
  have h1 : ¬ p 2 4 := fun t => c54 h _x14 _x16 t
  have h2 : ¬ p 2 2 := fun t => c51 h _x14 t _x16
  have h3 : p 0 3 := Classical.byContradiction (fun t => c639 h t h1 _x10 h0 _x7)
  have h4 : p 0 0 := Classical.byContradiction (fun t => c648 h t _x11 h2 _x9 h0)
  have h5 : p 0 2 := Classical.byContradiction (fun t => c635 h t _x9 h1 h0 _x7)
  exact c5 h h4 h5 h3
theorem c743 (_x6 : ¬ p 0 5) (_x9 : ¬ p 1 2) (_x7 : ¬ p 1 0) (_x18 : ¬ p 2 5) (_x16 : p 2 3) (_x11 : ¬ p 1 4) : False := by
  have h0 : p 2 0 := Classical.byContradiction (fun t => c663 h _x6 _x11 _x18 t _x7)
  have h1 : p 2 2 := Classical.byContradiction (fun t => c665 h _x6 _x9 _x18 t _x11)
  exact c45 h h0 h1 _x16
theorem c744 (_x13 : p 2 0) (_x1 : ¬ p 0 0) (_x9 : ¬ p 1 2) (_x7 : ¬ p 1 0) (_x16 : p 2 3) : False := by
  have h0 : ¬ p 2 2 := fun t => c45 h _x13 t _x16
  have h1 : ¬ p 2 4 := fun t => c48 h _x13 _x16 t
  exact c628 h _x1 _x9 _x7 h0 h1
theorem c745 (_x2 : p 0 1) (_x18 : ¬ p 2 5) (_x11 : ¬ p 1 4) (_x12 : p 1 5) (_x16 : p 2 3) : False := by
  have h0 : p 1 1 := Classical.byContradiction (fun t => c741 h t _x2 _x18 _x12 _x16 _x11)
  have h1 : ¬ p 1 3 := fun t => c35 h h0 t _x12
  have h2 : ¬ p 1 0 := fun t => c24 h t h0 _x12
  have h3 : ¬ p 1 2 := fun t => c33 h h0 t _x12
  have h4 : p 0 5 := Classical.byContradiction (fun t => c743 h t h3 h2 _x18 _x16 _x11)
  have h5 : ¬ p 0 3 := fun t => c15 h _x2 t h4
  have h6 : ¬ p 0 0 := fun t => c4 h t _x2 h4
  have h7 : ¬ p 2 0 := fun t => c744 h t h6 h3 h2 _x16
  have h8 : p 2 4 := Classical.byContradiction (fun t => c639 h h5 t h1 h7 h2)
  have h9 : p 2 2 := Classical.byContradiction (fun t => c648 h h6 _x11 t h3 h7)
  exact c57 h h9 _x16 h8
theorem c746 (_x8 : p 1 1) (_x2 : ¬ p 0 1) (_x12 : p 1 5) (_x16 : p 2 3) (_x11 : ¬ p 1 4) : False := by
  have h0 : ¬ p 1 3 := fun t => c35 h _x8 t _x12
  have h1 : ¬ p 1 0 := fun t => c24 h t _x8 _x12
  have h2 : ¬ p 1 2 := fun t => c33 h _x8 t _x12
  have h3 : ¬ p 2 1 := fun t => c742 h t h2 h1 h0 _x16 _x11
  have h4 : p 2 0 := Classical.byContradiction (fun t => c651 h _x11 _x2 t h3 h1)
  have h5 : p 2 2 := Classical.byContradiction (fun t => c652 h h2 _x11 t h3 _x2)
  exact c45 h h4 h5 _x16
theorem c747 (_x13 : p 2 0) (_x18 : ¬ p 2 5) (_x12 : p 1 5) (_x16 : p 2 3) (_x11 : ¬ p 1 4) : False := by
  have h0 : ¬ p 0 1 := fun t => c745 h t _x18 _x11 _x12 _x16
  have h1 : ¬ p 1 1 := fun t => c746 h t h0 _x12 _x16 _x11
  have h2 : ¬ p 2 2 := fun t => c45 h _x13 t _x16
  have h3 : ¬ p 2 1 := fun t => c42 h _x13 t _x16
  have h4 : ¬ p 2 4 := fun t => c48 h _x13 _x16 t
  have h5 : p 1 2 := Classical.byContradiction (fun t => c632 h h0 t h2 h1 h4)
  have h6 : p 0 2 := Classical.byContradiction (fun t => c656 h t _x11 h2 h3 h1)
  have h7 : p 0 5 := Classical.byContradiction (fun t => c664 h t _x18 _x11 h1 h3)
  have h8 : ¬ p 1 3 := fun t => c38 h h5 t _x12
  have h9 : ¬ p 0 3 := fun t => c18 h h6 t h7
  exact c640 h h9 h4 h8 h3 h1
theorem c748 (_x7 : ¬ p 1 0) (_x13 : ¬ p 2 0) (_x8 : ¬ p 1 1) (_x2 : ¬ p 0 1) (_x16 : p 2 3) (_x11 : ¬ p 1 4) : False := by
  have h0 : p 2 1 := Classical.byContradiction (fun t => c651 h _x11 _x2 _x13 t _x7)
  have h1 : p 2 4 := Classical.byContradiction (fun t => c631 h _x13 _x2 _x7 _x8 t)
  exact c54 h h0 _x16 h1
theorem c749 (_x15 : ¬ p 2 2) (_x9 : ¬ p 1 2) (_x8 : ¬ p 1 1) (_x2 : ¬ p 0 1) (_x16 : p 2 3) (_x11 : ¬ p 1 4) : False := by
  have h0 : p 2 4 := Classical.byContradiction (fun t => c632 h _x2 _x9 _x15 _x8 t)
  have h1 : p 2 1 := Classical.byContradiction (fun t => c652 h _x9 _x11 _x15 t _x2)
  exact c54 h h1 _x16 h0
theorem c750 (_x18 : ¬ p 2 5) (_x12 : p 1 5) (_x11 : ¬ p 1 4) (_x16 : p 2 3) : False := by
  have h0 : ¬ p 0 1 := fun t => c745 h t _x18 _x11 _x12 _x16
  have h1 : ¬ p 1 1 := fun t => c746 h t h0 _x12 _x16 _x11
  have h2 : ¬ p 2 0 := fun t => c747 h t _x18 _x12 _x16 _x11
  have h3 : p 1 0 := Classical.byContradiction (fun t => c748 h t h2 h1 h0 _x16 _x11)
  have h4 : ¬ p 1 3 := fun t => c29 h h3 t _x12
  have h5 : ¬ p 1 2 := fun t => c27 h h3 t _x12
  have h6 : p 2 2 := Classical.byContradiction (fun t => c749 h t h5 h1 h0 _x16 _x11)
  have h7 : ¬ p 2 1 := fun t => c51 h t h6 _x16
  have h8 : ¬ p 2 4 := fun t => c57 h h6 _x16 t
  have h9 : p 0 0 := Classical.byContradiction (fun t => c647 h t _x11 h1 h2 h7)
  have h10 : p 0 2 := Classical.byContradiction (fun t => c636 h t h5 h7 h8 h1)
  have h11 : p 0 3 := Classical.byContradiction (fun t => c640 h t h8 h4 h7 h1)
  exact c5 h h9 h10 h11
theorem c751 (_x8 : ¬ p 1 1) (_x15 : ¬ p 2 2) (_x13 : ¬ p 2 0) (_x14 : ¬ p 2 1) (_x17 : ¬ p 2 4) (_x12 : p 1 5) (_x11 : ¬ p 1 4) : False := by
  have h0 : p 0 0 := Classical.byContradiction (fun t => c740 h t _x15 _x17 _x13 _x8 _x12 _x11)
  have h1 : p 0 2 := Classical.byContradiction (fun t => c656 h t _x11 _x15 _x14 _x8)
  have h2 : ¬ p 0 3 := fun t => c5 h h0 h1 t
  have h3 : ¬ p 0 1 := fun t => c1 h h0 t h1
  have h4 : p 1 3 := Classical.byContradiction (fun t => c640 h h2 _x17 t _x14 _x8)
  have h5 : p 1 2 := Classical.byContradiction (fun t => c632 h h3 t _x15 _x8 _x17)
  exact c38 h h5 h4 _x12
theorem c752 (_x15 : ¬ p 2 2) (_x13 : ¬ p 2 0) (_x11 : ¬ p 1 4) (_x14 : ¬ p 2 1) (_x17 : ¬ p 2 4) (_x12 : p 1 5) : False := by
  have h0 : p 1 1 := Classical.byContradiction (fun t => c751 h t _x15 _x13 _x14 _x17 _x12 _x11)
  have h1 : ¬ p 1 3 := fun t => c35 h h0 t _x12
  have h2 : ¬ p 1 0 := fun t => c24 h t h0 _x12
  have h3 : ¬ p 1 2 := fun t => c33 h h0 t _x12
  have h4 : p 0 3 := Classical.byContradiction (fun t => c641 h h3 t h1 _x17 _x15)
  exact c677 h _x11 h4 _x13 _x14 h2 _x15
theorem c753 (_x12 : p 1 5) (_x16 : p 2 3) (_x11 : ¬ p 1 4) : False := by
  have h0 : p 2 5 := Classical.byContradiction (fun t => c750 h t _x12 _x11 _x16)
  have h1 : ¬ p 2 4 := fun t => c60 h _x16 t h0
  have h2 : ¬ p 2 1 := fun t => c55 h t _x16 h0
  have h3 : ¬ p 2 0 := fun t => c49 h t _x16 h0
  have h4 : ¬ p 2 2 := fun t => c58 h t _x16 h0
  exact c752 h h4 h3 _x11 h2 h1 _x12
theorem c754 (_x9 : ¬ p 1 2) (_x13 : ¬ p 2 0) (_x15 : ¬ p 2 2) (_x17 : ¬ p 2 4) (_x14 : ¬ p 2 1) (_x12 : ¬ p 1 5) (_x11 : ¬ p 1 4) : False := by
  have h0 : p 0 5 := Classical.byContradiction (fun t => c645 h t _x12 _x17 _x15 _x9)
  have h1 : p 0 0 := Classical.byContradiction (fun t => c648 h t _x11 _x15 _x9 _x13)
  have h2 : p 0 1 := Classical.byContradiction (fun t => c652 h _x9 _x11 _x15 _x14 t)
  exact c4 h h1 h2 h0
theorem c755 (_x8 : p 1 1) (_x9 : p 1 2) (_x13 : ¬ p 2 0) (_x15 : ¬ p 2 2) (_x17 : ¬ p 2 4) (_x14 : ¬ p 2 1) (_x11 : ¬ p 1 4) : False := by
  have h0 : ¬ p 1 3 := fun t => c31 h _x8 _x9 t
  have h1 : ¬ p 1 0 := fun t => c21 h t _x8 _x9
  have h2 : p 0 3 := Classical.byContradiction (fun t => c639 h t _x17 h0 _x13 h1)
  exact c677 h _x11 h2 _x13 _x14 h1 _x15
theorem c756 (_x13 : ¬ p 2 0) (_x15 : ¬ p 2 2) (_x11 : ¬ p 1 4) (_x17 : ¬ p 2 4) (_x14 : ¬ p 2 1) (_x12 : ¬ p 1 5) : False := by
  have h0 : p 1 2 := Classical.byContradiction (fun t => c754 h t _x13 _x15 _x17 _x14 _x12 _x11)
  have h1 : ¬ p 1 1 := fun t => c755 h t h0 _x13 _x15 _x17 _x14 _x11
  have h2 : p 0 5 := Classical.byContradiction (fun t => c644 h t _x12 h1 _x14 _x17)
  have h3 : p 0 0 := Classical.byContradiction (fun t => c647 h t _x11 h1 _x13 _x14)
  have h4 : p 0 2 := Classical.byContradiction (fun t => c656 h t _x11 _x15 _x14 h1)
  exact c7 h h3 h4 h2
theorem c757 (_x15 : ¬ p 2 2) (_x17 : ¬ p 2 4) (_x14 : ¬ p 2 1) (_x16 : p 2 3) (_x11 : ¬ p 1 4) : False := by
  have h0 : p 3 5 := Classical.byContradiction (fun t => c738 h t)
  have h1 : ¬ p 1 5 := fun t => c753 h t _x16 _x11
  have h2 : p 2 0 := Classical.byContradiction (fun t => c756 h t _x15 _x11 _x17 _x14 h1)
  have h3 : ¬ p 2 5 := fun t => c49 h h2 _x16 t
  have h4 : p 0 1 := Classical.byContradiction (fun t => c654 h h3 t _x14 _x11 h1)
  have h5 : p 0 2 := Classical.byContradiction (fun t => c658 h h3 t _x15 h1 _x11)
  have h6 : ¬ p 0 4 := fun t => c12 h h4 h5 t
  have h7 : p 3 1 := Classical.byContradiction (fun t => c178 h h6 _x11 h1 h3 _x14 t)
  have h8 : p 3 2 := Classical.byContradiction (fun t => c179 h h6 _x11 h1 h3 _x15 t)
  exact c73 h h7 h8 h0
theorem c758 (_x17 : ¬ p 2 4) (_x14 : ¬ p 2 1) (_x16 : p 2 3) (_x11 : ¬ p 1 4) : False := by
  have h0 : p 3 5 := Classical.byContradiction (fun t => c738 h t)
  have h1 : ¬ p 1 5 := fun t => c753 h t _x16 _x11
  have h2 : p 2 2 := Classical.byContradiction (fun t => c757 h t _x17 _x14 _x16 _x11)
  have h3 : ¬ p 2 5 := fun t => c58 h h2 _x16 t
  have h4 : ¬ p 2 0 := fun t => c45 h t h2 _x16
  have h5 : p 0 1 := Classical.byContradiction (fun t => c654 h h3 t _x14 _x11 h1)
  have h6 : p 0 0 := Classical.byContradiction (fun t => c650 h t h3 h4 _x11 h1)
  have h7 : p 3 1 := Classical.byContradiction (fun t => c390 h _x14 h6 h1 _x11 _x17 h3 t)
  have h8 : ¬ p 0 4 := fun t => c3 h h6 h5 t
  have h9 : ¬ p 3 0 := fun t => c64 h t h7 h0
  exact c177 h h8 _x11 h1 h3 h4 h9
theorem c759 (_x14 : ¬ p 2 1) (_x16 : p 2 3) (_x11 : ¬ p 1 4) : False := by
  have h0 : ¬ p 1 5 := fun t => c753 h t _x16 _x11
  have h1 : p 2 4 := Classical.byContradiction (fun t => c758 h t _x14 _x16 _x11)
  have h2 : ¬ p 2 0 := fun t => c48 h t _x16 h1
  have h3 : ¬ p 2 5 := fun t => c60 h _x16 h1 t
  have h4 : ¬ p 2 2 := fun t => c57 h t _x16 h1
  have h5 : p 0 1 := Classical.byContradiction (fun t => c654 h h3 t _x14 _x11 h0)
  have h6 : p 0 2 := Classical.byContradiction (fun t => c658 h h3 t h4 h0 _x11)
  have h7 : p 0 0 := Classical.byContradiction (fun t => c650 h t h3 h2 _x11 h0)
  exact c1 h h7 h5 h6
theorem c760 (_x16 : p 2 3) (_x11 : ¬ p 1 4) : False := by
  have h0 : ¬ p 1 5 := fun t => c753 h t _x16 _x11
  have h1 : p 2 1 := Classical.byContradiction (fun t => c759 h t _x16 _x11)
  have h2 : ¬ p 2 5 := fun t => c55 h h1 _x16 t
  have h3 : ¬ p 2 0 := fun t => c42 h t h1 _x16
  have h4 : ¬ p 2 4 := fun t => c54 h h1 _x16 t
  have h5 : ¬ p 2 2 := fun t => c51 h h1 t _x16
  have h6 : p 0 2 := Classical.byContradiction (fun t => c658 h h2 t h5 h0 _x11)
  have h7 : p 0 0 := Classical.byContradiction (fun t => c650 h t h2 h3 _x11 h0)
  have h8 : ¬ p 0 5 := fun t => c7 h h7 h6 t
  have h9 : ¬ p 0 3 := fun t => c5 h h7 h6 t
  have h10 : p 1 0 := Classical.byContradiction (fun t => c663 h h8 _x11 h2 h3 t)
  have h11 : p 1 2 := Classical.byContradiction (fun t => c665 h h8 t h2 h5 _x11)
  have h12 : p 1 3 := Classical.byContradiction (fun t => c642 h h9 h2 h0 h4 t)
  exact c25 h h10 h11 h12
theorem c762 (_x6 : ¬ p 0 5) (_x13 : ¬ p 2 0) (_x15 : ¬ p 2 2) (_x17 : ¬ p 2 4) (_x12 : ¬ p 1 5) (_x16 : ¬ p 2 3) : False := by
  have h0 : p 1 3 := Classical.byContradiction (fun t => c646 h _x6 _x12 _x17 _x16 t)
  have h1 : p 1 0 := Classical.byContradiction (fun t => c643 h _x6 _x12 _x17 _x13 t)
  have h2 : p 1 2 := Classical.byContradiction (fun t => c645 h _x6 _x12 _x17 _x15 t)
  exact c25 h h1 h2 h0
theorem c763 (_x1 : p 0 0) (_x6 : p 0 5) (_x13 : ¬ p 2 0) (_x15 : ¬ p 2 2) (_x11 : ¬ p 1 4) : False := by
  have h0 : ¬ p 2 3 := fun t => c760 h t _x11
  have h1 : ¬ p 0 2 := fun t => c7 h _x1 t _x6
  have h2 : ¬ p 0 3 := fun t => c9 h _x1 t _x6
  have h3 : p 1 3 := Classical.byContradiction (fun t => c657 h h1 _x11 t _x15 h0)
  have h4 : p 1 0 := Classical.byContradiction (fun t => c655 h h1 _x11 _x15 t _x13)
  have h5 : p 1 2 := Classical.byContradiction (fun t => c661 h h2 t h0 _x15 _x11)
  exact c25 h h4 h5 h3
theorem c764 (_x13 : ¬ p 2 0) (_x15 : ¬ p 2 2) (_x17 : ¬ p 2 4) (_x12 : ¬ p 1 5) (_x11 : ¬ p 1 4) : False := by
  have h0 : ¬ p 2 3 := fun t => c760 h t _x11
  have h1 : p 0 5 := Classical.byContradiction (fun t => c762 h t _x13 _x15 _x17 _x12 h0)
  have h2 : ¬ p 0 0 := fun t => c763 h t h1 _x13 _x15 _x11
  have h3 : p 1 3 := Classical.byContradiction (fun t => c649 h h2 _x11 t _x13 h0)
  have h4 : p 1 2 := Classical.byContradiction (fun t => c648 h h2 _x11 _x15 t _x13)
  have h5 : ¬ p 1 0 := fun t => c25 h t h4 h3
  have h6 : ¬ p 1 1 := fun t => c31 h t h4 h3
  have h7 : p 0 2 := Classical.byContradiction (fun t => c655 h t _x11 _x15 h5 _x13)
  have h8 : p 0 1 := Classical.byContradiction (fun t => c631 h _x13 t h5 h6 _x17)
  exact c13 h h8 h7 h1
end A5.Gap4
