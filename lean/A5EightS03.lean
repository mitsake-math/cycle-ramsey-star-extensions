import A5EightS02
namespace A5.Eight
variable {p : P} {q : Q} (h : Bad p q)
include h
theorem c669 (_x10 : ¬ p 1 2) (_x17 : ¬ p 2 2) (_x30 : ¬ q 1 4) (_x31 : q 1 5) (_x16 : ¬ p 2 1) (_x32 : ¬ q 1 6) (_x36 : q 2 6) (_x39 : q 3 6) : False := by
  have h0 : ¬ p 0 5 := fun t => c445 h t _x32
  have h1 : ¬ p 1 5 := fun t => c668 h t _x17 _x30 _x31 _x16 h0 _x39
  have h2 : ¬ p 0 3 := fun t => c441 h t _x30
  have h3 : ¬ p 0 2 := fun t => c440 h t _x32
  have h4 : p 1 6 := Classical.byContradiction (fun t => c396 h _x31 h0 h2 _x39 t _x10 _x17 _x16)
  have h5 : p 2 3 := Classical.byContradiction (fun t => c492 h _x31 h1 _x10 _x36 h2 t _x16)
  have h6 : ¬ p 1 0 := fun t => c156 h h4 t
  have h7 : ¬ p 2 4 := fun t => c265 h h5 t
  have h8 : ¬ p 2 0 := fun t => c273 h t h5 _x30
  have h9 : ¬ p 2 5 := fun t => c324 h h5 t _x30
  have h10 : ¬ q 0 4 := fun t => c402 h t h7 _x16 _x31 h0 h3 _x10 h6
  have h11 : p 1 3 := Classical.byContradiction (fun t => c481 h h6 t _x39 _x31 h9 h8)
  exact c191 h h11 h4 h10
theorem c670 (_x17 : ¬ p 2 2) (_x30 : ¬ q 1 4) (_x31 : q 1 5) (_x16 : ¬ p 2 1) (_x32 : ¬ q 1 6) (_x36 : q 2 6) (_x39 : q 3 6) : False := by
  have h0 : ¬ p 0 3 := fun t => c441 h t _x30
  have h1 : ¬ p 0 5 := fun t => c445 h t _x32
  have h2 : p 1 2 := Classical.byContradiction (fun t => c669 h t _x17 _x30 _x31 _x16 _x32 _x36 _x39)
  have h3 : ¬ p 1 1 := fun t => c151 h t h2
  have h4 : ¬ p 1 3 := fun t => c152 h h2 t
  have h5 : ¬ p 1 0 := fun t => c160 h t h2 _x32
  have h6 : p 2 5 := Classical.byContradiction (fun t => c494 h _x31 t _x17 _x36 h0 h4 h3)
  have h7 : ¬ p 2 6 := fun t => c267 h h6 t
  have h8 : ¬ p 2 0 := fun t => c277 h t h6 _x32
  exact c382 h h5 h3 _x31 h1 h0 _x39 h7 h8
theorem c671 (_x10 : p 1 2) (_x15 : ¬ p 2 0) (_x18 : ¬ p 2 3) (_x31 : q 1 5) (_x32 : ¬ q 1 6) (_x39 : q 3 6) : False := by
  have h0 : ¬ p 0 5 := fun t => c445 h t _x32
  have h1 : ¬ p 1 1 := fun t => c151 h t _x10
  have h2 : ¬ p 1 0 := fun t => c160 h t _x10 _x32
  exact c478 h h2 h1 _x31 h0 _x39 _x18 _x15
theorem c672 (_x16 : ¬ p 2 1) (_x32 : ¬ q 1 6) (_x41 : q 4 6) (_x36 : q 2 6) (_x39 : q 3 6) : False := by
  have h0 : q 1 5 := Classical.byContradiction (fun t => c663 h t _x16 _x32 _x36 _x39 _x41)
  have h1 : ¬ q 1 4 := fun t => c667 h t _x16 _x32 _x36 _x39 _x41
  have h2 : ¬ p 0 3 := fun t => c441 h t h1
  have h3 : p 2 2 := Classical.byContradiction (fun t => c670 h t h1 h0 _x16 _x32 _x36 _x39)
  have h4 : ¬ p 2 3 := fun t => c264 h h3 t
  have h5 : ¬ p 2 0 := fun t => c272 h t h3 _x32
  have h6 : ¬ p 2 5 := fun t => c296 h h3 t h1
  have h7 : ¬ p 1 2 := fun t => c671 h t h5 h4 h0 _x32 _x39
  have h8 : p 1 5 := Classical.byContradiction (fun t => c492 h h0 t h7 _x36 h2 h4 _x16)
  have h9 : ¬ p 1 0 := fun t => c165 h t h8 _x32
  have h10 : ¬ p 1 3 := fun t => c212 h t h8 h1
  exact c481 h h9 h10 _x39 h0 h6 h5
theorem c673 (_x11 : p 1 3) (_x30 : ¬ q 1 4) (_x9 : p 1 1) (_x18 : ¬ p 2 3) (_x15 : ¬ p 2 0) (_x6 : ¬ p 0 5) (_x34 : q 2 4) : False := by
  have h0 : ¬ p 0 3 := fun t => c441 h t _x30
  have h1 : ¬ p 1 4 := fun t => c153 h _x11 t
  have h2 : ¬ p 1 5 := fun t => c212 h _x11 t _x30
  have h3 : q 0 2 := Classical.byContradiction (fun t => c172 h _x9 _x11 t)
  exact c397 h h3 _x34 h1 h2 _x6 h0 _x18 _x15
theorem c674 (_x30 : ¬ q 1 4) (_x9 : p 1 1) (_x18 : ¬ p 2 3) (_x10 : ¬ p 1 2) (_x31 : q 1 5) (_x16 : p 2 1) (_x6 : ¬ p 0 5) (_x34 : q 2 4) (_x35 : q 2 5) (_x36 : q 2 6) (_x39 : q 3 6) : False := by
  have h0 : ¬ p 2 0 := fun t => c262 h t _x16
  have h1 : ¬ p 0 3 := fun t => c441 h t _x30
  have h2 : ¬ p 1 3 := fun t => c673 h t _x30 _x9 _x18 h0 _x6 _x34
  have h3 : p 2 5 := Classical.byContradiction (fun t => c626 h h2 t _x16 h1 _x31 _x36 _x39)
  have h4 : ¬ p 2 6 := fun t => c267 h h3 t
  have h5 : q 0 4 := Classical.byContradiction (fun t => c288 h _x16 h3 t)
  have h6 : ¬ q 0 3 := fun t => c471 h t h2 _x10 _x35 _x6 h4 h0
  have h7 : p 1 4 := Classical.byContradiction (fun t => c482 h h5 t _x10 _x36 h1 _x18 h0)
  exact c174 h _x9 h7 h6
theorem c675 (_x18 : ¬ p 2 3) (_x8 : ¬ p 1 0) (_x10 : ¬ p 1 2) (_x31 : q 1 5) (_x16 : p 2 1) (_x6 : ¬ p 0 5) (_x34 : q 2 4) (_x35 : q 2 5) (_x36 : q 2 6) (_x39 : q 3 6) : False := by
  have h0 : ¬ p 2 0 := fun t => c262 h t _x16
  have h1 : p 1 1 := Classical.byContradiction (fun t => c478 h _x8 t _x31 _x6 _x39 _x18 h0)
  have h2 : q 1 4 := Classical.byContradiction (fun t => c674 h t h1 _x18 _x10 _x31 _x16 _x6 _x34 _x35 _x36 _x39)
  have h3 : p 2 4 := Classical.byContradiction (fun t => c470 h _x8 _x10 _x36 h2 t h0)
  have h4 : ¬ p 2 5 := fun t => c266 h h3 t
  have h5 : ¬ p 2 6 := fun t => c250 h _x16 h3 t
  have h6 : p 1 3 := Classical.byContradiction (fun t => c481 h _x8 t _x39 _x31 h4 h0)
  have h7 : ¬ p 1 4 := fun t => c153 h h6 t
  have h8 : ¬ p 1 5 := fun t => c135 h h1 h6 t
  have h9 : q 0 2 := Classical.byContradiction (fun t => c172 h h1 h6 t)
  exact c488 h h9 _x34 h7 h8 _x6 h5 h0
theorem c676 (_x8 : ¬ p 1 0) (_x10 : ¬ p 1 2) (_x31 : q 1 5) (_x16 : p 2 1) (_x6 : ¬ p 0 5) (_x34 : q 2 4) (_x35 : q 2 5) (_x36 : q 2 6) (_x39 : q 3 6) : False := by
  have h0 : ¬ p 2 0 := fun t => c262 h t _x16
  have h1 : p 2 3 := Classical.byContradiction (fun t => c675 h t _x8 _x10 _x31 _x16 _x6 _x34 _x35 _x36 _x39)
  have h2 : ¬ p 2 4 := fun t => c246 h _x16 h1 t
  have h3 : ¬ p 2 5 := fun t => c247 h _x16 h1 t
  have h4 : q 0 2 := Classical.byContradiction (fun t => c284 h _x16 h1 t)
  have h5 : ¬ p 2 6 := fun t => c248 h _x16 h1 t
  have h6 : ¬ q 1 4 := fun t => c470 h _x8 _x10 _x36 t h2 h0
  have h7 : p 1 3 := Classical.byContradiction (fun t => c481 h _x8 t _x39 _x31 h3 h0)
  have h8 : ¬ p 1 4 := fun t => c153 h h7 t
  have h9 : ¬ p 1 5 := fun t => c212 h h7 t h6
  exact c488 h h4 _x34 h8 h9 _x6 h5 h0
theorem c677 (_x10 : ¬ p 1 2) (_x31 : q 1 5) (_x16 : p 2 1) (_x6 : ¬ p 0 5) (_x3 : ¬ p 0 2) (_x34 : q 2 4) (_x35 : q 2 5) (_x36 : q 2 6) (_x39 : q 3 6) : False := by
  have h0 : ¬ p 2 2 := fun t => c263 h _x16 t
  have h1 : ¬ p 2 0 := fun t => c262 h t _x16
  have h2 : p 1 0 := Classical.byContradiction (fun t => c676 h t _x10 _x31 _x16 _x6 _x34 _x35 _x36 _x39)
  have h3 : ¬ p 1 1 := fun t => c150 h h2 t
  have h4 : ¬ p 1 6 := fun t => c156 h t h2
  have h5 : ¬ q 0 3 := fun t => c496 h t _x39 h3 _x10 h0 h1
  have h6 : p 2 3 := Classical.byContradiction (fun t => c386 h _x31 _x6 _x3 h0 t _x39 h4 h3)
  have h7 : ¬ p 2 6 := fun t => c336 h t _x16 h5
  have h8 : q 0 2 := Classical.byContradiction (fun t => c284 h _x16 h6 t)
  exact c486 h h8 _x35 _x6 h3 h4 h7 h1
theorem c678 (_x31 : q 1 5) (_x16 : p 2 1) (_x32 : ¬ q 1 6) (_x34 : q 2 4) (_x35 : q 2 5) (_x36 : q 2 6) (_x39 : q 3 6) : False := by
  have h0 : ¬ p 2 0 := fun t => c262 h t _x16
  have h1 : ¬ p 0 5 := fun t => c445 h t _x32
  have h2 : ¬ p 0 2 := fun t => c440 h t _x32
  have h3 : p 1 2 := Classical.byContradiction (fun t => c677 h t _x31 _x16 h1 h2 _x34 _x35 _x36 _x39)
  have h4 : ¬ p 1 3 := fun t => c152 h h3 t
  have h5 : ¬ p 1 0 := fun t => c160 h t h3 _x32
  have h6 : p 2 3 := Classical.byContradiction (fun t => c671 h h3 h0 t _x31 _x32 _x39)
  have h7 : p 2 5 := Classical.byContradiction (fun t => c481 h h5 h4 _x39 _x31 t h0)
  exact c247 h _x16 h6 h7
theorem c680 (_x21 : ¬ p 2 6) (_x8 : ¬ p 1 0) (_x5 : ¬ p 0 4) (_x16 : p 2 1) (_x6 : ¬ p 0 5) (_x3 : ¬ p 0 2) (_x34 : q 2 4) (_x35 : q 2 5) (_x36 : q 2 6) : False := by
  have h0 : ¬ p 0 1 := fun t => c437 h t
  have h1 : ¬ p 0 6 := fun t => c438 h t
  have h2 : p 0 3 := Classical.byContradiction (fun t => c2 h h0 _x3 t _x5 _x6 h1)
  have h3 : q 1 4 := Classical.byContradiction (fun t => c441 h h2 t)
  have h4 : ¬ p 2 0 := fun t => c262 h t _x16
  have h5 : p 1 1 := Classical.byContradiction (fun t => c361 h _x8 t h3 _x5 _x3 _x36 _x21 h4)
  have h6 : ¬ p 1 2 := fun t => c151 h h5 t
  have h7 : p 2 4 := Classical.byContradiction (fun t => c508 h h5 h4 t h3 _x36)
  have h8 : q 0 3 := Classical.byContradiction (fun t => c286 h _x16 h7 t)
  have h9 : p 1 3 := Classical.byContradiction (fun t => c471 h h8 t h6 _x35 _x6 _x21 h4)
  have h10 : ¬ p 1 4 := fun t => c153 h h9 t
  have h11 : ¬ p 1 5 := fun t => c135 h h5 h9 t
  have h12 : q 0 2 := Classical.byContradiction (fun t => c172 h h5 h9 t)
  exact c488 h h12 _x34 h10 h11 _x6 _x21 h4
theorem c681 (_x8 : ¬ p 1 0) (_x31 : ¬ q 1 5) (_x16 : p 2 1) (_x6 : ¬ p 0 5) (_x3 : ¬ p 0 2) (_x34 : q 2 4) (_x35 : q 2 5) (_x36 : q 2 6) : False := by
  have h0 : ¬ p 0 1 := fun t => c437 h t
  have h1 : ¬ p 0 6 := fun t => c438 h t
  have h2 : ¬ p 0 4 := fun t => c443 h t _x31
  have h3 : p 0 3 := Classical.byContradiction (fun t => c2 h h0 _x3 t h2 _x6 h1)
  have h4 : q 1 4 := Classical.byContradiction (fun t => c441 h h3 t)
  have h5 : ¬ p 2 0 := fun t => c262 h t _x16
  have h6 : p 2 6 := Classical.byContradiction (fun t => c680 h t _x8 h2 _x16 _x6 _x3 _x34 _x35 _x36)
  have h7 : ¬ p 2 5 := fun t => c267 h t h6
  have h8 : ¬ p 2 4 := fun t => c328 h t h6 _x31
  have h9 : q 0 3 := Classical.byContradiction (fun t => c336 h h6 _x16 t)
  have h10 : p 1 2 := Classical.byContradiction (fun t => c470 h _x8 t _x36 h4 h8 h5)
  have h11 : ¬ p 1 1 := fun t => c508 h t h5 h8 h4 _x36
  have h12 : p 1 3 := Classical.byContradiction (fun t => c378 h h9 t h11 h4 h2 _x6 h7 h5)
  exact c152 h h10 h12
theorem c682 (_x34 : q 2 4) (_x35 : q 2 5) (_x41 : q 4 6) (_x39 : q 3 6) (_x36 : q 2 6) : False := by
  have h0 : ¬ p 0 1 := fun t => c437 h t
  have h1 : ¬ p 0 6 := fun t => c438 h t
  have h2 : ¬ q 1 6 := fun t => c653 h t _x34 _x41 _x39 _x35 _x36
  have h3 : ¬ p 0 2 := fun t => c440 h t h2
  have h4 : ¬ p 0 5 := fun t => c445 h t h2
  have h5 : p 2 1 := Classical.byContradiction (fun t => c672 h t h2 _x41 _x36 _x39)
  have h6 : ¬ p 2 0 := fun t => c262 h t h5
  have h7 : ¬ p 2 2 := fun t => c263 h h5 t
  have h8 : ¬ q 1 5 := fun t => c678 h t h5 h2 _x34 _x35 _x36 _x39
  have h9 : ¬ p 0 4 := fun t => c443 h t h8
  have h10 : p 0 3 := Classical.byContradiction (fun t => c2 h h0 h3 t h9 h4 h1)
  have h11 : q 1 4 := Classical.byContradiction (fun t => c441 h h10 t)
  have h12 : p 1 0 := Classical.byContradiction (fun t => c681 h t h8 h5 h4 h3 _x34 _x35 _x36)
  have h13 : ¬ p 1 1 := fun t => c150 h h12 t
  have h14 : ¬ p 1 6 := fun t => c156 h t h12
  have h15 : ¬ p 1 2 := fun t => c160 h h12 t h2
  have h16 : ¬ p 1 5 := fun t => c165 h h12 t h2
  have h17 : ¬ q 0 3 := fun t => c496 h t _x39 h13 h15 h7 h6
  have h18 : p 2 5 := Classical.byContradiction (fun t => c371 h h11 h9 h4 t h7 _x36 h14 h13)
  have h19 : ¬ p 2 6 := fun t => c336 h t h5 h17
  have h20 : q 0 4 := Classical.byContradiction (fun t => c288 h h5 h18 t)
  exact c473 h h20 h11 h4 h16 h14 h19 h6
theorem c683 (_x8 : p 1 0) (_x5 : ¬ p 0 4) (_x16 : p 2 1) (_x32 : ¬ q 1 6) (_x36 : q 2 6) (_x39 : q 3 6) : False := by
  have h0 : ¬ p 0 1 := fun t => c437 h t
  have h1 : ¬ p 0 6 := fun t => c438 h t
  have h2 : ¬ p 0 2 := fun t => c440 h t _x32
  have h3 : ¬ p 0 5 := fun t => c445 h t _x32
  have h4 : p 0 3 := Classical.byContradiction (fun t => c2 h h0 h2 t _x5 h3 h1)
  have h5 : q 1 4 := Classical.byContradiction (fun t => c441 h h4 t)
  have h6 : ¬ p 2 2 := fun t => c263 h _x16 t
  have h7 : ¬ p 2 0 := fun t => c262 h t _x16
  have h8 : ¬ p 1 1 := fun t => c150 h _x8 t
  have h9 : ¬ p 1 6 := fun t => c156 h t _x8
  have h10 : ¬ p 1 2 := fun t => c160 h _x8 t _x32
  have h11 : ¬ p 1 5 := fun t => c165 h _x8 t _x32
  have h12 : ¬ q 0 3 := fun t => c496 h t _x39 h8 h10 h6 h7
  have h13 : p 2 5 := Classical.byContradiction (fun t => c371 h h5 _x5 h3 t h6 _x36 h9 h8)
  have h14 : ¬ p 2 6 := fun t => c336 h t _x16 h12
  have h15 : q 0 4 := Classical.byContradiction (fun t => c288 h _x16 h13 t)
  exact c473 h h15 h5 h3 h11 h9 h14 h7
theorem c684 (_x21 : ¬ p 2 6) (_x8 : ¬ p 1 0) (_x5 : ¬ p 0 4) (_x16 : p 2 1) (_x6 : ¬ p 0 5) (_x3 : ¬ p 0 2) (_x34 : ¬ q 2 4) (_x35 : q 2 5) (_x36 : q 2 6) : False := by
  have h0 : ¬ p 0 1 := fun t => c437 h t
  have h1 : ¬ p 0 6 := fun t => c438 h t
  have h2 : p 0 3 := Classical.byContradiction (fun t => c2 h h0 _x3 t _x5 _x6 h1)
  have h3 : q 1 4 := Classical.byContradiction (fun t => c441 h h2 t)
  have h4 : ¬ p 2 0 := fun t => c262 h t _x16
  have h5 : p 1 1 := Classical.byContradiction (fun t => c361 h _x8 t h3 _x5 _x3 _x36 _x21 h4)
  have h6 : ¬ p 1 2 := fun t => c151 h h5 t
  have h7 : ¬ p 1 3 := fun t => c171 h h5 t _x34
  have h8 : p 2 4 := Classical.byContradiction (fun t => c508 h h5 h4 t h3 _x36)
  have h9 : ¬ q 0 3 := fun t => c471 h t h7 h6 _x35 _x6 _x21 h4
  exact c286 h _x16 h8 h9
theorem c685 (_x31 : ¬ q 1 5) (_x16 : p 2 1) (_x32 : ¬ q 1 6) (_x34 : ¬ q 2 4) (_x35 : q 2 5) (_x36 : q 2 6) (_x39 : q 3 6) : False := by
  have h0 : ¬ p 0 6 := fun t => c438 h t
  have h1 : ¬ p 0 1 := fun t => c437 h t
  have h2 : ¬ p 2 0 := fun t => c262 h t _x16
  have h3 : ¬ p 0 5 := fun t => c445 h t _x32
  have h4 : ¬ p 0 2 := fun t => c440 h t _x32
  have h5 : ¬ p 0 4 := fun t => c443 h t _x31
  have h6 : p 0 3 := Classical.byContradiction (fun t => c2 h h1 h4 t h5 h3 h0)
  have h7 : q 1 4 := Classical.byContradiction (fun t => c441 h h6 t)
  have h8 : ¬ p 1 0 := fun t => c683 h t h5 _x16 _x32 _x36 _x39
  have h9 : p 2 6 := Classical.byContradiction (fun t => c684 h t h8 h5 _x16 h3 h4 _x34 _x35 _x36)
  have h10 : ¬ p 2 5 := fun t => c267 h t h9
  have h11 : ¬ p 2 4 := fun t => c328 h t h9 _x31
  have h12 : q 0 3 := Classical.byContradiction (fun t => c336 h h9 _x16 t)
  have h13 : p 1 2 := Classical.byContradiction (fun t => c470 h h8 t _x36 h7 h11 h2)
  have h14 : ¬ p 1 1 := fun t => c508 h t h2 h11 h7 _x36
  have h15 : p 1 3 := Classical.byContradiction (fun t => c378 h h12 t h14 h7 h5 h3 h10 h2)
  exact c152 h h13 h15
theorem c686 (_x8 : ¬ p 1 0) (_x10 : ¬ p 1 2) (_x31 : q 1 5) (_x16 : p 2 1) (_x6 : ¬ p 0 5) (_x3 : ¬ p 0 2) (_x34 : ¬ q 2 4) (_x35 : q 2 5) (_x36 : q 2 6) (_x39 : q 3 6) : False := by
  have h0 : ¬ p 2 3 := fun t => c283 h _x16 t _x34
  have h1 : ¬ p 2 0 := fun t => c262 h t _x16
  have h2 : p 1 1 := Classical.byContradiction (fun t => c478 h _x8 t _x31 _x6 _x39 h0 h1)
  have h3 : ¬ p 1 3 := fun t => c171 h h2 t _x34
  have h4 : ¬ q 0 5 := fun t => c477 h t _x31 _x3 _x10 h3 h0 h1
  have h5 : p 2 5 := Classical.byContradiction (fun t => c481 h _x8 h3 _x39 _x31 t h1)
  have h6 : ¬ p 2 6 := fun t => c290 h _x16 t h4
  have h7 : q 0 4 := Classical.byContradiction (fun t => c288 h _x16 h5 t)
  have h8 : p 0 4 := Classical.byContradiction (fun t => c684 h h6 _x8 t _x16 _x6 _x3 _x34 _x35 _x36)
  have h9 : ¬ q 0 3 := fun t => c471 h t h3 _x10 _x35 _x6 h6 h1
  have h10 : ¬ p 0 3 := fun t => c431 h t h8
  have h11 : ¬ p 1 4 := fun t => c174 h h2 t h9
  exact c482 h h7 h11 _x10 _x36 h10 h0 h1
theorem c687 (_x32 : ¬ q 1 6) (_x35 : q 2 5) (_x36 : q 2 6) (_x39 : q 3 6) (_x41 : q 4 6) : False := by
  have h0 : ¬ q 2 4 := fun t => c682 h t _x35 _x41 _x39 _x36
  have h1 : ¬ p 0 2 := fun t => c440 h t _x32
  have h2 : ¬ p 0 5 := fun t => c445 h t _x32
  have h3 : p 2 1 := Classical.byContradiction (fun t => c672 h t _x32 _x41 _x36 _x39)
  have h4 : ¬ p 2 0 := fun t => c262 h t h3
  have h5 : ¬ p 2 2 := fun t => c263 h h3 t
  have h6 : ¬ p 2 3 := fun t => c283 h h3 t h0
  have h7 : q 1 5 := Classical.byContradiction (fun t => c685 h t h3 _x32 h0 _x35 _x36 _x39)
  have h8 : ¬ p 1 2 := fun t => c671 h t h4 h6 h7 _x32 _x39
  have h9 : p 1 0 := Classical.byContradiction (fun t => c686 h t h8 h7 h3 h2 h1 h0 _x35 _x36 _x39)
  have h10 : ¬ p 1 1 := fun t => c150 h h9 t
  have h11 : ¬ p 1 6 := fun t => c156 h t h9
  exact c386 h h7 h2 h1 h5 h6 _x39 h11 h10
theorem c688 (_x3 : p 0 2) (_x31 : q 1 5) (_x35 : q 2 5) (_x36 : q 2 6) (_x39 : q 3 6) (_x41 : q 4 6) : False := by
  have h0 : q 1 6 := Classical.byContradiction (fun t => c687 h t _x35 _x36 _x39 _x41)
  have h1 : q 1 3 := Classical.byContradiction (fun t => c439 h _x3 t)
  have h2 : q 1 4 := Classical.byContradiction (fun t => c448 h _x3 t)
  exact c590 h h1 h2 _x41 _x39 _x36 _x31 h0 _x35
theorem c689 (_x8 : p 1 0) (_x18 : ¬ p 2 3) (_x16 : p 2 1) (_x3 : ¬ p 0 2) (_x31 : q 1 5) (_x32 : q 1 6) (_x36 : q 2 6) (_x39 : q 3 6) : False := by
  have h0 : ¬ p 2 2 := fun t => c263 h _x16 t
  have h1 : ¬ p 1 1 := fun t => c150 h _x8 t
  have h2 : ¬ p 1 6 := fun t => c156 h t _x8
  have h3 : p 0 5 := Classical.byContradiction (fun t => c386 h _x31 t _x3 h0 _x18 _x39 h2 h1)
  have h4 : q 1 4 := Classical.byContradiction (fun t => c639 h _x18 _x16 h3 t _x3 _x32 _x36 _x39)
  have h5 : p 2 4 := Classical.byContradiction (fun t => c592 h h3 _x18 h1 t _x3 _x32 _x36)
  have h6 : ¬ p 2 5 := fun t => c266 h h5 t
  have h7 : ¬ p 2 6 := fun t => c250 h _x16 h5 t
  exact c596 h h3 h6 h7 h1 _x16 _x3 h4 _x31 _x36
theorem c690 (_x9 : ¬ p 1 1) (_x8 : ¬ p 1 0) (_x18 : ¬ p 2 3) (_x15 : ¬ p 2 0) (_x3 : ¬ p 0 2) (_x31 : q 1 5) (_x32 : q 1 6) (_x36 : q 2 6) (_x39 : q 3 6) : False := by
  have h0 : p 0 5 := Classical.byContradiction (fun t => c478 h _x8 _x9 _x31 t _x39 _x18 _x15)
  have h1 : p 0 3 := Classical.byContradiction (fun t => c404 h _x8 _x9 _x32 _x36 _x3 t _x18 _x15)
  exact c432 h h1 h0
theorem c691 (_x16 : p 2 1) (_x3 : ¬ p 0 2) (_x31 : q 1 5) (_x32 : q 1 6) (_x34 : ¬ q 2 4) (_x36 : q 2 6) (_x39 : q 3 6) : False := by
  have h0 : ¬ p 2 0 := fun t => c262 h t _x16
  have h1 : ¬ p 2 3 := fun t => c283 h _x16 t _x34
  have h2 : ¬ p 1 0 := fun t => c689 h t h1 _x16 _x3 _x31 _x32 _x36 _x39
  have h3 : q 1 4 := Classical.byContradiction (fun t => c630 h h2 h1 h0 t _x32 _x36)
  have h4 : p 1 1 := Classical.byContradiction (fun t => c690 h t h2 h1 h0 _x3 _x31 _x32 _x36 _x39)
  have h5 : ¬ p 1 3 := fun t => c171 h h4 t _x34
  have h6 : p 2 4 := Classical.byContradiction (fun t => c508 h h4 h0 t h3 _x36)
  have h7 : p 2 5 := Classical.byContradiction (fun t => c481 h h2 h5 _x39 _x31 t h0)
  exact c266 h h6 h7
theorem c692 (_x15 : ¬ p 2 0) (_x18 : ¬ p 2 3) (_x11 : ¬ p 1 3) (_x9 : p 1 1) (_x31 : q 1 5) (_x32 : q 1 6) (_x36 : q 2 6) (_x39 : q 3 6) : False := by
  have h0 : ¬ p 1 0 := fun t => c150 h t _x9
  have h1 : p 2 5 := Classical.byContradiction (fun t => c481 h h0 _x11 _x39 _x31 t _x15)
  have h2 : q 1 4 := Classical.byContradiction (fun t => c630 h h0 _x18 _x15 t _x32 _x36)
  have h3 : ¬ p 2 4 := fun t => c266 h t h1
  exact c508 h _x9 _x15 h3 h2 _x36
theorem c693 (_x18 : ¬ p 2 3) (_x11 : ¬ p 1 3) (_x9 : p 1 1) (_x16 : ¬ p 2 1) (_x3 : ¬ p 0 2) (_x31 : q 1 5) (_x32 : q 1 6) (_x36 : q 2 6) (_x39 : q 3 6) : False := by
  have h0 : ¬ p 1 2 := fun t => c151 h _x9 t
  have h1 : p 2 0 := Classical.byContradiction (fun t => c692 h t _x18 _x11 _x9 _x31 _x32 _x36 _x39)
  have h2 : ¬ p 2 6 := fun t => c268 h t h1
  have h3 : p 0 5 := Classical.byContradiction (fun t => c383 h _x31 t _x3 h0 _x11 _x39 h2 _x16)
  have h4 : ¬ p 0 3 := fun t => c432 h t h3
  have h5 : ¬ p 0 4 := fun t => c434 h t h3
  have h6 : p 1 5 := Classical.byContradiction (fun t => c492 h _x31 t h0 _x36 h4 _x18 _x16)
  have h7 : p 1 4 := Classical.byContradiction (fun t => c414 h _x32 _x36 _x3 h5 t _x11 _x18 _x16)
  exact c154 h h7 h6
theorem c694 (_x9 : p 1 1) (_x3 : ¬ p 0 2) (_x31 : q 1 5) (_x32 : q 1 6) (_x34 : ¬ q 2 4) (_x36 : q 2 6) (_x39 : q 3 6) : False := by
  have h0 : ¬ p 2 1 := fun t => c691 h t _x3 _x31 _x32 _x34 _x36 _x39
  have h1 : ¬ p 1 0 := fun t => c150 h t _x9
  have h2 : ¬ p 1 2 := fun t => c151 h _x9 t
  have h3 : ¬ p 1 3 := fun t => c171 h _x9 t _x34
  have h4 : p 2 3 := Classical.byContradiction (fun t => c693 h t h3 _x9 h0 _x3 _x31 _x32 _x36 _x39)
  have h5 : ¬ p 2 2 := fun t => c264 h t h4
  have h6 : ¬ p 2 5 := fun t => c302 h h4 t _x34
  have h7 : ¬ q 0 3 := fun t => c500 h t _x39 h0 h5 h2 h1
  have h8 : p 2 0 := Classical.byContradiction (fun t => c481 h h1 h3 _x39 _x31 h6 t)
  have h9 : ¬ p 1 4 := fun t => c174 h _x9 t h7
  have h10 : q 1 4 := Classical.byContradiction (fun t => c273 h h8 h4 t)
  exact c483 h h10 h9 h3 _x39 _x3 h5 h0
theorem c695 (_x30 : q 1 4) (_x20 : ¬ p 2 5) (_x31 : q 1 5) (_x35 : q 2 5) (_x36 : q 2 6) (_x39 : q 3 6) (_x41 : q 4 6) : False := by
  have h0 : ¬ q 2 4 := fun t => c682 h t _x35 _x41 _x39 _x36
  have h1 : q 1 6 := Classical.byContradiction (fun t => c687 h t _x35 _x36 _x39 _x41)
  have h2 : ¬ p 0 2 := fun t => c688 h t _x31 _x35 _x36 _x39 _x41
  have h3 : ¬ p 2 1 := fun t => c691 h t h2 _x31 h1 h0 _x36 _x39
  have h4 : ¬ q 1 3 := fun t => c590 h t _x30 _x41 _x39 _x36 _x31 h1 _x35
  exact c612 h _x20 h3 h4 _x30 _x31 h1 _x36 _x39 _x41
theorem c696 (_x18 : p 2 3) (_x31 : q 1 5) (_x35 : q 2 5) (_x36 : q 2 6) (_x39 : q 3 6) (_x41 : q 4 6) : False := by
  have h0 : ¬ q 2 4 := fun t => c682 h t _x35 _x41 _x39 _x36
  have h1 : q 1 6 := Classical.byContradiction (fun t => c687 h t _x35 _x36 _x39 _x41)
  have h2 : ¬ p 0 2 := fun t => c688 h t _x31 _x35 _x36 _x39 _x41
  have h3 : ¬ p 1 1 := fun t => c694 h t h2 _x31 h1 h0 _x36 _x39
  have h4 : ¬ p 2 1 := fun t => c691 h t h2 _x31 h1 h0 _x36 _x39
  have h5 : ¬ p 2 2 := fun t => c264 h t _x18
  have h6 : ¬ p 2 5 := fun t => c302 h _x18 t h0
  have h7 : ¬ q 1 4 := fun t => c695 h t h6 _x31 _x35 _x36 _x39 _x41
  have h8 : ¬ p 0 3 := fun t => c441 h t h7
  have h9 : ¬ p 2 0 := fun t => c273 h t _x18 h7
  have h10 : ¬ p 1 2 := fun t => c622 h t h6 h4 h7 h1 _x36
  have h11 : p 1 3 := Classical.byContradiction (fun t => c494 h _x31 h6 h5 _x36 h8 t h3)
  have h12 : ¬ p 1 4 := fun t => c153 h h11 t
  have h13 : ¬ p 1 0 := fun t => c161 h t h11 h7
  exact c623 h h3 h9 h13 h12 _x18 h10 h2 h8 _x31 h1 _x36 _x39
theorem c697 (_x30 : ¬ q 1 4) (_x15 : ¬ p 2 0) (_x18 : ¬ p 2 3) (_x9 : ¬ p 1 1) (_x16 : ¬ p 2 1) (_x3 : ¬ p 0 2) (_x31 : q 1 5) (_x32 : q 1 6) (_x35 : q 2 5) (_x36 : q 2 6) (_x39 : q 3 6) : False := by
  have h0 : ¬ p 0 3 := fun t => c441 h t _x30
  have h1 : ¬ p 2 5 := fun t => c632 h t _x16 _x30 _x31 _x32 _x36 _x39
  have h2 : ¬ p 1 3 := fun t => c629 h t _x18 _x15 _x30 _x32 _x36
  have h3 : ¬ p 1 2 := fun t => c622 h t h1 _x16 _x30 _x32 _x36
  have h4 : p 1 5 := Classical.byContradiction (fun t => c492 h _x31 t h3 _x36 h0 _x18 _x16)
  have h5 : p 2 2 := Classical.byContradiction (fun t => c494 h _x31 h1 t _x36 h0 h2 _x9)
  have h6 : ¬ p 1 4 := fun t => c154 h t h4
  have h7 : p 2 4 := Classical.byContradiction (fun t => c405 h _x32 _x36 _x3 h0 h2 h6 t _x16)
  have h8 : p 0 4 := Classical.byContradiction (fun t => c414 h _x32 _x36 _x3 t h6 h2 _x18 _x16)
  have h9 : q 0 3 := Classical.byContradiction (fun t => c319 h h5 h7 t)
  have h10 : ¬ p 2 6 := fun t => c256 h h5 h7 t
  have h11 : ¬ p 0 5 := fun t => c434 h h8 t
  exact c471 h h9 h2 h3 _x35 h11 h10 _x15
theorem c698 (_x15 : ¬ p 2 0) (_x31 : q 1 5) (_x35 : q 2 5) (_x36 : q 2 6) (_x39 : q 3 6) (_x41 : q 4 6) : False := by
  have h0 : ¬ p 2 3 := fun t => c696 h t _x31 _x35 _x36 _x39 _x41
  have h1 : ¬ q 2 4 := fun t => c682 h t _x35 _x41 _x39 _x36
  have h2 : q 1 6 := Classical.byContradiction (fun t => c687 h t _x35 _x36 _x39 _x41)
  have h3 : ¬ p 0 2 := fun t => c688 h t _x31 _x35 _x36 _x39 _x41
  have h4 : ¬ p 1 1 := fun t => c694 h t h3 _x31 h2 h1 _x36 _x39
  have h5 : ¬ p 2 1 := fun t => c691 h t h3 _x31 h2 h1 _x36 _x39
  have h6 : p 1 0 := Classical.byContradiction (fun t => c690 h h4 t h0 _x15 h3 _x31 h2 _x36 _x39)
  have h7 : q 1 4 := Classical.byContradiction (fun t => c697 h t _x15 h0 h4 h5 h3 _x31 h2 _x35 _x36 _x39)
  have h8 : ¬ q 1 3 := fun t => c590 h t h7 _x41 _x39 _x36 _x31 h2 _x35
  have h9 : p 2 5 := Classical.byContradiction (fun t => c695 h h7 t _x31 _x35 _x36 _x39 _x41)
  have h10 : ¬ p 1 2 := fun t => c159 h h6 t h8
  have h11 : ¬ p 2 4 := fun t => c604 h t h5 h8 h7 _x31 h2 _x36 _x39 _x41
  have h12 : ¬ p 1 5 := fun t => c615 h t h9 h11 h5 h8 h7 _x31 h2 _x36 _x39
  have h13 : ¬ p 2 6 := fun t => c267 h h9 t
  have h14 : ¬ p 0 5 := fun t => c592 h t h0 h4 h11 h3 h2 _x36
  exact c554 h h10 h14 h12 h13 h0 h5 h7 _x31 _x36
theorem c699 (_x30 : q 1 4) (_x31 : q 1 5) (_x35 : q 2 5) (_x36 : q 2 6) (_x39 : q 3 6) (_x41 : q 4 6) : False := by
  have h0 : p 2 0 := Classical.byContradiction (fun t => c698 h t _x31 _x35 _x36 _x39 _x41)
  have h1 : ¬ p 2 3 := fun t => c696 h t _x31 _x35 _x36 _x39 _x41
  have h2 : ¬ q 2 4 := fun t => c682 h t _x35 _x41 _x39 _x36
  have h3 : q 1 6 := Classical.byContradiction (fun t => c687 h t _x35 _x36 _x39 _x41)
  have h4 : ¬ p 0 2 := fun t => c688 h t _x31 _x35 _x36 _x39 _x41
  have h5 : ¬ p 1 1 := fun t => c694 h t h4 _x31 h3 h2 _x36 _x39
  have h6 : ¬ p 2 1 := fun t => c691 h t h4 _x31 h3 h2 _x36 _x39
  have h7 : ¬ q 1 3 := fun t => c590 h t _x30 _x41 _x39 _x36 _x31 h3 _x35
  have h8 : p 2 5 := Classical.byContradiction (fun t => c695 h _x30 t _x31 _x35 _x36 _x39 _x41)
  have h9 : ¬ p 2 2 := fun t => c271 h h0 t h7
  have h10 : ¬ p 2 4 := fun t => c604 h t h6 h7 _x30 _x31 h3 _x36 _x39 _x41
  have h11 : ¬ p 1 5 := fun t => c615 h t h8 h10 h6 h7 _x30 _x31 h3 _x36 _x39
  have h12 : ¬ p 1 2 := fun t => c616 h t h8 h10 h6 h7 _x30 h3 _x36 _x39
  have h13 : p 0 5 := Classical.byContradiction (fun t => c472 h _x30 _x41 t h11 h12 h9 h6)
  exact c592 h h13 h1 h5 h10 h4 h3 _x36
theorem c700 (_x31 : q 1 5) (_x35 : q 2 5) (_x36 : q 2 6) (_x39 : q 3 6) (_x41 : q 4 6) : False := by
  have h0 : q 1 6 := Classical.byContradiction (fun t => c687 h t _x35 _x36 _x39 _x41)
  have h1 : ¬ q 2 4 := fun t => c682 h t _x35 _x41 _x39 _x36
  have h2 : ¬ p 0 2 := fun t => c688 h t _x31 _x35 _x36 _x39 _x41
  have h3 : ¬ p 2 1 := fun t => c691 h t h2 _x31 h0 h1 _x36 _x39
  have h4 : ¬ p 1 1 := fun t => c694 h t h2 _x31 h0 h1 _x36 _x39
  have h5 : ¬ p 2 3 := fun t => c696 h t _x31 _x35 _x36 _x39 _x41
  have h6 : p 2 0 := Classical.byContradiction (fun t => c698 h t _x31 _x35 _x36 _x39 _x41)
  have h7 : ¬ q 1 4 := fun t => c699 h t _x31 _x35 _x36 _x39 _x41
  have h8 : ¬ p 0 3 := fun t => c441 h t h7
  have h9 : ¬ p 2 5 := fun t => c632 h t h3 h7 _x31 h0 _x36 _x39
  have h10 : ¬ p 2 2 := fun t => c312 h h6 t h7
  have h11 : ¬ p 1 2 := fun t => c622 h t h9 h3 h7 h0 _x36
  have h12 : p 1 5 := Classical.byContradiction (fun t => c492 h _x31 t h11 _x36 h8 h5 h3)
  have h13 : p 1 3 := Classical.byContradiction (fun t => c494 h _x31 h9 h10 _x36 h8 t h4)
  exact c190 h h13 h12 h1
theorem c701 (_x9 : p 1 1) (_x17 : ¬ p 2 2) (_x16 : ¬ p 2 1) (_x18 : ¬ p 2 3) (_x3 : ¬ p 0 2) (_x5 : ¬ p 0 4) (_x32 : q 1 6) (_x34 : ¬ q 2 4) (_x36 : q 2 6) (_x39 : q 3 6) : False := by
  have h0 : ¬ p 1 0 := fun t => c150 h t _x9
  have h1 : ¬ p 1 2 := fun t => c151 h _x9 t
  have h2 : ¬ p 1 3 := fun t => c171 h _x9 t _x34
  have h3 : ¬ q 0 3 := fun t => c500 h t _x39 _x16 _x17 h1 h0
  have h4 : p 1 4 := Classical.byContradiction (fun t => c414 h _x32 _x36 _x3 _x5 t h2 _x18 _x16)
  exact c174 h _x9 h4 h3
theorem c702 (_x15 : p 2 0) (_x18 : ¬ p 2 3) (_x31 : ¬ q 1 5) (_x32 : q 1 6) (_x34 : ¬ q 2 4) (_x36 : q 2 6) (_x39 : q 3 6) : False := by
  have h0 : ¬ p 0 6 := fun t => c438 h t
  have h1 : ¬ p 0 1 := fun t => c437 h t
  have h2 : ¬ p 0 2 := fun t => c449 h t _x31
  have h3 : ¬ p 0 4 := fun t => c443 h t _x31
  have h4 : ¬ p 2 1 := fun t => c262 h _x15 t
  have h5 : ¬ p 2 4 := fun t => c275 h _x15 t _x31
  have h6 : ¬ p 2 2 := fun t => c313 h _x15 t _x31
  have h7 : ¬ p 1 1 := fun t => c701 h t h6 h4 _x18 h2 h3 _x32 _x34 _x36 _x39
  have h8 : ¬ q 1 4 := fun t => c649 h h7 _x18 h4 t _x31 _x32 _x36
  have h9 : ¬ p 0 5 := fun t => c592 h t _x18 h7 h5 h2 _x32 _x36
  have h10 : ¬ p 0 3 := fun t => c441 h t h8
  exact c2 h h1 h2 h10 h3 h9 h0
theorem c703 (_x16 : ¬ p 2 1) (_x18 : ¬ p 2 3) (_x31 : ¬ q 1 5) (_x36 : q 2 6) (_x15 : ¬ p 2 0) (_x32 : q 1 6) : False := by
  have h0 : q 1 4 := Classical.byContradiction (fun t => c634 h _x15 _x18 _x16 t _x31 _x32 _x36)
  have h1 : ¬ p 2 4 := fun t => c648 h t _x18 _x16 h0 _x31 _x32 _x36
  have h2 : p 1 1 := Classical.byContradiction (fun t => c649 h t _x18 _x16 h0 _x31 _x32 _x36)
  exact c508 h h2 _x15 h1 h0 _x36
theorem c704 (_x9 : p 1 1) (_x15 : ¬ p 2 0) (_x18 : ¬ p 2 3) (_x31 : ¬ q 1 5) (_x32 : q 1 6) (_x34 : ¬ q 2 4) (_x35 : q 2 5) (_x36 : q 2 6) : False := by
  have h0 : p 2 1 := Classical.byContradiction (fun t => c703 h t _x18 _x31 _x36 _x15 _x32)
  have h1 : ¬ p 0 2 := fun t => c449 h t _x31
  have h2 : ¬ p 0 4 := fun t => c443 h t _x31
  have h3 : ¬ p 1 0 := fun t => c150 h t _x9
  have h4 : ¬ p 1 2 := fun t => c151 h _x9 t
  have h5 : p 0 3 := Classical.byContradiction (fun t => c493 h h3 h4 _x36 _x32 t _x18 _x15)
  have h6 : q 1 4 := Classical.byContradiction (fun t => c630 h h3 _x18 _x15 t _x32 _x36)
  have h7 : p 2 4 := Classical.byContradiction (fun t => c470 h h3 h4 _x36 h6 t _x15)
  have h8 : ¬ p 0 5 := fun t => c432 h h5 t
  have h9 : ¬ p 2 6 := fun t => c328 h h7 t _x31
  exact c684 h h9 h3 h2 h0 h8 h1 _x34 _x35 _x36
theorem c705 (_x19 : p 2 4) (_x9 : ¬ p 1 1) (_x16 : p 2 1) (_x15 : ¬ p 2 0) (_x18 : ¬ p 2 3) (_x31 : ¬ q 1 5) (_x36 : q 2 6) (_x39 : q 3 6) : False := by
  have h0 : ¬ p 2 2 := fun t => c263 h _x16 t
  have h1 : ¬ p 0 2 := fun t => c449 h t _x31
  have h2 : ¬ p 0 4 := fun t => c443 h t _x31
  have h3 : ¬ p 2 5 := fun t => c266 h _x19 t
  have h4 : q 0 3 := Classical.byContradiction (fun t => c286 h _x16 _x19 t)
  have h5 : ¬ p 2 6 := fun t => c328 h _x19 t _x31
  have h6 : p 1 2 := Classical.byContradiction (fun t => c496 h h4 _x39 _x9 t h0 _x15)
  have h7 : p 1 5 := Classical.byContradiction (fun t => c487 h h4 _x39 _x9 t h3 _x15)
  have h8 : ¬ q 1 4 := fun t => c645 h _x9 h5 h4 _x18 h0 _x15 t h1 h2 _x36 _x39
  exact c184 h h6 h7 h8
theorem c706 (_x18 : ¬ p 2 3) (_x31 : ¬ q 1 5) (_x32 : q 1 6) (_x34 : ¬ q 2 4) (_x35 : q 2 5) (_x36 : q 2 6) (_x39 : q 3 6) : False := by
  have h0 : ¬ p 0 2 := fun t => c449 h t _x31
  have h1 : ¬ p 0 4 := fun t => c443 h t _x31
  have h2 : ¬ p 2 0 := fun t => c702 h t _x18 _x31 _x32 _x34 _x36 _x39
  have h3 : p 2 1 := Classical.byContradiction (fun t => c703 h t _x18 _x31 _x36 h2 _x32)
  have h4 : ¬ p 1 1 := fun t => c704 h t h2 _x18 _x31 _x32 _x34 _x35 _x36
  have h5 : ¬ p 2 4 := fun t => c705 h t h4 h3 h2 _x18 _x31 _x36 _x39
  have h6 : ¬ q 1 4 := fun t => c644 h h5 _x18 h3 t h0 h1 _x32 _x36 _x39
  have h7 : p 1 3 := Classical.byContradiction (fun t => c412 h _x32 _x36 h0 h1 h5 _x18 t h4)
  exact c629 h h7 _x18 h2 h6 _x32 _x36
theorem c707 (_x30 : ¬ q 1 4) (_x12 : ¬ p 1 4) (_x8 : p 1 0) (_x16 : ¬ p 2 1) (_x19 : ¬ p 2 4) (_x3 : ¬ p 0 2) (_x32 : q 1 6) (_x36 : q 2 6) : False := by
  have h0 : ¬ p 0 3 := fun t => c441 h t _x30
  have h1 : ¬ p 1 3 := fun t => c161 h _x8 t _x30
  exact c405 h _x32 _x36 _x3 h0 h1 _x12 _x19 _x16
theorem c708 (_x9 : ¬ p 1 1) (_x15 : ¬ p 2 0) (_x20 : ¬ p 2 5) (_x16 : ¬ p 2 1) (_x19 : ¬ p 2 4) (_x31 : ¬ q 1 5) (_x32 : q 1 6) (_x36 : q 2 6) : False := by
  have h0 : ¬ p 0 2 := fun t => c449 h t _x31
  have h1 : ¬ p 0 4 := fun t => c443 h t _x31
  have h2 : p 1 0 := Classical.byContradiction (fun t => c411 h t _x9 _x32 _x36 h0 h1 _x19 _x15)
  have h3 : ¬ p 1 6 := fun t => c156 h t h2
  have h4 : ¬ p 1 4 := fun t => c163 h h2 t _x31
  have h5 : ¬ p 1 2 := fun t => c201 h h2 t _x31
  have h6 : q 1 4 := Classical.byContradiction (fun t => c707 h t h4 h2 _x16 _x19 h0 _x32 _x36)
  have h7 : p 1 5 := Classical.byContradiction (fun t => c608 h h3 t _x20 _x16 h0 h6 _x32 _x36)
  exact c610 h h5 h7 _x9 _x20 _x19 _x16 h0 h6 _x32 _x36
theorem c709 (_x9 : p 1 1) (_x18 : p 2 3) (_x3 : ¬ p 0 2) (_x5 : ¬ p 0 4) (_x32 : q 1 6) (_x34 : ¬ q 2 4) (_x36 : q 2 6) (_x39 : q 3 6) : False := by
  have h0 : ¬ p 2 1 := fun t => c283 h t _x18 _x34
  have h1 : ¬ p 2 4 := fun t => c265 h _x18 t
  have h2 : ¬ p 2 2 := fun t => c264 h t _x18
  have h3 : ¬ p 1 0 := fun t => c150 h t _x9
  have h4 : ¬ p 1 2 := fun t => c151 h _x9 t
  have h5 : ¬ p 1 3 := fun t => c171 h _x9 t _x34
  have h6 : ¬ q 1 4 := fun t => c651 h _x9 _x18 h0 t _x3 _x5 _x36 _x39
  have h7 : ¬ q 0 3 := fun t => c500 h t _x39 h0 h2 h4 h3
  have h8 : ¬ p 0 3 := fun t => c441 h t h6
  have h9 : ¬ p 1 4 := fun t => c174 h _x9 t h7
  exact c405 h _x32 _x36 _x3 h8 h5 h9 h1 h0
theorem c710 (_x35 : q 2 5) (_x36 : q 2 6) (_x41 : q 4 6) (_x39 : q 3 6) : False := by
  have h0 : ¬ q 2 4 := fun t => c682 h t _x35 _x41 _x39 _x36
  have h1 : q 1 6 := Classical.byContradiction (fun t => c687 h t _x35 _x36 _x39 _x41)
  have h2 : ¬ q 1 5 := fun t => c700 h t _x35 _x36 _x39 _x41
  have h3 : ¬ p 0 4 := fun t => c443 h t h2
  have h4 : ¬ p 0 2 := fun t => c449 h t h2
  have h5 : p 2 3 := Classical.byContradiction (fun t => c706 h t h2 h1 h0 _x35 _x36 _x39)
  have h6 : ¬ p 2 4 := fun t => c265 h h5 t
  have h7 : ¬ p 2 1 := fun t => c283 h t h5 h0
  have h8 : ¬ p 2 5 := fun t => c302 h h5 t h0
  have h9 : ¬ p 1 1 := fun t => c709 h t h5 h4 h3 h1 h0 _x36 _x39
  have h10 : p 2 0 := Classical.byContradiction (fun t => c708 h h9 t h8 h7 h6 h2 h1 _x36)
  have h11 : q 1 4 := Classical.byContradiction (fun t => c273 h h10 h5 t)
  exact c652 h h10 h5 h7 h11 h4 h3 h1 _x36 _x39
theorem c711 (_x15 : p 2 0) (_x16 : ¬ p 2 1) (_x18 : p 2 3) (_x31 : ¬ q 1 5) (_x32 : q 1 6) (_x36 : q 2 6) (_x39 : q 3 6) : False := by
  have h0 : ¬ p 0 2 := fun t => c449 h t _x31
  have h1 : ¬ p 0 4 := fun t => c443 h t _x31
  have h2 : q 1 4 := Classical.byContradiction (fun t => c273 h _x15 _x18 t)
  exact c652 h _x15 _x18 _x16 h2 h0 h1 _x32 _x36 _x39
theorem c712 (_x30 : q 1 4) (_x16 : ¬ p 2 1) (_x21 : ¬ p 2 6) (_x18 : p 2 3) (_x31 : ¬ q 1 5) (_x32 : q 1 6) (_x36 : q 2 6) (_x39 : q 3 6) : False := by
  have h0 : ¬ p 2 0 := fun t => c711 h t _x16 _x18 _x31 _x32 _x36 _x39
  have h1 : ¬ p 2 4 := fun t => c265 h _x18 t
  have h2 : ¬ p 0 2 := fun t => c449 h t _x31
  have h3 : ¬ p 0 4 := fun t => c443 h t _x31
  have h4 : ¬ p 1 1 := fun t => c651 h t _x18 _x16 _x30 h2 h3 _x36 _x39
  have h5 : p 1 0 := Classical.byContradiction (fun t => c361 h t h4 _x30 h3 h2 _x36 _x21 h0)
  have h6 : p 2 5 := Classical.byContradiction (fun t => c708 h h4 h0 t _x16 h1 _x31 _x32 _x36)
  have h7 : ¬ p 1 6 := fun t => c156 h t h5
  have h8 : ¬ p 1 2 := fun t => c201 h h5 t _x31
  have h9 : q 0 4 := Classical.byContradiction (fun t => c323 h _x18 h6 t)
  exact c469 h h9 _x30 h2 h8 h7 _x21 h0
theorem c713 (_x18 : p 2 3) (_x31 : ¬ q 1 5) (_x32 : q 1 6) (_x35 : ¬ q 2 5) (_x36 : q 2 6) (_x39 : q 3 6) : False := by
  have h0 : ¬ p 0 2 := fun t => c449 h t _x31
  have h1 : ¬ p 0 4 := fun t => c443 h t _x31
  have h2 : ¬ p 2 4 := fun t => c265 h _x18 t
  have h3 : ¬ p 2 6 := fun t => c304 h _x18 t _x35
  have h4 : ¬ p 2 1 := fun t => c317 h t _x18 _x35
  have h5 : ¬ p 2 0 := fun t => c711 h t h4 _x18 _x31 _x32 _x36 _x39
  have h6 : ¬ q 1 4 := fun t => c712 h t h4 h3 _x18 _x31 _x32 _x36 _x39
  have h7 : ¬ q 2 4 := fun t => c642 h h6 _x31 _x32 t _x36 _x39
  have h8 : ¬ p 2 5 := fun t => c324 h _x18 t h6
  have h9 : ¬ p 1 1 := fun t => c709 h t _x18 h0 h1 _x32 h7 _x36 _x39
  exact c708 h h9 h5 h8 h4 h2 _x31 _x32 _x36
theorem c714 (_x19 : ¬ p 2 4) (_x16 : p 2 1) (_x5 : ¬ p 0 4) (_x18 : ¬ p 2 3) (_x3 : ¬ p 0 2) (_x39 : q 3 6) (_x32 : q 1 6) (_x36 : q 2 6) : False := by
  have h0 : ¬ p 0 1 := fun t => c437 h t
  have h1 : ¬ p 0 6 := fun t => c438 h t
  have h2 : ¬ q 1 4 := fun t => c644 h _x19 _x18 _x16 t _x3 _x5 _x32 _x36 _x39
  have h3 : ¬ p 0 3 := fun t => c441 h t h2
  have h4 : ¬ p 0 5 := fun t => c639 h _x18 _x16 t h2 _x3 _x32 _x36 _x39
  exact c2 h h0 _x3 h3 _x5 h4 h1
theorem c715 (_x16 : p 2 1) (_x31 : ¬ q 1 5) (_x32 : q 1 6) (_x35 : ¬ q 2 5) (_x36 : q 2 6) (_x39 : q 3 6) : False := by
  have h0 : ¬ p 2 3 := fun t => c713 h t _x31 _x32 _x35 _x36 _x39
  have h1 : ¬ p 0 2 := fun t => c449 h t _x31
  have h2 : ¬ p 0 4 := fun t => c443 h t _x31
  have h3 : ¬ p 2 4 := fun t => c285 h _x16 t _x35
  exact c714 h h3 _x16 h2 h0 h1 _x39 _x32 _x36
theorem c716 (_x31 : ¬ q 1 5) (_x32 : q 1 6) (_x39 : q 3 6) (_x35 : ¬ q 2 5) (_x36 : q 2 6) : False := by
  have h0 : ¬ p 2 3 := fun t => c713 h t _x31 _x32 _x35 _x36 _x39
  have h1 : ¬ p 2 1 := fun t => c715 h t _x31 _x32 _x35 _x36 _x39
  have h2 : p 2 0 := Classical.byContradiction (fun t => c703 h h1 h0 _x31 _x36 t _x32)
  have h3 : ¬ q 2 4 := fun t => c650 h h0 h1 _x31 _x32 t _x36 _x39
  exact c702 h h2 h0 _x31 _x32 h3 _x36 _x39
theorem c717 (_x19 : ¬ p 2 4) (_x5 : ¬ p 0 4) (_x9 : ¬ p 1 1) (_x3 : ¬ p 0 2) (_x34 : ¬ q 2 4) (_x21 : ¬ p 2 6) (_x16 : ¬ p 2 1) (_x18 : ¬ p 2 3) (_x31 : q 1 5) (_x32 : q 1 6) (_x36 : q 2 6) : False := by
  have h0 : ¬ p 0 6 := fun t => c438 h t
  have h1 : ¬ p 0 1 := fun t => c437 h t
  have h2 : ¬ p 0 5 := fun t => c592 h t _x18 _x9 _x19 _x3 _x32 _x36
  have h3 : p 1 3 := Classical.byContradiction (fun t => c412 h _x32 _x36 _x3 _x5 _x19 _x18 t _x9)
  have h4 : p 0 3 := Classical.byContradiction (fun t => c2 h h1 _x3 t _x5 h2 h0)
  have h5 : ¬ p 1 2 := fun t => c152 h t h3
  have h6 : ¬ p 1 5 := fun t => c190 h h3 t _x34
  have h7 : q 1 4 := Classical.byContradiction (fun t => c441 h h4 t)
  exact c554 h h5 h2 h6 _x21 _x18 _x16 h7 _x31 _x36
theorem c718 (_x30 : q 1 4) (_x20 : ¬ p 2 5) (_x5 : ¬ p 0 4) (_x9 : ¬ p 1 1) (_x3 : ¬ p 0 2) (_x34 : ¬ q 2 4) (_x21 : ¬ p 2 6) (_x18 : ¬ p 2 3) (_x36 : q 2 6) : False := by
  have h0 : p 1 3 := Classical.byContradiction (fun t => c365 h _x30 _x5 _x3 _x36 _x21 _x18 t _x9)
  have h1 : p 1 5 := Classical.byContradiction (fun t => c372 h _x30 _x5 _x3 _x36 _x21 _x20 t _x9)
  exact c190 h h0 h1 _x34
theorem c719 (_x5 : ¬ p 0 4) (_x9 : ¬ p 1 1) (_x3 : ¬ p 0 2) (_x34 : ¬ q 2 4) (_x15 : p 2 0) (_x16 : ¬ p 2 1) (_x18 : ¬ p 2 3) (_x31 : q 1 5) (_x32 : q 1 6) (_x36 : q 2 6) : False := by
  have h0 : ¬ p 2 6 := fun t => c268 h t _x15
  have h1 : p 2 4 := Classical.byContradiction (fun t => c717 h t _x5 _x9 _x3 _x34 h0 _x16 _x18 _x31 _x32 _x36)
  have h2 : ¬ p 2 5 := fun t => c266 h h1 t
  have h3 : ¬ p 2 2 := fun t => c233 h _x15 t h1
  have h4 : ¬ q 1 4 := fun t => c718 h t h2 _x5 _x9 _x3 _x34 h0 _x18 _x36
  have h5 : ¬ p 0 3 := fun t => c441 h t h4
  have h6 : ¬ p 1 2 := fun t => c622 h t h2 _x16 h4 _x32 _x36
  have h7 : p 1 3 := Classical.byContradiction (fun t => c494 h _x31 h2 h3 _x36 h5 t _x9)
  have h8 : p 1 5 := Classical.byContradiction (fun t => c492 h _x31 t h6 _x36 h5 _x18 _x16)
  exact c190 h h7 h8 _x34
theorem c720 (_x19 : p 2 4) (_x6 : ¬ p 0 5) (_x4 : ¬ p 0 3) (_x9 : ¬ p 1 1) (_x15 : p 2 0) (_x31 : q 1 5) (_x36 : q 2 6) (_x39 : q 3 6) : False := by
  have h0 : ¬ p 2 6 := fun t => c268 h t _x15
  have h1 : ¬ p 2 5 := fun t => c266 h _x19 t
  have h2 : ¬ p 2 2 := fun t => c233 h _x15 t _x19
  have h3 : p 1 3 := Classical.byContradiction (fun t => c494 h _x31 h1 h2 _x36 _x4 t _x9)
  have h4 : p 1 2 := Classical.byContradiction (fun t => c403 h _x31 _x6 _x4 _x39 h0 h2 t _x9)
  exact c152 h h4 h3
theorem c721 (_x3 : ¬ p 0 2) (_x34 : ¬ q 2 4) (_x15 : p 2 0) (_x16 : ¬ p 2 1) (_x18 : ¬ p 2 3) (_x32 : q 1 6) (_x35 : ¬ q 2 5) (_x36 : q 2 6) (_x39 : q 3 6) : False := by
  have h0 : q 1 5 := Classical.byContradiction (fun t => c716 h t _x32 _x39 _x35 _x36)
  have h1 : ¬ p 1 1 := fun t => c694 h t _x3 h0 _x32 _x34 _x36 _x39
  have h2 : p 0 4 := Classical.byContradiction (fun t => c719 h t h1 _x3 _x34 _x15 _x16 _x18 h0 _x32 _x36)
  have h3 : ¬ p 0 3 := fun t => c431 h t h2
  have h4 : ¬ p 0 5 := fun t => c434 h h2 t
  have h5 : ¬ p 2 4 := fun t => c720 h t h4 h3 h1 _x15 h0 _x36 _x39
  have h6 : p 1 4 := Classical.byContradiction (fun t => c407 h _x32 _x36 _x3 h3 _x18 h5 t h1)
  have h7 : ¬ p 1 3 := fun t => c153 h t h6
  have h8 : ¬ p 1 5 := fun t => c154 h h6 t
  have h9 : ¬ p 1 6 := fun t => c217 h h6 t _x35
  have h10 : p 2 5 := Classical.byContradiction (fun t => c408 h _x32 _x36 _x3 h3 h7 h8 t _x16)
  have h11 : p 2 2 := Classical.byContradiction (fun t => c386 h h0 h4 _x3 t _x18 _x39 h9 h1)
  exact c234 h _x15 h11 h10
theorem c722 (_x13 : ¬ p 1 5) (_x19 : ¬ p 2 4) (_x3 : p 0 2) (_x21 : ¬ p 2 6) (_x16 : ¬ p 2 1) (_x31 : q 1 5) (_x35 : ¬ q 2 5) (_x39 : q 3 6) : False := by
  have h0 : q 1 3 := Classical.byContradiction (fun t => c439 h _x3 t)
  have h1 : ¬ p 0 5 := fun t => c429 h _x3 t
  have h2 : ¬ p 0 4 := fun t => c428 h _x3 t
  have h3 : ¬ p 0 3 := fun t => c427 h _x3 t
  have h4 : p 1 6 := Classical.byContradiction (fun t => c351 h h0 h3 h2 _x19 _x21 t _x13 _x31)
  have h5 : p 1 4 := Classical.byContradiction (fun t => c457 h h0 _x39 h1 _x13 t _x19 _x16)
  exact c217 h h5 h4 _x35
theorem c723 (_x20 : p 2 5) (_x19 : ¬ p 2 4) (_x3 : p 0 2) (_x15 : p 2 0) (_x16 : ¬ p 2 1) (_x32 : q 1 6) (_x36 : q 2 6) (_x39 : q 3 6) (_x41 : q 4 6) : False := by
  have h0 : ¬ q 2 5 := fun t => c710 h t _x36 _x41 _x39
  have h1 : q 1 5 := Classical.byContradiction (fun t => c716 h t _x32 _x39 h0 _x36)
  have h2 : ¬ p 2 6 := fun t => c268 h t _x15
  have h3 : p 1 5 := Classical.byContradiction (fun t => c722 h t _x19 _x3 h2 _x16 h1 h0 _x39)
  have h4 : q 1 4 := Classical.byContradiction (fun t => c448 h _x3 t)
  have h5 : q 1 3 := Classical.byContradiction (fun t => c439 h _x3 t)
  have h6 : ¬ p 2 2 := fun t => c234 h _x15 t _x20
  have h7 : ¬ q 0 4 := fun t => c578 h t h3 _x20 _x16 h5 h4 h1 _x32 _x36 _x39
  exact c579 h h6 h7 h3 h2 _x19 _x16 h5 h4 h1 _x32 _x36 _x39 _x41
theorem c724 (_x19 : ¬ p 2 4) (_x3 : p 0 2) (_x15 : p 2 0) (_x16 : ¬ p 2 1) (_x32 : q 1 6) (_x36 : q 2 6) (_x39 : q 3 6) (_x41 : q 4 6) : False := by
  have h0 : q 1 4 := Classical.byContradiction (fun t => c448 h _x3 t)
  have h1 : q 1 3 := Classical.byContradiction (fun t => c439 h _x3 t)
  have h2 : ¬ p 2 6 := fun t => c268 h t _x15
  have h3 : ¬ q 2 5 := fun t => c710 h t _x36 _x41 _x39
  have h4 : q 1 5 := Classical.byContradiction (fun t => c716 h t _x32 _x39 h3 _x36)
  have h5 : p 1 5 := Classical.byContradiction (fun t => c722 h t _x19 _x3 h2 _x16 h4 h3 _x39)
  have h6 : ¬ p 2 5 := fun t => c723 h t _x19 _x3 _x15 _x16 _x32 _x36 _x39 _x41
  exact c584 h h5 h6 _x16 h1 h0 h4 _x32 _x36 _x39
theorem c725 (_x3 : p 0 2) (_x15 : p 2 0) (_x16 : ¬ p 2 1) (_x18 : ¬ p 2 3) (_x32 : q 1 6) (_x36 : q 2 6) (_x39 : q 3 6) (_x41 : q 4 6) : False := by
  have h0 : ¬ q 2 5 := fun t => c710 h t _x36 _x41 _x39
  have h1 : q 1 5 := Classical.byContradiction (fun t => c716 h t _x32 _x39 h0 _x36)
  have h2 : ¬ p 0 3 := fun t => c427 h _x3 t
  have h3 : ¬ p 0 5 := fun t => c429 h _x3 t
  have h4 : q 1 3 := Classical.byContradiction (fun t => c439 h _x3 t)
  have h5 : q 1 4 := Classical.byContradiction (fun t => c448 h _x3 t)
  have h6 : p 2 4 := Classical.byContradiction (fun t => c724 h t _x3 _x15 _x16 _x32 _x36 _x39 _x41)
  have h7 : ¬ p 2 5 := fun t => c266 h h6 t
  have h8 : p 1 1 := Classical.byContradiction (fun t => c720 h h6 h3 h2 t _x15 h1 _x36 _x39)
  have h9 : ¬ p 1 5 := fun t => c584 h t h7 _x16 h4 h5 h1 _x32 _x36 _x39
  have h10 : ¬ p 1 2 := fun t => c151 h h8 t
  exact c492 h h1 h9 h10 _x36 h2 _x18 _x16
theorem c726 (_x13 : ¬ p 1 5) (_x19 : p 2 4) (_x15 : p 2 0) (_x16 : ¬ p 2 1) (_x18 : ¬ p 2 3) (_x32 : q 1 6) (_x36 : q 2 6) (_x39 : q 3 6) (_x41 : q 4 6) : False := by
  have h0 : ¬ p 2 2 := fun t => c233 h _x15 t _x19
  have h1 : ¬ p 2 5 := fun t => c266 h _x19 t
  have h2 : ¬ q 2 5 := fun t => c710 h t _x36 _x41 _x39
  have h3 : ¬ p 0 2 := fun t => c725 h t _x15 _x16 _x18 _x32 _x36 _x39 _x41
  have h4 : q 2 4 := Classical.byContradiction (fun t => c721 h h3 t _x15 _x16 _x18 _x32 h2 _x36 _x39)
  have h5 : q 1 5 := Classical.byContradiction (fun t => c716 h t _x32 _x39 h2 _x36)
  have h6 : q 1 4 := Classical.byContradiction (fun t => c624 h _x13 h1 _x16 t h5 _x32 h4 _x36 _x39)
  have h7 : q 0 3 := Classical.byContradiction (fun t => c547 h _x13 h0 _x41 _x16 h1 _x18 t h6 h5 _x36 _x39)
  have h8 : p 1 6 := Classical.byContradiction (fun t => c608 h t _x13 h1 _x16 h3 h6 _x32 _x36)
  exact c501 h h8 _x16 h1 h7 _x39
theorem c727 (_x30 : q 1 4) (_x13 : p 1 5) (_x20 : ¬ p 2 5) (_x16 : ¬ p 2 1) (_x32 : q 1 6) (_x36 : q 2 6) (_x39 : q 3 6) (_x41 : q 4 6) : False := by
  have h0 : ¬ q 2 5 := fun t => c710 h t _x36 _x41 _x39
  have h1 : q 1 5 := Classical.byContradiction (fun t => c716 h t _x32 _x39 h0 _x36)
  have h2 : q 1 3 := Classical.byContradiction (fun t => c612 h _x20 _x16 t _x30 h1 _x32 _x36 _x39 _x41)
  exact c584 h _x13 _x20 _x16 h2 _x30 h1 _x32 _x36 _x39
theorem c728 (_x19 : p 2 4) (_x15 : p 2 0) (_x16 : ¬ p 2 1) (_x18 : ¬ p 2 3) (_x32 : q 1 6) (_x36 : q 2 6) (_x39 : q 3 6) (_x41 : q 4 6) : False := by
  have h0 : ¬ q 2 5 := fun t => c710 h t _x36 _x41 _x39
  have h1 : ¬ p 0 2 := fun t => c725 h t _x15 _x16 _x18 _x32 _x36 _x39 _x41
  have h2 : q 2 4 := Classical.byContradiction (fun t => c721 h h1 t _x15 _x16 _x18 _x32 h0 _x36 _x39)
  have h3 : ¬ p 2 6 := fun t => c268 h t _x15
  have h4 : q 1 5 := Classical.byContradiction (fun t => c716 h t _x32 _x39 h0 _x36)
  have h5 : ¬ p 2 5 := fun t => c266 h _x19 t
  have h6 : ¬ p 2 2 := fun t => c233 h _x15 t _x19
  have h7 : p 1 5 := Classical.byContradiction (fun t => c726 h t _x19 _x15 _x16 _x18 _x32 _x36 _x39 _x41)
  have h8 : ¬ p 1 4 := fun t => c154 h t h7
  have h9 : ¬ p 1 6 := fun t => c155 h h7 t
  have h10 : ¬ q 1 4 := fun t => c727 h t h7 h5 _x16 _x32 _x36 _x39 _x41
  have h11 : ¬ p 0 3 := fun t => c441 h t h10
  have h12 : p 0 5 := Classical.byContradiction (fun t => c668 h h7 h6 h10 h4 _x16 t _x39)
  have h13 : q 1 3 := Classical.byContradiction (fun t => c625 h _x16 t h10 h4 _x32 h2 _x36 _x39)
  have h14 : p 0 4 := Classical.byContradiction (fun t => c350 h h13 h11 t h8 h9 h3 h5 h4)
  exact c434 h h14 h12
theorem c729 (_x30 : ¬ q 1 4) (_x13 : p 1 5) (_x19 : ¬ p 2 4) (_x3 : ¬ p 0 2) (_x16 : ¬ p 2 1) (_x32 : q 1 6) (_x36 : q 2 6) : False := by
  have h0 : ¬ p 1 4 := fun t => c154 h t _x13
  have h1 : ¬ p 0 3 := fun t => c441 h t _x30
  have h2 : ¬ p 1 3 := fun t => c212 h t _x13 _x30
  exact c405 h _x32 _x36 _x3 h1 h2 h0 _x19 _x16
theorem c730 (_x13 : p 1 5) (_x19 : ¬ p 2 4) (_x3 : ¬ p 0 2) (_x15 : p 2 0) (_x16 : ¬ p 2 1) (_x32 : q 1 6) (_x36 : q 2 6) (_x39 : q 3 6) (_x41 : q 4 6) : False := by
  have h0 : ¬ p 2 6 := fun t => c268 h t _x15
  have h1 : ¬ q 2 5 := fun t => c710 h t _x36 _x41 _x39
  have h2 : q 1 5 := Classical.byContradiction (fun t => c716 h t _x32 _x39 h1 _x36)
  have h3 : q 1 4 := Classical.byContradiction (fun t => c729 h t _x13 _x19 _x3 _x16 _x32 _x36)
  have h4 : p 2 5 := Classical.byContradiction (fun t => c727 h h3 _x13 t _x16 _x32 _x36 _x39 _x41)
  have h5 : ¬ p 2 2 := fun t => c234 h _x15 t h4
  have h6 : q 1 3 := Classical.byContradiction (fun t => c615 h _x13 h4 _x19 _x16 t h3 h2 _x32 _x36 _x39)
  have h7 : q 0 4 := Classical.byContradiction (fun t => c579 h h5 t _x13 h0 _x19 _x16 h6 h3 h2 _x32 _x36 _x39 _x41)
  exact c578 h h7 _x13 h4 _x16 h6 h3 h2 _x32 _x36 _x39
theorem c731 (_x12 : p 1 4) (_x17 : ¬ p 2 2) (_x13 : ¬ p 1 5) (_x19 : ¬ p 2 4) (_x3 : ¬ p 0 2) (_x16 : ¬ p 2 1) (_x18 : ¬ p 2 3) (_x32 : q 1 6) (_x35 : ¬ q 2 5) (_x36 : q 2 6) (_x39 : q 3 6) : False := by
  have h0 : q 1 5 := Classical.byContradiction (fun t => c716 h t _x32 _x39 _x35 _x36)
  have h1 : ¬ p 1 3 := fun t => c153 h t _x12
  have h2 : ¬ p 1 1 := fun t => c173 h t _x12 _x35
  have h3 : ¬ p 1 6 := fun t => c217 h _x12 t _x35
  have h4 : ¬ p 0 5 := fun t => c570 h t h1 _x13 _x18 _x19 _x16 h0 _x32 _x36
  exact c386 h h0 h4 _x3 _x17 _x18 _x39 h3 h2
theorem c732 (_x20 : p 2 5) (_x15 : p 2 0) (_x16 : ¬ p 2 1) (_x18 : ¬ p 2 3) (_x32 : q 1 6) (_x36 : q 2 6) (_x39 : q 3 6) (_x41 : q 4 6) : False := by
  have h0 : ¬ p 0 2 := fun t => c725 h t _x15 _x16 _x18 _x32 _x36 _x39 _x41
  have h1 : ¬ p 2 4 := fun t => c728 h t _x15 _x16 _x18 _x32 _x36 _x39 _x41
  have h2 : ¬ p 1 5 := fun t => c730 h t h1 h0 _x15 _x16 _x32 _x36 _x39 _x41
  have h3 : ¬ p 2 6 := fun t => c268 h t _x15
  have h4 : ¬ q 2 5 := fun t => c710 h t _x36 _x41 _x39
  have h5 : q 1 5 := Classical.byContradiction (fun t => c716 h t _x32 _x39 h4 _x36)
  have h6 : q 1 4 := Classical.byContradiction (fun t => c632 h _x20 _x16 t h5 _x32 _x36 _x39)
  have h7 : ¬ p 2 2 := fun t => c234 h _x15 t _x20
  have h8 : ¬ p 1 4 := fun t => c731 h t h7 h2 h1 h0 _x16 _x18 _x32 h4 _x36 _x39
  have h9 : p 1 3 := Classical.byContradiction (fun t => c483 h h6 h8 t _x39 h0 h7 _x16)
  have h10 : ¬ p 1 2 := fun t => c152 h t h9
  have h11 : ¬ p 1 1 := fun t => c205 h t h9 h4
  have h12 : p 0 5 := Classical.byContradiction (fun t => c514 h h10 t _x15 h2 h3 h6 h5 _x36 _x41)
  exact c592 h h12 _x18 h11 h1 h0 _x32 _x36
theorem c733 (_x15 : p 2 0) (_x16 : ¬ p 2 1) (_x18 : ¬ p 2 3) (_x32 : q 1 6) (_x36 : q 2 6) (_x39 : q 3 6) (_x41 : q 4 6) : False := by
  have h0 : ¬ q 2 5 := fun t => c710 h t _x36 _x41 _x39
  have h1 : q 1 5 := Classical.byContradiction (fun t => c716 h t _x32 _x39 h0 _x36)
  have h2 : ¬ p 0 2 := fun t => c725 h t _x15 _x16 _x18 _x32 _x36 _x39 _x41
  have h3 : q 2 4 := Classical.byContradiction (fun t => c721 h h2 t _x15 _x16 _x18 _x32 h0 _x36 _x39)
  have h4 : ¬ p 2 4 := fun t => c728 h t _x15 _x16 _x18 _x32 _x36 _x39 _x41
  have h5 : ¬ p 1 5 := fun t => c730 h t h4 h2 _x15 _x16 _x32 _x36 _x39 _x41
  have h6 : ¬ p 2 5 := fun t => c732 h t _x15 _x16 _x18 _x32 _x36 _x39 _x41
  have h7 : q 1 4 := Classical.byContradiction (fun t => c624 h h5 h6 _x16 t h1 _x32 h3 _x36 _x39)
  have h8 : p 1 6 := Classical.byContradiction (fun t => c608 h t h5 h6 _x16 h2 h7 _x32 _x36)
  have h9 : q 1 3 := Classical.byContradiction (fun t => c612 h h6 _x16 t h7 h1 _x32 _x36 _x39 _x41)
  have h10 : ¬ p 1 3 := fun t => c192 h t h8 h0
  have h11 : ¬ p 1 4 := fun t => c217 h t h8 h0
  have h12 : p 0 5 := Classical.byContradiction (fun t => c457 h h9 _x39 t h5 h11 h4 _x16)
  exact c570 h h12 h10 h5 _x18 h4 _x16 h1 _x32 _x36
theorem c734 (_x11 : ¬ p 1 3) (_x12 : ¬ p 1 4) (_x3 : ¬ p 0 2) (_x19 : ¬ p 2 4) (_x16 : ¬ p 2 1) (_x18 : ¬ p 2 3) (_x32 : q 1 6) (_x36 : q 2 6) : False := by
  have h0 : p 0 4 := Classical.byContradiction (fun t => c414 h _x32 _x36 _x3 t _x12 _x11 _x18 _x16)
  have h1 : p 0 3 := Classical.byContradiction (fun t => c405 h _x32 _x36 _x3 t _x11 _x12 _x19 _x16)
  exact c431 h h1 h0
theorem c735 (_x11 : p 1 3) (_x3 : ¬ p 0 2) (_x20 : ¬ p 2 5) (_x13 : ¬ p 1 5) (_x15 : ¬ p 2 0) (_x16 : ¬ p 2 1) (_x18 : ¬ p 2 3) (_x32 : q 1 6) (_x35 : ¬ q 2 5) (_x36 : q 2 6) : False := by
  have h0 : ¬ p 1 6 := fun t => c192 h _x11 t _x35
  have h1 : q 1 4 := Classical.byContradiction (fun t => c629 h _x11 _x18 _x15 t _x32 _x36)
  exact c608 h h0 _x13 _x20 _x16 _x3 h1 _x32 _x36
theorem c736 (_x3 : ¬ p 0 2) (_x20 : ¬ p 2 5) (_x13 : ¬ p 1 5) (_x19 : ¬ p 2 4) (_x15 : ¬ p 2 0) (_x16 : ¬ p 2 1) (_x18 : ¬ p 2 3) (_x32 : q 1 6) (_x35 : ¬ q 2 5) (_x36 : q 2 6) (_x39 : q 3 6) : False := by
  have h0 : q 1 5 := Classical.byContradiction (fun t => c716 h t _x32 _x39 _x35 _x36)
  have h1 : ¬ p 1 3 := fun t => c735 h t _x3 _x20 _x13 _x15 _x16 _x18 _x32 _x35 _x36
  have h2 : ¬ p 1 1 := fun t => c693 h _x18 h1 t _x16 _x3 h0 _x32 _x36 _x39
  have h3 : p 0 3 := Classical.byContradiction (fun t => c408 h _x32 _x36 _x3 t h1 _x13 _x20 _x16)
  have h4 : p 0 4 := Classical.byContradiction (fun t => c412 h _x32 _x36 _x3 t _x19 _x18 h1 h2)
  exact c431 h h3 h4
theorem c737 (_x20 : ¬ p 2 5) (_x13 : ¬ p 1 5) (_x19 : ¬ p 2 4) (_x15 : ¬ p 2 0) (_x16 : ¬ p 2 1) (_x18 : ¬ p 2 3) (_x32 : q 1 6) (_x35 : ¬ q 2 5) (_x36 : q 2 6) (_x39 : q 3 6) : False := by
  have h0 : q 1 5 := Classical.byContradiction (fun t => c716 h t _x32 _x39 _x35 _x36)
  have h1 : p 0 2 := Classical.byContradiction (fun t => c736 h t _x20 _x13 _x19 _x15 _x16 _x18 _x32 _x35 _x36 _x39)
  have h2 : ¬ p 0 3 := fun t => c427 h h1 t
  have h3 : ¬ p 0 4 := fun t => c428 h h1 t
  have h4 : q 1 3 := Classical.byContradiction (fun t => c439 h h1 t)
  have h5 : q 1 4 := Classical.byContradiction (fun t => c448 h h1 t)
  have h6 : p 2 6 := Classical.byContradiction (fun t => c722 h _x13 _x19 h1 t _x16 h0 _x35 _x39)
  have h7 : p 1 2 := Classical.byContradiction (fun t => c492 h h0 _x13 t _x36 h2 _x18 _x16)
  have h8 : p 1 6 := Classical.byContradiction (fun t => c348 h h4 h2 h3 _x19 _x20 _x13 t _x32)
  have h9 : ¬ q 0 3 := fun t => c507 h h6 t h4 h5 h0 _x36 _x39
  exact c185 h h7 h8 h9
theorem c738 (_x13 : ¬ p 1 5) (_x19 : ¬ p 2 4) (_x16 : ¬ p 2 1) (_x18 : ¬ p 2 3) (_x32 : q 1 6) (_x36 : q 2 6) (_x39 : q 3 6) (_x41 : q 4 6) : False := by
  have h0 : ¬ p 2 0 := fun t => c733 h t _x16 _x18 _x32 _x36 _x39 _x41
  have h1 : ¬ q 2 5 := fun t => c710 h t _x36 _x41 _x39
  have h2 : q 1 5 := Classical.byContradiction (fun t => c716 h t _x32 _x39 h1 _x36)
  have h3 : p 2 5 := Classical.byContradiction (fun t => c737 h t _x13 _x19 h0 _x16 _x18 _x32 h1 _x36 _x39)
  have h4 : ¬ p 2 6 := fun t => c267 h h3 t
  have h5 : q 1 4 := Classical.byContradiction (fun t => c632 h h3 _x16 t h2 _x32 _x36 _x39)
  have h6 : ¬ p 0 2 := fun t => c722 h _x13 _x19 t h4 _x16 h2 h1 _x39
  have h7 : ¬ p 1 1 := fun t => c508 h t h0 _x19 h5 _x36
  have h8 : ¬ p 0 5 := fun t => c592 h t _x18 h7 _x19 h6 _x32 _x36
  have h9 : p 1 0 := Classical.byContradiction (fun t => c690 h h7 t _x18 h0 h6 h2 _x32 _x36 _x39)
  have h10 : p 1 2 := Classical.byContradiction (fun t => c618 h h8 t _x13 h3 _x16 h5 h2 _x36 _x41)
  have h11 : ¬ p 1 3 := fun t => c152 h h10 t
  have h12 : ¬ p 1 4 := fun t => c121 h h9 h10 t
  exact c734 h h11 h12 h6 _x19 _x16 _x18 _x32 _x36
theorem c739 (_x3 : ¬ p 0 2) (_x13 : p 1 5) (_x19 : ¬ p 2 4) (_x15 : ¬ p 2 0) (_x16 : ¬ p 2 1) (_x18 : ¬ p 2 3) (_x31 : q 1 5) (_x32 : q 1 6) (_x36 : q 2 6) (_x39 : q 3 6) : False := by
  have h0 : ¬ p 1 4 := fun t => c154 h t _x13
  have h1 : q 1 4 := Classical.byContradiction (fun t => c729 h t _x13 _x19 _x3 _x16 _x32 _x36)
  have h2 : p 1 3 := Classical.byContradiction (fun t => c734 h t h0 _x3 _x19 _x16 _x18 _x32 _x36)
  have h3 : ¬ p 1 1 := fun t => c508 h t _x15 _x19 h1 _x36
  have h4 : ¬ p 1 0 := fun t => c125 h t h2 _x13
  exact c690 h h3 h4 _x18 _x15 _x3 _x31 _x32 _x36 _x39
theorem c740 (_x19 : ¬ p 2 4) (_x16 : ¬ p 2 1) (_x18 : ¬ p 2 3) (_x32 : q 1 6) (_x36 : q 2 6) (_x39 : q 3 6) (_x41 : q 4 6) : False := by
  have h0 : ¬ p 2 0 := fun t => c733 h t _x16 _x18 _x32 _x36 _x39 _x41
  have h1 : ¬ q 2 5 := fun t => c710 h t _x36 _x41 _x39
  have h2 : q 1 5 := Classical.byContradiction (fun t => c716 h t _x32 _x39 h1 _x36)
  have h3 : p 1 5 := Classical.byContradiction (fun t => c738 h t _x19 _x16 _x18 _x32 _x36 _x39 _x41)
  have h4 : ¬ p 1 4 := fun t => c154 h t h3
  have h5 : p 0 2 := Classical.byContradiction (fun t => c739 h t h3 _x19 h0 _x16 _x18 h2 _x32 _x36 _x39)
  have h6 : ¬ p 0 3 := fun t => c427 h h5 t
  have h7 : ¬ p 0 5 := fun t => c429 h h5 t
  have h8 : q 1 4 := Classical.byContradiction (fun t => c448 h h5 t)
  have h9 : p 1 2 := Classical.byContradiction (fun t => c485 h h8 h4 t _x36 h6 _x18 _x16)
  have h10 : ¬ p 1 1 := fun t => c508 h t h0 _x19 h8 _x36
  have h11 : ¬ p 1 0 := fun t => c122 h t h9 h3
  exact c478 h h11 h10 h2 h7 _x39 _x18 h0
theorem c741 (_x3 : p 0 2) (_x16 : ¬ p 2 1) (_x18 : ¬ p 2 3) (_x32 : q 1 6) (_x36 : q 2 6) (_x39 : q 3 6) (_x41 : q 4 6) : False := by
  have h0 : ¬ q 2 5 := fun t => c710 h t _x36 _x41 _x39
  have h1 : p 2 4 := Classical.byContradiction (fun t => c740 h t _x16 _x18 _x32 _x36 _x39 _x41)
  have h2 : ¬ p 2 6 := fun t => c329 h h1 t h0
  have h3 : ¬ p 2 5 := fun t => c266 h h1 t
  have h4 : ¬ p 2 0 := fun t => c733 h t _x16 _x18 _x32 _x36 _x39 _x41
  have h5 : q 1 5 := Classical.byContradiction (fun t => c716 h t _x32 _x39 h0 _x36)
  have h6 : ¬ p 0 4 := fun t => c428 h _x3 t
  have h7 : ¬ p 0 5 := fun t => c429 h _x3 t
  have h8 : q 1 4 := Classical.byContradiction (fun t => c448 h _x3 t)
  have h9 : ¬ p 1 1 := fun t => c647 h t h2 h4 h3 _x18 _x16 h8 h6 _x32 _x36
  have h10 : ¬ p 2 2 := fun t => c664 h h1 h4 t h8 h5 _x16 h7 _x36 _x39 _x41
  have h11 : ¬ p 1 5 := fun t => c582 h _x18 h4 t h3 _x16 h8 h5 _x32 _x36 _x39
  have h12 : ¬ q 0 3 := fun t => c487 h t _x39 h9 h11 h3 h4
  exact c547 h h11 h10 _x41 _x16 h3 _x18 h12 h8 h5 _x36 _x39
theorem c742 (_x13 : ¬ p 1 5) (_x16 : ¬ p 2 1) (_x18 : ¬ p 2 3) (_x32 : q 1 6) (_x36 : q 2 6) (_x39 : q 3 6) (_x41 : q 4 6) : False := by
  have h0 : ¬ p 0 2 := fun t => c741 h t _x16 _x18 _x32 _x36 _x39 _x41
  have h1 : p 2 4 := Classical.byContradiction (fun t => c740 h t _x16 _x18 _x32 _x36 _x39 _x41)
  have h2 : ¬ p 2 5 := fun t => c266 h h1 t
  have h3 : ¬ p 2 0 := fun t => c733 h t _x16 _x18 _x32 _x36 _x39 _x41
  have h4 : ¬ q 2 5 := fun t => c710 h t _x36 _x41 _x39
  have h5 : q 1 5 := Classical.byContradiction (fun t => c716 h t _x32 _x39 h4 _x36)
  have h6 : ¬ p 1 3 := fun t => c735 h t h0 h2 _x13 h3 _x16 _x18 _x32 h4 _x36
  have h7 : ¬ p 1 1 := fun t => c693 h _x18 h6 t _x16 h0 h5 _x32 _x36 _x39
  have h8 : p 0 3 := Classical.byContradiction (fun t => c408 h _x32 _x36 h0 t h6 _x13 h2 _x16)
  have h9 : ¬ q 0 3 := fun t => c487 h t _x39 h7 _x13 h2 h3
  have h10 : q 1 4 := Classical.byContradiction (fun t => c441 h h8 t)
  have h11 : p 2 2 := Classical.byContradiction (fun t => c603 h h9 t h2 _x18 _x16 h0 h10 h5 _x32 _x36 _x39 _x41)
  exact c319 h h11 h1 h9
theorem c743 (_x16 : ¬ p 2 1) (_x18 : ¬ p 2 3) (_x32 : q 1 6) (_x36 : q 2 6) (_x39 : q 3 6) (_x41 : q 4 6) : False := by
  have h0 : ¬ q 2 5 := fun t => c710 h t _x36 _x41 _x39
  have h1 : q 1 5 := Classical.byContradiction (fun t => c716 h t _x32 _x39 h0 _x36)
  have h2 : ¬ p 2 0 := fun t => c733 h t _x16 _x18 _x32 _x36 _x39 _x41
  have h3 : p 2 4 := Classical.byContradiction (fun t => c740 h t _x16 _x18 _x32 _x36 _x39 _x41)
  have h4 : ¬ p 2 5 := fun t => c266 h h3 t
  have h5 : ¬ p 2 6 := fun t => c329 h h3 t h0
  have h6 : ¬ p 0 2 := fun t => c741 h t _x16 _x18 _x32 _x36 _x39 _x41
  have h7 : p 1 5 := Classical.byContradiction (fun t => c742 h t _x16 _x18 _x32 _x36 _x39 _x41)
  have h8 : ¬ p 1 4 := fun t => c154 h t h7
  have h9 : ¬ q 1 4 := fun t => c727 h t h7 h4 _x16 _x32 _x36 _x39 _x41
  have h10 : ¬ p 1 3 := fun t => c629 h t _x18 h2 h9 _x32 _x36
  have h11 : ¬ p 1 2 := fun t => c622 h t h4 _x16 h9 _x32 _x36
  have h12 : p 0 4 := Classical.byContradiction (fun t => c414 h _x32 _x36 h6 t h8 h10 _x18 _x16)
  have h13 : p 0 5 := Classical.byContradiction (fun t => c383 h h1 t h6 h11 h10 _x39 h5 _x16)
  exact c434 h h12 h13
theorem c744 (_x3 : ¬ p 0 2) (_x19 : ¬ p 2 4) (_x16 : p 2 1) (_x18 : ¬ p 2 3) (_x31 : q 1 5) (_x32 : q 1 6) (_x36 : q 2 6) (_x39 : q 3 6) : False := by
  have h0 : ¬ p 2 0 := fun t => c262 h t _x16
  have h1 : q 2 4 := Classical.byContradiction (fun t => c691 h _x16 _x3 _x31 _x32 t _x36 _x39)
  have h2 : ¬ p 1 0 := fun t => c689 h t _x18 _x16 _x3 _x31 _x32 _x36 _x39
  have h3 : q 1 4 := Classical.byContradiction (fun t => c631 h _x16 t _x31 _x32 h1 _x36 _x39)
  have h4 : p 1 1 := Classical.byContradiction (fun t => c690 h t h2 _x18 h0 _x3 _x31 _x32 _x36 _x39)
  exact c508 h h4 h0 _x19 h3 _x36
theorem c745 (_x18 : ¬ p 2 3) (_x32 : q 1 6) (_x36 : q 2 6) (_x39 : q 3 6) (_x41 : q 4 6) : False := by
  have h0 : ¬ q 2 5 := fun t => c710 h t _x36 _x41 _x39
  have h1 : q 1 5 := Classical.byContradiction (fun t => c716 h t _x32 _x39 h0 _x36)
  have h2 : p 2 1 := Classical.byContradiction (fun t => c743 h t _x18 _x32 _x36 _x39 _x41)
  have h3 : ¬ p 2 0 := fun t => c262 h t h2
  have h4 : ¬ p 2 2 := fun t => c263 h h2 t
  have h5 : ¬ p 2 4 := fun t => c285 h h2 t h0
  have h6 : p 0 2 := Classical.byContradiction (fun t => c744 h t h5 h2 _x18 h1 _x32 _x36 _x39)
  have h7 : ¬ p 0 3 := fun t => c427 h h6 t
  have h8 : ¬ p 0 4 := fun t => c428 h h6 t
  have h9 : ¬ p 0 5 := fun t => c429 h h6 t
  have h10 : q 1 3 := Classical.byContradiction (fun t => c439 h h6 t)
  have h11 : q 1 4 := Classical.byContradiction (fun t => c448 h h6 t)
  have h12 : ¬ p 1 1 := fun t => c508 h t h3 h5 h11 _x36
  have h13 : p 1 0 := Classical.byContradiction (fun t => c478 h t h12 h1 h9 _x39 _x18 h3)
  have h14 : ¬ p 1 6 := fun t => c156 h t h13
  have h15 : p 2 5 := Classical.byContradiction (fun t => c371 h h11 h8 h9 t h4 _x36 h14 h12)
  have h16 : ¬ p 2 6 := fun t => c267 h h15 t
  have h17 : q 0 4 := Classical.byContradiction (fun t => c288 h h2 h15 t)
  have h18 : p 1 5 := Classical.byContradiction (fun t => c351 h h10 h7 h8 h5 h16 h14 t h1)
  exact c539 h h2 h15 h9 h18 h12 h3 h17 h1 _x39
theorem c746 (_x3 : p 0 2) (_x32 : q 1 6) (_x36 : q 2 6) (_x39 : q 3 6) (_x41 : q 4 6) : False := by
  have h0 : ¬ q 2 5 := fun t => c710 h t _x36 _x41 _x39
  have h1 : p 2 3 := Classical.byContradiction (fun t => c745 h t _x32 _x36 _x39 _x41)
  have h2 : ¬ p 2 1 := fun t => c317 h t h1 h0
  have h3 : ¬ p 2 6 := fun t => c304 h h1 t h0
  have h4 : ¬ p 2 4 := fun t => c265 h h1 t
  have h5 : ¬ p 2 2 := fun t => c264 h t h1
  have h6 : q 1 5 := Classical.byContradiction (fun t => c716 h t _x32 _x39 h0 _x36)
  have h7 : q 1 3 := Classical.byContradiction (fun t => c439 h _x3 t)
  have h8 : q 1 4 := Classical.byContradiction (fun t => c448 h _x3 t)
  have h9 : p 1 5 := Classical.byContradiction (fun t => c722 h t h4 _x3 h3 h2 h6 h0 _x39)
  have h10 : p 2 5 := Classical.byContradiction (fun t => c727 h h8 h9 t h2 _x32 _x36 _x39 _x41)
  have h11 : q 0 4 := Classical.byContradiction (fun t => c579 h h5 t h9 h3 h4 h2 h7 h8 h6 _x32 _x36 _x39 _x41)
  exact c578 h h11 h9 h10 h2 h7 h8 h6 _x32 _x36 _x39
theorem c747 (_x13 : p 1 5) (_x30 : q 1 4) (_x32 : q 1 6) (_x36 : q 2 6) (_x39 : q 3 6) (_x41 : q 4 6) : False := by
  have h0 : ¬ q 2 5 := fun t => c710 h t _x36 _x41 _x39
  have h1 : p 2 3 := Classical.byContradiction (fun t => c745 h t _x32 _x36 _x39 _x41)
  have h2 : ¬ p 2 1 := fun t => c317 h t h1 h0
  have h3 : ¬ p 2 4 := fun t => c265 h h1 t
  have h4 : q 1 5 := Classical.byContradiction (fun t => c716 h t _x32 _x39 h0 _x36)
  have h5 : p 2 5 := Classical.byContradiction (fun t => c727 h _x30 _x13 t h2 _x32 _x36 _x39 _x41)
  have h6 : q 0 4 := Classical.byContradiction (fun t => c323 h h1 h5 t)
  have h7 : q 1 3 := Classical.byContradiction (fun t => c615 h _x13 h5 h3 h2 t _x30 h4 _x32 _x36 _x39)
  exact c578 h h6 _x13 h5 h2 h7 _x30 h4 _x32 _x36 _x39
theorem c748 (_x29 : q 1 3) (_x15 : ¬ p 2 0) (_x25 : q 0 4) (_x13 : ¬ p 1 5) (_x30 : q 1 4) (_x16 : ¬ p 2 1) (_x21 : ¬ p 2 6) (_x19 : ¬ p 2 4) (_x31 : q 1 5) (_x35 : ¬ q 2 5) (_x36 : q 2 6) (_x39 : q 3 6) : False := by
  have h0 : ¬ p 0 5 := fun t => c526 h t _x13 _x15 _x19 _x21 _x29 _x30 _x31 _x36
  have h1 : p 1 4 := Classical.byContradiction (fun t => c457 h _x29 _x39 h0 _x13 t _x19 _x16)
  have h2 : p 1 6 := Classical.byContradiction (fun t => c473 h _x25 _x30 h0 _x13 t _x21 _x15)
  exact c217 h h1 h2 _x35
theorem c749 (_x20 : p 2 5) (_x13 : ¬ p 1 5) (_x30 : q 1 4) (_x3 : ¬ p 0 2) (_x18 : p 2 3) (_x32 : q 1 6) (_x35 : ¬ q 2 5) (_x36 : q 2 6) (_x39 : q 3 6) : False := by
  have h0 : ¬ p 2 1 := fun t => c317 h t _x18 _x35
  have h1 : ¬ p 2 6 := fun t => c304 h _x18 t _x35
  have h2 : ¬ p 2 4 := fun t => c265 h _x18 t
  have h3 : q 1 5 := Classical.byContradiction (fun t => c716 h t _x32 _x39 _x35 _x36)
  have h4 : q 0 4 := Classical.byContradiction (fun t => c323 h _x18 _x20 t)
  have h5 : ¬ p 2 0 := fun t => c237 h t _x18 _x20
  have h6 : ¬ q 1 3 := fun t => c748 h t h5 h4 _x13 _x30 h0 h1 h2 h3 _x35 _x36 _x39
  have h7 : ¬ p 1 2 := fun t => c616 h t _x20 h2 h0 h6 _x30 _x32 _x36 _x39
  have h8 : p 1 0 := Classical.byContradiction (fun t => c470 h t h7 _x36 _x30 h2 h5)
  have h9 : p 1 6 := Classical.byContradiction (fun t => c469 h h4 _x30 _x3 h7 t h1 h5)
  exact c156 h h9 h8
theorem c750 (_x30 : q 1 4) (_x32 : q 1 6) (_x36 : q 2 6) (_x39 : q 3 6) (_x41 : q 4 6) : False := by
  have h0 : ¬ p 0 2 := fun t => c746 h t _x32 _x36 _x39 _x41
  have h1 : ¬ q 2 5 := fun t => c710 h t _x36 _x41 _x39
  have h2 : p 2 3 := Classical.byContradiction (fun t => c745 h t _x32 _x36 _x39 _x41)
  have h3 : ¬ p 2 1 := fun t => c317 h t h2 h1
  have h4 : ¬ p 2 6 := fun t => c304 h h2 t h1
  have h5 : ¬ p 2 4 := fun t => c265 h h2 t
  have h6 : ¬ p 2 2 := fun t => c264 h t h2
  have h7 : q 1 5 := Classical.byContradiction (fun t => c716 h t _x32 _x39 h1 _x36)
  have h8 : ¬ p 1 5 := fun t => c747 h t _x30 _x32 _x36 _x39 _x41
  have h9 : ¬ p 2 5 := fun t => c749 h t h8 _x30 h0 h2 _x32 h1 _x36 _x39
  have h10 : p 1 6 := Classical.byContradiction (fun t => c608 h t h8 h9 h3 h0 _x30 _x32 _x36)
  have h11 : q 1 3 := Classical.byContradiction (fun t => c612 h h9 h3 t _x30 h7 _x32 _x36 _x39 _x41)
  have h12 : ¬ q 0 3 := fun t => c501 h h10 h3 h9 t _x39
  exact c557 h h8 h6 h4 h5 h3 h12 h11 _x30 h7 _x36 _x39 _x41
theorem c751 (_x32 : q 1 6) (_x36 : q 2 6) (_x39 : q 3 6) (_x41 : q 4 6) : False := by
  have h0 : ¬ q 2 5 := fun t => c710 h t _x36 _x41 _x39
  have h1 : q 1 5 := Classical.byContradiction (fun t => c716 h t _x32 _x39 h0 _x36)
  have h2 : p 2 3 := Classical.byContradiction (fun t => c745 h t _x32 _x36 _x39 _x41)
  have h3 : ¬ p 2 4 := fun t => c265 h h2 t
  have h4 : ¬ p 2 1 := fun t => c317 h t h2 h0
  have h5 : ¬ p 0 2 := fun t => c746 h t _x32 _x36 _x39 _x41
  have h6 : ¬ q 1 4 := fun t => c750 h t _x32 _x36 _x39 _x41
  have h7 : ¬ p 0 3 := fun t => c441 h t h6
  have h8 : ¬ p 2 5 := fun t => c324 h h2 t h6
  have h9 : ¬ p 2 0 := fun t => c273 h t h2 h6
  have h10 : ¬ p 1 2 := fun t => c622 h t h8 h4 h6 _x32 _x36
  have h11 : ¬ p 1 5 := fun t => c729 h h6 t h3 h5 h4 _x32 _x36
  have h12 : p 1 3 := Classical.byContradiction (fun t => c408 h _x32 _x36 h5 h7 t h11 h8 h4)
  have h13 : ¬ p 1 4 := fun t => c153 h h12 t
  have h14 : ¬ p 1 1 := fun t => c205 h t h12 h0
  have h15 : ¬ p 1 0 := fun t => c161 h t h12 h6
  exact c623 h h14 h9 h15 h13 h2 h10 h5 h7 h1 _x32 _x36 _x39
theorem c752 (_x11 : p 1 3) (_x31 : q 1 5) (_x18 : ¬ p 2 3) (_x17 : ¬ p 2 2) (_x6 : ¬ p 0 5) (_x3 : ¬ p 0 2) (_x35 : ¬ q 2 5) (_x39 : q 3 6) : False := by
  have h0 : ¬ p 1 6 := fun t => c192 h _x11 t _x35
  have h1 : ¬ p 1 1 := fun t => c205 h t _x11 _x35
  exact c386 h _x31 _x6 _x3 _x17 _x18 _x39 h0 h1
theorem c753 (_x4 : ¬ p 0 3) (_x11 : ¬ p 1 3) (_x10 : ¬ p 1 2) (_x31 : q 1 5) (_x16 : p 2 1) (_x6 : ¬ p 0 5) (_x35 : ¬ q 2 5) (_x36 : q 2 6) (_x39 : q 3 6) : False := by
  have h0 : ¬ p 2 3 := fun t => c317 h _x16 t _x35
  have h1 : ¬ p 2 2 := fun t => c263 h _x16 t
  have h2 : ¬ p 2 0 := fun t => c262 h t _x16
  have h3 : p 2 5 := Classical.byContradiction (fun t => c626 h _x11 t _x16 _x4 _x31 _x36 _x39)
  have h4 : ¬ p 2 6 := fun t => c267 h h3 t
  have h5 : q 0 4 := Classical.byContradiction (fun t => c288 h _x16 h3 t)
  have h6 : p 1 1 := Classical.byContradiction (fun t => c403 h _x31 _x6 _x4 _x39 h4 h1 _x10 t)
  have h7 : p 1 4 := Classical.byContradiction (fun t => c482 h h5 t _x10 _x36 _x4 h0 h2)
  exact c173 h h6 h7 _x35
theorem c754 (_x31 : q 1 5) (_x16 : p 2 1) (_x32 : ¬ q 1 6) (_x35 : ¬ q 2 5) (_x36 : q 2 6) (_x39 : q 3 6) : False := by
  have h0 : ¬ p 2 3 := fun t => c317 h _x16 t _x35
  have h1 : ¬ p 2 4 := fun t => c285 h _x16 t _x35
  have h2 : ¬ p 2 2 := fun t => c263 h _x16 t
  have h3 : ¬ p 2 0 := fun t => c262 h t _x16
  have h4 : ¬ p 0 5 := fun t => c445 h t _x32
  have h5 : ¬ p 0 2 := fun t => c440 h t _x32
  have h6 : ¬ p 1 2 := fun t => c671 h t h3 h0 _x31 _x32 _x39
  have h7 : ¬ p 1 3 := fun t => c752 h t _x31 h0 h2 h4 h5 _x35 _x39
  have h8 : ¬ q 0 5 := fun t => c477 h t _x31 h5 h6 h7 h0 h3
  have h9 : p 0 3 := Classical.byContradiction (fun t => c753 h t h7 h6 _x31 _x16 h4 _x35 _x36 _x39)
  have h10 : ¬ p 2 6 := fun t => c290 h _x16 t h8
  have h11 : ¬ p 0 4 := fun t => c431 h h9 t
  have h12 : q 1 4 := Classical.byContradiction (fun t => c441 h h9 t)
  have h13 : p 1 1 := Classical.byContradiction (fun t => c365 h h12 h11 h5 _x36 h10 h0 h7 t)
  exact c508 h h13 h3 h1 h12 _x36
theorem c755 (_x36 : q 2 6) (_x39 : q 3 6) (_x41 : q 4 6) : False := by
  have h0 : ¬ p 0 1 := fun t => c437 h t
  have h1 : ¬ p 0 6 := fun t => c438 h t
  have h2 : ¬ q 2 5 := fun t => c710 h t _x36 _x41 _x39
  have h3 : ¬ q 1 6 := fun t => c751 h t _x36 _x39 _x41
  have h4 : ¬ p 0 2 := fun t => c440 h t h3
  have h5 : ¬ p 0 5 := fun t => c445 h t h3
  have h6 : p 2 1 := Classical.byContradiction (fun t => c672 h t h3 _x41 _x36 _x39)
  have h7 : ¬ p 2 0 := fun t => c262 h t h6
  have h8 : ¬ p 2 2 := fun t => c263 h h6 t
  have h9 : ¬ p 2 4 := fun t => c285 h h6 t h2
  have h10 : ¬ q 1 5 := fun t => c754 h t h6 h3 h2 _x36 _x39
  have h11 : ¬ p 0 4 := fun t => c443 h t h10
  have h12 : ¬ p 1 0 := fun t => c683 h t h11 h6 h3 _x36 _x39
  have h13 : p 0 3 := Classical.byContradiction (fun t => c2 h h0 h4 t h11 h5 h1)
  have h14 : q 1 4 := Classical.byContradiction (fun t => c441 h h13 t)
  have h15 : ¬ p 1 1 := fun t => c508 h t h7 h9 h14 _x36
  have h16 : p 1 2 := Classical.byContradiction (fun t => c470 h h12 t _x36 h14 h9 h7)
  have h17 : p 2 6 := Classical.byContradiction (fun t => c361 h h12 h15 h14 h11 h4 _x36 t h7)
  have h18 : ¬ p 1 3 := fun t => c152 h h16 t
  have h19 : q 0 3 := Classical.byContradiction (fun t => c336 h h17 h6 t)
  exact c377 h h19 h18 h15 h14 h11 h4 h8 h7
theorem c756 (_x11 : ¬ p 1 3) (_x10 : ¬ p 1 2) (_x18 : ¬ p 2 3) (_x20 : ¬ p 2 5) (_x16 : p 2 1) (_x3 : ¬ p 0 2) (_x6 : ¬ p 0 5) (_x4 : ¬ p 0 3) (_x39 : q 3 6) : False := by
  have h0 : ¬ p 0 1 := fun t => c437 h t
  have h1 : ¬ p 0 6 := fun t => c438 h t
  have h2 : ¬ p 2 2 := fun t => c263 h _x16 t
  have h3 : ¬ p 2 0 := fun t => c262 h t _x16
  have h4 : p 0 4 := Classical.byContradiction (fun t => c2 h h0 _x3 _x4 t _x6 h1)
  have h5 : q 1 5 := Classical.byContradiction (fun t => c443 h h4 t)
  have h6 : ¬ q 0 5 := fun t => c477 h t h5 _x3 _x10 _x11 _x18 h3
  have h7 : p 1 0 := Classical.byContradiction (fun t => c481 h t _x11 _x39 h5 _x20 h3)
  have h8 : ¬ p 2 6 := fun t => c290 h _x16 t h6
  have h9 : ¬ p 1 1 := fun t => c150 h h7 t
  exact c403 h h5 _x6 _x4 _x39 h8 h2 _x10 h9
theorem c757 (_x16 : p 2 1) (_x32 : ¬ q 1 6) (_x36 : ¬ q 2 6) (_x39 : q 3 6) : False := by
  have h0 : ¬ p 0 1 := fun t => c437 h t
  have h1 : ¬ p 0 6 := fun t => c438 h t
  have h2 : ¬ p 0 3 := fun t => c442 h t _x36
  have h3 : ¬ p 0 5 := fun t => c452 h t _x36
  have h4 : ¬ p 0 2 := fun t => c440 h t _x32
  have h5 : p 0 4 := Classical.byContradiction (fun t => c2 h h0 h4 h2 t h3 h1)
  have h6 : q 1 5 := Classical.byContradiction (fun t => c443 h h5 t)
  have h7 : ¬ p 2 0 := fun t => c262 h t _x16
  have h8 : ¬ p 2 5 := fun t => c287 h _x16 t _x36
  have h9 : ¬ p 2 3 := fun t => c318 h _x16 t _x36
  have h10 : ¬ p 1 2 := fun t => c671 h t h7 h9 h6 _x32 _x39
  have h11 : p 1 3 := Classical.byContradiction (fun t => c756 h t h10 h9 h8 _x16 h4 h3 h2 _x39)
  have h12 : ¬ p 1 0 := fun t => c162 h t h11 _x36
  have h13 : ¬ p 1 1 := fun t => c206 h t h11 _x36
  exact c478 h h12 h13 h6 h3 _x39 h9 h7
theorem c758 (_x15 : ¬ p 2 0) (_x8 : ¬ p 1 0) (_x12 : ¬ p 1 4) (_x9 : ¬ p 1 1) (_x3 : ¬ p 0 2) (_x6 : ¬ p 0 5) (_x4 : ¬ p 0 3) (_x39 : q 3 6) : False := by
  have h0 : ¬ p 0 1 := fun t => c437 h t
  have h1 : ¬ p 0 6 := fun t => c438 h t
  have h2 : p 0 4 := Classical.byContradiction (fun t => c2 h h0 _x3 _x4 t _x6 h1)
  have h3 : q 1 5 := Classical.byContradiction (fun t => c443 h h2 t)
  have h4 : p 2 3 := Classical.byContradiction (fun t => c478 h _x8 _x9 h3 _x6 _x39 t _x15)
  have h5 : p 2 6 := Classical.byContradiction (fun t => c382 h _x8 _x9 h3 _x6 _x4 _x39 t _x15)
  have h6 : ¬ p 2 2 := fun t => c264 h t h4
  have h7 : q 0 4 := Classical.byContradiction (fun t => c303 h h4 h5 t)
  exact c385 h h7 _x12 _x9 h3 _x6 _x3 h6 _x15
theorem c759 (_x11 : p 1 3) (_x9 : ¬ p 1 1) (_x32 : ¬ q 1 6) (_x36 : ¬ q 2 6) (_x39 : q 3 6) : False := by
  have h0 : ¬ p 0 1 := fun t => c437 h t
  have h1 : ¬ p 0 6 := fun t => c438 h t
  have h2 : ¬ p 0 3 := fun t => c442 h t _x36
  have h3 : ¬ p 0 5 := fun t => c452 h t _x36
  have h4 : ¬ p 0 2 := fun t => c440 h t _x32
  have h5 : p 0 4 := Classical.byContradiction (fun t => c2 h h0 h4 h2 t h3 h1)
  have h6 : q 1 5 := Classical.byContradiction (fun t => c443 h h5 t)
  have h7 : ¬ p 1 2 := fun t => c152 h t _x11
  have h8 : ¬ p 1 4 := fun t => c153 h _x11 t
  have h9 : ¬ p 1 0 := fun t => c162 h t _x11 _x36
  have h10 : p 2 0 := Classical.byContradiction (fun t => c758 h t h9 h8 _x9 h4 h3 h2 _x39)
  have h11 : ¬ p 2 6 := fun t => c268 h t h10
  have h12 : ¬ p 2 2 := fun t => c272 h h10 t _x32
  exact c403 h h6 h3 h2 _x39 h11 h12 h7 _x9
theorem c760 (_x15 : p 2 0) (_x9 : ¬ p 1 1) (_x32 : ¬ q 1 6) (_x36 : ¬ q 2 6) (_x39 : q 3 6) : False := by
  have h0 : ¬ p 0 1 := fun t => c437 h t
  have h1 : ¬ p 0 6 := fun t => c438 h t
  have h2 : ¬ p 1 3 := fun t => c759 h t _x9 _x32 _x36 _x39
  have h3 : ¬ p 2 1 := fun t => c757 h t _x32 _x36 _x39
  have h4 : ¬ p 0 3 := fun t => c442 h t _x36
  have h5 : ¬ p 0 5 := fun t => c452 h t _x36
  have h6 : ¬ p 0 2 := fun t => c440 h t _x32
  have h7 : p 0 4 := Classical.byContradiction (fun t => c2 h h0 h6 h4 t h5 h1)
  have h8 : q 1 5 := Classical.byContradiction (fun t => c443 h h7 t)
  have h9 : ¬ p 2 6 := fun t => c268 h t _x15
  have h10 : ¬ p 2 2 := fun t => c272 h _x15 t _x32
  have h11 : ¬ p 2 5 := fun t => c277 h _x15 t _x32
  have h12 : ¬ p 2 3 := fun t => c274 h _x15 t _x36
  have h13 : p 1 2 := Classical.byContradiction (fun t => c383 h h8 h5 h6 t h2 _x39 h9 h3)
  have h14 : p 1 6 := Classical.byContradiction (fun t => c386 h h8 h5 h6 h10 h12 _x39 t _x9)
  have h15 : q 0 3 := Classical.byContradiction (fun t => c185 h h13 h14 t)
  exact c501 h h14 h3 h11 h15 _x39
theorem c761 (_x21 : ¬ p 2 6) (_x15 : ¬ p 2 0) (_x11 : ¬ p 1 3) (_x9 : ¬ p 1 1) (_x16 : ¬ p 2 1) (_x32 : ¬ q 1 6) (_x6 : ¬ p 0 5) (_x4 : ¬ p 0 3) (_x39 : q 3 6) : False := by
  have h0 : ¬ p 0 1 := fun t => c437 h t
  have h1 : ¬ p 0 6 := fun t => c438 h t
  have h2 : ¬ p 0 2 := fun t => c440 h t _x32
  have h3 : p 0 4 := Classical.byContradiction (fun t => c2 h h0 h2 _x4 t _x6 h1)
  have h4 : q 1 5 := Classical.byContradiction (fun t => c443 h h3 t)
  have h5 : p 1 0 := Classical.byContradiction (fun t => c382 h t _x9 h4 _x6 _x4 _x39 _x21 _x15)
  have h6 : p 1 2 := Classical.byContradiction (fun t => c383 h h4 _x6 h2 t _x11 _x39 _x21 _x16)
  exact c160 h h5 h6 _x32
theorem c762 (_x9 : ¬ p 1 1) (_x32 : ¬ q 1 6) (_x36 : ¬ q 2 6) (_x39 : q 3 6) : False := by
  have h0 : ¬ p 0 1 := fun t => c437 h t
  have h1 : ¬ p 0 6 := fun t => c438 h t
  have h2 : ¬ p 2 1 := fun t => c757 h t _x32 _x36 _x39
  have h3 : ¬ p 0 3 := fun t => c442 h t _x36
  have h4 : ¬ p 0 5 := fun t => c452 h t _x36
  have h5 : ¬ p 0 2 := fun t => c440 h t _x32
  have h6 : p 0 4 := Classical.byContradiction (fun t => c2 h h0 h5 h3 t h4 h1)
  have h7 : q 1 5 := Classical.byContradiction (fun t => c443 h h6 t)
  have h8 : ¬ p 1 3 := fun t => c759 h t _x9 _x32 _x36 _x39
  have h9 : ¬ p 2 0 := fun t => c760 h t _x9 _x32 _x36 _x39
  have h10 : p 2 6 := Classical.byContradiction (fun t => c761 h t h9 h8 _x9 h2 _x32 h4 h3 _x39)
  have h11 : ¬ p 2 5 := fun t => c267 h t h10
  have h12 : p 1 0 := Classical.byContradiction (fun t => c481 h t h8 _x39 h7 h11 h9)
  have h13 : ¬ p 1 6 := fun t => c156 h t h12
  have h14 : ¬ p 1 2 := fun t => c160 h h12 t _x32
  have h15 : ¬ p 1 5 := fun t => c165 h h12 t _x32
  have h16 : p 2 2 := Classical.byContradiction (fun t => c396 h h7 h4 h3 _x39 h13 h14 t h2)
  have h17 : q 0 3 := Classical.byContradiction (fun t => c297 h h16 h10 t)
  exact c502 h h15 h2 h10 h17 _x39
theorem c763 (_x32 : ¬ q 1 6) (_x36 : ¬ q 2 6) (_x39 : q 3 6) : False := by
  have h0 : ¬ p 0 6 := fun t => c438 h t
  have h1 : ¬ p 0 1 := fun t => c437 h t
  have h2 : ¬ p 0 5 := fun t => c452 h t _x36
  have h3 : ¬ p 0 3 := fun t => c442 h t _x36
  have h4 : ¬ p 0 2 := fun t => c440 h t _x32
  have h5 : p 0 4 := Classical.byContradiction (fun t => c2 h h1 h4 h3 t h2 h0)
  have h6 : q 1 5 := Classical.byContradiction (fun t => c443 h h5 t)
  have h7 : ¬ p 2 1 := fun t => c757 h t _x32 _x36 _x39
  have h8 : p 1 1 := Classical.byContradiction (fun t => c762 h t _x32 _x36 _x39)
  have h9 : ¬ p 1 0 := fun t => c150 h t h8
  have h10 : ¬ p 1 2 := fun t => c151 h h8 t
  have h11 : ¬ p 1 3 := fun t => c206 h h8 t _x36
  have h12 : p 2 6 := Classical.byContradiction (fun t => c383 h h6 h2 h4 h10 h11 _x39 t h7)
  have h13 : ¬ p 2 5 := fun t => c267 h t h12
  have h14 : ¬ p 2 0 := fun t => c268 h h12 t
  exact c481 h h9 h11 _x39 h6 h13 h14
theorem c764 (_x15 : ¬ p 2 0) (_x9 : p 1 1) (_x31 : q 1 5) (_x36 : ¬ q 2 6) (_x39 : q 3 6) : False := by
  have h0 : ¬ p 1 3 := fun t => c206 h _x9 t _x36
  have h1 : ¬ p 1 2 := fun t => c151 h _x9 t
  have h2 : ¬ p 1 0 := fun t => c150 h t _x9
  have h3 : ¬ p 0 5 := fun t => c452 h t _x36
  have h4 : p 2 5 := Classical.byContradiction (fun t => c481 h h2 h0 _x39 _x31 t _x15)
  have h5 : ¬ p 2 6 := fun t => c267 h h4 t
  have h6 : ¬ p 2 1 := fun t => c287 h t h4 _x36
  have h7 : p 0 2 := Classical.byContradiction (fun t => c383 h _x31 h3 t h1 h0 _x39 h5 h6)
  have h8 : ¬ p 0 4 := fun t => c428 h h7 t
  have h9 : q 1 3 := Classical.byContradiction (fun t => c439 h h7 t)
  have h10 : q 1 4 := Classical.byContradiction (fun t => c448 h h7 t)
  exact c455 h h2 h0 h9 h10 h8 h5 _x15
theorem c765 (_x9 : p 1 1) (_x31 : q 1 5) (_x36 : ¬ q 2 6) (_x39 : q 3 6) : False := by
  have h0 : q 1 6 := Classical.byContradiction (fun t => c763 h t _x36 _x39)
  have h1 : ¬ p 0 5 := fun t => c452 h t _x36
  have h2 : ¬ p 0 3 := fun t => c442 h t _x36
  have h3 : ¬ p 1 0 := fun t => c150 h t _x9
  have h4 : ¬ p 1 2 := fun t => c151 h _x9 t
  have h5 : ¬ p 1 5 := fun t => c175 h _x9 t _x36
  have h6 : ¬ p 1 3 := fun t => c206 h _x9 t _x36
  have h7 : p 2 0 := Classical.byContradiction (fun t => c764 h t _x9 _x31 _x36 _x39)
  have h8 : ¬ p 2 1 := fun t => c262 h h7 t
  have h9 : ¬ p 2 6 := fun t => c268 h t h7
  have h10 : ¬ p 2 5 := fun t => c332 h t h7 _x36
  have h11 : p 0 2 := Classical.byContradiction (fun t => c383 h _x31 h1 t h4 h6 _x39 h9 h8)
  have h12 : ¬ q 0 3 := fun t => c491 h t _x39 h8 h10 h5 h3
  have h13 : ¬ p 0 4 := fun t => c428 h h11 t
  have h14 : q 1 3 := Classical.byContradiction (fun t => c439 h h11 t)
  have h15 : ¬ p 1 4 := fun t => c174 h _x9 t h12
  exact c342 h h14 h2 h13 h15 h5 h10 h9 h0
theorem c766 (_x10 : ¬ p 1 2) (_x20 : ¬ p 2 5) (_x18 : ¬ p 2 3) (_x15 : p 2 0) (_x11 : ¬ p 1 3) (_x9 : ¬ p 1 1) (_x31 : q 1 5) (_x6 : ¬ p 0 5) (_x4 : ¬ p 0 3) (_x39 : q 3 6) : False := by
  have h0 : ¬ p 2 6 := fun t => c268 h t _x15
  have h1 : ¬ p 2 1 := fun t => c262 h _x15 t
  have h2 : p 0 2 := Classical.byContradiction (fun t => c383 h _x31 _x6 t _x10 _x11 _x39 h0 h1)
  have h3 : p 2 2 := Classical.byContradiction (fun t => c403 h _x31 _x6 _x4 _x39 h0 t _x10 _x9)
  have h4 : ¬ p 0 4 := fun t => c428 h h2 t
  have h5 : q 1 3 := Classical.byContradiction (fun t => c439 h h2 t)
  have h6 : ¬ p 2 4 := fun t => c233 h _x15 h3 t
  have h7 : p 1 4 := Classical.byContradiction (fun t => c489 h h5 _x39 _x6 _x20 h6 t _x9)
  have h8 : ¬ p 1 5 := fun t => c154 h h7 t
  have h9 : p 1 6 := Classical.byContradiction (fun t => c351 h h5 _x4 h4 h6 h0 t h8 _x31)
  have h10 : ¬ p 1 0 := fun t => c156 h h9 t
  have h11 : q 0 5 := Classical.byContradiction (fun t => c195 h h7 h9 t)
  exact c466 h h11 _x31 h4 h6 _x18 _x11 h10
theorem c767 (_x13 : ¬ p 1 5) (_x3 : p 0 2) (_x8 : ¬ p 1 0) (_x10 : p 1 2) (_x20 : ¬ p 2 5) (_x21 : ¬ p 2 6) (_x16 : ¬ p 2 1) (_x32 : q 1 6) (_x4 : ¬ p 0 3) (_x39 : q 3 6) : False := by
  have h0 : q 1 3 := Classical.byContradiction (fun t => c439 h _x3 t)
  have h1 : ¬ p 0 4 := fun t => c428 h _x3 t
  have h2 : p 1 4 := Classical.byContradiction (fun t => c342 h h0 _x4 h1 t _x13 _x20 _x21 _x32)
  have h3 : ¬ q 0 3 := fun t => c491 h t _x39 _x16 _x20 _x13 _x8
  exact c207 h _x10 h2 h3
theorem c768 (_x3 : p 0 2) (_x8 : ¬ p 1 0) (_x10 : p 1 2) (_x20 : ¬ p 2 5) (_x21 : ¬ p 2 6) (_x16 : ¬ p 2 1) (_x31 : q 1 5) (_x32 : q 1 6) (_x4 : ¬ p 0 3) (_x39 : q 3 6) : False := by
  have h0 : ¬ p 0 4 := fun t => c428 h _x3 t
  have h1 : q 1 3 := Classical.byContradiction (fun t => c439 h _x3 t)
  have h2 : p 1 5 := Classical.byContradiction (fun t => c767 h t _x3 _x8 _x10 _x20 _x21 _x16 _x32 _x4 _x39)
  have h3 : ¬ p 1 4 := fun t => c154 h t h2
  have h4 : ¬ p 1 6 := fun t => c155 h h2 t
  exact c350 h h1 _x4 h0 h3 h4 _x21 _x20 _x31
theorem c769 (_x13 : p 1 5) (_x29 : q 1 3) (_x3 : ¬ p 0 2) (_x20 : ¬ p 2 5) (_x18 : ¬ p 2 3) (_x15 : p 2 0) (_x9 : ¬ p 1 1) (_x31 : q 1 5) (_x6 : ¬ p 0 5) (_x39 : q 3 6) : False := by
  have h0 : ¬ p 1 4 := fun t => c154 h t _x13
  have h1 : ¬ p 1 6 := fun t => c155 h _x13 t
  have h2 : p 2 4 := Classical.byContradiction (fun t => c489 h _x29 _x39 _x6 _x20 t h0 _x9)
  have h3 : p 2 2 := Classical.byContradiction (fun t => c386 h _x31 _x6 _x3 t _x18 _x39 h1 _x9)
  exact c233 h _x15 h3 h2
theorem c770 (_x29 : q 1 3) (_x3 : ¬ p 0 2) (_x8 : ¬ p 1 0) (_x10 : p 1 2) (_x20 : ¬ p 2 5) (_x18 : ¬ p 2 3) (_x15 : p 2 0) (_x9 : ¬ p 1 1) (_x31 : q 1 5) (_x6 : ¬ p 0 5) (_x39 : q 3 6) : False := by
  have h0 : ¬ p 2 1 := fun t => c262 h _x15 t
  have h1 : ¬ p 1 5 := fun t => c769 h t _x29 _x3 _x20 _x18 _x15 _x9 _x31 _x6 _x39
  have h2 : ¬ q 0 3 := fun t => c491 h t _x39 h0 _x20 h1 _x8
  have h3 : ¬ p 1 6 := fun t => c185 h _x10 t h2
  have h4 : ¬ p 1 4 := fun t => c207 h _x10 t h2
  have h5 : p 2 2 := Classical.byContradiction (fun t => c386 h _x31 _x6 _x3 t _x18 _x39 h3 _x9)
  have h6 : p 2 4 := Classical.byContradiction (fun t => c489 h _x29 _x39 _x6 _x20 t h4 _x9)
  exact c233 h _x15 h5 h6
theorem c771 (_x14 : p 1 6) (_x10 : p 1 2) (_x20 : ¬ p 2 5) (_x16 : ¬ p 2 1) (_x39 : q 3 6) : False := by
  have h0 : ¬ q 0 3 := fun t => c501 h _x14 _x16 _x20 t _x39
  exact c185 h _x10 _x14 h0
theorem c772 (_x3 : ¬ p 0 2) (_x10 : p 1 2) (_x20 : ¬ p 2 5) (_x18 : ¬ p 2 3) (_x15 : p 2 0) (_x9 : ¬ p 1 1) (_x31 : q 1 5) (_x6 : ¬ p 0 5) (_x39 : q 3 6) : False := by
  have h0 : ¬ p 2 1 := fun t => c262 h _x15 t
  have h1 : ¬ p 1 6 := fun t => c771 h t _x10 _x20 h0 _x39
  have h2 : p 2 2 := Classical.byContradiction (fun t => c386 h _x31 _x6 _x3 t _x18 _x39 h1 _x9)
  have h3 : ¬ p 2 4 := fun t => c233 h _x15 h2 t
  have h4 : q 1 3 := Classical.byContradiction (fun t => c271 h _x15 h2 t)
  have h5 : p 1 4 := Classical.byContradiction (fun t => c489 h h4 _x39 _x6 _x20 h3 t _x9)
  have h6 : p 1 0 := Classical.byContradiction (fun t => c770 h h4 _x3 t _x10 _x20 _x18 _x15 _x9 _x31 _x6 _x39)
  exact c121 h h6 _x10 h5
theorem c773 (_x15 : p 2 0) (_x11 : ¬ p 1 3) (_x31 : q 1 5) (_x36 : ¬ q 2 6) (_x39 : q 3 6) : False := by
  have h0 : ¬ p 1 1 := fun t => c765 h t _x31 _x36 _x39
  have h1 : q 1 6 := Classical.byContradiction (fun t => c763 h t _x36 _x39)
  have h2 : ¬ p 0 5 := fun t => c452 h t _x36
  have h3 : ¬ p 0 3 := fun t => c442 h t _x36
  have h4 : ¬ p 2 1 := fun t => c262 h _x15 t
  have h5 : ¬ p 2 6 := fun t => c268 h t _x15
  have h6 : ¬ p 2 3 := fun t => c274 h _x15 t _x36
  have h7 : ¬ p 2 5 := fun t => c332 h t _x15 _x36
  have h8 : p 1 2 := Classical.byContradiction (fun t => c766 h t h7 h6 _x15 _x11 h0 _x31 h2 h3 _x39)
  have h9 : ¬ p 1 6 := fun t => c771 h t h8 h7 h4 _x39
  have h10 : p 0 2 := Classical.byContradiction (fun t => c772 h t h8 h7 h6 _x15 h0 _x31 h2 _x39)
  have h11 : ¬ p 0 4 := fun t => c428 h h10 t
  have h12 : q 1 3 := Classical.byContradiction (fun t => c439 h h10 t)
  have h13 : p 1 0 := Classical.byContradiction (fun t => c768 h h10 t h8 h7 h5 h4 _x31 h1 h3 _x39)
  have h14 : p 1 4 := Classical.byContradiction (fun t => c350 h h12 h3 h11 t h9 h5 h7 _x31)
  exact c121 h h13 h8 h14
theorem c774 (_x20 : ¬ p 2 5) (_x10 : p 1 2) (_x11 : ¬ p 1 3) (_x31 : q 1 5) (_x36 : ¬ q 2 6) (_x39 : q 3 6) : False := by
  have h0 : ¬ p 2 0 := fun t => c773 h t _x11 _x31 _x36 _x39
  have h1 : ¬ p 1 1 := fun t => c765 h t _x31 _x36 _x39
  have h2 : ¬ p 0 5 := fun t => c452 h t _x36
  have h3 : ¬ p 0 3 := fun t => c442 h t _x36
  have h4 : p 1 0 := Classical.byContradiction (fun t => c481 h t _x11 _x39 _x31 _x20 h0)
  have h5 : ¬ p 1 6 := fun t => c156 h t h4
  have h6 : ¬ p 1 5 := fun t => c220 h t h4 _x36
  have h7 : q 1 3 := Classical.byContradiction (fun t => c199 h h4 _x10 t)
  have h8 : ¬ p 1 4 := fun t => c121 h h4 _x10 t
  have h9 : ¬ q 0 3 := fun t => c487 h t _x39 h1 h6 _x20 h0
  have h10 : p 2 4 := Classical.byContradiction (fun t => c489 h h7 _x39 h2 _x20 t h8 h1)
  have h11 : ¬ p 2 3 := fun t => c265 h t h10
  have h12 : ¬ p 2 2 := fun t => c319 h t h10 h9
  have h13 : p 0 2 := Classical.byContradiction (fun t => c386 h _x31 h2 t h12 h11 _x39 h5 h1)
  have h14 : ¬ p 0 4 := fun t => c428 h h13 t
  have h15 : p 2 6 := Classical.byContradiction (fun t => c350 h h7 h3 h14 h8 h5 t _x20 _x31)
  have h16 : ¬ q 0 5 := fun t => c460 h t _x31 h14 h8 _x11 h11 h0
  exact c307 h h10 h15 h16
theorem c775 (_x10 : p 1 2) (_x11 : ¬ p 1 3) (_x31 : q 1 5) (_x36 : ¬ q 2 6) (_x39 : q 3 6) : False := by
  have h0 : ¬ p 2 0 := fun t => c773 h t _x11 _x31 _x36 _x39
  have h1 : ¬ p 1 1 := fun t => c765 h t _x31 _x36 _x39
  have h2 : ¬ p 0 5 := fun t => c452 h t _x36
  have h3 : ¬ p 0 3 := fun t => c442 h t _x36
  have h4 : p 2 5 := Classical.byContradiction (fun t => c774 h t _x10 _x11 _x31 _x36 _x39)
  have h5 : ¬ p 2 4 := fun t => c266 h t h4
  have h6 : ¬ p 2 6 := fun t => c267 h h4 t
  have h7 : ¬ p 2 1 := fun t => c287 h t h4 _x36
  have h8 : p 1 0 := Classical.byContradiction (fun t => c382 h t h1 _x31 h2 h3 _x39 h6 h0)
  have h9 : ¬ p 1 5 := fun t => c220 h t h8 _x36
  have h10 : q 1 3 := Classical.byContradiction (fun t => c199 h h8 _x10 t)
  have h11 : ¬ p 1 4 := fun t => c121 h h8 _x10 t
  exact c457 h h10 _x39 h2 h9 h11 h5 h7
theorem c776 (_x20 : p 2 5) (_x11 : ¬ p 1 3) (_x31 : q 1 5) (_x36 : ¬ q 2 6) (_x39 : q 3 6) : False := by
  have h0 : ¬ p 1 2 := fun t => c775 h t _x11 _x31 _x36 _x39
  have h1 : ¬ p 2 0 := fun t => c773 h t _x11 _x31 _x36 _x39
  have h2 : ¬ p 1 1 := fun t => c765 h t _x31 _x36 _x39
  have h3 : ¬ p 0 5 := fun t => c452 h t _x36
  have h4 : ¬ p 0 3 := fun t => c442 h t _x36
  have h5 : ¬ p 2 4 := fun t => c266 h t _x20
  have h6 : ¬ p 2 6 := fun t => c267 h _x20 t
  have h7 : ¬ p 2 1 := fun t => c287 h t _x20 _x36
  have h8 : p 1 0 := Classical.byContradiction (fun t => c382 h t h2 _x31 h3 h4 _x39 h6 h1)
  have h9 : p 0 2 := Classical.byContradiction (fun t => c383 h _x31 h3 t h0 _x11 _x39 h6 h7)
  have h10 : ¬ p 1 6 := fun t => c156 h t h8
  have h11 : ¬ p 1 5 := fun t => c220 h t h8 _x36
  have h12 : ¬ p 0 4 := fun t => c428 h h9 t
  have h13 : q 1 3 := Classical.byContradiction (fun t => c439 h h9 t)
  exact c351 h h13 h4 h12 h5 h6 h10 h11 _x31
theorem c777 (_x21 : ¬ p 2 6) (_x29 : q 1 3) (_x24 : ¬ q 0 3) (_x13 : ¬ p 1 5) (_x14 : ¬ p 1 6) (_x10 : ¬ p 1 2) (_x11 : ¬ p 1 3) (_x9 : ¬ p 1 1) (_x31 : q 1 5) (_x6 : ¬ p 0 5) (_x4 : ¬ p 0 3) (_x39 : q 3 6) : False := by
  have h0 : p 2 2 := Classical.byContradiction (fun t => c403 h _x31 _x6 _x4 _x39 _x21 t _x10 _x9)
  have h1 : ¬ p 2 1 := fun t => c263 h t h0
  have h2 : ¬ p 2 4 := fun t => c319 h h0 t _x24
  have h3 : p 0 2 := Classical.byContradiction (fun t => c383 h _x31 _x6 t _x10 _x11 _x39 _x21 h1)
  have h4 : p 0 4 := Classical.byContradiction (fun t => c351 h _x29 _x4 t h2 _x21 _x14 _x13 _x31)
  exact c428 h h3 h4
theorem c778 (_x21 : p 2 6) (_x24 : ¬ q 0 3) (_x14 : ¬ p 1 6) (_x10 : ¬ p 1 2) (_x31 : q 1 5) (_x6 : ¬ p 0 5) (_x4 : ¬ p 0 3) (_x39 : q 3 6) : False := by
  have h0 : ¬ p 2 1 := fun t => c336 h _x21 t _x24
  have h1 : ¬ p 2 2 := fun t => c297 h t _x21 _x24
  exact c396 h _x31 _x6 _x4 _x39 _x14 _x10 h1 h0
theorem c779 (_x11 : ¬ p 1 3) (_x31 : q 1 5) (_x36 : ¬ q 2 6) (_x39 : q 3 6) : False := by
  have h0 : ¬ p 1 1 := fun t => c765 h t _x31 _x36 _x39
  have h1 : ¬ p 0 5 := fun t => c452 h t _x36
  have h2 : ¬ p 0 3 := fun t => c442 h t _x36
  have h3 : ¬ p 2 0 := fun t => c773 h t _x11 _x31 _x36 _x39
  have h4 : ¬ p 1 2 := fun t => c775 h t _x11 _x31 _x36 _x39
  have h5 : ¬ p 2 5 := fun t => c776 h t _x11 _x31 _x36 _x39
  have h6 : p 1 0 := Classical.byContradiction (fun t => c481 h t _x11 _x39 _x31 h5 h3)
  have h7 : ¬ p 1 6 := fun t => c156 h t h6
  have h8 : ¬ p 1 5 := fun t => c220 h t h6 _x36
  have h9 : ¬ q 0 3 := fun t => c487 h t _x39 h0 h8 h5 h3
  have h10 : ¬ p 2 6 := fun t => c778 h t h9 h7 h4 _x31 h1 h2 _x39
  have h11 : p 2 2 := Classical.byContradiction (fun t => c403 h _x31 h1 h2 _x39 h10 t h4 h0)
  have h12 : ¬ q 1 3 := fun t => c777 h h10 t h9 h8 h7 h4 _x11 h0 _x31 h1 h2 _x39
  have h13 : ¬ p 2 1 := fun t => c263 h t h11
  have h14 : ¬ p 0 2 := fun t => c439 h t h12
  exact c383 h _x31 h1 h14 h4 _x11 _x39 h10 h13
theorem c780 (_x15 : ¬ p 2 0) (_x8 : ¬ p 1 0) (_x12 : ¬ p 1 4) (_x10 : ¬ p 1 2) (_x9 : ¬ p 1 1) (_x31 : q 1 5) (_x6 : ¬ p 0 5) (_x4 : ¬ p 0 3) (_x39 : q 3 6) : False := by
  have h0 : p 0 2 := Classical.byContradiction (fun t => c758 h _x15 _x8 _x12 _x9 t _x6 _x4 _x39)
  have h1 : p 2 3 := Classical.byContradiction (fun t => c478 h _x8 _x9 _x31 _x6 _x39 t _x15)
  have h2 : p 2 6 := Classical.byContradiction (fun t => c382 h _x8 _x9 _x31 _x6 _x4 _x39 t _x15)
  have h3 : ¬ p 0 4 := fun t => c428 h h0 t
  have h4 : q 1 3 := Classical.byContradiction (fun t => c439 h h0 t)
  have h5 : ¬ p 2 2 := fun t => c264 h t h1
  have h6 : ¬ p 2 5 := fun t => c267 h t h2
  exact c340 h h4 _x4 h3 _x12 _x10 h5 h6 _x31
theorem c781 (_x31 : q 1 5) (_x36 : ¬ q 2 6) (_x39 : q 3 6) : False := by
  have h0 : ¬ p 0 5 := fun t => c452 h t _x36
  have h1 : ¬ p 0 3 := fun t => c442 h t _x36
  have h2 : ¬ p 1 1 := fun t => c765 h t _x31 _x36 _x39
  have h3 : p 1 3 := Classical.byContradiction (fun t => c779 h t _x31 _x36 _x39)
  have h4 : ¬ p 1 2 := fun t => c152 h t h3
  have h5 : ¬ p 1 4 := fun t => c153 h h3 t
  have h6 : ¬ p 1 0 := fun t => c162 h t h3 _x36
  have h7 : p 2 0 := Classical.byContradiction (fun t => c780 h t h6 h5 h4 h2 _x31 h0 h1 _x39)
  have h8 : ¬ p 2 6 := fun t => c268 h t h7
  have h9 : ¬ p 2 5 := fun t => c332 h t h7 _x36
  have h10 : p 2 2 := Classical.byContradiction (fun t => c403 h _x31 h0 h1 _x39 h8 t h4 h2)
  have h11 : ¬ p 2 4 := fun t => c233 h h7 h10 t
  have h12 : q 1 3 := Classical.byContradiction (fun t => c271 h h7 h10 t)
  exact c489 h h12 _x39 h0 h9 h11 h5 h2
theorem c782 (_x39 : q 3 6) (_x41 : q 4 6) : False := by
  have h0 : ¬ p 0 1 := fun t => c437 h t
  have h1 : ¬ p 0 6 := fun t => c438 h t
  have h2 : ¬ q 2 6 := fun t => c755 h t _x39 _x41
  have h3 : ¬ p 0 3 := fun t => c442 h t h2
  have h4 : ¬ p 0 5 := fun t => c452 h t h2
  have h5 : ¬ q 1 5 := fun t => c781 h t h2 _x39
  have h6 : ¬ p 0 4 := fun t => c443 h t h5
  have h7 : ¬ p 0 2 := fun t => c449 h t h5
  exact c2 h h0 h7 h3 h6 h4 h1
theorem c783 (_x12 : ¬ p 1 4) (_x20 : ¬ p 2 5) (_x21 : ¬ p 2 6) (_x31 : q 1 5) (_x32 : q 1 6) (_x29 : q 1 3) (_x4 : ¬ p 0 3) (_x5 : ¬ p 0 4) : False := by
  have h0 : p 1 6 := Classical.byContradiction (fun t => c350 h _x29 _x4 _x5 _x12 t _x21 _x20 _x31)
  have h1 : p 1 5 := Classical.byContradiction (fun t => c342 h _x29 _x4 _x5 _x12 t _x20 _x21 _x32)
  exact c155 h h1 h0
theorem c784 (_x15 : p 2 0) (_x36 : ¬ q 2 6) (_x39 : ¬ q 3 6) : False := by
  have h0 : ¬ p 0 1 := fun t => c437 h t
  have h1 : ¬ p 0 6 := fun t => c438 h t
  have h2 : ¬ p 0 4 := fun t => c444 h t _x39
  have h3 : ¬ p 0 5 := fun t => c453 h t _x39
  have h4 : ¬ p 0 3 := fun t => c442 h t _x36
  have h5 : p 0 2 := Classical.byContradiction (fun t => c2 h h0 t h4 h2 h3 h1)
  have h6 : q 1 5 := Classical.byContradiction (fun t => c449 h h5 t)
  have h7 : q 1 6 := Classical.byContradiction (fun t => c440 h h5 t)
  have h8 : q 1 3 := Classical.byContradiction (fun t => c439 h h5 t)
  have h9 : ¬ p 2 6 := fun t => c268 h t _x15
  have h10 : ¬ p 2 4 := fun t => c276 h _x15 t _x39
  have h11 : ¬ p 2 5 := fun t => c333 h t _x15 _x39
  have h12 : ¬ p 2 3 := fun t => c274 h _x15 t _x36
  have h13 : p 1 4 := Classical.byContradiction (fun t => c783 h t h11 h9 h6 h7 h8 h4 h2)
  have h14 : ¬ p 1 3 := fun t => c153 h t h13
  have h15 : ¬ p 1 5 := fun t => c154 h h13 t
  have h16 : ¬ p 1 0 := fun t => c164 h t h13 _x39
  have h17 : p 1 6 := Classical.byContradiction (fun t => c351 h h8 h4 h2 h10 h9 t h15 h6)
  have h18 : ¬ q 0 5 := fun t => c466 h t h6 h2 h10 h12 h14 h16
  exact c195 h h13 h17 h18
theorem c785 (_x11 : ¬ p 1 3) (_x20 : ¬ p 2 5) (_x36 : ¬ q 2 6) (_x39 : ¬ q 3 6) : False := by
  have h0 : ¬ p 0 1 := fun t => c437 h t
  have h1 : ¬ p 0 6 := fun t => c438 h t
  have h2 : ¬ p 2 0 := fun t => c784 h t _x36 _x39
  have h3 : ¬ p 0 4 := fun t => c444 h t _x39
  have h4 : ¬ p 0 5 := fun t => c453 h t _x39
  have h5 : ¬ p 0 3 := fun t => c442 h t _x36
  have h6 : p 0 2 := Classical.byContradiction (fun t => c2 h h0 t h5 h3 h4 h1)
  have h7 : q 1 5 := Classical.byContradiction (fun t => c449 h h6 t)
  have h8 : q 1 4 := Classical.byContradiction (fun t => c448 h h6 t)
  have h9 : q 1 6 := Classical.byContradiction (fun t => c440 h h6 t)
  have h10 : q 1 3 := Classical.byContradiction (fun t => c439 h h6 t)
  have h11 : p 1 0 := Classical.byContradiction (fun t => c339 h t _x11 h10 h8 h3 h4 _x20 h2)
  have h12 : ¬ p 1 6 := fun t => c156 h t h11
  have h13 : ¬ p 1 4 := fun t => c164 h h11 t _x39
  have h14 : ¬ p 1 5 := fun t => c221 h t h11 _x39
  have h15 : p 2 6 := Classical.byContradiction (fun t => c350 h h10 h5 h3 h13 h12 t _x20 h7)
  have h16 : p 2 4 := Classical.byContradiction (fun t => c348 h h10 h5 h3 t _x20 h14 h12 h9)
  have h17 : ¬ p 2 3 := fun t => c265 h t h16
  have h18 : q 0 5 := Classical.byContradiction (fun t => c307 h h16 h15 t)
  exact c460 h h18 h7 h3 h13 _x11 h17 h2
theorem c786 (_x20 : ¬ p 2 5) (_x36 : ¬ q 2 6) (_x39 : ¬ q 3 6) : False := by
  have h0 : ¬ p 0 1 := fun t => c437 h t
  have h1 : ¬ p 0 6 := fun t => c438 h t
  have h2 : ¬ p 2 0 := fun t => c784 h t _x36 _x39
  have h3 : ¬ p 0 4 := fun t => c444 h t _x39
  have h4 : ¬ p 0 5 := fun t => c453 h t _x39
  have h5 : ¬ p 0 3 := fun t => c442 h t _x36
  have h6 : p 0 2 := Classical.byContradiction (fun t => c2 h h0 t h5 h3 h4 h1)
  have h7 : q 1 5 := Classical.byContradiction (fun t => c449 h h6 t)
  have h8 : q 1 6 := Classical.byContradiction (fun t => c440 h h6 t)
  have h9 : q 1 3 := Classical.byContradiction (fun t => c439 h h6 t)
  have h10 : p 1 3 := Classical.byContradiction (fun t => c785 h t _x20 _x36 _x39)
  have h11 : ¬ p 1 2 := fun t => c152 h t h10
  have h12 : ¬ p 1 4 := fun t => c153 h h10 t
  have h13 : p 2 2 := Classical.byContradiction (fun t => c340 h h9 h5 h3 h12 h11 t _x20 h7)
  have h14 : p 2 6 := Classical.byContradiction (fun t => c783 h h12 _x20 t h7 h8 h9 h5 h3)
  have h15 : ¬ p 2 4 := fun t => c322 h h13 t _x39
  have h16 : q 0 3 := Classical.byContradiction (fun t => c297 h h13 h14 t)
  have h17 : ¬ p 1 5 := fun t => c506 h t h15 h2 h16 h9
  exact c458 h h16 h9 h3 h12 h17 _x20 h2
theorem c787 (_x11 : p 1 3) (_x17 : ¬ p 2 2) (_x21 : ¬ p 2 6) (_x32 : q 1 6) (_x29 : q 1 3) (_x4 : ¬ p 0 3) (_x5 : ¬ p 0 4) : False := by
  have h0 : ¬ p 1 2 := fun t => c152 h t _x11
  have h1 : ¬ p 1 4 := fun t => c153 h _x11 t
  exact c344 h _x29 _x4 _x5 h1 h0 _x17 _x21 _x32
theorem c788 (_x36 : ¬ q 2 6) (_x39 : ¬ q 3 6) : False := by
  have h0 : ¬ p 0 6 := fun t => c438 h t
  have h1 : ¬ p 0 1 := fun t => c437 h t
  have h2 : ¬ p 0 5 := fun t => c453 h t _x39
  have h3 : ¬ p 0 4 := fun t => c444 h t _x39
  have h4 : ¬ p 0 3 := fun t => c442 h t _x36
  have h5 : p 0 2 := Classical.byContradiction (fun t => c2 h h1 t h4 h3 h2 h0)
  have h6 : q 1 3 := Classical.byContradiction (fun t => c439 h h5 t)
  have h7 : q 1 6 := Classical.byContradiction (fun t => c440 h h5 t)
  have h8 : q 1 4 := Classical.byContradiction (fun t => c448 h h5 t)
  have h9 : q 1 5 := Classical.byContradiction (fun t => c449 h h5 t)
  have h10 : ¬ p 2 0 := fun t => c784 h t _x36 _x39
  have h11 : p 2 5 := Classical.byContradiction (fun t => c786 h t _x36 _x39)
  have h12 : ¬ p 2 4 := fun t => c266 h t h11
  have h13 : ¬ p 2 6 := fun t => c267 h h11 t
  have h14 : ¬ p 2 2 := fun t => c295 h t h11 _x39
  have h15 : ¬ p 1 3 := fun t => c787 h t h14 h13 h7 h6 h4 h3
  have h16 : p 1 0 := Classical.byContradiction (fun t => c455 h t h15 h6 h8 h3 h13 h10)
  have h17 : ¬ p 1 6 := fun t => c156 h t h16
  have h18 : ¬ p 1 5 := fun t => c221 h t h16 _x39
  exact c351 h h6 h4 h3 h12 h13 h17 h18 h9
theorem c789 (_x20 : p 2 5) (_x4 : ¬ p 0 3) (_x39 : ¬ q 3 6) : False := by
  have h0 : ¬ p 0 1 := fun t => c437 h t
  have h1 : ¬ p 0 6 := fun t => c438 h t
  have h2 : ¬ p 0 4 := fun t => c444 h t _x39
  have h3 : ¬ p 0 5 := fun t => c453 h t _x39
  have h4 : p 0 2 := Classical.byContradiction (fun t => c2 h h0 t _x4 h2 h3 h1)
  have h5 : q 1 5 := Classical.byContradiction (fun t => c449 h h4 t)
  have h6 : q 1 4 := Classical.byContradiction (fun t => c448 h h4 t)
  have h7 : q 1 6 := Classical.byContradiction (fun t => c440 h h4 t)
  have h8 : q 1 3 := Classical.byContradiction (fun t => c439 h h4 t)
  have h9 : ¬ p 2 4 := fun t => c266 h t _x20
  have h10 : ¬ p 2 6 := fun t => c267 h _x20 t
  have h11 : ¬ p 2 2 := fun t => c295 h t _x20 _x39
  have h12 : ¬ p 2 0 := fun t => c333 h _x20 t _x39
  have h13 : ¬ p 1 3 := fun t => c787 h t h11 h10 h7 h8 _x4 h2
  have h14 : p 1 0 := Classical.byContradiction (fun t => c455 h t h13 h8 h6 h2 h10 h12)
  have h15 : ¬ p 1 6 := fun t => c156 h t h14
  have h16 : ¬ p 1 5 := fun t => c221 h t h14 _x39
  exact c351 h h8 _x4 h2 h9 h10 h15 h16 h5
theorem c790 (_x21 : ¬ p 2 6) (_x11 : ¬ p 1 3) (_x4 : ¬ p 0 3) (_x41 : q 4 6) : False := by
  have h0 : ¬ p 0 1 := fun t => c437 h t
  have h1 : ¬ p 0 6 := fun t => c438 h t
  have h2 : ¬ q 3 6 := fun t => c782 h t _x41
  have h3 : ¬ p 2 5 := fun t => c789 h t _x4 h2
  have h4 : ¬ p 0 4 := fun t => c444 h t h2
  have h5 : ¬ p 0 5 := fun t => c453 h t h2
  have h6 : p 0 2 := Classical.byContradiction (fun t => c2 h h0 t _x4 h4 h5 h1)
  have h7 : q 1 5 := Classical.byContradiction (fun t => c449 h h6 t)
  have h8 : q 1 4 := Classical.byContradiction (fun t => c448 h h6 t)
  have h9 : q 1 6 := Classical.byContradiction (fun t => c440 h h6 t)
  have h10 : q 1 3 := Classical.byContradiction (fun t => c439 h h6 t)
  have h11 : q 2 6 := Classical.byContradiction (fun t => c788 h t h2)
  have h12 : p 1 4 := Classical.byContradiction (fun t => c783 h t h3 _x21 h7 h9 h10 _x4 h4)
  have h13 : ¬ p 1 5 := fun t => c154 h h12 t
  have h14 : ¬ p 1 0 := fun t => c164 h t h12 h2
  have h15 : ¬ p 1 2 := fun t => c210 h t h12 h2
  have h16 : ¬ p 2 0 := fun t => c514 h h15 h5 t h13 _x21 h8 h7 h11 _x41
  exact c339 h h14 _x11 h10 h8 h4 h5 h3 h16
theorem c791 (_x11 : ¬ p 1 3) (_x4 : ¬ p 0 3) (_x41 : q 4 6) : False := by
  have h0 : ¬ p 0 1 := fun t => c437 h t
  have h1 : ¬ p 0 6 := fun t => c438 h t
  have h2 : ¬ q 3 6 := fun t => c782 h t _x41
  have h3 : ¬ p 2 5 := fun t => c789 h t _x4 h2
  have h4 : ¬ p 0 4 := fun t => c444 h t h2
  have h5 : ¬ p 0 5 := fun t => c453 h t h2
  have h6 : p 0 2 := Classical.byContradiction (fun t => c2 h h0 t _x4 h4 h5 h1)
  have h7 : q 1 5 := Classical.byContradiction (fun t => c449 h h6 t)
  have h8 : q 1 4 := Classical.byContradiction (fun t => c448 h h6 t)
  have h9 : q 1 6 := Classical.byContradiction (fun t => c440 h h6 t)
  have h10 : q 1 3 := Classical.byContradiction (fun t => c439 h h6 t)
  have h11 : q 2 6 := Classical.byContradiction (fun t => c788 h t h2)
  have h12 : p 2 6 := Classical.byContradiction (fun t => c790 h t _x11 _x4 _x41)
  have h13 : ¬ p 2 0 := fun t => c268 h h12 t
  have h14 : p 1 0 := Classical.byContradiction (fun t => c339 h t _x11 h10 h8 h4 h5 h3 h13)
  have h15 : ¬ p 1 1 := fun t => c150 h h14 t
  have h16 : ¬ p 1 6 := fun t => c156 h t h14
  have h17 : ¬ p 1 5 := fun t => c221 h t h14 h2
  have h18 : p 2 2 := Classical.byContradiction (fun t => c494 h h7 h3 t h11 _x4 _x11 h15)
  have h19 : p 2 4 := Classical.byContradiction (fun t => c348 h h10 _x4 h4 t h3 h17 h16 h9)
  exact c322 h h18 h19 h2
theorem c792 (_x4 : ¬ p 0 3) (_x41 : q 4 6) : False := by
  have h0 : ¬ p 0 6 := fun t => c438 h t
  have h1 : ¬ p 0 1 := fun t => c437 h t
  have h2 : ¬ q 3 6 := fun t => c782 h t _x41
  have h3 : q 2 6 := Classical.byContradiction (fun t => c788 h t h2)
  have h4 : ¬ p 0 5 := fun t => c453 h t h2
  have h5 : ¬ p 0 4 := fun t => c444 h t h2
  have h6 : p 0 2 := Classical.byContradiction (fun t => c2 h h1 t _x4 h5 h4 h0)
  have h7 : q 1 3 := Classical.byContradiction (fun t => c439 h h6 t)
  have h8 : q 1 4 := Classical.byContradiction (fun t => c448 h h6 t)
  have h9 : q 1 5 := Classical.byContradiction (fun t => c449 h h6 t)
  have h10 : ¬ p 2 5 := fun t => c789 h t _x4 h2
  have h11 : p 1 3 := Classical.byContradiction (fun t => c791 h t _x4 _x41)
  have h12 : ¬ p 1 2 := fun t => c152 h t h11
  have h13 : ¬ p 1 4 := fun t => c153 h h11 t
  have h14 : p 2 1 := Classical.byContradiction (fun t => c484 h h8 h13 h12 h3 h4 h10 t)
  have h15 : p 2 2 := Classical.byContradiction (fun t => c340 h h7 _x4 h5 h13 h12 t h10 h9)
  exact c263 h h14 h15
theorem c795 (_x13 : p 1 5) (_x11 : p 1 3) (_x20 : ¬ p 2 5) (_x41 : q 4 6) : False := by
  have h0 : ¬ p 1 4 := fun t => c153 h _x11 t
  have h1 : ¬ q 3 6 := fun t => c782 h t _x41
  have h2 : ¬ p 0 5 := fun t => c453 h t h1
  have h3 : p 0 3 := Classical.byContradiction (fun t => c792 h t _x41)
  have h4 : q 1 4 := Classical.byContradiction (fun t => c441 h h3 t)
  have h5 : q 2 6 := Classical.byContradiction (fun t => c788 h t h1)
  have h6 : ¬ p 1 2 := fun t => c152 h t _x11
  have h7 : p 2 1 := Classical.byContradiction (fun t => c484 h h4 h0 h6 h5 h2 _x20 t)
  have h8 : ¬ p 2 2 := fun t => c263 h h7 t
  have h9 : ¬ p 0 4 := fun t => c444 h t h1
  have h10 : ¬ p 1 6 := fun t => c155 h _x13 t
  have h11 : ¬ p 1 1 := fun t => c135 h t _x11 _x13
  exact c371 h h4 h9 h2 _x20 h8 h5 h10 h11
theorem c796 (_x11 : p 1 3) (_x20 : ¬ p 2 5) (_x41 : q 4 6) : False := by
  have h0 : p 0 3 := Classical.byContradiction (fun t => c792 h t _x41)
  have h1 : q 1 4 := Classical.byContradiction (fun t => c441 h h0 t)
  have h2 : ¬ p 0 2 := fun t => c427 h t h0
  have h3 : ¬ q 3 6 := fun t => c782 h t _x41
  have h4 : q 2 6 := Classical.byContradiction (fun t => c788 h t h3)
  have h5 : ¬ p 0 5 := fun t => c453 h t h3
  have h6 : ¬ p 0 4 := fun t => c444 h t h3
  have h7 : ¬ p 1 2 := fun t => c152 h t _x11
  have h8 : ¬ p 1 4 := fun t => c153 h _x11 t
  have h9 : p 2 1 := Classical.byContradiction (fun t => c484 h h1 h8 h7 h4 h5 _x20 t)
  have h10 : ¬ p 2 0 := fun t => c262 h t h9
  have h11 : ¬ p 1 5 := fun t => c795 h t _x11 _x20 _x41
  have h12 : ¬ q 0 4 := fun t => c476 h t h1 h2 h7 h11 _x20 h10
  have h13 : ¬ p 2 6 := fun t => c337 h t h9 h12
  have h14 : p 1 1 := Classical.byContradiction (fun t => c372 h h1 h6 h2 h4 h13 _x20 h11 t)
  have h15 : ¬ p 1 0 := fun t => c150 h t h14
  have h16 : q 2 4 := Classical.byContradiction (fun t => c171 h h14 _x11 t)
  have h17 : q 2 5 := Classical.byContradiction (fun t => c205 h h14 _x11 t)
  exact c680 h h13 h15 h6 h9 h5 h2 h16 h17 h4
theorem c797 (_x16 : p 2 1) (_x9 : p 1 1) (_x13 : ¬ p 1 5) (_x20 : ¬ p 2 5) (_x41 : q 4 6) : False := by
  have h0 : ¬ p 1 2 := fun t => c151 h _x9 t
  have h1 : ¬ p 1 3 := fun t => c796 h t _x20 _x41
  have h2 : p 0 3 := Classical.byContradiction (fun t => c792 h t _x41)
  have h3 : q 1 4 := Classical.byContradiction (fun t => c441 h h2 t)
  have h4 : ¬ p 0 2 := fun t => c427 h t h2
  have h5 : ¬ q 3 6 := fun t => c782 h t _x41
  have h6 : q 2 6 := Classical.byContradiction (fun t => c788 h t h5)
  have h7 : ¬ p 0 5 := fun t => c453 h t h5
  have h8 : ¬ p 2 0 := fun t => c262 h t _x16
  have h9 : ¬ q 0 4 := fun t => c476 h t h3 h4 h0 _x13 _x20 h8
  have h10 : p 2 4 := Classical.byContradiction (fun t => c508 h _x9 h8 t h3 h6)
  have h11 : ¬ p 2 6 := fun t => c337 h t _x16 h9
  have h12 : q 0 3 := Classical.byContradiction (fun t => c286 h _x16 h10 t)
  have h13 : q 2 5 := Classical.byContradiction (fun t => c285 h _x16 h10 t)
  exact c471 h h12 h1 h0 h13 h7 h11 h8
theorem c798 (_x9 : p 1 1) (_x13 : ¬ p 1 5) (_x20 : ¬ p 2 5) (_x41 : q 4 6) : False := by
  have h0 : p 0 3 := Classical.byContradiction (fun t => c792 h t _x41)
  have h1 : q 1 4 := Classical.byContradiction (fun t => c441 h h0 t)
  have h2 : ¬ p 0 2 := fun t => c427 h t h0
  have h3 : ¬ q 3 6 := fun t => c782 h t _x41
  have h4 : q 2 6 := Classical.byContradiction (fun t => c788 h t h3)
  have h5 : ¬ p 0 5 := fun t => c453 h t h3
  have h6 : ¬ p 0 4 := fun t => c444 h t h3
  have h7 : ¬ p 1 2 := fun t => c151 h _x9 t
  have h8 : ¬ p 2 1 := fun t => c797 h t _x9 _x13 _x20 _x41
  have h9 : p 1 6 := Classical.byContradiction (fun t => c363 h h1 h6 h2 h4 t _x13 _x20 h8)
  have h10 : p 1 4 := Classical.byContradiction (fun t => c484 h h1 t h7 h4 h5 _x20 h8)
  exact c138 h _x9 h10 h9
theorem c799 (_x13 : ¬ p 1 5) (_x20 : ¬ p 2 5) (_x41 : q 4 6) : False := by
  have h0 : ¬ p 1 3 := fun t => c796 h t _x20 _x41
  have h1 : p 0 3 := Classical.byContradiction (fun t => c792 h t _x41)
  have h2 : q 1 4 := Classical.byContradiction (fun t => c441 h h1 t)
  have h3 : ¬ p 0 2 := fun t => c427 h t h1
  have h4 : ¬ q 3 6 := fun t => c782 h t _x41
  have h5 : q 2 6 := Classical.byContradiction (fun t => c788 h t h4)
  have h6 : ¬ p 0 5 := fun t => c453 h t h4
  have h7 : ¬ p 0 4 := fun t => c444 h t h4
  have h8 : ¬ p 1 1 := fun t => c798 h t _x13 _x20 _x41
  have h9 : p 2 6 := Classical.byContradiction (fun t => c372 h h2 h7 h3 h5 t _x20 _x13 h8)
  have h10 : ¬ p 2 0 := fun t => c268 h h9 t
  have h11 : ¬ q 0 3 := fun t => c378 h t h0 h8 h2 h7 h6 _x20 h10
  have h12 : ¬ p 2 2 := fun t => c297 h t h9 h11
  have h13 : ¬ p 2 1 := fun t => c336 h h9 t h11
  have h14 : p 1 6 := Classical.byContradiction (fun t => c371 h h2 h7 h6 _x20 h12 h5 t h8)
  have h15 : p 1 2 := Classical.byContradiction (fun t => c472 h h2 _x41 h6 _x13 t h12 h13)
  exact c185 h h15 h14 h11
theorem c800 (_x20 : ¬ p 2 5) (_x41 : q 4 6) : False := by
  have h0 : p 0 3 := Classical.byContradiction (fun t => c792 h t _x41)
  have h1 : q 1 4 := Classical.byContradiction (fun t => c441 h h0 t)
  have h2 : ¬ q 3 6 := fun t => c782 h t _x41
  have h3 : q 2 6 := Classical.byContradiction (fun t => c788 h t h2)
  have h4 : ¬ p 0 5 := fun t => c453 h t h2
  have h5 : ¬ p 1 3 := fun t => c796 h t _x20 _x41
  have h6 : p 1 5 := Classical.byContradiction (fun t => c799 h t _x20 _x41)
  have h7 : ¬ p 1 4 := fun t => c154 h t h6
  have h8 : ¬ p 1 2 := fun t => c183 h t h6 h2
  have h9 : ¬ p 1 0 := fun t => c221 h h6 t h2
  have h10 : p 2 1 := Classical.byContradiction (fun t => c484 h h1 h7 h8 h3 h4 _x20 t)
  have h11 : ¬ p 2 0 := fun t => c262 h t h10
  have h12 : p 2 4 := Classical.byContradiction (fun t => c470 h h9 h8 h3 h1 t h11)
  have h13 : q 0 3 := Classical.byContradiction (fun t => c286 h h10 h12 t)
  have h14 : ¬ p 2 6 := fun t => c250 h h10 h12 t
  have h15 : q 2 5 := Classical.byContradiction (fun t => c285 h h10 h12 t)
  exact c471 h h13 h5 h8 h15 h4 h14 h11
theorem c801 (_x41 : q 4 6) : False := by
  have h0 : ¬ q 3 6 := fun t => c782 h t _x41
  have h1 : ¬ p 0 4 := fun t => c444 h t h0
  have h2 : ¬ p 0 5 := fun t => c453 h t h0
  have h3 : q 2 6 := Classical.byContradiction (fun t => c788 h t h0)
  have h4 : p 0 3 := Classical.byContradiction (fun t => c792 h t _x41)
  have h5 : ¬ p 0 2 := fun t => c427 h t h4
  have h6 : q 1 4 := Classical.byContradiction (fun t => c441 h h4 t)
  have h7 : p 2 5 := Classical.byContradiction (fun t => c800 h t _x41)
  have h8 : ¬ p 2 4 := fun t => c266 h t h7
  have h9 : ¬ p 2 6 := fun t => c267 h h7 t
  have h10 : ¬ p 2 0 := fun t => c333 h h7 t h0
  have h11 : ¬ p 1 1 := fun t => c508 h t h10 h8 h6 h3
  have h12 : p 1 0 := Classical.byContradiction (fun t => c361 h t h11 h6 h1 h5 h3 h9 h10)
  have h13 : ¬ p 1 6 := fun t => c156 h t h12
  have h14 : ¬ p 1 5 := fun t => c221 h t h12 h0
  have h15 : ¬ q 0 4 := fun t => c473 h t h6 h2 h14 h13 h9 h10
  have h16 : ¬ p 2 1 := fun t => c288 h t h7 h15
  have h17 : ¬ p 2 3 := fun t => c323 h t h7 h15
  have h18 : p 1 2 := Classical.byContradiction (fun t => c374 h h6 h1 h2 h14 t h3 h9 h16)
  have h19 : p 1 3 := Classical.byContradiction (fun t => c365 h h6 h1 h5 h3 h9 h17 t h11)
  exact c152 h h18 h19
theorem c802 (_x6 : p 0 5) : False := by
  have h0 : ¬ q 4 6 := fun t => c801 h t
  exact c446 h _x6 h0
theorem c803 (_x3 : ¬ p 0 2) (_x4 : ¬ p 0 3) (_x5 : ¬ p 0 4) : False := by
  have h0 : ¬ p 0 1 := fun t => c437 h t
  have h1 : ¬ p 0 5 := fun t => c802 h t
  have h2 : ¬ p 0 6 := fun t => c438 h t
  exact c2 h h0 _x3 _x4 _x5 h1 h2
theorem c804 (_x13 : p 1 5) (_x8 : p 1 0) : False := by
  have h0 : ¬ q 4 6 := fun t => c801 h t
  exact c166 h _x8 _x13 h0
theorem c805 (_x11 : p 1 3) (_x13 : p 1 5) : False := by
  have h0 : ¬ q 4 6 := fun t => c801 h t
  exact c189 h _x11 _x13 h0
theorem c806 (_x11 : p 1 3) (_x13 : p 1 5) : False := by
  have h0 : ¬ q 4 6 := fun t => c801 h t
  exact c214 h _x11 _x13 h0
theorem c807 (_x13 : p 1 5) (_x8 : p 1 0) : False := by
  have h0 : ¬ q 4 6 := fun t => c801 h t
  exact c222 h _x13 _x8 h0
theorem c808 (_x20 : p 2 5) (_x15 : p 2 0) : False := by
  have h0 : ¬ q 4 6 := fun t => c801 h t
  exact c278 h _x15 _x20 h0
theorem c809 (_x18 : p 2 3) (_x20 : p 2 5) : False := by
  have h0 : ¬ q 4 6 := fun t => c801 h t
  exact c301 h _x18 _x20 h0
theorem c812 (_x29 : q 1 3) (_x8 : ¬ p 1 0) (_x5 : ¬ p 0 4) (_x15 : ¬ p 2 0) (_x11 : ¬ p 1 3) (_x30 : q 1 4) (_x20 : ¬ p 2 5) : False := by
  have h0 : ¬ p 0 5 := fun t => c802 h t
  exact c339 h _x8 _x11 _x29 _x30 _x5 h0 _x20 _x15
theorem c813 (_x19 : ¬ p 2 4) (_x16 : ¬ p 2 1) (_x12 : ¬ p 1 4) (_x29 : q 1 3) (_x39 : q 3 6) (_x13 : ¬ p 1 5) : False := by
  have h0 : ¬ p 0 5 := fun t => c802 h t
  exact c457 h _x29 _x39 h0 _x13 _x12 _x19 _x16
theorem c816 (_x24 : q 0 3) (_x29 : q 1 3) (_x13 : ¬ p 1 5) (_x15 : ¬ p 2 0) (_x21 : ¬ p 2 6) (_x14 : ¬ p 1 6) : False := by
  have h0 : ¬ p 0 5 := fun t => c802 h t
  exact c462 h _x24 _x29 h0 _x13 _x14 _x21 _x15
theorem c818 (_x35 : q 2 5) (_x24 : q 0 3) (_x11 : ¬ p 1 3) (_x15 : ¬ p 2 0) (_x21 : ¬ p 2 6) (_x10 : ¬ p 1 2) : False := by
  have h0 : ¬ p 0 5 := fun t => c802 h t
  exact c471 h _x24 _x11 _x10 _x35 h0 _x21 _x15
theorem c819 (_x9 : ¬ p 1 1) (_x14 : ¬ p 1 6) (_x20 : ¬ p 2 5) (_x30 : q 1 4) (_x5 : ¬ p 0 4) (_x36 : q 2 6) (_x17 : ¬ p 2 2) : False := by
  have h0 : ¬ p 0 5 := fun t => c802 h t
  exact c371 h _x30 _x5 h0 _x20 _x17 _x36 _x14 _x9
theorem c820 (_x25 : q 0 4) (_x14 : ¬ p 1 6) (_x15 : ¬ p 2 0) (_x13 : ¬ p 1 5) (_x21 : ¬ p 2 6) (_x30 : q 1 4) : False := by
  have h0 : ¬ p 0 5 := fun t => c802 h t
  exact c473 h _x25 _x30 h0 _x13 _x14 _x21 _x15
theorem c821 (_x16 : ¬ p 2 1) (_x10 : ¬ p 1 2) (_x21 : ¬ p 2 6) (_x13 : ¬ p 1 5) (_x5 : ¬ p 0 4) (_x36 : q 2 6) (_x30 : q 1 4) : False := by
  have h0 : ¬ p 0 5 := fun t => c802 h t
  exact c374 h _x30 _x5 h0 _x13 _x10 _x36 _x21 _x16
theorem c822 (_x23 : q 0 2) (_x34 : q 2 4) (_x14 : ¬ p 1 6) (_x21 : ¬ p 2 6) (_x15 : ¬ p 2 0) (_x13 : ¬ p 1 5) (_x5 : ¬ p 0 4) : False := by
  have h0 : ¬ p 0 5 := fun t => c802 h t
  exact c375 h _x23 _x34 _x5 h0 _x13 _x14 _x21 _x15
theorem c823 (_x24 : q 0 3) (_x9 : ¬ p 1 1) (_x11 : ¬ p 1 3) (_x30 : q 1 4) (_x15 : ¬ p 2 0) (_x5 : ¬ p 0 4) (_x20 : ¬ p 2 5) : False := by
  have h0 : ¬ p 0 5 := fun t => c802 h t
  exact c378 h _x24 _x11 _x9 _x30 _x5 h0 _x20 _x15
theorem c825 (_x21 : ¬ p 2 6) (_x8 : ¬ p 1 0) (_x9 : ¬ p 1 1) (_x15 : ¬ p 2 0) (_x39 : q 3 6) (_x31 : q 1 5) (_x4 : ¬ p 0 3) : False := by
  have h0 : ¬ p 0 5 := fun t => c802 h t
  exact c382 h _x8 _x9 _x31 h0 _x4 _x39 _x21 _x15
theorem c826 (_x16 : ¬ p 2 1) (_x10 : ¬ p 1 2) (_x3 : ¬ p 0 2) (_x11 : ¬ p 1 3) (_x39 : q 3 6) (_x31 : q 1 5) (_x21 : ¬ p 2 6) : False := by
  have h0 : ¬ p 0 5 := fun t => c802 h t
  exact c383 h _x31 h0 _x3 _x10 _x11 _x39 _x21 _x16
theorem c827 (_x18 : ¬ p 2 3) (_x8 : ¬ p 1 0) (_x9 : ¬ p 1 1) (_x15 : ¬ p 2 0) (_x39 : q 3 6) (_x31 : q 1 5) : False := by
  have h0 : ¬ p 0 5 := fun t => c802 h t
  exact c478 h _x8 _x9 _x31 h0 _x39 _x18 _x15
end A5.Eight
