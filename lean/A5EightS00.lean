import A5EightDefs
namespace A5.Eight
variable {p : P} {q : Q} (h : Bad p q)
include h
theorem c1 (_x1 : ¬ p 0 0) : False := by
  exact _x1 h.pin
theorem c2 (_x2 : ¬ p 0 1) (_x3 : ¬ p 0 2) (_x4 : ¬ p 0 3) (_x5 : ¬ p 0 4) (_x6 : ¬ p 0 5) (_x7 : ¬ p 0 6) : False := by
  rcases h.second with u|u|u|u|u|u
  · exact _x2 u
  · exact _x3 u
  · exact _x4 u
  · exact _x5 u
  · exact _x6 u
  · exact _x7 u
theorem c8 (_x1 : p 0 0) (_x3 : p 0 2) (_x4 : p 0 3) : False := by
  exact h.tri 0 0 2 3 (by decide) _x1 _x3 _x4
theorem c9 (_x1 : p 0 0) (_x3 : p 0 2) (_x5 : p 0 4) : False := by
  exact h.tri 0 0 2 4 (by decide) _x1 _x3 _x5
theorem c10 (_x1 : p 0 0) (_x3 : p 0 2) (_x6 : p 0 5) : False := by
  exact h.tri 0 0 2 5 (by decide) _x1 _x3 _x6
theorem c12 (_x1 : p 0 0) (_x4 : p 0 3) (_x5 : p 0 4) : False := by
  exact h.tri 0 0 3 4 (by decide) _x1 _x4 _x5
theorem c13 (_x1 : p 0 0) (_x4 : p 0 3) (_x6 : p 0 5) : False := by
  exact h.tri 0 0 3 5 (by decide) _x1 _x4 _x6
theorem c15 (_x1 : p 0 0) (_x5 : p 0 4) (_x6 : p 0 5) : False := by
  exact h.tri 0 0 4 5 (by decide) _x1 _x5 _x6
theorem c38 (_x1 : p 0 0) (_x2 : p 0 1) : False := by
  exact h.adj 0 0 _x1 _x2
theorem c40 (_x3 : p 0 2) (_x4 : p 0 3) : False := by
  exact h.adj 0 2 _x3 _x4
theorem c44 (_x7 : p 0 6) (_x1 : p 0 0) : False := by
  exact h.adj 0 6 _x7 _x1
theorem c47 (_x1 : p 0 0) (_x3 : p 0 2) (_x29 : ¬ q 1 3) : False := by
  exact _x29 (h.shift 0 0 2 1 (by decide) (by decide) _x1 _x3)
theorem c48 (_x1 : p 0 0) (_x3 : p 0 2) (_x32 : ¬ q 1 6) : False := by
  exact _x32 (h.shift 0 0 2 6 (by decide) (by decide) _x1 _x3)
theorem c49 (_x1 : p 0 0) (_x4 : p 0 3) (_x30 : ¬ q 1 4) : False := by
  exact _x30 (h.shift 0 0 3 1 (by decide) (by decide) _x1 _x4)
theorem c50 (_x1 : p 0 0) (_x4 : p 0 3) (_x36 : ¬ q 2 6) : False := by
  exact _x36 (h.shift 0 0 3 6 (by decide) (by decide) _x1 _x4)
theorem c51 (_x1 : p 0 0) (_x5 : p 0 4) (_x31 : ¬ q 1 5) : False := by
  exact _x31 (h.shift 0 0 4 1 (by decide) (by decide) _x1 _x5)
theorem c52 (_x1 : p 0 0) (_x5 : p 0 4) (_x39 : ¬ q 3 6) : False := by
  exact _x39 (h.shift 0 0 4 6 (by decide) (by decide) _x1 _x5)
theorem c53 (_x1 : p 0 0) (_x6 : p 0 5) (_x32 : ¬ q 1 6) : False := by
  exact _x32 (h.shift 0 0 5 1 (by decide) (by decide) _x1 _x6)
theorem c54 (_x1 : p 0 0) (_x6 : p 0 5) (_x41 : ¬ q 4 6) : False := by
  exact _x41 (h.shift 0 0 5 6 (by decide) (by decide) _x1 _x6)
theorem c88 (_x1 : p 0 0) (_x3 : p 0 2) (_x30 : ¬ q 1 4) : False := by
  exact _x30 (h.mid 0 0 4 (by decide) (by decide) (by decide) _x1 _x3)
theorem c89 (_x1 : p 0 0) (_x3 : p 0 2) (_x31 : ¬ q 1 5) : False := by
  exact _x31 (h.mid 0 0 5 (by decide) (by decide) (by decide) _x1 _x3)
theorem c108 (_x6 : p 0 5) (_x1 : p 0 0) (_x36 : ¬ q 2 6) : False := by
  exact _x36 (h.mid 0 5 2 (by decide) (by decide) (by decide) _x6 _x1)
theorem c109 (_x6 : p 0 5) (_x1 : p 0 0) (_x39 : ¬ q 3 6) : False := by
  exact _x39 (h.mid 0 5 3 (by decide) (by decide) (by decide) _x6 _x1)
theorem c120 (_x8 : p 1 0) (_x10 : p 1 2) (_x11 : p 1 3) : False := by
  exact h.tri 1 0 2 3 (by decide) _x8 _x10 _x11
theorem c121 (_x8 : p 1 0) (_x10 : p 1 2) (_x12 : p 1 4) : False := by
  exact h.tri 1 0 2 4 (by decide) _x8 _x10 _x12
theorem c122 (_x8 : p 1 0) (_x10 : p 1 2) (_x13 : p 1 5) : False := by
  exact h.tri 1 0 2 5 (by decide) _x8 _x10 _x13
theorem c125 (_x8 : p 1 0) (_x11 : p 1 3) (_x13 : p 1 5) : False := by
  exact h.tri 1 0 3 5 (by decide) _x8 _x11 _x13
theorem c132 (_x9 : p 1 1) (_x10 : p 1 2) (_x13 : p 1 5) : False := by
  exact h.tri 1 1 2 5 (by decide) _x9 _x10 _x13
theorem c134 (_x9 : p 1 1) (_x11 : p 1 3) (_x12 : p 1 4) : False := by
  exact h.tri 1 1 3 4 (by decide) _x9 _x11 _x12
theorem c135 (_x9 : p 1 1) (_x11 : p 1 3) (_x13 : p 1 5) : False := by
  exact h.tri 1 1 3 5 (by decide) _x9 _x11 _x13
theorem c136 (_x9 : p 1 1) (_x11 : p 1 3) (_x14 : p 1 6) : False := by
  exact h.tri 1 1 3 6 (by decide) _x9 _x11 _x14
theorem c138 (_x9 : p 1 1) (_x12 : p 1 4) (_x14 : p 1 6) : False := by
  exact h.tri 1 1 4 6 (by decide) _x9 _x12 _x14
theorem c140 (_x10 : p 1 2) (_x11 : p 1 3) (_x12 : p 1 4) : False := by
  exact h.tri 1 2 3 4 (by decide) _x10 _x11 _x12
theorem c141 (_x10 : p 1 2) (_x11 : p 1 3) (_x13 : p 1 5) : False := by
  exact h.tri 1 2 3 5 (by decide) _x10 _x11 _x13
theorem c144 (_x10 : p 1 2) (_x12 : p 1 4) (_x14 : p 1 6) : False := by
  exact h.tri 1 2 4 6 (by decide) _x10 _x12 _x14
theorem c150 (_x8 : p 1 0) (_x9 : p 1 1) : False := by
  exact h.adj 1 0 _x8 _x9
theorem c151 (_x9 : p 1 1) (_x10 : p 1 2) : False := by
  exact h.adj 1 1 _x9 _x10
theorem c152 (_x10 : p 1 2) (_x11 : p 1 3) : False := by
  exact h.adj 1 2 _x10 _x11
theorem c153 (_x11 : p 1 3) (_x12 : p 1 4) : False := by
  exact h.adj 1 3 _x11 _x12
theorem c154 (_x12 : p 1 4) (_x13 : p 1 5) : False := by
  exact h.adj 1 4 _x12 _x13
theorem c155 (_x13 : p 1 5) (_x14 : p 1 6) : False := by
  exact h.adj 1 5 _x13 _x14
theorem c156 (_x14 : p 1 6) (_x8 : p 1 0) : False := by
  exact h.adj 1 6 _x14 _x8
theorem c159 (_x8 : p 1 0) (_x10 : p 1 2) (_x29 : ¬ q 1 3) : False := by
  exact _x29 (h.shift 1 0 2 1 (by decide) (by decide) _x8 _x10)
theorem c160 (_x8 : p 1 0) (_x10 : p 1 2) (_x32 : ¬ q 1 6) : False := by
  exact _x32 (h.shift 1 0 2 6 (by decide) (by decide) _x8 _x10)
theorem c161 (_x8 : p 1 0) (_x11 : p 1 3) (_x30 : ¬ q 1 4) : False := by
  exact _x30 (h.shift 1 0 3 1 (by decide) (by decide) _x8 _x11)
theorem c162 (_x8 : p 1 0) (_x11 : p 1 3) (_x36 : ¬ q 2 6) : False := by
  exact _x36 (h.shift 1 0 3 6 (by decide) (by decide) _x8 _x11)
theorem c163 (_x8 : p 1 0) (_x12 : p 1 4) (_x31 : ¬ q 1 5) : False := by
  exact _x31 (h.shift 1 0 4 1 (by decide) (by decide) _x8 _x12)
theorem c164 (_x8 : p 1 0) (_x12 : p 1 4) (_x39 : ¬ q 3 6) : False := by
  exact _x39 (h.shift 1 0 4 6 (by decide) (by decide) _x8 _x12)
theorem c165 (_x8 : p 1 0) (_x13 : p 1 5) (_x32 : ¬ q 1 6) : False := by
  exact _x32 (h.shift 1 0 5 1 (by decide) (by decide) _x8 _x13)
theorem c166 (_x8 : p 1 0) (_x13 : p 1 5) (_x41 : ¬ q 4 6) : False := by
  exact _x41 (h.shift 1 0 5 6 (by decide) (by decide) _x8 _x13)
theorem c171 (_x9 : p 1 1) (_x11 : p 1 3) (_x34 : ¬ q 2 4) : False := by
  exact _x34 (h.shift 1 1 3 1 (by decide) (by decide) _x9 _x11)
theorem c172 (_x9 : p 1 1) (_x11 : p 1 3) (_x23 : ¬ q 0 2) : False := by
  exact _x23 (h.shift 1 1 3 6 (by decide) (by decide) _x9 _x11)
theorem c173 (_x9 : p 1 1) (_x12 : p 1 4) (_x35 : ¬ q 2 5) : False := by
  exact _x35 (h.shift 1 1 4 1 (by decide) (by decide) _x9 _x12)
theorem c174 (_x9 : p 1 1) (_x12 : p 1 4) (_x24 : ¬ q 0 3) : False := by
  exact _x24 (h.shift 1 1 4 6 (by decide) (by decide) _x9 _x12)
theorem c175 (_x9 : p 1 1) (_x13 : p 1 5) (_x36 : ¬ q 2 6) : False := by
  exact _x36 (h.shift 1 1 5 1 (by decide) (by decide) _x9 _x13)
theorem c176 (_x9 : p 1 1) (_x13 : p 1 5) (_x25 : ¬ q 0 4) : False := by
  exact _x25 (h.shift 1 1 5 6 (by decide) (by decide) _x9 _x13)
theorem c178 (_x9 : p 1 1) (_x14 : p 1 6) (_x26 : ¬ q 0 5) : False := by
  exact _x26 (h.shift 1 1 6 6 (by decide) (by decide) _x9 _x14)
theorem c182 (_x10 : p 1 2) (_x12 : p 1 4) (_x29 : ¬ q 1 3) : False := by
  exact _x29 (h.shift 1 2 4 6 (by decide) (by decide) _x10 _x12)
theorem c183 (_x10 : p 1 2) (_x13 : p 1 5) (_x39 : ¬ q 3 6) : False := by
  exact _x39 (h.shift 1 2 5 1 (by decide) (by decide) _x10 _x13)
theorem c184 (_x10 : p 1 2) (_x13 : p 1 5) (_x30 : ¬ q 1 4) : False := by
  exact _x30 (h.shift 1 2 5 6 (by decide) (by decide) _x10 _x13)
theorem c185 (_x10 : p 1 2) (_x14 : p 1 6) (_x24 : ¬ q 0 3) : False := by
  exact _x24 (h.shift 1 2 6 1 (by decide) (by decide) _x10 _x14)
theorem c186 (_x10 : p 1 2) (_x14 : p 1 6) (_x31 : ¬ q 1 5) : False := by
  exact _x31 (h.shift 1 2 6 6 (by decide) (by decide) _x10 _x14)
theorem c189 (_x11 : p 1 3) (_x13 : p 1 5) (_x41 : ¬ q 4 6) : False := by
  exact _x41 (h.shift 1 3 5 1 (by decide) (by decide) _x11 _x13)
theorem c190 (_x11 : p 1 3) (_x13 : p 1 5) (_x34 : ¬ q 2 4) : False := by
  exact _x34 (h.shift 1 3 5 6 (by decide) (by decide) _x11 _x13)
theorem c191 (_x11 : p 1 3) (_x14 : p 1 6) (_x25 : ¬ q 0 4) : False := by
  exact _x25 (h.shift 1 3 6 1 (by decide) (by decide) _x11 _x14)
theorem c192 (_x11 : p 1 3) (_x14 : p 1 6) (_x35 : ¬ q 2 5) : False := by
  exact _x35 (h.shift 1 3 6 6 (by decide) (by decide) _x11 _x14)
theorem c195 (_x12 : p 1 4) (_x14 : p 1 6) (_x26 : ¬ q 0 5) : False := by
  exact _x26 (h.shift 1 4 6 1 (by decide) (by decide) _x12 _x14)
theorem c199 (_x8 : p 1 0) (_x10 : p 1 2) (_x29 : ¬ q 1 3) : False := by
  exact _x29 (h.mid 1 0 3 (by decide) (by decide) (by decide) _x8 _x10)
theorem c200 (_x8 : p 1 0) (_x10 : p 1 2) (_x30 : ¬ q 1 4) : False := by
  exact _x30 (h.mid 1 0 4 (by decide) (by decide) (by decide) _x8 _x10)
theorem c201 (_x8 : p 1 0) (_x10 : p 1 2) (_x31 : ¬ q 1 5) : False := by
  exact _x31 (h.mid 1 0 5 (by decide) (by decide) (by decide) _x8 _x10)
theorem c205 (_x9 : p 1 1) (_x11 : p 1 3) (_x35 : ¬ q 2 5) : False := by
  exact _x35 (h.mid 1 1 5 (by decide) (by decide) (by decide) _x9 _x11)
theorem c206 (_x9 : p 1 1) (_x11 : p 1 3) (_x36 : ¬ q 2 6) : False := by
  exact _x36 (h.mid 1 1 6 (by decide) (by decide) (by decide) _x9 _x11)
theorem c207 (_x10 : p 1 2) (_x12 : p 1 4) (_x24 : ¬ q 0 3) : False := by
  exact _x24 (h.mid 1 2 0 (by decide) (by decide) (by decide) _x10 _x12)
theorem c210 (_x10 : p 1 2) (_x12 : p 1 4) (_x39 : ¬ q 3 6) : False := by
  exact _x39 (h.mid 1 2 6 (by decide) (by decide) (by decide) _x10 _x12)
theorem c211 (_x11 : p 1 3) (_x13 : p 1 5) (_x25 : ¬ q 0 4) : False := by
  exact _x25 (h.mid 1 3 0 (by decide) (by decide) (by decide) _x11 _x13)
theorem c212 (_x11 : p 1 3) (_x13 : p 1 5) (_x30 : ¬ q 1 4) : False := by
  exact _x30 (h.mid 1 3 1 (by decide) (by decide) (by decide) _x11 _x13)
theorem c214 (_x11 : p 1 3) (_x13 : p 1 5) (_x41 : ¬ q 4 6) : False := by
  exact _x41 (h.mid 1 3 6 (by decide) (by decide) (by decide) _x11 _x13)
theorem c216 (_x12 : p 1 4) (_x14 : p 1 6) (_x31 : ¬ q 1 5) : False := by
  exact _x31 (h.mid 1 4 1 (by decide) (by decide) (by decide) _x12 _x14)
theorem c217 (_x12 : p 1 4) (_x14 : p 1 6) (_x35 : ¬ q 2 5) : False := by
  exact _x35 (h.mid 1 4 2 (by decide) (by decide) (by decide) _x12 _x14)
theorem c220 (_x13 : p 1 5) (_x8 : p 1 0) (_x36 : ¬ q 2 6) : False := by
  exact _x36 (h.mid 1 5 2 (by decide) (by decide) (by decide) _x13 _x8)
theorem c221 (_x13 : p 1 5) (_x8 : p 1 0) (_x39 : ¬ q 3 6) : False := by
  exact _x39 (h.mid 1 5 3 (by decide) (by decide) (by decide) _x13 _x8)
theorem c222 (_x13 : p 1 5) (_x8 : p 1 0) (_x41 : ¬ q 4 6) : False := by
  exact _x41 (h.mid 1 5 4 (by decide) (by decide) (by decide) _x13 _x8)
theorem c224 (_x14 : p 1 6) (_x9 : p 1 1) (_x24 : ¬ q 0 3) : False := by
  exact _x24 (h.mid 1 6 3 (by decide) (by decide) (by decide) _x14 _x9)
theorem c225 (_x14 : p 1 6) (_x9 : p 1 1) (_x25 : ¬ q 0 4) : False := by
  exact _x25 (h.mid 1 6 4 (by decide) (by decide) (by decide) _x14 _x9)
theorem c232 (_x15 : p 2 0) (_x17 : p 2 2) (_x18 : p 2 3) : False := by
  exact h.tri 2 0 2 3 (by decide) _x15 _x17 _x18
theorem c233 (_x15 : p 2 0) (_x17 : p 2 2) (_x19 : p 2 4) : False := by
  exact h.tri 2 0 2 4 (by decide) _x15 _x17 _x19
theorem c234 (_x15 : p 2 0) (_x17 : p 2 2) (_x20 : p 2 5) : False := by
  exact h.tri 2 0 2 5 (by decide) _x15 _x17 _x20
theorem c237 (_x15 : p 2 0) (_x18 : p 2 3) (_x20 : p 2 5) : False := by
  exact h.tri 2 0 3 5 (by decide) _x15 _x18 _x20
theorem c243 (_x16 : p 2 1) (_x17 : p 2 2) (_x19 : p 2 4) : False := by
  exact h.tri 2 1 2 4 (by decide) _x16 _x17 _x19
theorem c244 (_x16 : p 2 1) (_x17 : p 2 2) (_x20 : p 2 5) : False := by
  exact h.tri 2 1 2 5 (by decide) _x16 _x17 _x20
theorem c246 (_x16 : p 2 1) (_x18 : p 2 3) (_x19 : p 2 4) : False := by
  exact h.tri 2 1 3 4 (by decide) _x16 _x18 _x19
theorem c247 (_x16 : p 2 1) (_x18 : p 2 3) (_x20 : p 2 5) : False := by
  exact h.tri 2 1 3 5 (by decide) _x16 _x18 _x20
theorem c248 (_x16 : p 2 1) (_x18 : p 2 3) (_x21 : p 2 6) : False := by
  exact h.tri 2 1 3 6 (by decide) _x16 _x18 _x21
theorem c250 (_x16 : p 2 1) (_x19 : p 2 4) (_x21 : p 2 6) : False := by
  exact h.tri 2 1 4 6 (by decide) _x16 _x19 _x21
theorem c253 (_x17 : p 2 2) (_x18 : p 2 3) (_x20 : p 2 5) : False := by
  exact h.tri 2 2 3 5 (by decide) _x17 _x18 _x20
theorem c256 (_x17 : p 2 2) (_x19 : p 2 4) (_x21 : p 2 6) : False := by
  exact h.tri 2 2 4 6 (by decide) _x17 _x19 _x21
theorem c262 (_x15 : p 2 0) (_x16 : p 2 1) : False := by
  exact h.adj 2 0 _x15 _x16
theorem c263 (_x16 : p 2 1) (_x17 : p 2 2) : False := by
  exact h.adj 2 1 _x16 _x17
theorem c264 (_x17 : p 2 2) (_x18 : p 2 3) : False := by
  exact h.adj 2 2 _x17 _x18
theorem c265 (_x18 : p 2 3) (_x19 : p 2 4) : False := by
  exact h.adj 2 3 _x18 _x19
theorem c266 (_x19 : p 2 4) (_x20 : p 2 5) : False := by
  exact h.adj 2 4 _x19 _x20
theorem c267 (_x20 : p 2 5) (_x21 : p 2 6) : False := by
  exact h.adj 2 5 _x20 _x21
theorem c268 (_x21 : p 2 6) (_x15 : p 2 0) : False := by
  exact h.adj 2 6 _x21 _x15
theorem c271 (_x15 : p 2 0) (_x17 : p 2 2) (_x29 : ¬ q 1 3) : False := by
  exact _x29 (h.shift 2 0 2 1 (by decide) (by decide) _x15 _x17)
theorem c272 (_x15 : p 2 0) (_x17 : p 2 2) (_x32 : ¬ q 1 6) : False := by
  exact _x32 (h.shift 2 0 2 6 (by decide) (by decide) _x15 _x17)
theorem c273 (_x15 : p 2 0) (_x18 : p 2 3) (_x30 : ¬ q 1 4) : False := by
  exact _x30 (h.shift 2 0 3 1 (by decide) (by decide) _x15 _x18)
theorem c274 (_x15 : p 2 0) (_x18 : p 2 3) (_x36 : ¬ q 2 6) : False := by
  exact _x36 (h.shift 2 0 3 6 (by decide) (by decide) _x15 _x18)
theorem c275 (_x15 : p 2 0) (_x19 : p 2 4) (_x31 : ¬ q 1 5) : False := by
  exact _x31 (h.shift 2 0 4 1 (by decide) (by decide) _x15 _x19)
theorem c276 (_x15 : p 2 0) (_x19 : p 2 4) (_x39 : ¬ q 3 6) : False := by
  exact _x39 (h.shift 2 0 4 6 (by decide) (by decide) _x15 _x19)
theorem c277 (_x15 : p 2 0) (_x20 : p 2 5) (_x32 : ¬ q 1 6) : False := by
  exact _x32 (h.shift 2 0 5 1 (by decide) (by decide) _x15 _x20)
theorem c278 (_x15 : p 2 0) (_x20 : p 2 5) (_x41 : ¬ q 4 6) : False := by
  exact _x41 (h.shift 2 0 5 6 (by decide) (by decide) _x15 _x20)
theorem c283 (_x16 : p 2 1) (_x18 : p 2 3) (_x34 : ¬ q 2 4) : False := by
  exact _x34 (h.shift 2 1 3 1 (by decide) (by decide) _x16 _x18)
theorem c284 (_x16 : p 2 1) (_x18 : p 2 3) (_x23 : ¬ q 0 2) : False := by
  exact _x23 (h.shift 2 1 3 6 (by decide) (by decide) _x16 _x18)
theorem c285 (_x16 : p 2 1) (_x19 : p 2 4) (_x35 : ¬ q 2 5) : False := by
  exact _x35 (h.shift 2 1 4 1 (by decide) (by decide) _x16 _x19)
theorem c286 (_x16 : p 2 1) (_x19 : p 2 4) (_x24 : ¬ q 0 3) : False := by
  exact _x24 (h.shift 2 1 4 6 (by decide) (by decide) _x16 _x19)
theorem c287 (_x16 : p 2 1) (_x20 : p 2 5) (_x36 : ¬ q 2 6) : False := by
  exact _x36 (h.shift 2 1 5 1 (by decide) (by decide) _x16 _x20)
theorem c288 (_x16 : p 2 1) (_x20 : p 2 5) (_x25 : ¬ q 0 4) : False := by
  exact _x25 (h.shift 2 1 5 6 (by decide) (by decide) _x16 _x20)
theorem c290 (_x16 : p 2 1) (_x21 : p 2 6) (_x26 : ¬ q 0 5) : False := by
  exact _x26 (h.shift 2 1 6 6 (by decide) (by decide) _x16 _x21)
theorem c294 (_x17 : p 2 2) (_x19 : p 2 4) (_x29 : ¬ q 1 3) : False := by
  exact _x29 (h.shift 2 2 4 6 (by decide) (by decide) _x17 _x19)
theorem c295 (_x17 : p 2 2) (_x20 : p 2 5) (_x39 : ¬ q 3 6) : False := by
  exact _x39 (h.shift 2 2 5 1 (by decide) (by decide) _x17 _x20)
theorem c296 (_x17 : p 2 2) (_x20 : p 2 5) (_x30 : ¬ q 1 4) : False := by
  exact _x30 (h.shift 2 2 5 6 (by decide) (by decide) _x17 _x20)
theorem c297 (_x17 : p 2 2) (_x21 : p 2 6) (_x24 : ¬ q 0 3) : False := by
  exact _x24 (h.shift 2 2 6 1 (by decide) (by decide) _x17 _x21)
theorem c298 (_x17 : p 2 2) (_x21 : p 2 6) (_x31 : ¬ q 1 5) : False := by
  exact _x31 (h.shift 2 2 6 6 (by decide) (by decide) _x17 _x21)
theorem c301 (_x18 : p 2 3) (_x20 : p 2 5) (_x41 : ¬ q 4 6) : False := by
  exact _x41 (h.shift 2 3 5 1 (by decide) (by decide) _x18 _x20)
theorem c302 (_x18 : p 2 3) (_x20 : p 2 5) (_x34 : ¬ q 2 4) : False := by
  exact _x34 (h.shift 2 3 5 6 (by decide) (by decide) _x18 _x20)
theorem c303 (_x18 : p 2 3) (_x21 : p 2 6) (_x25 : ¬ q 0 4) : False := by
  exact _x25 (h.shift 2 3 6 1 (by decide) (by decide) _x18 _x21)
theorem c304 (_x18 : p 2 3) (_x21 : p 2 6) (_x35 : ¬ q 2 5) : False := by
  exact _x35 (h.shift 2 3 6 6 (by decide) (by decide) _x18 _x21)
theorem c307 (_x19 : p 2 4) (_x21 : p 2 6) (_x26 : ¬ q 0 5) : False := by
  exact _x26 (h.shift 2 4 6 1 (by decide) (by decide) _x19 _x21)
theorem c312 (_x15 : p 2 0) (_x17 : p 2 2) (_x30 : ¬ q 1 4) : False := by
  exact _x30 (h.mid 2 0 4 (by decide) (by decide) (by decide) _x15 _x17)
theorem c313 (_x15 : p 2 0) (_x17 : p 2 2) (_x31 : ¬ q 1 5) : False := by
  exact _x31 (h.mid 2 0 5 (by decide) (by decide) (by decide) _x15 _x17)
theorem c317 (_x16 : p 2 1) (_x18 : p 2 3) (_x35 : ¬ q 2 5) : False := by
  exact _x35 (h.mid 2 1 5 (by decide) (by decide) (by decide) _x16 _x18)
theorem c318 (_x16 : p 2 1) (_x18 : p 2 3) (_x36 : ¬ q 2 6) : False := by
  exact _x36 (h.mid 2 1 6 (by decide) (by decide) (by decide) _x16 _x18)
theorem c319 (_x17 : p 2 2) (_x19 : p 2 4) (_x24 : ¬ q 0 3) : False := by
  exact _x24 (h.mid 2 2 0 (by decide) (by decide) (by decide) _x17 _x19)
theorem c322 (_x17 : p 2 2) (_x19 : p 2 4) (_x39 : ¬ q 3 6) : False := by
  exact _x39 (h.mid 2 2 6 (by decide) (by decide) (by decide) _x17 _x19)
theorem c323 (_x18 : p 2 3) (_x20 : p 2 5) (_x25 : ¬ q 0 4) : False := by
  exact _x25 (h.mid 2 3 0 (by decide) (by decide) (by decide) _x18 _x20)
theorem c324 (_x18 : p 2 3) (_x20 : p 2 5) (_x30 : ¬ q 1 4) : False := by
  exact _x30 (h.mid 2 3 1 (by decide) (by decide) (by decide) _x18 _x20)
theorem c328 (_x19 : p 2 4) (_x21 : p 2 6) (_x31 : ¬ q 1 5) : False := by
  exact _x31 (h.mid 2 4 1 (by decide) (by decide) (by decide) _x19 _x21)
theorem c329 (_x19 : p 2 4) (_x21 : p 2 6) (_x35 : ¬ q 2 5) : False := by
  exact _x35 (h.mid 2 4 2 (by decide) (by decide) (by decide) _x19 _x21)
theorem c332 (_x20 : p 2 5) (_x15 : p 2 0) (_x36 : ¬ q 2 6) : False := by
  exact _x36 (h.mid 2 5 2 (by decide) (by decide) (by decide) _x20 _x15)
theorem c333 (_x20 : p 2 5) (_x15 : p 2 0) (_x39 : ¬ q 3 6) : False := by
  exact _x39 (h.mid 2 5 3 (by decide) (by decide) (by decide) _x20 _x15)
theorem c336 (_x21 : p 2 6) (_x16 : p 2 1) (_x24 : ¬ q 0 3) : False := by
  exact _x24 (h.mid 2 6 3 (by decide) (by decide) (by decide) _x21 _x16)
theorem c337 (_x21 : p 2 6) (_x16 : p 2 1) (_x25 : ¬ q 0 4) : False := by
  exact _x25 (h.mid 2 6 4 (by decide) (by decide) (by decide) _x21 _x16)
theorem c339 (_x8 : ¬ p 1 0) (_x11 : ¬ p 1 3) (_x29 : q 1 3) (_x30 : q 1 4) (_x5 : ¬ p 0 4) (_x6 : ¬ p 0 5) (_x20 : ¬ p 2 5) (_x15 : ¬ p 2 0) : False := by
  exact h.ring (.inr 0) (.inl 1) (.inr 3) (.inr 1) (.inr 4) (.inl 0) (.inr 5) (.inl 2) (by decide) _x8 _x11 _x29 _x30 _x5 _x6 _x20 _x15
theorem c340 (_x29 : q 1 3) (_x4 : ¬ p 0 3) (_x5 : ¬ p 0 4) (_x12 : ¬ p 1 4) (_x10 : ¬ p 1 2) (_x17 : ¬ p 2 2) (_x20 : ¬ p 2 5) (_x31 : q 1 5) : False := by
  exact h.ring (.inr 1) (.inr 3) (.inl 0) (.inr 4) (.inl 1) (.inr 2) (.inl 2) (.inr 5) (by decide) _x29 _x4 _x5 _x12 _x10 _x17 _x20 _x31
theorem c341 (_x8 : ¬ p 1 0) (_x11 : ¬ p 1 3) (_x29 : q 1 3) (_x30 : q 1 4) (_x5 : ¬ p 0 4) (_x7 : ¬ p 0 6) (_x21 : ¬ p 2 6) (_x15 : ¬ p 2 0) : False := by
  exact h.ring (.inr 0) (.inl 1) (.inr 3) (.inr 1) (.inr 4) (.inl 0) (.inr 6) (.inl 2) (by decide) _x8 _x11 _x29 _x30 _x5 _x7 _x21 _x15
theorem c342 (_x29 : q 1 3) (_x4 : ¬ p 0 3) (_x5 : ¬ p 0 4) (_x12 : ¬ p 1 4) (_x13 : ¬ p 1 5) (_x20 : ¬ p 2 5) (_x21 : ¬ p 2 6) (_x32 : q 1 6) : False := by
  exact h.ring (.inr 1) (.inr 3) (.inl 0) (.inr 4) (.inl 1) (.inr 5) (.inl 2) (.inr 6) (by decide) _x29 _x4 _x5 _x12 _x13 _x20 _x21 _x32
theorem c343 (_x29 : q 1 3) (_x39 : q 3 6) (_x7 : ¬ p 0 6) (_x5 : ¬ p 0 4) (_x12 : ¬ p 1 4) (_x10 : ¬ p 1 2) (_x17 : ¬ p 2 2) (_x16 : ¬ p 2 1) : False := by
  exact h.ring (.inr 1) (.inr 3) (.inr 6) (.inl 0) (.inr 4) (.inl 1) (.inr 2) (.inl 2) (by decide) _x29 _x39 _x7 _x5 _x12 _x10 _x17 _x16
theorem c344 (_x29 : q 1 3) (_x4 : ¬ p 0 3) (_x5 : ¬ p 0 4) (_x12 : ¬ p 1 4) (_x10 : ¬ p 1 2) (_x17 : ¬ p 2 2) (_x21 : ¬ p 2 6) (_x32 : q 1 6) : False := by
  exact h.ring (.inr 1) (.inr 3) (.inl 0) (.inr 4) (.inl 1) (.inr 2) (.inl 2) (.inr 6) (by decide) _x29 _x4 _x5 _x12 _x10 _x17 _x21 _x32
theorem c345 (_x29 : q 1 3) (_x39 : q 3 6) (_x7 : ¬ p 0 6) (_x6 : ¬ p 0 5) (_x13 : ¬ p 1 5) (_x12 : ¬ p 1 4) (_x19 : ¬ p 2 4) (_x16 : ¬ p 2 1) : False := by
  exact h.ring (.inr 1) (.inr 3) (.inr 6) (.inl 0) (.inr 5) (.inl 1) (.inr 4) (.inl 2) (by decide) _x29 _x39 _x7 _x6 _x13 _x12 _x19 _x16
theorem c346 (_x24 : q 0 3) (_x29 : q 1 3) (_x2 : ¬ p 0 1) (_x5 : ¬ p 0 4) (_x12 : ¬ p 1 4) (_x13 : ¬ p 1 5) (_x20 : ¬ p 2 5) (_x15 : ¬ p 2 0) : False := by
  exact h.ring (.inr 0) (.inr 3) (.inr 1) (.inl 0) (.inr 4) (.inl 1) (.inr 5) (.inl 2) (by decide) _x24 _x29 _x2 _x5 _x12 _x13 _x20 _x15
end A5.Eight
