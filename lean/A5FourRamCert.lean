import A5FourRamS00
namespace A5.FourRam
variable {p:P} (h:Bad p)
include h
theorem c147 (_x9 : p 1 5) (_x6 : p 1 2) (_x15 : p 4 5) : False := by
  have h0 : p 2 5 := Classical.byContradiction (fun t => c146 h t _x6 _x15)
  have h1 : ¬ p 1 4 := fun t => c75 h t _x6 h0 _x15
  have h2 : p 0 5 := Classical.byContradiction (fun t => c144 h t _x6 _x15)
  have h3 : ¬ p 0 1 := fun t => c140 h t _x15
  have h4 : ¬ p 2 4 := fun t => c73 h _x9 _x6 t _x15
  have h5 : ¬ p 0 2 := fun t => c17 h h2 t _x6 _x9
  exact c10 h h5 h3 h1 h4
theorem c148 (_x6 : p 1 2) (_x15 : p 4 5) : False := by
  have h0 : ¬ p 0 1 := fun t => c140 h t _x15
  have h1 : ¬ p 3 5 := fun t => c123 h t _x15
  have h2 : p 0 5 := Classical.byContradiction (fun t => c144 h t _x6 _x15)
  have h3 : p 2 5 := Classical.byContradiction (fun t => c146 h t _x6 _x15)
  have h4 : ¬ p 1 4 := fun t => c75 h t _x6 h3 _x15
  have h5 : ¬ p 1 5 := fun t => c147 h t _x6 _x15
  have h6 : p 0 3 := Classical.byContradiction (fun t => c28 h t h0 h5 h1)
  have h7 : p 3 4 := Classical.byContradiction (fun t => c84 h h5 h4 t h1)
  exact c55 h h2 h6 h7 _x15
theorem c149 (_x9 : ¬ p 1 5) (_x5 : p 0 5) (_x15 : p 4 5) : False := by
  have h0 : ¬ p 1 2 := fun t => c148 h t _x15
  have h1 : ¬ p 0 1 := fun t => c140 h t _x15
  have h2 : ¬ p 3 5 := fun t => c123 h t _x15
  have h3 : p 2 3 := Classical.byContradiction (fun t => c68 h _x9 h0 t h2)
  have h4 : p 0 3 := Classical.byContradiction (fun t => c28 h t h1 _x9 h2)
  have h5 : p 2 5 := Classical.byContradiction (fun t => c145 h _x9 t _x5 _x15)
  exact c47 h _x5 h4 h3 h5
theorem c150 (_x12 : p 2 5) (_x5 : p 0 5) (_x15 : p 4 5) : False := by
  have h0 : p 1 5 := Classical.byContradiction (fun t => c149 h t _x5 _x15)
  have h1 : ¬ p 1 2 := fun t => c148 h t _x15
  have h2 : ¬ p 0 1 := fun t => c140 h t _x15
  have h3 : ¬ p 0 4 := fun t => c112 h t h2 h0 _x5 _x12 _x15
  have h4 : p 2 4 := Classical.byContradiction (fun t => c8 h h3 h2 h1 t)
  have h5 : ¬ p 0 2 := fun t => c49 h _x5 t h4 _x15
  have h6 : ¬ p 1 4 := fun t => c77 h h0 t h4 _x12
  exact c12 h h3 h5 h1 h6
theorem c151 (_x5 : p 0 5) (_x15 : p 4 5) : False := by
  have h0 : ¬ p 1 2 := fun t => c148 h t _x15
  have h1 : ¬ p 3 5 := fun t => c123 h t _x15
  have h2 : p 1 5 := Classical.byContradiction (fun t => c149 h t _x5 _x15)
  have h3 : ¬ p 2 5 := fun t => c150 h t _x5 _x15
  have h4 : p 1 3 := Classical.byContradiction (fun t => c70 h t h0 h3 h1)
  have h5 : ¬ p 3 4 := fun t => c79 h h2 h4 t _x15
  have h6 : ¬ p 0 3 := fun t => c29 h _x5 t h4 h2
  have h7 : p 2 4 := Classical.byContradiction (fun t => c90 h h3 t h5 h1)
  have h8 : p 0 2 := Classical.byContradiction (fun t => c46 h h6 t h3 h1)
  exact c49 h _x5 h8 h7 _x15
theorem c152 (_x9 : p 1 5) (_x15 : p 4 5) : False := by
  have h0 : ¬ p 0 1 := fun t => c140 h t _x15
  have h1 : ¬ p 1 2 := fun t => c148 h t _x15
  have h2 : ¬ p 0 5 := fun t => c151 h t _x15
  have h3 : p 2 5 := Classical.byContradiction (fun t => c14 h h2 h0 h1 t)
  have h4 : ¬ p 3 5 := fun t => c123 h t _x15
  have h5 : p 1 3 := Classical.byContradiction (fun t => c26 h h2 h0 t h4)
  have h6 : ¬ p 3 4 := fun t => c79 h _x9 h5 t _x15
  have h7 : ¬ p 2 3 := fun t => c71 h _x9 h5 t h3
  have h8 : p 0 4 := Classical.byContradiction (fun t => c60 h h2 t h6 h4)
  have h9 : p 0 2 := Classical.byContradiction (fun t => c44 h h2 t h7 h4)
  exact c51 h h8 h9 h3 _x15
theorem c153 (_x15 : p 4 5) : False := by
  have h0 : ¬ p 3 5 := fun t => c123 h t _x15
  have h1 : ¬ p 0 1 := fun t => c140 h t _x15
  have h2 : ¬ p 1 2 := fun t => c148 h t _x15
  have h3 : ¬ p 0 5 := fun t => c151 h t _x15
  have h4 : p 1 3 := Classical.byContradiction (fun t => c26 h h3 h1 t h0)
  have h5 : p 2 5 := Classical.byContradiction (fun t => c14 h h3 h1 h2 t)
  have h6 : ¬ p 1 5 := fun t => c152 h t _x15
  have h7 : p 2 3 := Classical.byContradiction (fun t => c68 h h6 h2 t h0)
  have h8 : p 0 3 := Classical.byContradiction (fun t => c28 h t h1 h6 h0)
  have h9 : p 1 4 := Classical.byContradiction (fun t => c141 h h6 t h5 h3 _x15)
  have h10 : ¬ p 3 4 := fun t => c85 h h5 h7 t _x15
  have h11 : ¬ p 0 4 := fun t => c23 h t h8 h4 h9
  exact c60 h h3 h11 h10 h0
theorem c154 (_x13 : ¬ p 3 4) (_x14 : ¬ p 3 5) (_x9 : ¬ p 1 5) (_x5 : ¬ p 0 5) : False := by
  have h0 : ¬ p 4 5 := fun t => c153 h t
  have h1 : p 1 4 := Classical.byContradiction (fun t => c84 h _x9 t _x13 _x14)
  have h2 : p 0 4 := Classical.byContradiction (fun t => c60 h _x5 t _x13 _x14)
  have h3 : p 0 3 := Classical.byContradiction (fun t => c56 h _x5 t _x13 h0)
  have h4 : p 1 3 := Classical.byContradiction (fun t => c80 h _x9 t _x13 h0)
  exact c23 h h2 h3 h4 h1
theorem c155 (_x10 : ¬ p 2 3) (_x7 : p 1 3) (_x13 : p 3 4) (_x14 : ¬ p 3 5) (_x9 : ¬ p 1 5) : False := by
  have h0 : ¬ p 4 5 := fun t => c153 h t
  have h1 : p 2 4 := Classical.byContradiction (fun t => c88 h t _x10 _x14 h0)
  have h2 : p 1 2 := Classical.byContradiction (fun t => c68 h _x9 t _x10 _x14)
  exact c63 h _x7 h2 h1 _x13
theorem c156 (_x7 : p 1 3) (_x13 : p 3 4) (_x14 : ¬ p 3 5) (_x2 : p 0 2) (_x9 : ¬ p 1 5) : False := by
  have h0 : ¬ p 4 5 := fun t => c153 h t
  have h1 : p 2 3 := Classical.byContradiction (fun t => c155 h t _x7 _x13 _x14 _x9)
  have h2 : ¬ p 0 1 := fun t => c3 h _x2 t _x7 h1
  have h3 : ¬ p 0 4 := fun t => c37 h t _x2 h1 _x13
  exact c34 h h3 h2 _x9 h0
theorem c157 (_x14 : ¬ p 3 5) (_x2 : p 0 2) (_x9 : ¬ p 1 5) (_x5 : ¬ p 0 5) : False := by
  have h0 : ¬ p 4 5 := fun t => c153 h t
  have h1 : p 3 4 := Classical.byContradiction (fun t => c154 h t _x14 _x9 _x5)
  have h2 : ¬ p 1 3 := fun t => c156 h t h1 _x14 _x2 _x9
  have h3 : p 1 4 := Classical.byContradiction (fun t => c82 h t h2 _x14 h0)
  have h4 : p 0 1 := Classical.byContradiction (fun t => c26 h _x5 t h2 _x14)
  have h5 : p 0 3 := Classical.byContradiction (fun t => c30 h _x5 t h2 _x9)
  exact c21 h h5 h4 h3 h1
theorem c158 (_x2 : p 0 2) (_x12 : p 2 5) (_x9 : ¬ p 1 5) (_x5 : ¬ p 0 5) : False := by
  have h0 : ¬ p 4 5 := fun t => c153 h t
  have h1 : p 3 5 := Classical.byContradiction (fun t => c157 h t _x2 _x9 _x5)
  have h2 : ¬ p 0 3 := fun t => c45 h t _x2 _x12 h1
  have h3 : p 3 4 := Classical.byContradiction (fun t => c56 h _x5 h2 t h0)
  have h4 : p 1 3 := Classical.byContradiction (fun t => c30 h _x5 h2 t _x9)
  have h5 : ¬ p 2 4 := fun t => c89 h _x12 t h3 h1
  have h6 : ¬ p 1 2 := fun t => c69 h h4 t _x12 h1
  exact c74 h _x9 h6 h5 h0
theorem c159 (_x14 : p 3 5) (_x11 : p 2 4) (_x6 : p 1 2) (_x12 : p 2 5) (_x9 : ¬ p 1 5) : False := by
  have h0 : ¬ p 4 5 := fun t => c153 h t
  have h1 : ¬ p 1 3 := fun t => c69 h t _x6 _x12 _x14
  have h2 : ¬ p 3 4 := fun t => c89 h _x12 _x11 t _x14
  exact c80 h _x9 h1 h2 h0
theorem c160 (_x12 : p 2 5) (_x9 : ¬ p 1 5) (_x5 : ¬ p 0 5) : False := by
  have h0 : ¬ p 4 5 := fun t => c153 h t
  have h1 : ¬ p 0 2 := fun t => c158 h t _x12 _x9 _x5
  have h2 : p 1 2 := Classical.byContradiction (fun t => c18 h _x5 h1 t _x9)
  have h3 : p 2 4 := Classical.byContradiction (fun t => c50 h _x5 h1 t h0)
  have h4 : ¬ p 3 5 := fun t => c159 h t h3 h2 _x12 _x9
  have h5 : p 3 4 := Classical.byContradiction (fun t => c154 h t h4 _x9 _x5)
  have h6 : p 2 3 := Classical.byContradiction (fun t => c44 h _x5 h1 t h4)
  have h7 : ¬ p 1 3 := fun t => c63 h t h2 h3 h5
  have h8 : ¬ p 1 4 := fun t => c61 h t h2 h6 h5
  exact c82 h h8 h7 h4 h0
theorem c162 (_x2 : ¬ p 0 2) (_x7 : p 1 3) (_x13 : p 3 4) (_x12 : ¬ p 2 5) (_x9 : ¬ p 1 5) : False := by
  have h0 : ¬ p 4 5 := fun t => c153 h t
  have h1 : p 0 1 := Classical.byContradiction (fun t => c16 h _x2 t _x9 _x12)
  have h2 : p 0 4 := Classical.byContradiction (fun t => c52 h t _x2 _x12 h0)
  exact c19 h h2 h1 _x7 _x13
theorem c163 (_x1 : p 0 1) (_x7 : p 1 3) (_x13 : p 3 4) (_x9 : ¬ p 1 5) (_x5 : ¬ p 0 5) : False := by
  have h0 : ¬ p 2 5 := fun t => c160 h t _x9 _x5
  have h1 : p 0 2 := Classical.byContradiction (fun t => c162 h t _x7 _x13 h0 _x9)
  have h2 : ¬ p 2 3 := fun t => c3 h h1 _x1 _x7 t
  have h3 : ¬ p 0 4 := fun t => c19 h t _x1 _x7 _x13
  have h4 : p 0 3 := Classical.byContradiction (fun t => c48 h _x5 t h2 h0)
  have h5 : p 1 4 := Classical.byContradiction (fun t => c36 h _x5 h3 t _x9)
  exact c21 h h4 _x1 h5 _x13
theorem c164 (_x7 : p 1 3) (_x13 : p 3 4) (_x9 : ¬ p 1 5) (_x5 : ¬ p 0 5) : False := by
  have h0 : ¬ p 4 5 := fun t => c153 h t
  have h1 : ¬ p 2 5 := fun t => c160 h t _x9 _x5
  have h2 : p 0 2 := Classical.byContradiction (fun t => c162 h t _x7 _x13 h1 _x9)
  have h3 : ¬ p 0 1 := fun t => c163 h t _x7 _x13 _x9 _x5
  have h4 : p 0 4 := Classical.byContradiction (fun t => c34 h t h3 _x9 h0)
  have h5 : p 1 4 := Classical.byContradiction (fun t => c32 h _x5 h3 t h0)
  have h6 : p 1 2 := Classical.byContradiction (fun t => c14 h _x5 h3 t h1)
  exact c11 h h4 h2 h6 h5
theorem c165 (_x2 : p 0 2) (_x3 : p 0 3) (_x10 : p 2 3) (_x13 : p 3 4) (_x12 : ¬ p 2 5) (_x5 : ¬ p 0 5) : False := by
  have h0 : ¬ p 0 4 := fun t => c37 h t _x2 _x10 _x13
  have h1 : ¬ p 2 4 := fun t => c39 h _x3 _x2 t _x13
  exact c54 h _x5 h0 h1 _x12
theorem c166 (_x13 : p 3 4) (_x9 : ¬ p 1 5) (_x5 : ¬ p 0 5) : False := by
  have h0 : ¬ p 2 5 := fun t => c160 h t _x9 _x5
  have h1 : ¬ p 1 3 := fun t => c164 h t _x13 _x9 _x5
  have h2 : p 2 3 := Classical.byContradiction (fun t => c72 h _x9 h1 t h0)
  have h3 : p 0 3 := Classical.byContradiction (fun t => c30 h _x5 t h1 _x9)
  have h4 : ¬ p 0 2 := fun t => c165 h t h3 h2 _x13 h0 _x5
  have h5 : p 0 1 := Classical.byContradiction (fun t => c16 h h4 t _x9 h0)
  have h6 : p 1 2 := Classical.byContradiction (fun t => c18 h _x5 h4 t _x9)
  exact c138 h _x9 h0 _x5 h6 h1 h5
theorem c167 (_x2 : ¬ p 0 2) (_x9 : ¬ p 1 5) (_x5 : ¬ p 0 5) : False := by
  have h0 : ¬ p 4 5 := fun t => c153 h t
  have h1 : ¬ p 2 5 := fun t => c160 h t _x9 _x5
  have h2 : ¬ p 3 4 := fun t => c166 h t _x9 _x5
  have h3 : p 2 3 := Classical.byContradiction (fun t => c86 h h1 t h2 h0)
  have h4 : p 0 3 := Classical.byContradiction (fun t => c56 h _x5 t h2 h0)
  have h5 : p 0 1 := Classical.byContradiction (fun t => c16 h _x2 t _x9 h1)
  have h6 : p 1 2 := Classical.byContradiction (fun t => c18 h _x5 _x2 t _x9)
  exact c1 h h4 h5 h6 h3
theorem c168 (_x9 : ¬ p 1 5) (_x5 : ¬ p 0 5) : False := by
  have h0 : ¬ p 4 5 := fun t => c153 h t
  have h1 : ¬ p 2 5 := fun t => c160 h t _x9 _x5
  have h2 : ¬ p 3 4 := fun t => c166 h t _x9 _x5
  have h3 : p 0 3 := Classical.byContradiction (fun t => c56 h _x5 t h2 h0)
  have h4 : p 1 3 := Classical.byContradiction (fun t => c80 h _x9 t h2 h0)
  have h5 : p 2 3 := Classical.byContradiction (fun t => c86 h h1 t h2 h0)
  have h6 : p 0 2 := Classical.byContradiction (fun t => c167 h t _x9 _x5)
  have h7 : ¬ p 0 1 := fun t => c3 h h6 t h4 h5
  have h8 : ¬ p 1 2 := fun t => c5 h h3 h6 t h4
  exact c14 h _x5 h7 h8 h1
theorem c169 (_x1 : ¬ p 0 1) (_x13 : ¬ p 3 4) (_x10 : p 2 3) (_x12 : ¬ p 2 5) (_x2 : p 0 2) (_x5 : ¬ p 0 5) : False := by
  have h0 : ¬ p 4 5 := fun t => c153 h t
  have h1 : p 1 5 := Classical.byContradiction (fun t => c168 h t _x5)
  have h2 : p 1 4 := Classical.byContradiction (fun t => c32 h _x5 _x1 t h0)
  have h3 : p 1 2 := Classical.byContradiction (fun t => c14 h _x5 _x1 t _x12)
  have h4 : ¬ p 0 4 := fun t => c11 h t _x2 h3 h2
  have h5 : ¬ p 3 5 := fun t => c67 h h1 h3 _x10 t
  exact c60 h _x5 h4 _x13 h5
theorem c170 (_x3 : p 0 3) (_x10 : p 2 3) (_x12 : ¬ p 2 5) (_x2 : p 0 2) (_x5 : ¬ p 0 5) : False := by
  have h0 : p 1 5 := Classical.byContradiction (fun t => c168 h t _x5)
  have h1 : ¬ p 3 4 := fun t => c165 h _x2 _x3 _x10 t _x12 _x5
  have h2 : p 0 1 := Classical.byContradiction (fun t => c169 h t h1 _x10 _x12 _x2 _x5)
  have h3 : ¬ p 1 3 := fun t => c3 h _x2 h2 t _x10
  have h4 : ¬ p 1 2 := fun t => c1 h _x3 h2 t _x10
  have h5 : ¬ p 3 5 := fun t => c27 h _x3 h2 h0 t
  exact c70 h h3 h4 _x12 h5
theorem c171 (_x10 : p 2 3) (_x12 : ¬ p 2 5) (_x2 : p 0 2) (_x5 : ¬ p 0 5) : False := by
  have h0 : ¬ p 4 5 := fun t => c153 h t
  have h1 : p 1 5 := Classical.byContradiction (fun t => c168 h t _x5)
  have h2 : ¬ p 0 3 := fun t => c170 h t _x10 _x12 _x2 _x5
  have h3 : p 3 4 := Classical.byContradiction (fun t => c56 h _x5 h2 t h0)
  have h4 : ¬ p 0 4 := fun t => c37 h t _x2 _x10 h3
  have h5 : p 3 5 := Classical.byContradiction (fun t => c58 h h4 h2 t h0)
  have h6 : ¬ p 1 2 := fun t => c67 h h1 t _x10 h5
  have h7 : ¬ p 1 4 := fun t => c83 h h1 t h3 h5
  exact c76 h h7 h6 _x12 h0
theorem c172 (_x12 : ¬ p 2 5) (_x2 : p 0 2) (_x5 : ¬ p 0 5) : False := by
  have h0 : ¬ p 4 5 := fun t => c153 h t
  have h1 : p 1 5 := Classical.byContradiction (fun t => c168 h t _x5)
  have h2 : ¬ p 2 3 := fun t => c171 h t _x12 _x2 _x5
  have h3 : p 3 4 := Classical.byContradiction (fun t => c86 h _x12 h2 t h0)
  have h4 : p 0 3 := Classical.byContradiction (fun t => c48 h _x5 t h2 _x12)
  have h5 : ¬ p 2 4 := fun t => c39 h h4 _x2 t h3
  have h6 : p 3 5 := Classical.byContradiction (fun t => c88 h h5 h2 t h0)
  have h7 : ¬ p 0 1 := fun t => c27 h h4 t h1 h6
  have h8 : ¬ p 1 4 := fun t => c83 h h1 t h3 h6
  exact c32 h _x5 h7 h8 h0
theorem c173 (_x14 : p 3 5) (_x2 : p 0 2) (_x5 : ¬ p 0 5) : False := by
  have h0 : ¬ p 4 5 := fun t => c153 h t
  have h1 : p 1 5 := Classical.byContradiction (fun t => c168 h t _x5)
  have h2 : p 2 5 := Classical.byContradiction (fun t => c172 h t _x2 _x5)
  have h3 : ¬ p 0 1 := fun t => c15 h _x2 t h1 h2
  have h4 : p 1 4 := Classical.byContradiction (fun t => c32 h _x5 h3 t h0)
  have h5 : ¬ p 3 4 := fun t => c83 h h1 h4 t _x14
  have h6 : ¬ p 0 3 := fun t => c45 h t _x2 h2 _x14
  exact c56 h _x5 h6 h5 h0
theorem c174 (_x2 : p 0 2) (_x5 : ¬ p 0 5) : False := by
  have h0 : ¬ p 4 5 := fun t => c153 h t
  have h1 : p 1 5 := Classical.byContradiction (fun t => c168 h t _x5)
  have h2 : p 2 5 := Classical.byContradiction (fun t => c172 h t _x2 _x5)
  have h3 : ¬ p 0 1 := fun t => c15 h _x2 t h1 h2
  have h4 : p 1 4 := Classical.byContradiction (fun t => c32 h _x5 h3 t h0)
  have h5 : ¬ p 2 4 := fun t => c77 h h1 h4 t h2
  have h6 : ¬ p 3 5 := fun t => c173 h t _x2 _x5
  have h7 : p 1 3 := Classical.byContradiction (fun t => c26 h _x5 h3 t h6)
  have h8 : p 2 3 := Classical.byContradiction (fun t => c88 h h5 t h6 h0)
  exact c71 h h1 h7 h8 h2
theorem c175 (_x14 : p 3 5) (_x12 : p 2 5) (_x5 : ¬ p 0 5) : False := by
  have h0 : ¬ p 4 5 := fun t => c153 h t
  have h1 : ¬ p 0 2 := fun t => c174 h t _x5
  have h2 : p 2 4 := Classical.byContradiction (fun t => c50 h _x5 h1 t h0)
  have h3 : p 1 5 := Classical.byContradiction (fun t => c168 h t _x5)
  have h4 : ¬ p 1 4 := fun t => c77 h h3 t h2 _x12
  have h5 : p 0 1 := Classical.byContradiction (fun t => c32 h _x5 t h4 h0)
  have h6 : ¬ p 0 3 := fun t => c27 h t h5 h3 _x14
  have h7 : ¬ p 3 4 := fun t => c89 h _x12 h2 t _x14
  exact c56 h _x5 h6 h7 h0
theorem c176 (_x12 : p 2 5) (_x5 : ¬ p 0 5) : False := by
  have h0 : ¬ p 4 5 := fun t => c153 h t
  have h1 : ¬ p 0 2 := fun t => c174 h t _x5
  have h2 : p 2 4 := Classical.byContradiction (fun t => c50 h _x5 h1 t h0)
  have h3 : p 1 5 := Classical.byContradiction (fun t => c168 h t _x5)
  have h4 : ¬ p 1 4 := fun t => c77 h h3 t h2 _x12
  have h5 : ¬ p 3 5 := fun t => c175 h t _x12 _x5
  have h6 : p 2 3 := Classical.byContradiction (fun t => c44 h _x5 h1 t h5)
  have h7 : p 1 3 := Classical.byContradiction (fun t => c82 h h4 t h5 h0)
  exact c71 h h3 h7 h6 _x12
theorem c177 (_x14 : ¬ p 3 5) (_x5 : ¬ p 0 5) : False := by
  have h0 : ¬ p 4 5 := fun t => c153 h t
  have h1 : ¬ p 0 2 := fun t => c174 h t _x5
  have h2 : ¬ p 2 5 := fun t => c176 h t _x5
  have h3 : p 0 4 := Classical.byContradiction (fun t => c52 h t h1 h2 h0)
  have h4 : p 2 4 := Classical.byContradiction (fun t => c50 h _x5 h1 t h0)
  have h5 : p 2 3 := Classical.byContradiction (fun t => c44 h _x5 h1 t _x14)
  have h6 : p 0 3 := Classical.byContradiction (fun t => c46 h t h1 h2 _x14)
  exact c41 h h3 h6 h5 h4
theorem c178 (_x10 : p 2 3) (_x5 : ¬ p 0 5) : False := by
  have h0 : ¬ p 4 5 := fun t => c153 h t
  have h1 : p 3 5 := Classical.byContradiction (fun t => c177 h t _x5)
  have h2 : ¬ p 0 2 := fun t => c174 h t _x5
  have h3 : ¬ p 2 5 := fun t => c176 h t _x5
  have h4 : p 0 4 := Classical.byContradiction (fun t => c52 h t h2 h3 h0)
  have h5 : p 2 4 := Classical.byContradiction (fun t => c50 h _x5 h2 t h0)
  have h6 : p 1 5 := Classical.byContradiction (fun t => c168 h t _x5)
  have h7 : ¬ p 0 3 := fun t => c41 h h4 t _x10 h5
  have h8 : ¬ p 1 2 := fun t => c67 h h6 t _x10 h1
  have h9 : p 3 4 := Classical.byContradiction (fun t => c56 h _x5 h7 t h0)
  have h10 : p 1 4 := Classical.byContradiction (fun t => c76 h t h8 h3 h0)
  exact c83 h h6 h10 h9 h1
theorem c179 (_x5 : ¬ p 0 5) : False := by
  have h0 : ¬ p 4 5 := fun t => c153 h t
  have h1 : p 1 5 := Classical.byContradiction (fun t => c168 h t _x5)
  have h2 : ¬ p 2 5 := fun t => c176 h t _x5
  have h3 : p 3 5 := Classical.byContradiction (fun t => c177 h t _x5)
  have h4 : ¬ p 2 3 := fun t => c178 h t _x5
  have h5 : p 3 4 := Classical.byContradiction (fun t => c86 h h2 h4 t h0)
  have h6 : p 0 3 := Classical.byContradiction (fun t => c48 h _x5 t h4 h2)
  have h7 : ¬ p 1 4 := fun t => c83 h h1 t h5 h3
  have h8 : ¬ p 0 1 := fun t => c27 h h6 t h1 h3
  exact c32 h _x5 h8 h7 h0
theorem c180 (_x9 : p 1 5) (_x13 : p 3 4) (_x14 : p 3 5) (_x12 : ¬ p 2 5) : False := by
  have h0 : p 0 5 := Classical.byContradiction (fun t => c179 h t)
  have h1 : ¬ p 4 5 := fun t => c153 h t
  have h2 : ¬ p 0 4 := fun t => c59 h h0 t _x13 _x14
  have h3 : p 0 2 := Classical.byContradiction (fun t => c52 h h2 t _x12 h1)
  have h4 : ¬ p 1 4 := fun t => c83 h _x9 t _x13 _x14
  have h5 : ¬ p 1 2 := fun t => c17 h h0 h3 t _x9
  exact c76 h h4 h5 _x12 h1
theorem c181 (_x10 : ¬ p 2 3) (_x14 : p 3 5) (_x12 : ¬ p 2 5) : False := by
  have h0 : ¬ p 4 5 := fun t => c153 h t
  have h1 : p 0 5 := Classical.byContradiction (fun t => c179 h t)
  have h2 : p 3 4 := Classical.byContradiction (fun t => c86 h _x12 _x10 t h0)
  have h3 : ¬ p 0 4 := fun t => c59 h h1 t h2 _x14
  have h4 : ¬ p 1 5 := fun t => c180 h t h2 _x14 _x12
  have h5 : p 1 3 := Classical.byContradiction (fun t => c72 h h4 t _x10 _x12)
  have h6 : p 0 1 := Classical.byContradiction (fun t => c34 h h3 t h4 h0)
  exact c25 h h1 h6 h5 _x14
theorem c182 (_x9 : ¬ p 1 5) (_x14 : p 3 5) (_x12 : ¬ p 2 5) : False := by
  have h0 : ¬ p 4 5 := fun t => c153 h t
  have h1 : p 0 5 := Classical.byContradiction (fun t => c179 h t)
  have h2 : p 2 3 := Classical.byContradiction (fun t => c181 h t _x14 _x12)
  have h3 : ¬ p 0 2 := fun t => c43 h h1 t h2 _x14
  have h4 : p 0 4 := Classical.byContradiction (fun t => c52 h t h3 _x12 h0)
  have h5 : ¬ p 3 4 := fun t => c59 h h1 h4 t _x14
  have h6 : p 0 1 := Classical.byContradiction (fun t => c16 h h3 t _x9 _x12)
  have h7 : p 1 3 := Classical.byContradiction (fun t => c80 h _x9 t h5 h0)
  exact c25 h h1 h6 h7 _x14
theorem c183 (_x14 : p 3 5) (_x12 : ¬ p 2 5) : False := by
  have h0 : ¬ p 4 5 := fun t => c153 h t
  have h1 : p 0 5 := Classical.byContradiction (fun t => c179 h t)
  have h2 : p 2 3 := Classical.byContradiction (fun t => c181 h t _x14 _x12)
  have h3 : ¬ p 0 2 := fun t => c43 h h1 t h2 _x14
  have h4 : p 0 4 := Classical.byContradiction (fun t => c52 h t h3 _x12 h0)
  have h5 : p 1 5 := Classical.byContradiction (fun t => c182 h t _x14 _x12)
  have h6 : ¬ p 1 2 := fun t => c67 h h5 t h2 _x14
  have h7 : ¬ p 1 4 := fun t => c35 h h1 h4 t h5
  exact c76 h h7 h6 _x12 h0
theorem c184 (_x2 : ¬ p 0 2) (_x9 : p 1 5) (_x12 : ¬ p 2 5) : False := by
  have h0 : p 0 5 := Classical.byContradiction (fun t => c179 h t)
  have h1 : ¬ p 4 5 := fun t => c153 h t
  have h2 : ¬ p 3 5 := fun t => c183 h t _x12
  have h3 : p 0 4 := Classical.byContradiction (fun t => c52 h t _x2 _x12 h1)
  have h4 : p 0 3 := Classical.byContradiction (fun t => c46 h t _x2 _x12 h2)
  have h5 : ¬ p 1 4 := fun t => c35 h h0 h3 t _x9
  have h6 : ¬ p 1 3 := fun t => c29 h h0 h4 t _x9
  exact c82 h h5 h6 h2 h1
theorem c185 (_x9 : p 1 5) (_x12 : ¬ p 2 5) : False := by
  have h0 : p 0 5 := Classical.byContradiction (fun t => c179 h t)
  have h1 : ¬ p 4 5 := fun t => c153 h t
  have h2 : ¬ p 3 5 := fun t => c183 h t _x12
  have h3 : p 0 2 := Classical.byContradiction (fun t => c184 h t _x9 _x12)
  have h4 : ¬ p 1 2 := fun t => c17 h h0 h3 t _x9
  have h5 : p 1 4 := Classical.byContradiction (fun t => c76 h t h4 _x12 h1)
  have h6 : p 1 3 := Classical.byContradiction (fun t => c70 h t h4 _x12 h2)
  have h7 : ¬ p 0 4 := fun t => c35 h h0 t h5 _x9
  have h8 : ¬ p 0 3 := fun t => c29 h h0 t h6 _x9
  exact c58 h h7 h8 h2 h1
theorem c188 (_x8 : ¬ p 1 4) (_x12 : ¬ p 2 5) : False := by
  have h0 : ¬ p 4 5 := fun t => c153 h t
  have h1 : ¬ p 1 5 := fun t => c185 h t _x12
  have h2 : ¬ p 3 5 := fun t => c183 h t _x12
  have h3 : p 1 2 := Classical.byContradiction (fun t => c76 h _x8 t _x12 h0)
  have h4 : p 3 4 := Classical.byContradiction (fun t => c84 h h1 _x8 t h2)
  have h5 : p 2 4 := Classical.byContradiction (fun t => c78 h h1 _x8 t _x12)
  have h6 : p 1 3 := Classical.byContradiction (fun t => c82 h _x8 t h2 h0)
  exact c63 h h6 h3 h5 h4
theorem c189 (_x6 : ¬ p 1 2) (_x12 : ¬ p 2 5) : False := by
  have h0 : ¬ p 4 5 := fun t => c153 h t
  have h1 : p 1 4 := Classical.byContradiction (fun t => c188 h t _x12)
  have h2 : ¬ p 1 5 := fun t => c185 h t _x12
  have h3 : ¬ p 3 5 := fun t => c183 h t _x12
  have h4 : p 2 4 := Classical.byContradiction (fun t => c74 h h2 _x6 t h0)
  have h5 : p 2 3 := Classical.byContradiction (fun t => c68 h h2 _x6 t h3)
  have h6 : p 1 3 := Classical.byContradiction (fun t => c70 h t _x6 _x12 h3)
  exact c65 h h1 h6 h5 h4
theorem c190 (_x11 : p 2 4) (_x7 : p 1 3) (_x12 : ¬ p 2 5) : False := by
  have h0 : ¬ p 4 5 := fun t => c153 h t
  have h1 : p 1 2 := Classical.byContradiction (fun t => c189 h t _x12)
  have h2 : p 1 4 := Classical.byContradiction (fun t => c188 h t _x12)
  have h3 : ¬ p 2 3 := fun t => c65 h h2 _x7 t _x11
  have h4 : ¬ p 3 4 := fun t => c63 h _x7 h1 _x11 t
  exact c86 h _x12 h3 h4 h0
theorem c191 (_x7 : p 1 3) (_x12 : ¬ p 2 5) : False := by
  have h0 : ¬ p 1 5 := fun t => c185 h t _x12
  have h1 : ¬ p 3 5 := fun t => c183 h t _x12
  have h2 : ¬ p 2 4 := fun t => c190 h t _x7 _x12
  have h3 : p 3 4 := Classical.byContradiction (fun t => c90 h _x12 h2 t h1)
  have h4 : ¬ p 0 2 := fun t => c156 h _x7 h3 h1 t h0
  exact c162 h h4 _x7 h3 _x12 h0
theorem c192 (_x12 : ¬ p 2 5) : False := by
  have h0 : ¬ p 4 5 := fun t => c153 h t
  have h1 : ¬ p 1 5 := fun t => c185 h t _x12
  have h2 : p 1 4 := Classical.byContradiction (fun t => c188 h t _x12)
  have h3 : p 1 2 := Classical.byContradiction (fun t => c189 h t _x12)
  have h4 : ¬ p 1 3 := fun t => c191 h t _x12
  have h5 : p 3 4 := Classical.byContradiction (fun t => c80 h h1 h4 t h0)
  have h6 : p 2 3 := Classical.byContradiction (fun t => c72 h h1 h4 t _x12)
  exact c61 h h2 h3 h6 h5
theorem c193 (_x14 : ¬ p 3 5) (_x13 : p 3 4) (_x11 : ¬ p 2 4) (_x7 : ¬ p 1 3) : False := by
  have h0 : p 2 5 := Classical.byContradiction (fun t => c192 h t)
  have h1 : ¬ p 4 5 := fun t => c153 h t
  have h2 : p 0 5 := Classical.byContradiction (fun t => c179 h t)
  have h3 : p 1 4 := Classical.byContradiction (fun t => c82 h t _x7 _x14 h1)
  have h4 : p 2 3 := Classical.byContradiction (fun t => c88 h _x11 t _x14 h1)
  have h5 : ¬ p 0 3 := fun t => c47 h h2 t h4 h0
  have h6 : ¬ p 1 2 := fun t => c61 h h3 t h4 _x13
  have h7 : p 0 4 := Classical.byContradiction (fun t => c58 h t h5 _x14 h1)
  have h8 : p 1 5 := Classical.byContradiction (fun t => c74 h t h6 _x11 h1)
  exact c35 h h2 h7 h3 h8
theorem c194 (_x8 : ¬ p 1 4) (_x4 : ¬ p 0 4) (_x11 : ¬ p 2 4) (_x7 : ¬ p 1 3) : False := by
  have h0 : p 2 5 := Classical.byContradiction (fun t => c192 h t)
  have h1 : p 0 5 := Classical.byContradiction (fun t => c179 h t)
  have h2 : p 0 3 := Classical.byContradiction (fun t => c24 h _x4 t _x7 _x8)
  have h3 : p 2 3 := Classical.byContradiction (fun t => c66 h _x8 _x7 t _x11)
  exact c47 h h1 h2 h3 h0
theorem c195 (_x13 : p 3 4) (_x11 : ¬ p 2 4) (_x7 : ¬ p 1 3) : False := by
  have h0 : p 0 5 := Classical.byContradiction (fun t => c179 h t)
  have h1 : p 2 5 := Classical.byContradiction (fun t => c192 h t)
  have h2 : ¬ p 4 5 := fun t => c153 h t
  have h3 : p 3 5 := Classical.byContradiction (fun t => c193 h t _x13 _x11 _x7)
  have h4 : ¬ p 0 4 := fun t => c59 h h0 t _x13 h3
  have h5 : p 1 4 := Classical.byContradiction (fun t => c194 h t h4 _x11 _x7)
  have h6 : ¬ p 1 5 := fun t => c83 h t h5 _x13 h3
  have h7 : p 1 2 := Classical.byContradiction (fun t => c74 h h6 t _x11 h2)
  have h8 : p 0 1 := Classical.byContradiction (fun t => c34 h h4 t h6 h2)
  exact c13 h h0 h8 h7 h1
theorem c196 (_x13 : ¬ p 3 4) (_x11 : ¬ p 2 4) (_x7 : ¬ p 1 3) : False := by
  have h0 : p 0 5 := Classical.byContradiction (fun t => c179 h t)
  have h1 : p 2 5 := Classical.byContradiction (fun t => c192 h t)
  have h2 : ¬ p 4 5 := fun t => c153 h t
  have h3 : p 1 2 := Classical.byContradiction (fun t => c64 h _x7 t _x11 _x13)
  have h4 : p 1 5 := Classical.byContradiction (fun t => c80 h t _x7 _x13 h2)
  have h5 : ¬ p 0 2 := fun t => c17 h h0 t h3 h4
  have h6 : ¬ p 0 1 := fun t => c13 h h0 t h3 h1
  have h7 : p 0 3 := Classical.byContradiction (fun t => c40 h t h5 _x11 _x13)
  have h8 : p 2 3 := Classical.byContradiction (fun t => c4 h h5 h6 _x7 t)
  exact c47 h h0 h7 h8 h1
theorem c197 (_x11 : ¬ p 2 4) (_x7 : ¬ p 1 3) : False := by
  have h0 : ¬ p 3 4 := fun t => c195 h t _x11 _x7
  exact c196 h h0 _x11 _x7
theorem c198 (_x13 : ¬ p 3 4) (_x7 : ¬ p 1 3) : False := by
  have h0 : ¬ p 4 5 := fun t => c153 h t
  have h1 : p 2 5 := Classical.byContradiction (fun t => c192 h t)
  have h2 : p 0 5 := Classical.byContradiction (fun t => c179 h t)
  have h3 : p 2 4 := Classical.byContradiction (fun t => c197 h t _x7)
  have h4 : ¬ p 0 4 := fun t => c53 h h2 t h3 h1
  have h5 : p 1 5 := Classical.byContradiction (fun t => c80 h t _x7 _x13 h0)
  have h6 : p 0 1 := Classical.byContradiction (fun t => c20 h h4 t _x7 _x13)
  have h7 : ¬ p 1 4 := fun t => c77 h h5 t h3 h1
  have h8 : ¬ p 0 2 := fun t => c15 h t h6 h5 h1
  have h9 : ¬ p 1 2 := fun t => c13 h h2 h6 t h1
  exact c12 h h4 h8 h9 h7
theorem c199 (_x7 : ¬ p 1 3) : False := by
  have h0 : p 0 5 := Classical.byContradiction (fun t => c179 h t)
  have h1 : p 2 5 := Classical.byContradiction (fun t => c192 h t)
  have h2 : ¬ p 4 5 := fun t => c153 h t
  have h3 : p 2 4 := Classical.byContradiction (fun t => c197 h t _x7)
  have h4 : ¬ p 0 4 := fun t => c53 h h0 t h3 h1
  have h5 : p 3 4 := Classical.byContradiction (fun t => c198 h t _x7)
  have h6 : ¬ p 3 5 := fun t => c89 h h1 h3 h5 t
  have h7 : p 1 4 := Classical.byContradiction (fun t => c82 h t _x7 h6 h2)
  have h8 : p 0 3 := Classical.byContradiction (fun t => c58 h h4 t h6 h2)
  have h9 : ¬ p 1 5 := fun t => c77 h t h7 h3 h1
  have h10 : ¬ p 0 1 := fun t => c21 h h8 t h7 h5
  exact c34 h h4 h10 h9 h2
theorem c200 (_x13 : p 3 4) (_x11 : p 2 4) : False := by
  have h0 : ¬ p 4 5 := fun t => c153 h t
  have h1 : p 2 5 := Classical.byContradiction (fun t => c192 h t)
  have h2 : p 0 5 := Classical.byContradiction (fun t => c179 h t)
  have h3 : p 1 3 := Classical.byContradiction (fun t => c199 h t)
  have h4 : ¬ p 0 4 := fun t => c53 h h2 t _x11 h1
  have h5 : ¬ p 3 5 := fun t => c89 h h1 _x11 _x13 t
  have h6 : p 0 3 := Classical.byContradiction (fun t => c58 h h4 t h5 h0)
  have h7 : ¬ p 1 5 := fun t => c29 h h2 h6 h3 t
  have h8 : ¬ p 2 3 := fun t => c47 h h2 h6 t h1
  exact c155 h h8 h3 _x13 h5 h7
theorem c201 (_x9 : ¬ p 1 5) (_x4 : ¬ p 0 4) : False := by
  have h0 : p 0 5 := Classical.byContradiction (fun t => c179 h t)
  have h1 : p 2 5 := Classical.byContradiction (fun t => c192 h t)
  have h2 : ¬ p 4 5 := fun t => c153 h t
  have h3 : p 1 3 := Classical.byContradiction (fun t => c199 h t)
  have h4 : p 0 1 := Classical.byContradiction (fun t => c34 h _x4 t _x9 h2)
  have h5 : ¬ p 1 2 := fun t => c13 h h0 h4 t h1
  have h6 : ¬ p 3 5 := fun t => c25 h h0 h4 h3 t
  have h7 : p 2 3 := Classical.byContradiction (fun t => c68 h _x9 h5 t h6)
  have h8 : p 0 3 := Classical.byContradiction (fun t => c58 h _x4 t h6 h2)
  exact c47 h h0 h8 h7 h1
theorem c202 (_x11 : p 2 4) : False := by
  have h0 : p 2 5 := Classical.byContradiction (fun t => c192 h t)
  have h1 : p 0 5 := Classical.byContradiction (fun t => c179 h t)
  have h2 : p 1 3 := Classical.byContradiction (fun t => c199 h t)
  have h3 : ¬ p 4 5 := fun t => c153 h t
  have h4 : ¬ p 0 4 := fun t => c53 h h1 t _x11 h0
  have h5 : ¬ p 3 4 := fun t => c200 h t _x11
  have h6 : p 1 5 := Classical.byContradiction (fun t => c201 h t h4)
  have h7 : ¬ p 1 4 := fun t => c77 h h6 t _x11 h0
  have h8 : ¬ p 0 3 := fun t => c29 h h1 t h2 h6
  have h9 : ¬ p 3 5 := fun t => c104 h h2 h6 h1 h7 h5 t
  exact c58 h h4 h8 h9 h3
theorem c203 (_x9 : p 1 5) : False := by
  have h0 : ¬ p 4 5 := fun t => c153 h t
  have h1 : ¬ p 2 4 := fun t => c202 h t
  have h2 : p 0 5 := Classical.byContradiction (fun t => c179 h t)
  have h3 : p 2 5 := Classical.byContradiction (fun t => c192 h t)
  have h4 : p 1 3 := Classical.byContradiction (fun t => c199 h t)
  have h5 : ¬ p 2 3 := fun t => c71 h _x9 h4 t h3
  have h6 : ¬ p 0 3 := fun t => c29 h h2 t h4 _x9
  have h7 : p 3 5 := Classical.byContradiction (fun t => c88 h h1 h5 t h0)
  have h8 : ¬ p 0 1 := fun t => c25 h h2 t h4 h7
  have h9 : ¬ p 1 2 := fun t => c69 h h4 t h3 h7
  exact c2 h h6 h8 h9 h5
theorem c204 (_x6 : ¬ p 1 2) : False := by
  have h0 : ¬ p 1 5 := fun t => c203 h t
  have h1 : ¬ p 2 4 := fun t => c202 h t
  have h2 : ¬ p 4 5 := fun t => c153 h t
  exact c74 h h0 _x6 h1 h2
theorem c206 (_x14 : p 3 5) : False := by
  have h0 : p 1 2 := Classical.byContradiction (fun t => c204 h t)
  have h1 : p 1 3 := Classical.byContradiction (fun t => c199 h t)
  have h2 : p 2 5 := Classical.byContradiction (fun t => c192 h t)
  exact c69 h h1 h0 h2 _x14
theorem c207 (_x1 : p 0 1) : False := by
  have h0 : p 1 2 := Classical.byContradiction (fun t => c204 h t)
  have h1 : p 0 5 := Classical.byContradiction (fun t => c179 h t)
  have h2 : p 2 5 := Classical.byContradiction (fun t => c192 h t)
  exact c13 h h1 _x1 h0 h2
theorem c208 (_x10 : ¬ p 2 3) : False := by
  have h0 : ¬ p 3 5 := fun t => c206 h t
  have h1 : ¬ p 2 4 := fun t => c202 h t
  have h2 : ¬ p 4 5 := fun t => c153 h t
  exact c88 h h1 _x10 h0 h2
theorem c209 (_x3 : ¬ p 0 3) : False := by
  have h0 : ¬ p 0 1 := fun t => c207 h t
  have h1 : ¬ p 3 5 := fun t => c206 h t
  have h2 : ¬ p 1 5 := fun t => c203 h t
  exact c28 h _x3 h0 h2 h1
theorem impossible  : False := by
  have h0 : p 0 3 := Classical.byContradiction (fun t => c209 h t)
  have h1 : p 2 3 := Classical.byContradiction (fun t => c208 h t)
  have h2 : p 0 5 := Classical.byContradiction (fun t => c179 h t)
  have h3 : p 2 5 := Classical.byContradiction (fun t => c192 h t)
  exact c47 h h2 h0 h1 h3
#print axioms impossible
end A5.FourRam
