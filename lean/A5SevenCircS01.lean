import A5SevenCircS00
namespace A5.SevenCirc
variable {p:P} (h:Bad p)
include h
theorem c143 (_x6 : p 0 6) (_x5 : p 0 5) (_x14 : p 2 5) (_x7 : p 1 2) (_x11 : p 1 6) : False := by
  exact (h.ban5 0 5 2 1 6 (by decide)).1 _x6 _x5 _x14 _x7 _x11
theorem c144 (_x6 : ¬ p 0 6) (_x5 : ¬ p 0 5) (_x14 : ¬ p 2 5) (_x7 : ¬ p 1 2) (_x11 : ¬ p 1 6) : False := by
  exact (h.ban5 0 5 2 1 6 (by decide)).2 _x6 _x5 _x14 _x7 _x11
theorem c145 (_x5 : p 0 5) (_x1 : p 0 1) (_x8 : p 1 3) (_x16 : p 3 4) (_x19 : p 4 5) : False := by
  exact (h.ban5 0 1 3 4 5 (by decide)).1 _x5 _x1 _x8 _x16 _x19
theorem c146 (_x5 : ¬ p 0 5) (_x1 : ¬ p 0 1) (_x8 : ¬ p 1 3) (_x16 : ¬ p 3 4) (_x19 : ¬ p 4 5) : False := by
  exact (h.ban5 0 1 3 4 5 (by decide)).2 _x5 _x1 _x8 _x16 _x19
theorem c147 (_x4 : p 0 4) (_x1 : p 0 1) (_x8 : p 1 3) (_x17 : p 3 5) (_x19 : p 4 5) : False := by
  exact (h.ban5 0 1 3 5 4 (by decide)).1 _x4 _x1 _x8 _x17 _x19
theorem c148 (_x4 : ¬ p 0 4) (_x1 : ¬ p 0 1) (_x8 : ¬ p 1 3) (_x17 : ¬ p 3 5) (_x19 : ¬ p 4 5) : False := by
  exact (h.ban5 0 1 3 5 4 (by decide)).2 _x4 _x1 _x8 _x17 _x19
theorem c149 (_x5 : p 0 5) (_x1 : p 0 1) (_x9 : p 1 4) (_x16 : p 3 4) (_x17 : p 3 5) : False := by
  exact (h.ban5 0 1 4 3 5 (by decide)).1 _x5 _x1 _x9 _x16 _x17
theorem c150 (_x5 : ¬ p 0 5) (_x1 : ¬ p 0 1) (_x9 : ¬ p 1 4) (_x16 : ¬ p 3 4) (_x17 : ¬ p 3 5) : False := by
  exact (h.ban5 0 1 4 3 5 (by decide)).2 _x5 _x1 _x9 _x16 _x17
theorem c151 (_x3 : p 0 3) (_x1 : p 0 1) (_x9 : p 1 4) (_x19 : p 4 5) (_x17 : p 3 5) : False := by
  exact (h.ban5 0 1 4 5 3 (by decide)).1 _x3 _x1 _x9 _x19 _x17
theorem c152 (_x3 : ¬ p 0 3) (_x1 : ¬ p 0 1) (_x9 : ¬ p 1 4) (_x19 : ¬ p 4 5) (_x17 : ¬ p 3 5) : False := by
  exact (h.ban5 0 1 4 5 3 (by decide)).2 _x3 _x1 _x9 _x19 _x17
theorem c153 (_x4 : p 0 4) (_x1 : p 0 1) (_x10 : p 1 5) (_x17 : p 3 5) (_x16 : p 3 4) : False := by
  exact (h.ban5 0 1 5 3 4 (by decide)).1 _x4 _x1 _x10 _x17 _x16
theorem c154 (_x4 : ¬ p 0 4) (_x1 : ¬ p 0 1) (_x10 : ¬ p 1 5) (_x17 : ¬ p 3 5) (_x16 : ¬ p 3 4) : False := by
  exact (h.ban5 0 1 5 3 4 (by decide)).2 _x4 _x1 _x10 _x17 _x16
theorem c155 (_x3 : p 0 3) (_x1 : p 0 1) (_x10 : p 1 5) (_x19 : p 4 5) (_x16 : p 3 4) : False := by
  exact (h.ban5 0 1 5 4 3 (by decide)).1 _x3 _x1 _x10 _x19 _x16
theorem c156 (_x3 : ¬ p 0 3) (_x1 : ¬ p 0 1) (_x10 : ¬ p 1 5) (_x19 : ¬ p 4 5) (_x16 : ¬ p 3 4) : False := by
  exact (h.ban5 0 1 5 4 3 (by decide)).2 _x3 _x1 _x10 _x19 _x16
theorem c157 (_x5 : p 0 5) (_x3 : p 0 3) (_x8 : p 1 3) (_x9 : p 1 4) (_x19 : p 4 5) : False := by
  exact (h.ban5 0 3 1 4 5 (by decide)).1 _x5 _x3 _x8 _x9 _x19
theorem c158 (_x5 : ¬ p 0 5) (_x3 : ¬ p 0 3) (_x8 : ¬ p 1 3) (_x9 : ¬ p 1 4) (_x19 : ¬ p 4 5) : False := by
  exact (h.ban5 0 3 1 4 5 (by decide)).2 _x5 _x3 _x8 _x9 _x19
theorem c159 (_x4 : p 0 4) (_x3 : p 0 3) (_x8 : p 1 3) (_x10 : p 1 5) (_x19 : p 4 5) : False := by
  exact (h.ban5 0 3 1 5 4 (by decide)).1 _x4 _x3 _x8 _x10 _x19
theorem c160 (_x4 : ¬ p 0 4) (_x3 : ¬ p 0 3) (_x8 : ¬ p 1 3) (_x10 : ¬ p 1 5) (_x19 : ¬ p 4 5) : False := by
  exact (h.ban5 0 3 1 5 4 (by decide)).2 _x4 _x3 _x8 _x10 _x19
theorem c161 (_x5 : p 0 5) (_x3 : p 0 3) (_x16 : p 3 4) (_x9 : p 1 4) (_x10 : p 1 5) : False := by
  exact (h.ban5 0 3 4 1 5 (by decide)).1 _x5 _x3 _x16 _x9 _x10
theorem c162 (_x5 : ¬ p 0 5) (_x3 : ¬ p 0 3) (_x16 : ¬ p 3 4) (_x9 : ¬ p 1 4) (_x10 : ¬ p 1 5) : False := by
  exact (h.ban5 0 3 4 1 5 (by decide)).2 _x5 _x3 _x16 _x9 _x10
theorem c163 (_x4 : p 0 4) (_x3 : p 0 3) (_x17 : p 3 5) (_x10 : p 1 5) (_x9 : p 1 4) : False := by
  exact (h.ban5 0 3 5 1 4 (by decide)).1 _x4 _x3 _x17 _x10 _x9
theorem c164 (_x4 : ¬ p 0 4) (_x3 : ¬ p 0 3) (_x17 : ¬ p 3 5) (_x10 : ¬ p 1 5) (_x9 : ¬ p 1 4) : False := by
  exact (h.ban5 0 3 5 1 4 (by decide)).2 _x4 _x3 _x17 _x10 _x9
theorem c165 (_x5 : p 0 5) (_x4 : p 0 4) (_x9 : p 1 4) (_x8 : p 1 3) (_x17 : p 3 5) : False := by
  exact (h.ban5 0 4 1 3 5 (by decide)).1 _x5 _x4 _x9 _x8 _x17
theorem c166 (_x5 : ¬ p 0 5) (_x4 : ¬ p 0 4) (_x9 : ¬ p 1 4) (_x8 : ¬ p 1 3) (_x17 : ¬ p 3 5) : False := by
  exact (h.ban5 0 4 1 3 5 (by decide)).2 _x5 _x4 _x9 _x8 _x17
theorem c167 (_x5 : p 0 5) (_x4 : p 0 4) (_x16 : p 3 4) (_x8 : p 1 3) (_x10 : p 1 5) : False := by
  exact (h.ban5 0 4 3 1 5 (by decide)).1 _x5 _x4 _x16 _x8 _x10
theorem c168 (_x5 : ¬ p 0 5) (_x4 : ¬ p 0 4) (_x16 : ¬ p 3 4) (_x8 : ¬ p 1 3) (_x10 : ¬ p 1 5) : False := by
  exact (h.ban5 0 4 3 1 5 (by decide)).2 _x5 _x4 _x16 _x8 _x10
theorem c169 (_x6 : p 0 6) (_x1 : p 0 1) (_x8 : p 1 3) (_x16 : p 3 4) (_x20 : p 4 6) : False := by
  exact (h.ban5 0 1 3 4 6 (by decide)).1 _x6 _x1 _x8 _x16 _x20
theorem c170 (_x6 : ¬ p 0 6) (_x1 : ¬ p 0 1) (_x8 : ¬ p 1 3) (_x16 : ¬ p 3 4) (_x20 : ¬ p 4 6) : False := by
  exact (h.ban5 0 1 3 4 6 (by decide)).2 _x6 _x1 _x8 _x16 _x20
theorem c171 (_x4 : p 0 4) (_x1 : p 0 1) (_x8 : p 1 3) (_x18 : p 3 6) (_x20 : p 4 6) : False := by
  exact (h.ban5 0 1 3 6 4 (by decide)).1 _x4 _x1 _x8 _x18 _x20
theorem c172 (_x4 : ¬ p 0 4) (_x1 : ¬ p 0 1) (_x8 : ¬ p 1 3) (_x18 : ¬ p 3 6) (_x20 : ¬ p 4 6) : False := by
  exact (h.ban5 0 1 3 6 4 (by decide)).2 _x4 _x1 _x8 _x18 _x20
theorem c173 (_x6 : p 0 6) (_x1 : p 0 1) (_x9 : p 1 4) (_x16 : p 3 4) (_x18 : p 3 6) : False := by
  exact (h.ban5 0 1 4 3 6 (by decide)).1 _x6 _x1 _x9 _x16 _x18
theorem c174 (_x6 : ¬ p 0 6) (_x1 : ¬ p 0 1) (_x9 : ¬ p 1 4) (_x16 : ¬ p 3 4) (_x18 : ¬ p 3 6) : False := by
  exact (h.ban5 0 1 4 3 6 (by decide)).2 _x6 _x1 _x9 _x16 _x18
theorem c175 (_x3 : p 0 3) (_x1 : p 0 1) (_x9 : p 1 4) (_x20 : p 4 6) (_x18 : p 3 6) : False := by
  exact (h.ban5 0 1 4 6 3 (by decide)).1 _x3 _x1 _x9 _x20 _x18
theorem c176 (_x3 : ¬ p 0 3) (_x1 : ¬ p 0 1) (_x9 : ¬ p 1 4) (_x20 : ¬ p 4 6) (_x18 : ¬ p 3 6) : False := by
  exact (h.ban5 0 1 4 6 3 (by decide)).2 _x3 _x1 _x9 _x20 _x18
theorem c177 (_x4 : p 0 4) (_x1 : p 0 1) (_x11 : p 1 6) (_x18 : p 3 6) (_x16 : p 3 4) : False := by
  exact (h.ban5 0 1 6 3 4 (by decide)).1 _x4 _x1 _x11 _x18 _x16
theorem c178 (_x4 : ¬ p 0 4) (_x1 : ¬ p 0 1) (_x11 : ¬ p 1 6) (_x18 : ¬ p 3 6) (_x16 : ¬ p 3 4) : False := by
  exact (h.ban5 0 1 6 3 4 (by decide)).2 _x4 _x1 _x11 _x18 _x16
theorem c179 (_x3 : p 0 3) (_x1 : p 0 1) (_x11 : p 1 6) (_x20 : p 4 6) (_x16 : p 3 4) : False := by
  exact (h.ban5 0 1 6 4 3 (by decide)).1 _x3 _x1 _x11 _x20 _x16
theorem c180 (_x3 : ¬ p 0 3) (_x1 : ¬ p 0 1) (_x11 : ¬ p 1 6) (_x20 : ¬ p 4 6) (_x16 : ¬ p 3 4) : False := by
  exact (h.ban5 0 1 6 4 3 (by decide)).2 _x3 _x1 _x11 _x20 _x16
theorem c181 (_x6 : p 0 6) (_x3 : p 0 3) (_x8 : p 1 3) (_x9 : p 1 4) (_x20 : p 4 6) : False := by
  exact (h.ban5 0 3 1 4 6 (by decide)).1 _x6 _x3 _x8 _x9 _x20
theorem c182 (_x6 : ¬ p 0 6) (_x3 : ¬ p 0 3) (_x8 : ¬ p 1 3) (_x9 : ¬ p 1 4) (_x20 : ¬ p 4 6) : False := by
  exact (h.ban5 0 3 1 4 6 (by decide)).2 _x6 _x3 _x8 _x9 _x20
theorem c183 (_x4 : p 0 4) (_x3 : p 0 3) (_x8 : p 1 3) (_x11 : p 1 6) (_x20 : p 4 6) : False := by
  exact (h.ban5 0 3 1 6 4 (by decide)).1 _x4 _x3 _x8 _x11 _x20
theorem c184 (_x4 : ¬ p 0 4) (_x3 : ¬ p 0 3) (_x8 : ¬ p 1 3) (_x11 : ¬ p 1 6) (_x20 : ¬ p 4 6) : False := by
  exact (h.ban5 0 3 1 6 4 (by decide)).2 _x4 _x3 _x8 _x11 _x20
theorem c185 (_x6 : p 0 6) (_x3 : p 0 3) (_x16 : p 3 4) (_x9 : p 1 4) (_x11 : p 1 6) : False := by
  exact (h.ban5 0 3 4 1 6 (by decide)).1 _x6 _x3 _x16 _x9 _x11
theorem c186 (_x6 : ¬ p 0 6) (_x3 : ¬ p 0 3) (_x16 : ¬ p 3 4) (_x9 : ¬ p 1 4) (_x11 : ¬ p 1 6) : False := by
  exact (h.ban5 0 3 4 1 6 (by decide)).2 _x6 _x3 _x16 _x9 _x11
theorem c187 (_x4 : p 0 4) (_x3 : p 0 3) (_x18 : p 3 6) (_x11 : p 1 6) (_x9 : p 1 4) : False := by
  exact (h.ban5 0 3 6 1 4 (by decide)).1 _x4 _x3 _x18 _x11 _x9
theorem c188 (_x4 : ¬ p 0 4) (_x3 : ¬ p 0 3) (_x18 : ¬ p 3 6) (_x11 : ¬ p 1 6) (_x9 : ¬ p 1 4) : False := by
  exact (h.ban5 0 3 6 1 4 (by decide)).2 _x4 _x3 _x18 _x11 _x9
theorem c189 (_x6 : p 0 6) (_x4 : p 0 4) (_x9 : p 1 4) (_x8 : p 1 3) (_x18 : p 3 6) : False := by
  exact (h.ban5 0 4 1 3 6 (by decide)).1 _x6 _x4 _x9 _x8 _x18
theorem c190 (_x6 : ¬ p 0 6) (_x4 : ¬ p 0 4) (_x9 : ¬ p 1 4) (_x8 : ¬ p 1 3) (_x18 : ¬ p 3 6) : False := by
  exact (h.ban5 0 4 1 3 6 (by decide)).2 _x6 _x4 _x9 _x8 _x18
theorem c191 (_x6 : p 0 6) (_x4 : p 0 4) (_x16 : p 3 4) (_x8 : p 1 3) (_x11 : p 1 6) : False := by
  exact (h.ban5 0 4 3 1 6 (by decide)).1 _x6 _x4 _x16 _x8 _x11
theorem c192 (_x6 : ¬ p 0 6) (_x4 : ¬ p 0 4) (_x16 : ¬ p 3 4) (_x8 : ¬ p 1 3) (_x11 : ¬ p 1 6) : False := by
  exact (h.ban5 0 4 3 1 6 (by decide)).2 _x6 _x4 _x16 _x8 _x11
theorem c193 (_x6 : p 0 6) (_x1 : p 0 1) (_x8 : p 1 3) (_x17 : p 3 5) (_x21 : p 5 6) : False := by
  exact (h.ban5 0 1 3 5 6 (by decide)).1 _x6 _x1 _x8 _x17 _x21
theorem c194 (_x6 : ¬ p 0 6) (_x1 : ¬ p 0 1) (_x8 : ¬ p 1 3) (_x17 : ¬ p 3 5) (_x21 : ¬ p 5 6) : False := by
  exact (h.ban5 0 1 3 5 6 (by decide)).2 _x6 _x1 _x8 _x17 _x21
theorem c195 (_x5 : p 0 5) (_x1 : p 0 1) (_x8 : p 1 3) (_x18 : p 3 6) (_x21 : p 5 6) : False := by
  exact (h.ban5 0 1 3 6 5 (by decide)).1 _x5 _x1 _x8 _x18 _x21
theorem c196 (_x5 : ¬ p 0 5) (_x1 : ¬ p 0 1) (_x8 : ¬ p 1 3) (_x18 : ¬ p 3 6) (_x21 : ¬ p 5 6) : False := by
  exact (h.ban5 0 1 3 6 5 (by decide)).2 _x5 _x1 _x8 _x18 _x21
theorem c197 (_x6 : p 0 6) (_x1 : p 0 1) (_x10 : p 1 5) (_x17 : p 3 5) (_x18 : p 3 6) : False := by
  exact (h.ban5 0 1 5 3 6 (by decide)).1 _x6 _x1 _x10 _x17 _x18
theorem c198 (_x6 : ¬ p 0 6) (_x1 : ¬ p 0 1) (_x10 : ¬ p 1 5) (_x17 : ¬ p 3 5) (_x18 : ¬ p 3 6) : False := by
  exact (h.ban5 0 1 5 3 6 (by decide)).2 _x6 _x1 _x10 _x17 _x18
theorem c199 (_x3 : p 0 3) (_x1 : p 0 1) (_x10 : p 1 5) (_x21 : p 5 6) (_x18 : p 3 6) : False := by
  exact (h.ban5 0 1 5 6 3 (by decide)).1 _x3 _x1 _x10 _x21 _x18
theorem c200 (_x3 : ¬ p 0 3) (_x1 : ¬ p 0 1) (_x10 : ¬ p 1 5) (_x21 : ¬ p 5 6) (_x18 : ¬ p 3 6) : False := by
  exact (h.ban5 0 1 5 6 3 (by decide)).2 _x3 _x1 _x10 _x21 _x18
theorem c201 (_x5 : p 0 5) (_x1 : p 0 1) (_x11 : p 1 6) (_x18 : p 3 6) (_x17 : p 3 5) : False := by
  exact (h.ban5 0 1 6 3 5 (by decide)).1 _x5 _x1 _x11 _x18 _x17
theorem c202 (_x5 : ¬ p 0 5) (_x1 : ¬ p 0 1) (_x11 : ¬ p 1 6) (_x18 : ¬ p 3 6) (_x17 : ¬ p 3 5) : False := by
  exact (h.ban5 0 1 6 3 5 (by decide)).2 _x5 _x1 _x11 _x18 _x17
theorem c203 (_x3 : p 0 3) (_x1 : p 0 1) (_x11 : p 1 6) (_x21 : p 5 6) (_x17 : p 3 5) : False := by
  exact (h.ban5 0 1 6 5 3 (by decide)).1 _x3 _x1 _x11 _x21 _x17
theorem c204 (_x3 : ¬ p 0 3) (_x1 : ¬ p 0 1) (_x11 : ¬ p 1 6) (_x21 : ¬ p 5 6) (_x17 : ¬ p 3 5) : False := by
  exact (h.ban5 0 1 6 5 3 (by decide)).2 _x3 _x1 _x11 _x21 _x17
theorem c205 (_x6 : p 0 6) (_x3 : p 0 3) (_x8 : p 1 3) (_x10 : p 1 5) (_x21 : p 5 6) : False := by
  exact (h.ban5 0 3 1 5 6 (by decide)).1 _x6 _x3 _x8 _x10 _x21
theorem c206 (_x6 : ¬ p 0 6) (_x3 : ¬ p 0 3) (_x8 : ¬ p 1 3) (_x10 : ¬ p 1 5) (_x21 : ¬ p 5 6) : False := by
  exact (h.ban5 0 3 1 5 6 (by decide)).2 _x6 _x3 _x8 _x10 _x21
theorem c207 (_x5 : p 0 5) (_x3 : p 0 3) (_x8 : p 1 3) (_x11 : p 1 6) (_x21 : p 5 6) : False := by
  exact (h.ban5 0 3 1 6 5 (by decide)).1 _x5 _x3 _x8 _x11 _x21
theorem c208 (_x5 : ¬ p 0 5) (_x3 : ¬ p 0 3) (_x8 : ¬ p 1 3) (_x11 : ¬ p 1 6) (_x21 : ¬ p 5 6) : False := by
  exact (h.ban5 0 3 1 6 5 (by decide)).2 _x5 _x3 _x8 _x11 _x21
theorem c209 (_x6 : p 0 6) (_x3 : p 0 3) (_x17 : p 3 5) (_x10 : p 1 5) (_x11 : p 1 6) : False := by
  exact (h.ban5 0 3 5 1 6 (by decide)).1 _x6 _x3 _x17 _x10 _x11
theorem c210 (_x6 : ¬ p 0 6) (_x3 : ¬ p 0 3) (_x17 : ¬ p 3 5) (_x10 : ¬ p 1 5) (_x11 : ¬ p 1 6) : False := by
  exact (h.ban5 0 3 5 1 6 (by decide)).2 _x6 _x3 _x17 _x10 _x11
theorem c211 (_x5 : p 0 5) (_x3 : p 0 3) (_x18 : p 3 6) (_x11 : p 1 6) (_x10 : p 1 5) : False := by
  exact (h.ban5 0 3 6 1 5 (by decide)).1 _x5 _x3 _x18 _x11 _x10
theorem c212 (_x5 : ¬ p 0 5) (_x3 : ¬ p 0 3) (_x18 : ¬ p 3 6) (_x11 : ¬ p 1 6) (_x10 : ¬ p 1 5) : False := by
  exact (h.ban5 0 3 6 1 5 (by decide)).2 _x5 _x3 _x18 _x11 _x10
theorem c213 (_x6 : p 0 6) (_x5 : p 0 5) (_x10 : p 1 5) (_x8 : p 1 3) (_x18 : p 3 6) : False := by
  exact (h.ban5 0 5 1 3 6 (by decide)).1 _x6 _x5 _x10 _x8 _x18
theorem c214 (_x6 : ¬ p 0 6) (_x5 : ¬ p 0 5) (_x10 : ¬ p 1 5) (_x8 : ¬ p 1 3) (_x18 : ¬ p 3 6) : False := by
  exact (h.ban5 0 5 1 3 6 (by decide)).2 _x6 _x5 _x10 _x8 _x18
theorem c215 (_x6 : p 0 6) (_x5 : p 0 5) (_x17 : p 3 5) (_x8 : p 1 3) (_x11 : p 1 6) : False := by
  exact (h.ban5 0 5 3 1 6 (by decide)).1 _x6 _x5 _x17 _x8 _x11
theorem c216 (_x6 : ¬ p 0 6) (_x5 : ¬ p 0 5) (_x17 : ¬ p 3 5) (_x8 : ¬ p 1 3) (_x11 : ¬ p 1 6) : False := by
  exact (h.ban5 0 5 3 1 6 (by decide)).2 _x6 _x5 _x17 _x8 _x11
theorem c217 (_x6 : p 0 6) (_x1 : p 0 1) (_x9 : p 1 4) (_x19 : p 4 5) (_x21 : p 5 6) : False := by
  exact (h.ban5 0 1 4 5 6 (by decide)).1 _x6 _x1 _x9 _x19 _x21
theorem c218 (_x6 : ¬ p 0 6) (_x1 : ¬ p 0 1) (_x9 : ¬ p 1 4) (_x19 : ¬ p 4 5) (_x21 : ¬ p 5 6) : False := by
  exact (h.ban5 0 1 4 5 6 (by decide)).2 _x6 _x1 _x9 _x19 _x21
theorem c219 (_x5 : p 0 5) (_x1 : p 0 1) (_x9 : p 1 4) (_x20 : p 4 6) (_x21 : p 5 6) : False := by
  exact (h.ban5 0 1 4 6 5 (by decide)).1 _x5 _x1 _x9 _x20 _x21
theorem c220 (_x5 : ¬ p 0 5) (_x1 : ¬ p 0 1) (_x9 : ¬ p 1 4) (_x20 : ¬ p 4 6) (_x21 : ¬ p 5 6) : False := by
  exact (h.ban5 0 1 4 6 5 (by decide)).2 _x5 _x1 _x9 _x20 _x21
theorem c221 (_x6 : p 0 6) (_x1 : p 0 1) (_x10 : p 1 5) (_x19 : p 4 5) (_x20 : p 4 6) : False := by
  exact (h.ban5 0 1 5 4 6 (by decide)).1 _x6 _x1 _x10 _x19 _x20
theorem c222 (_x6 : ¬ p 0 6) (_x1 : ¬ p 0 1) (_x10 : ¬ p 1 5) (_x19 : ¬ p 4 5) (_x20 : ¬ p 4 6) : False := by
  exact (h.ban5 0 1 5 4 6 (by decide)).2 _x6 _x1 _x10 _x19 _x20
theorem c223 (_x4 : p 0 4) (_x1 : p 0 1) (_x10 : p 1 5) (_x21 : p 5 6) (_x20 : p 4 6) : False := by
  exact (h.ban5 0 1 5 6 4 (by decide)).1 _x4 _x1 _x10 _x21 _x20
theorem c224 (_x4 : ¬ p 0 4) (_x1 : ¬ p 0 1) (_x10 : ¬ p 1 5) (_x21 : ¬ p 5 6) (_x20 : ¬ p 4 6) : False := by
  exact (h.ban5 0 1 5 6 4 (by decide)).2 _x4 _x1 _x10 _x21 _x20
theorem c225 (_x5 : p 0 5) (_x1 : p 0 1) (_x11 : p 1 6) (_x20 : p 4 6) (_x19 : p 4 5) : False := by
  exact (h.ban5 0 1 6 4 5 (by decide)).1 _x5 _x1 _x11 _x20 _x19
theorem c226 (_x5 : ¬ p 0 5) (_x1 : ¬ p 0 1) (_x11 : ¬ p 1 6) (_x20 : ¬ p 4 6) (_x19 : ¬ p 4 5) : False := by
  exact (h.ban5 0 1 6 4 5 (by decide)).2 _x5 _x1 _x11 _x20 _x19
theorem c227 (_x4 : p 0 4) (_x1 : p 0 1) (_x11 : p 1 6) (_x21 : p 5 6) (_x19 : p 4 5) : False := by
  exact (h.ban5 0 1 6 5 4 (by decide)).1 _x4 _x1 _x11 _x21 _x19
theorem c228 (_x4 : ¬ p 0 4) (_x1 : ¬ p 0 1) (_x11 : ¬ p 1 6) (_x21 : ¬ p 5 6) (_x19 : ¬ p 4 5) : False := by
  exact (h.ban5 0 1 6 5 4 (by decide)).2 _x4 _x1 _x11 _x21 _x19
theorem c229 (_x6 : p 0 6) (_x4 : p 0 4) (_x9 : p 1 4) (_x10 : p 1 5) (_x21 : p 5 6) : False := by
  exact (h.ban5 0 4 1 5 6 (by decide)).1 _x6 _x4 _x9 _x10 _x21
theorem c230 (_x6 : ¬ p 0 6) (_x4 : ¬ p 0 4) (_x9 : ¬ p 1 4) (_x10 : ¬ p 1 5) (_x21 : ¬ p 5 6) : False := by
  exact (h.ban5 0 4 1 5 6 (by decide)).2 _x6 _x4 _x9 _x10 _x21
theorem c231 (_x5 : p 0 5) (_x4 : p 0 4) (_x9 : p 1 4) (_x11 : p 1 6) (_x21 : p 5 6) : False := by
  exact (h.ban5 0 4 1 6 5 (by decide)).1 _x5 _x4 _x9 _x11 _x21
theorem c232 (_x5 : ¬ p 0 5) (_x4 : ¬ p 0 4) (_x9 : ¬ p 1 4) (_x11 : ¬ p 1 6) (_x21 : ¬ p 5 6) : False := by
  exact (h.ban5 0 4 1 6 5 (by decide)).2 _x5 _x4 _x9 _x11 _x21
theorem c233 (_x6 : p 0 6) (_x4 : p 0 4) (_x19 : p 4 5) (_x10 : p 1 5) (_x11 : p 1 6) : False := by
  exact (h.ban5 0 4 5 1 6 (by decide)).1 _x6 _x4 _x19 _x10 _x11
theorem c234 (_x6 : ¬ p 0 6) (_x4 : ¬ p 0 4) (_x19 : ¬ p 4 5) (_x10 : ¬ p 1 5) (_x11 : ¬ p 1 6) : False := by
  exact (h.ban5 0 4 5 1 6 (by decide)).2 _x6 _x4 _x19 _x10 _x11
theorem c235 (_x5 : p 0 5) (_x4 : p 0 4) (_x20 : p 4 6) (_x11 : p 1 6) (_x10 : p 1 5) : False := by
  exact (h.ban5 0 4 6 1 5 (by decide)).1 _x5 _x4 _x20 _x11 _x10
theorem c236 (_x5 : ¬ p 0 5) (_x4 : ¬ p 0 4) (_x20 : ¬ p 4 6) (_x11 : ¬ p 1 6) (_x10 : ¬ p 1 5) : False := by
  exact (h.ban5 0 4 6 1 5 (by decide)).2 _x5 _x4 _x20 _x11 _x10
theorem c237 (_x6 : p 0 6) (_x5 : p 0 5) (_x10 : p 1 5) (_x9 : p 1 4) (_x20 : p 4 6) : False := by
  exact (h.ban5 0 5 1 4 6 (by decide)).1 _x6 _x5 _x10 _x9 _x20
theorem c238 (_x6 : ¬ p 0 6) (_x5 : ¬ p 0 5) (_x10 : ¬ p 1 5) (_x9 : ¬ p 1 4) (_x20 : ¬ p 4 6) : False := by
  exact (h.ban5 0 5 1 4 6 (by decide)).2 _x6 _x5 _x10 _x9 _x20
theorem c239 (_x6 : p 0 6) (_x5 : p 0 5) (_x19 : p 4 5) (_x9 : p 1 4) (_x11 : p 1 6) : False := by
  exact (h.ban5 0 5 4 1 6 (by decide)).1 _x6 _x5 _x19 _x9 _x11
theorem c240 (_x6 : ¬ p 0 6) (_x5 : ¬ p 0 5) (_x19 : ¬ p 4 5) (_x9 : ¬ p 1 4) (_x11 : ¬ p 1 6) : False := by
  exact (h.ban5 0 5 4 1 6 (by decide)).2 _x6 _x5 _x19 _x9 _x11
theorem c241 (_x5 : p 0 5) (_x2 : p 0 2) (_x12 : p 2 3) (_x16 : p 3 4) (_x19 : p 4 5) : False := by
  exact (h.ban5 0 2 3 4 5 (by decide)).1 _x5 _x2 _x12 _x16 _x19
theorem c242 (_x5 : ¬ p 0 5) (_x2 : ¬ p 0 2) (_x12 : ¬ p 2 3) (_x16 : ¬ p 3 4) (_x19 : ¬ p 4 5) : False := by
  exact (h.ban5 0 2 3 4 5 (by decide)).2 _x5 _x2 _x12 _x16 _x19
theorem c243 (_x4 : p 0 4) (_x2 : p 0 2) (_x12 : p 2 3) (_x17 : p 3 5) (_x19 : p 4 5) : False := by
  exact (h.ban5 0 2 3 5 4 (by decide)).1 _x4 _x2 _x12 _x17 _x19
theorem c244 (_x4 : ¬ p 0 4) (_x2 : ¬ p 0 2) (_x12 : ¬ p 2 3) (_x17 : ¬ p 3 5) (_x19 : ¬ p 4 5) : False := by
  exact (h.ban5 0 2 3 5 4 (by decide)).2 _x4 _x2 _x12 _x17 _x19
theorem c245 (_x5 : p 0 5) (_x2 : p 0 2) (_x13 : p 2 4) (_x16 : p 3 4) (_x17 : p 3 5) : False := by
  exact (h.ban5 0 2 4 3 5 (by decide)).1 _x5 _x2 _x13 _x16 _x17
theorem c246 (_x5 : ¬ p 0 5) (_x2 : ¬ p 0 2) (_x13 : ¬ p 2 4) (_x16 : ¬ p 3 4) (_x17 : ¬ p 3 5) : False := by
  exact (h.ban5 0 2 4 3 5 (by decide)).2 _x5 _x2 _x13 _x16 _x17
theorem c247 (_x3 : p 0 3) (_x2 : p 0 2) (_x13 : p 2 4) (_x19 : p 4 5) (_x17 : p 3 5) : False := by
  exact (h.ban5 0 2 4 5 3 (by decide)).1 _x3 _x2 _x13 _x19 _x17
theorem c248 (_x3 : ¬ p 0 3) (_x2 : ¬ p 0 2) (_x13 : ¬ p 2 4) (_x19 : ¬ p 4 5) (_x17 : ¬ p 3 5) : False := by
  exact (h.ban5 0 2 4 5 3 (by decide)).2 _x3 _x2 _x13 _x19 _x17
theorem c249 (_x4 : p 0 4) (_x2 : p 0 2) (_x14 : p 2 5) (_x17 : p 3 5) (_x16 : p 3 4) : False := by
  exact (h.ban5 0 2 5 3 4 (by decide)).1 _x4 _x2 _x14 _x17 _x16
theorem c250 (_x4 : ¬ p 0 4) (_x2 : ¬ p 0 2) (_x14 : ¬ p 2 5) (_x17 : ¬ p 3 5) (_x16 : ¬ p 3 4) : False := by
  exact (h.ban5 0 2 5 3 4 (by decide)).2 _x4 _x2 _x14 _x17 _x16
theorem c251 (_x3 : p 0 3) (_x2 : p 0 2) (_x14 : p 2 5) (_x19 : p 4 5) (_x16 : p 3 4) : False := by
  exact (h.ban5 0 2 5 4 3 (by decide)).1 _x3 _x2 _x14 _x19 _x16
theorem c252 (_x3 : ¬ p 0 3) (_x2 : ¬ p 0 2) (_x14 : ¬ p 2 5) (_x19 : ¬ p 4 5) (_x16 : ¬ p 3 4) : False := by
  exact (h.ban5 0 2 5 4 3 (by decide)).2 _x3 _x2 _x14 _x19 _x16
theorem c253 (_x5 : p 0 5) (_x3 : p 0 3) (_x12 : p 2 3) (_x13 : p 2 4) (_x19 : p 4 5) : False := by
  exact (h.ban5 0 3 2 4 5 (by decide)).1 _x5 _x3 _x12 _x13 _x19
theorem c254 (_x5 : ¬ p 0 5) (_x3 : ¬ p 0 3) (_x12 : ¬ p 2 3) (_x13 : ¬ p 2 4) (_x19 : ¬ p 4 5) : False := by
  exact (h.ban5 0 3 2 4 5 (by decide)).2 _x5 _x3 _x12 _x13 _x19
theorem c255 (_x4 : p 0 4) (_x3 : p 0 3) (_x12 : p 2 3) (_x14 : p 2 5) (_x19 : p 4 5) : False := by
  exact (h.ban5 0 3 2 5 4 (by decide)).1 _x4 _x3 _x12 _x14 _x19
theorem c256 (_x4 : ¬ p 0 4) (_x3 : ¬ p 0 3) (_x12 : ¬ p 2 3) (_x14 : ¬ p 2 5) (_x19 : ¬ p 4 5) : False := by
  exact (h.ban5 0 3 2 5 4 (by decide)).2 _x4 _x3 _x12 _x14 _x19
theorem c257 (_x5 : p 0 5) (_x3 : p 0 3) (_x16 : p 3 4) (_x13 : p 2 4) (_x14 : p 2 5) : False := by
  exact (h.ban5 0 3 4 2 5 (by decide)).1 _x5 _x3 _x16 _x13 _x14
theorem c258 (_x5 : ¬ p 0 5) (_x3 : ¬ p 0 3) (_x16 : ¬ p 3 4) (_x13 : ¬ p 2 4) (_x14 : ¬ p 2 5) : False := by
  exact (h.ban5 0 3 4 2 5 (by decide)).2 _x5 _x3 _x16 _x13 _x14
theorem c259 (_x4 : p 0 4) (_x3 : p 0 3) (_x17 : p 3 5) (_x14 : p 2 5) (_x13 : p 2 4) : False := by
  exact (h.ban5 0 3 5 2 4 (by decide)).1 _x4 _x3 _x17 _x14 _x13
theorem c260 (_x4 : ¬ p 0 4) (_x3 : ¬ p 0 3) (_x17 : ¬ p 3 5) (_x14 : ¬ p 2 5) (_x13 : ¬ p 2 4) : False := by
  exact (h.ban5 0 3 5 2 4 (by decide)).2 _x4 _x3 _x17 _x14 _x13
theorem c261 (_x5 : p 0 5) (_x4 : p 0 4) (_x13 : p 2 4) (_x12 : p 2 3) (_x17 : p 3 5) : False := by
  exact (h.ban5 0 4 2 3 5 (by decide)).1 _x5 _x4 _x13 _x12 _x17
theorem c262 (_x5 : ¬ p 0 5) (_x4 : ¬ p 0 4) (_x13 : ¬ p 2 4) (_x12 : ¬ p 2 3) (_x17 : ¬ p 3 5) : False := by
  exact (h.ban5 0 4 2 3 5 (by decide)).2 _x5 _x4 _x13 _x12 _x17
theorem c263 (_x5 : p 0 5) (_x4 : p 0 4) (_x16 : p 3 4) (_x12 : p 2 3) (_x14 : p 2 5) : False := by
  exact (h.ban5 0 4 3 2 5 (by decide)).1 _x5 _x4 _x16 _x12 _x14
theorem c264 (_x5 : ¬ p 0 5) (_x4 : ¬ p 0 4) (_x16 : ¬ p 3 4) (_x12 : ¬ p 2 3) (_x14 : ¬ p 2 5) : False := by
  exact (h.ban5 0 4 3 2 5 (by decide)).2 _x5 _x4 _x16 _x12 _x14
theorem c265 (_x6 : p 0 6) (_x2 : p 0 2) (_x12 : p 2 3) (_x16 : p 3 4) (_x20 : p 4 6) : False := by
  exact (h.ban5 0 2 3 4 6 (by decide)).1 _x6 _x2 _x12 _x16 _x20
theorem c266 (_x6 : ¬ p 0 6) (_x2 : ¬ p 0 2) (_x12 : ¬ p 2 3) (_x16 : ¬ p 3 4) (_x20 : ¬ p 4 6) : False := by
  exact (h.ban5 0 2 3 4 6 (by decide)).2 _x6 _x2 _x12 _x16 _x20
theorem c267 (_x4 : p 0 4) (_x2 : p 0 2) (_x12 : p 2 3) (_x18 : p 3 6) (_x20 : p 4 6) : False := by
  exact (h.ban5 0 2 3 6 4 (by decide)).1 _x4 _x2 _x12 _x18 _x20
theorem c268 (_x4 : ¬ p 0 4) (_x2 : ¬ p 0 2) (_x12 : ¬ p 2 3) (_x18 : ¬ p 3 6) (_x20 : ¬ p 4 6) : False := by
  exact (h.ban5 0 2 3 6 4 (by decide)).2 _x4 _x2 _x12 _x18 _x20
theorem c269 (_x6 : p 0 6) (_x2 : p 0 2) (_x13 : p 2 4) (_x16 : p 3 4) (_x18 : p 3 6) : False := by
  exact (h.ban5 0 2 4 3 6 (by decide)).1 _x6 _x2 _x13 _x16 _x18
theorem c270 (_x6 : ¬ p 0 6) (_x2 : ¬ p 0 2) (_x13 : ¬ p 2 4) (_x16 : ¬ p 3 4) (_x18 : ¬ p 3 6) : False := by
  exact (h.ban5 0 2 4 3 6 (by decide)).2 _x6 _x2 _x13 _x16 _x18
theorem c271 (_x3 : p 0 3) (_x2 : p 0 2) (_x13 : p 2 4) (_x20 : p 4 6) (_x18 : p 3 6) : False := by
  exact (h.ban5 0 2 4 6 3 (by decide)).1 _x3 _x2 _x13 _x20 _x18
theorem c272 (_x3 : ¬ p 0 3) (_x2 : ¬ p 0 2) (_x13 : ¬ p 2 4) (_x20 : ¬ p 4 6) (_x18 : ¬ p 3 6) : False := by
  exact (h.ban5 0 2 4 6 3 (by decide)).2 _x3 _x2 _x13 _x20 _x18
theorem c273 (_x4 : p 0 4) (_x2 : p 0 2) (_x15 : p 2 6) (_x18 : p 3 6) (_x16 : p 3 4) : False := by
  exact (h.ban5 0 2 6 3 4 (by decide)).1 _x4 _x2 _x15 _x18 _x16
theorem c274 (_x4 : ¬ p 0 4) (_x2 : ¬ p 0 2) (_x15 : ¬ p 2 6) (_x18 : ¬ p 3 6) (_x16 : ¬ p 3 4) : False := by
  exact (h.ban5 0 2 6 3 4 (by decide)).2 _x4 _x2 _x15 _x18 _x16
theorem c275 (_x3 : p 0 3) (_x2 : p 0 2) (_x15 : p 2 6) (_x20 : p 4 6) (_x16 : p 3 4) : False := by
  exact (h.ban5 0 2 6 4 3 (by decide)).1 _x3 _x2 _x15 _x20 _x16
theorem c276 (_x3 : ¬ p 0 3) (_x2 : ¬ p 0 2) (_x15 : ¬ p 2 6) (_x20 : ¬ p 4 6) (_x16 : ¬ p 3 4) : False := by
  exact (h.ban5 0 2 6 4 3 (by decide)).2 _x3 _x2 _x15 _x20 _x16
theorem c277 (_x6 : p 0 6) (_x3 : p 0 3) (_x12 : p 2 3) (_x13 : p 2 4) (_x20 : p 4 6) : False := by
  exact (h.ban5 0 3 2 4 6 (by decide)).1 _x6 _x3 _x12 _x13 _x20
theorem c278 (_x6 : ¬ p 0 6) (_x3 : ¬ p 0 3) (_x12 : ¬ p 2 3) (_x13 : ¬ p 2 4) (_x20 : ¬ p 4 6) : False := by
  exact (h.ban5 0 3 2 4 6 (by decide)).2 _x6 _x3 _x12 _x13 _x20
theorem c279 (_x4 : p 0 4) (_x3 : p 0 3) (_x12 : p 2 3) (_x15 : p 2 6) (_x20 : p 4 6) : False := by
  exact (h.ban5 0 3 2 6 4 (by decide)).1 _x4 _x3 _x12 _x15 _x20
theorem c280 (_x4 : ¬ p 0 4) (_x3 : ¬ p 0 3) (_x12 : ¬ p 2 3) (_x15 : ¬ p 2 6) (_x20 : ¬ p 4 6) : False := by
  exact (h.ban5 0 3 2 6 4 (by decide)).2 _x4 _x3 _x12 _x15 _x20
theorem c281 (_x6 : p 0 6) (_x3 : p 0 3) (_x16 : p 3 4) (_x13 : p 2 4) (_x15 : p 2 6) : False := by
  exact (h.ban5 0 3 4 2 6 (by decide)).1 _x6 _x3 _x16 _x13 _x15
theorem c282 (_x6 : ¬ p 0 6) (_x3 : ¬ p 0 3) (_x16 : ¬ p 3 4) (_x13 : ¬ p 2 4) (_x15 : ¬ p 2 6) : False := by
  exact (h.ban5 0 3 4 2 6 (by decide)).2 _x6 _x3 _x16 _x13 _x15
end A5.SevenCirc
