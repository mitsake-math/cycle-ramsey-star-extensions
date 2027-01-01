import A5SevenCircS05
namespace A5.SevenCirc
variable {p:P} (h:Bad p)
include h
theorem c1092 (_x5 : ¬ p 0 5) (_x4 : ¬ p 0 4) (_x20 : ¬ p 4 6) (_x18 : ¬ p 3 6) (_x8 : ¬ p 1 3) (_x10 : ¬ p 1 5) : False := by
  exact (h.ban6 0 4 6 3 1 5 (by decide)).2 _x5 _x4 _x20 _x18 _x8 _x10
theorem c1093 (_x6 : p 0 6) (_x5 : p 0 5) (_x10 : p 1 5) (_x8 : p 1 3) (_x16 : p 3 4) (_x20 : p 4 6) : False := by
  exact (h.ban6 0 5 1 3 4 6 (by decide)).1 _x6 _x5 _x10 _x8 _x16 _x20
theorem c1094 (_x6 : ¬ p 0 6) (_x5 : ¬ p 0 5) (_x10 : ¬ p 1 5) (_x8 : ¬ p 1 3) (_x16 : ¬ p 3 4) (_x20 : ¬ p 4 6) : False := by
  exact (h.ban6 0 5 1 3 4 6 (by decide)).2 _x6 _x5 _x10 _x8 _x16 _x20
theorem c1095 (_x6 : p 0 6) (_x5 : p 0 5) (_x10 : p 1 5) (_x9 : p 1 4) (_x16 : p 3 4) (_x18 : p 3 6) : False := by
  exact (h.ban6 0 5 1 4 3 6 (by decide)).1 _x6 _x5 _x10 _x9 _x16 _x18
theorem c1097 (_x6 : p 0 6) (_x5 : p 0 5) (_x17 : p 3 5) (_x8 : p 1 3) (_x9 : p 1 4) (_x20 : p 4 6) : False := by
  exact (h.ban6 0 5 3 1 4 6 (by decide)).1 _x6 _x5 _x17 _x8 _x9 _x20
theorem c1101 (_x6 : p 0 6) (_x5 : p 0 5) (_x19 : p 4 5) (_x9 : p 1 4) (_x8 : p 1 3) (_x18 : p 3 6) : False := by
  exact (h.ban6 0 5 4 1 3 6 (by decide)).1 _x6 _x5 _x19 _x9 _x8 _x18
theorem c1106 (_x6 : ¬ p 0 6) (_x2 : ¬ p 0 2) (_x12 : ¬ p 2 3) (_x16 : ¬ p 3 4) (_x19 : ¬ p 4 5) (_x21 : ¬ p 5 6) : False := by
  exact (h.ban6 0 2 3 4 5 6 (by decide)).2 _x6 _x2 _x12 _x16 _x19 _x21
theorem c1107 (_x5 : p 0 5) (_x2 : p 0 2) (_x12 : p 2 3) (_x16 : p 3 4) (_x20 : p 4 6) (_x21 : p 5 6) : False := by
  exact (h.ban6 0 2 3 4 6 5 (by decide)).1 _x5 _x2 _x12 _x16 _x20 _x21
theorem c1109 (_x6 : p 0 6) (_x2 : p 0 2) (_x12 : p 2 3) (_x17 : p 3 5) (_x19 : p 4 5) (_x20 : p 4 6) : False := by
  exact (h.ban6 0 2 3 5 4 6 (by decide)).1 _x6 _x2 _x12 _x17 _x19 _x20
theorem c1111 (_x4 : p 0 4) (_x2 : p 0 2) (_x12 : p 2 3) (_x17 : p 3 5) (_x21 : p 5 6) (_x20 : p 4 6) : False := by
  exact (h.ban6 0 2 3 5 6 4 (by decide)).1 _x4 _x2 _x12 _x17 _x21 _x20
theorem c1113 (_x5 : p 0 5) (_x2 : p 0 2) (_x12 : p 2 3) (_x18 : p 3 6) (_x20 : p 4 6) (_x19 : p 4 5) : False := by
  exact (h.ban6 0 2 3 6 4 5 (by decide)).1 _x5 _x2 _x12 _x18 _x20 _x19
theorem c1115 (_x4 : p 0 4) (_x2 : p 0 2) (_x12 : p 2 3) (_x18 : p 3 6) (_x21 : p 5 6) (_x19 : p 4 5) : False := by
  exact (h.ban6 0 2 3 6 5 4 (by decide)).1 _x4 _x2 _x12 _x18 _x21 _x19
theorem c1116 (_x4 : ¬ p 0 4) (_x2 : ¬ p 0 2) (_x12 : ¬ p 2 3) (_x18 : ¬ p 3 6) (_x21 : ¬ p 5 6) (_x19 : ¬ p 4 5) : False := by
  exact (h.ban6 0 2 3 6 5 4 (by decide)).2 _x4 _x2 _x12 _x18 _x21 _x19
theorem c1118 (_x6 : ¬ p 0 6) (_x2 : ¬ p 0 2) (_x13 : ¬ p 2 4) (_x16 : ¬ p 3 4) (_x17 : ¬ p 3 5) (_x21 : ¬ p 5 6) : False := by
  exact (h.ban6 0 2 4 3 5 6 (by decide)).2 _x6 _x2 _x13 _x16 _x17 _x21
theorem c1120 (_x5 : ¬ p 0 5) (_x2 : ¬ p 0 2) (_x13 : ¬ p 2 4) (_x16 : ¬ p 3 4) (_x18 : ¬ p 3 6) (_x21 : ¬ p 5 6) : False := by
  exact (h.ban6 0 2 4 3 6 5 (by decide)).2 _x5 _x2 _x13 _x16 _x18 _x21
theorem c1122 (_x6 : ¬ p 0 6) (_x2 : ¬ p 0 2) (_x13 : ¬ p 2 4) (_x19 : ¬ p 4 5) (_x17 : ¬ p 3 5) (_x18 : ¬ p 3 6) : False := by
  exact (h.ban6 0 2 4 5 3 6 (by decide)).2 _x6 _x2 _x13 _x19 _x17 _x18
theorem c1124 (_x3 : ¬ p 0 3) (_x2 : ¬ p 0 2) (_x13 : ¬ p 2 4) (_x19 : ¬ p 4 5) (_x21 : ¬ p 5 6) (_x18 : ¬ p 3 6) : False := by
  exact (h.ban6 0 2 4 5 6 3 (by decide)).2 _x3 _x2 _x13 _x19 _x21 _x18
theorem c1125 (_x5 : p 0 5) (_x2 : p 0 2) (_x13 : p 2 4) (_x20 : p 4 6) (_x18 : p 3 6) (_x17 : p 3 5) : False := by
  exact (h.ban6 0 2 4 6 3 5 (by decide)).1 _x5 _x2 _x13 _x20 _x18 _x17
theorem c1126 (_x5 : ¬ p 0 5) (_x2 : ¬ p 0 2) (_x13 : ¬ p 2 4) (_x20 : ¬ p 4 6) (_x18 : ¬ p 3 6) (_x17 : ¬ p 3 5) : False := by
  exact (h.ban6 0 2 4 6 3 5 (by decide)).2 _x5 _x2 _x13 _x20 _x18 _x17
theorem c1127 (_x3 : p 0 3) (_x2 : p 0 2) (_x13 : p 2 4) (_x20 : p 4 6) (_x21 : p 5 6) (_x17 : p 3 5) : False := by
  exact (h.ban6 0 2 4 6 5 3 (by decide)).1 _x3 _x2 _x13 _x20 _x21 _x17
theorem c1128 (_x3 : ¬ p 0 3) (_x2 : ¬ p 0 2) (_x13 : ¬ p 2 4) (_x20 : ¬ p 4 6) (_x21 : ¬ p 5 6) (_x17 : ¬ p 3 5) : False := by
  exact (h.ban6 0 2 4 6 5 3 (by decide)).2 _x3 _x2 _x13 _x20 _x21 _x17
theorem c1129 (_x6 : p 0 6) (_x2 : p 0 2) (_x14 : p 2 5) (_x17 : p 3 5) (_x16 : p 3 4) (_x20 : p 4 6) : False := by
  exact (h.ban6 0 2 5 3 4 6 (by decide)).1 _x6 _x2 _x14 _x17 _x16 _x20
theorem c1130 (_x6 : ¬ p 0 6) (_x2 : ¬ p 0 2) (_x14 : ¬ p 2 5) (_x17 : ¬ p 3 5) (_x16 : ¬ p 3 4) (_x20 : ¬ p 4 6) : False := by
  exact (h.ban6 0 2 5 3 4 6 (by decide)).2 _x6 _x2 _x14 _x17 _x16 _x20
theorem c1134 (_x6 : ¬ p 0 6) (_x2 : ¬ p 0 2) (_x14 : ¬ p 2 5) (_x19 : ¬ p 4 5) (_x16 : ¬ p 3 4) (_x18 : ¬ p 3 6) : False := by
  exact (h.ban6 0 2 5 4 3 6 (by decide)).2 _x6 _x2 _x14 _x19 _x16 _x18
theorem c1135 (_x3 : p 0 3) (_x2 : p 0 2) (_x14 : p 2 5) (_x19 : p 4 5) (_x20 : p 4 6) (_x18 : p 3 6) : False := by
  exact (h.ban6 0 2 5 4 6 3 (by decide)).1 _x3 _x2 _x14 _x19 _x20 _x18
theorem c1136 (_x3 : ¬ p 0 3) (_x2 : ¬ p 0 2) (_x14 : ¬ p 2 5) (_x19 : ¬ p 4 5) (_x20 : ¬ p 4 6) (_x18 : ¬ p 3 6) : False := by
  exact (h.ban6 0 2 5 4 6 3 (by decide)).2 _x3 _x2 _x14 _x19 _x20 _x18
theorem c1137 (_x4 : p 0 4) (_x2 : p 0 2) (_x14 : p 2 5) (_x21 : p 5 6) (_x18 : p 3 6) (_x16 : p 3 4) : False := by
  exact (h.ban6 0 2 5 6 3 4 (by decide)).1 _x4 _x2 _x14 _x21 _x18 _x16
theorem c1138 (_x4 : ¬ p 0 4) (_x2 : ¬ p 0 2) (_x14 : ¬ p 2 5) (_x21 : ¬ p 5 6) (_x18 : ¬ p 3 6) (_x16 : ¬ p 3 4) : False := by
  exact (h.ban6 0 2 5 6 3 4 (by decide)).2 _x4 _x2 _x14 _x21 _x18 _x16
theorem c1139 (_x3 : p 0 3) (_x2 : p 0 2) (_x14 : p 2 5) (_x21 : p 5 6) (_x20 : p 4 6) (_x16 : p 3 4) : False := by
  exact (h.ban6 0 2 5 6 4 3 (by decide)).1 _x3 _x2 _x14 _x21 _x20 _x16
theorem c1141 (_x5 : p 0 5) (_x2 : p 0 2) (_x15 : p 2 6) (_x18 : p 3 6) (_x16 : p 3 4) (_x19 : p 4 5) : False := by
  exact (h.ban6 0 2 6 3 4 5 (by decide)).1 _x5 _x2 _x15 _x18 _x16 _x19
theorem c1143 (_x4 : p 0 4) (_x2 : p 0 2) (_x15 : p 2 6) (_x18 : p 3 6) (_x17 : p 3 5) (_x19 : p 4 5) : False := by
  exact (h.ban6 0 2 6 3 5 4 (by decide)).1 _x4 _x2 _x15 _x18 _x17 _x19
theorem c1144 (_x4 : ¬ p 0 4) (_x2 : ¬ p 0 2) (_x15 : ¬ p 2 6) (_x18 : ¬ p 3 6) (_x17 : ¬ p 3 5) (_x19 : ¬ p 4 5) : False := by
  exact (h.ban6 0 2 6 3 5 4 (by decide)).2 _x4 _x2 _x15 _x18 _x17 _x19
theorem c1146 (_x5 : ¬ p 0 5) (_x2 : ¬ p 0 2) (_x15 : ¬ p 2 6) (_x20 : ¬ p 4 6) (_x16 : ¬ p 3 4) (_x17 : ¬ p 3 5) : False := by
  exact (h.ban6 0 2 6 4 3 5 (by decide)).2 _x5 _x2 _x15 _x20 _x16 _x17
theorem c1147 (_x3 : p 0 3) (_x2 : p 0 2) (_x15 : p 2 6) (_x20 : p 4 6) (_x19 : p 4 5) (_x17 : p 3 5) : False := by
  exact (h.ban6 0 2 6 4 5 3 (by decide)).1 _x3 _x2 _x15 _x20 _x19 _x17
theorem c1149 (_x4 : p 0 4) (_x2 : p 0 2) (_x15 : p 2 6) (_x21 : p 5 6) (_x17 : p 3 5) (_x16 : p 3 4) : False := by
  exact (h.ban6 0 2 6 5 3 4 (by decide)).1 _x4 _x2 _x15 _x21 _x17 _x16
theorem c1150 (_x4 : ¬ p 0 4) (_x2 : ¬ p 0 2) (_x15 : ¬ p 2 6) (_x21 : ¬ p 5 6) (_x17 : ¬ p 3 5) (_x16 : ¬ p 3 4) : False := by
  exact (h.ban6 0 2 6 5 3 4 (by decide)).2 _x4 _x2 _x15 _x21 _x17 _x16
theorem c1151 (_x3 : p 0 3) (_x2 : p 0 2) (_x15 : p 2 6) (_x21 : p 5 6) (_x19 : p 4 5) (_x16 : p 3 4) : False := by
  exact (h.ban6 0 2 6 5 4 3 (by decide)).1 _x3 _x2 _x15 _x21 _x19 _x16
theorem c1152 (_x3 : ¬ p 0 3) (_x2 : ¬ p 0 2) (_x15 : ¬ p 2 6) (_x21 : ¬ p 5 6) (_x19 : ¬ p 4 5) (_x16 : ¬ p 3 4) : False := by
  exact (h.ban6 0 2 6 5 4 3 (by decide)).2 _x3 _x2 _x15 _x21 _x19 _x16
theorem c1154 (_x6 : ¬ p 0 6) (_x3 : ¬ p 0 3) (_x12 : ¬ p 2 3) (_x13 : ¬ p 2 4) (_x19 : ¬ p 4 5) (_x21 : ¬ p 5 6) : False := by
  exact (h.ban6 0 3 2 4 5 6 (by decide)).2 _x6 _x3 _x12 _x13 _x19 _x21
theorem c1156 (_x5 : ¬ p 0 5) (_x3 : ¬ p 0 3) (_x12 : ¬ p 2 3) (_x13 : ¬ p 2 4) (_x20 : ¬ p 4 6) (_x21 : ¬ p 5 6) : False := by
  exact (h.ban6 0 3 2 4 6 5 (by decide)).2 _x5 _x3 _x12 _x13 _x20 _x21
theorem c1159 (_x4 : p 0 4) (_x3 : p 0 3) (_x12 : p 2 3) (_x14 : p 2 5) (_x21 : p 5 6) (_x20 : p 4 6) : False := by
  exact (h.ban6 0 3 2 5 6 4 (by decide)).1 _x4 _x3 _x12 _x14 _x21 _x20
theorem c1162 (_x5 : ¬ p 0 5) (_x3 : ¬ p 0 3) (_x12 : ¬ p 2 3) (_x15 : ¬ p 2 6) (_x20 : ¬ p 4 6) (_x19 : ¬ p 4 5) : False := by
  exact (h.ban6 0 3 2 6 4 5 (by decide)).2 _x5 _x3 _x12 _x15 _x20 _x19
theorem c1163 (_x4 : p 0 4) (_x3 : p 0 3) (_x12 : p 2 3) (_x15 : p 2 6) (_x21 : p 5 6) (_x19 : p 4 5) : False := by
  exact (h.ban6 0 3 2 6 5 4 (by decide)).1 _x4 _x3 _x12 _x15 _x21 _x19
theorem c1164 (_x4 : ¬ p 0 4) (_x3 : ¬ p 0 3) (_x12 : ¬ p 2 3) (_x15 : ¬ p 2 6) (_x21 : ¬ p 5 6) (_x19 : ¬ p 4 5) : False := by
  exact (h.ban6 0 3 2 6 5 4 (by decide)).2 _x4 _x3 _x12 _x15 _x21 _x19
theorem c1168 (_x5 : ¬ p 0 5) (_x3 : ¬ p 0 3) (_x16 : ¬ p 3 4) (_x13 : ¬ p 2 4) (_x15 : ¬ p 2 6) (_x21 : ¬ p 5 6) : False := by
  exact (h.ban6 0 3 4 2 6 5 (by decide)).2 _x5 _x3 _x16 _x13 _x15 _x21
theorem c1169 (_x6 : p 0 6) (_x3 : p 0 3) (_x16 : p 3 4) (_x19 : p 4 5) (_x14 : p 2 5) (_x15 : p 2 6) : False := by
  exact (h.ban6 0 3 4 5 2 6 (by decide)).1 _x6 _x3 _x16 _x19 _x14 _x15
theorem c1172 (_x5 : ¬ p 0 5) (_x3 : ¬ p 0 3) (_x16 : ¬ p 3 4) (_x20 : ¬ p 4 6) (_x15 : ¬ p 2 6) (_x14 : ¬ p 2 5) : False := by
  exact (h.ban6 0 3 4 6 2 5 (by decide)).2 _x5 _x3 _x16 _x20 _x15 _x14
theorem c1174 (_x6 : ¬ p 0 6) (_x3 : ¬ p 0 3) (_x17 : ¬ p 3 5) (_x14 : ¬ p 2 5) (_x13 : ¬ p 2 4) (_x20 : ¬ p 4 6) : False := by
  exact (h.ban6 0 3 5 2 4 6 (by decide)).2 _x6 _x3 _x17 _x14 _x13 _x20
theorem c1175 (_x4 : p 0 4) (_x3 : p 0 3) (_x17 : p 3 5) (_x14 : p 2 5) (_x15 : p 2 6) (_x20 : p 4 6) : False := by
  exact (h.ban6 0 3 5 2 6 4 (by decide)).1 _x4 _x3 _x17 _x14 _x15 _x20
theorem c1176 (_x4 : ¬ p 0 4) (_x3 : ¬ p 0 3) (_x17 : ¬ p 3 5) (_x14 : ¬ p 2 5) (_x15 : ¬ p 2 6) (_x20 : ¬ p 4 6) : False := by
  exact (h.ban6 0 3 5 2 6 4 (by decide)).2 _x4 _x3 _x17 _x14 _x15 _x20
theorem c1177 (_x6 : p 0 6) (_x3 : p 0 3) (_x17 : p 3 5) (_x19 : p 4 5) (_x13 : p 2 4) (_x15 : p 2 6) : False := by
  exact (h.ban6 0 3 5 4 2 6 (by decide)).1 _x6 _x3 _x17 _x19 _x13 _x15
theorem c1179 (_x4 : p 0 4) (_x3 : p 0 3) (_x17 : p 3 5) (_x21 : p 5 6) (_x15 : p 2 6) (_x13 : p 2 4) : False := by
  exact (h.ban6 0 3 5 6 2 4 (by decide)).1 _x4 _x3 _x17 _x21 _x15 _x13
theorem c1180 (_x4 : ¬ p 0 4) (_x3 : ¬ p 0 3) (_x17 : ¬ p 3 5) (_x21 : ¬ p 5 6) (_x15 : ¬ p 2 6) (_x13 : ¬ p 2 4) : False := by
  exact (h.ban6 0 3 5 6 2 4 (by decide)).2 _x4 _x3 _x17 _x21 _x15 _x13
theorem c1181 (_x5 : p 0 5) (_x3 : p 0 3) (_x18 : p 3 6) (_x15 : p 2 6) (_x13 : p 2 4) (_x19 : p 4 5) : False := by
  exact (h.ban6 0 3 6 2 4 5 (by decide)).1 _x5 _x3 _x18 _x15 _x13 _x19
theorem c1183 (_x4 : p 0 4) (_x3 : p 0 3) (_x18 : p 3 6) (_x15 : p 2 6) (_x14 : p 2 5) (_x19 : p 4 5) : False := by
  exact (h.ban6 0 3 6 2 5 4 (by decide)).1 _x4 _x3 _x18 _x15 _x14 _x19
theorem c1185 (_x5 : p 0 5) (_x3 : p 0 3) (_x18 : p 3 6) (_x20 : p 4 6) (_x13 : p 2 4) (_x14 : p 2 5) : False := by
  exact (h.ban6 0 3 6 4 2 5 (by decide)).1 _x5 _x3 _x18 _x20 _x13 _x14
theorem c1186 (_x5 : ¬ p 0 5) (_x3 : ¬ p 0 3) (_x18 : ¬ p 3 6) (_x20 : ¬ p 4 6) (_x13 : ¬ p 2 4) (_x14 : ¬ p 2 5) : False := by
  exact (h.ban6 0 3 6 4 2 5 (by decide)).2 _x5 _x3 _x18 _x20 _x13 _x14
theorem c1188 (_x4 : ¬ p 0 4) (_x3 : ¬ p 0 3) (_x18 : ¬ p 3 6) (_x21 : ¬ p 5 6) (_x14 : ¬ p 2 5) (_x13 : ¬ p 2 4) : False := by
  exact (h.ban6 0 3 6 5 2 4 (by decide)).2 _x4 _x3 _x18 _x21 _x14 _x13
theorem c1190 (_x6 : ¬ p 0 6) (_x4 : ¬ p 0 4) (_x13 : ¬ p 2 4) (_x12 : ¬ p 2 3) (_x17 : ¬ p 3 5) (_x21 : ¬ p 5 6) : False := by
  exact (h.ban6 0 4 2 3 5 6 (by decide)).2 _x6 _x4 _x13 _x12 _x17 _x21
theorem c1191 (_x5 : p 0 5) (_x4 : p 0 4) (_x13 : p 2 4) (_x12 : p 2 3) (_x18 : p 3 6) (_x21 : p 5 6) : False := by
  exact (h.ban6 0 4 2 3 6 5 (by decide)).1 _x5 _x4 _x13 _x12 _x18 _x21
theorem c1192 (_x5 : ¬ p 0 5) (_x4 : ¬ p 0 4) (_x13 : ¬ p 2 4) (_x12 : ¬ p 2 3) (_x18 : ¬ p 3 6) (_x21 : ¬ p 5 6) : False := by
  exact (h.ban6 0 4 2 3 6 5 (by decide)).2 _x5 _x4 _x13 _x12 _x18 _x21
theorem c1195 (_x5 : p 0 5) (_x4 : p 0 4) (_x13 : p 2 4) (_x15 : p 2 6) (_x18 : p 3 6) (_x17 : p 3 5) : False := by
  exact (h.ban6 0 4 2 6 3 5 (by decide)).1 _x5 _x4 _x13 _x15 _x18 _x17
theorem c1196 (_x5 : ¬ p 0 5) (_x4 : ¬ p 0 4) (_x13 : ¬ p 2 4) (_x15 : ¬ p 2 6) (_x18 : ¬ p 3 6) (_x17 : ¬ p 3 5) : False := by
  exact (h.ban6 0 4 2 6 3 5 (by decide)).2 _x5 _x4 _x13 _x15 _x18 _x17
theorem c1197 (_x6 : p 0 6) (_x4 : p 0 4) (_x16 : p 3 4) (_x12 : p 2 3) (_x14 : p 2 5) (_x21 : p 5 6) : False := by
  exact (h.ban6 0 4 3 2 5 6 (by decide)).1 _x6 _x4 _x16 _x12 _x14 _x21
theorem c1198 (_x6 : ¬ p 0 6) (_x4 : ¬ p 0 4) (_x16 : ¬ p 3 4) (_x12 : ¬ p 2 3) (_x14 : ¬ p 2 5) (_x21 : ¬ p 5 6) : False := by
  exact (h.ban6 0 4 3 2 5 6 (by decide)).2 _x6 _x4 _x16 _x12 _x14 _x21
theorem c1199 (_x5 : p 0 5) (_x4 : p 0 4) (_x16 : p 3 4) (_x12 : p 2 3) (_x15 : p 2 6) (_x21 : p 5 6) : False := by
  exact (h.ban6 0 4 3 2 6 5 (by decide)).1 _x5 _x4 _x16 _x12 _x15 _x21
theorem c1201 (_x6 : p 0 6) (_x4 : p 0 4) (_x16 : p 3 4) (_x17 : p 3 5) (_x14 : p 2 5) (_x15 : p 2 6) : False := by
  exact (h.ban6 0 4 3 5 2 6 (by decide)).1 _x6 _x4 _x16 _x17 _x14 _x15
theorem c1202 (_x6 : ¬ p 0 6) (_x4 : ¬ p 0 4) (_x16 : ¬ p 3 4) (_x17 : ¬ p 3 5) (_x14 : ¬ p 2 5) (_x15 : ¬ p 2 6) : False := by
  exact (h.ban6 0 4 3 5 2 6 (by decide)).2 _x6 _x4 _x16 _x17 _x14 _x15
theorem c1203 (_x5 : p 0 5) (_x4 : p 0 4) (_x16 : p 3 4) (_x18 : p 3 6) (_x15 : p 2 6) (_x14 : p 2 5) : False := by
  exact (h.ban6 0 4 3 6 2 5 (by decide)).1 _x5 _x4 _x16 _x18 _x15 _x14
theorem c1204 (_x5 : ¬ p 0 5) (_x4 : ¬ p 0 4) (_x16 : ¬ p 3 4) (_x18 : ¬ p 3 6) (_x15 : ¬ p 2 6) (_x14 : ¬ p 2 5) : False := by
  exact (h.ban6 0 4 3 6 2 5 (by decide)).2 _x5 _x4 _x16 _x18 _x15 _x14
theorem c1206 (_x6 : ¬ p 0 6) (_x4 : ¬ p 0 4) (_x19 : ¬ p 4 5) (_x14 : ¬ p 2 5) (_x12 : ¬ p 2 3) (_x18 : ¬ p 3 6) : False := by
  exact (h.ban6 0 4 5 2 3 6 (by decide)).2 _x6 _x4 _x19 _x14 _x12 _x18
theorem c1210 (_x5 : ¬ p 0 5) (_x4 : ¬ p 0 4) (_x20 : ¬ p 4 6) (_x15 : ¬ p 2 6) (_x12 : ¬ p 2 3) (_x17 : ¬ p 3 5) : False := by
  exact (h.ban6 0 4 6 2 3 5 (by decide)).2 _x5 _x4 _x20 _x15 _x12 _x17
theorem c1212 (_x5 : ¬ p 0 5) (_x4 : ¬ p 0 4) (_x20 : ¬ p 4 6) (_x18 : ¬ p 3 6) (_x12 : ¬ p 2 3) (_x14 : ¬ p 2 5) : False := by
  exact (h.ban6 0 4 6 3 2 5 (by decide)).2 _x5 _x4 _x20 _x18 _x12 _x14
theorem c1213 (_x6 : p 0 6) (_x5 : p 0 5) (_x14 : p 2 5) (_x12 : p 2 3) (_x16 : p 3 4) (_x20 : p 4 6) : False := by
  exact (h.ban6 0 5 2 3 4 6 (by decide)).1 _x6 _x5 _x14 _x12 _x16 _x20
theorem c1218 (_x6 : ¬ p 0 6) (_x5 : ¬ p 0 5) (_x17 : ¬ p 3 5) (_x12 : ¬ p 2 3) (_x13 : ¬ p 2 4) (_x20 : ¬ p 4 6) : False := by
  exact (h.ban6 0 5 3 2 4 6 (by decide)).2 _x6 _x5 _x17 _x12 _x13 _x20
theorem c1219 (_x6 : p 0 6) (_x5 : p 0 5) (_x17 : p 3 5) (_x16 : p 3 4) (_x13 : p 2 4) (_x15 : p 2 6) : False := by
  exact (h.ban6 0 5 3 4 2 6 (by decide)).1 _x6 _x5 _x17 _x16 _x13 _x15
theorem c1222 (_x6 : ¬ p 0 6) (_x5 : ¬ p 0 5) (_x19 : ¬ p 4 5) (_x13 : ¬ p 2 4) (_x12 : ¬ p 2 3) (_x18 : ¬ p 3 6) : False := by
  exact (h.ban6 0 5 4 2 3 6 (by decide)).2 _x6 _x5 _x19 _x13 _x12 _x18
theorem c1225 (_x11 : p 1 6) (_x7 : p 1 2) (_x12 : p 2 3) (_x16 : p 3 4) (_x19 : p 4 5) (_x21 : p 5 6) : False := by
  exact (h.ban6 1 2 3 4 5 6 (by decide)).1 _x11 _x7 _x12 _x16 _x19 _x21
theorem c1227 (_x10 : p 1 5) (_x7 : p 1 2) (_x12 : p 2 3) (_x16 : p 3 4) (_x20 : p 4 6) (_x21 : p 5 6) : False := by
  exact (h.ban6 1 2 3 4 6 5 (by decide)).1 _x10 _x7 _x12 _x16 _x20 _x21
theorem c1229 (_x11 : p 1 6) (_x7 : p 1 2) (_x12 : p 2 3) (_x17 : p 3 5) (_x19 : p 4 5) (_x20 : p 4 6) : False := by
  exact (h.ban6 1 2 3 5 4 6 (by decide)).1 _x11 _x7 _x12 _x17 _x19 _x20
theorem c1230 (_x11 : ¬ p 1 6) (_x7 : ¬ p 1 2) (_x12 : ¬ p 2 3) (_x17 : ¬ p 3 5) (_x19 : ¬ p 4 5) (_x20 : ¬ p 4 6) : False := by
  exact (h.ban6 1 2 3 5 4 6 (by decide)).2 _x11 _x7 _x12 _x17 _x19 _x20
theorem c1231 (_x9 : p 1 4) (_x7 : p 1 2) (_x12 : p 2 3) (_x17 : p 3 5) (_x21 : p 5 6) (_x20 : p 4 6) : False := by
  exact (h.ban6 1 2 3 5 6 4 (by decide)).1 _x9 _x7 _x12 _x17 _x21 _x20
theorem c1232 (_x9 : ¬ p 1 4) (_x7 : ¬ p 1 2) (_x12 : ¬ p 2 3) (_x17 : ¬ p 3 5) (_x21 : ¬ p 5 6) (_x20 : ¬ p 4 6) : False := by
  exact (h.ban6 1 2 3 5 6 4 (by decide)).2 _x9 _x7 _x12 _x17 _x21 _x20
theorem c1233 (_x10 : p 1 5) (_x7 : p 1 2) (_x12 : p 2 3) (_x18 : p 3 6) (_x20 : p 4 6) (_x19 : p 4 5) : False := by
  exact (h.ban6 1 2 3 6 4 5 (by decide)).1 _x10 _x7 _x12 _x18 _x20 _x19
theorem c1236 (_x9 : ¬ p 1 4) (_x7 : ¬ p 1 2) (_x12 : ¬ p 2 3) (_x18 : ¬ p 3 6) (_x21 : ¬ p 5 6) (_x19 : ¬ p 4 5) : False := by
  exact (h.ban6 1 2 3 6 5 4 (by decide)).2 _x9 _x7 _x12 _x18 _x21 _x19
theorem c1237 (_x11 : p 1 6) (_x7 : p 1 2) (_x13 : p 2 4) (_x16 : p 3 4) (_x17 : p 3 5) (_x21 : p 5 6) : False := by
  exact (h.ban6 1 2 4 3 5 6 (by decide)).1 _x11 _x7 _x13 _x16 _x17 _x21
theorem c1238 (_x11 : ¬ p 1 6) (_x7 : ¬ p 1 2) (_x13 : ¬ p 2 4) (_x16 : ¬ p 3 4) (_x17 : ¬ p 3 5) (_x21 : ¬ p 5 6) : False := by
  exact (h.ban6 1 2 4 3 5 6 (by decide)).2 _x11 _x7 _x13 _x16 _x17 _x21
theorem c1240 (_x10 : ¬ p 1 5) (_x7 : ¬ p 1 2) (_x13 : ¬ p 2 4) (_x16 : ¬ p 3 4) (_x18 : ¬ p 3 6) (_x21 : ¬ p 5 6) : False := by
  exact (h.ban6 1 2 4 3 6 5 (by decide)).2 _x10 _x7 _x13 _x16 _x18 _x21
theorem c1241 (_x11 : p 1 6) (_x7 : p 1 2) (_x13 : p 2 4) (_x19 : p 4 5) (_x17 : p 3 5) (_x18 : p 3 6) : False := by
  exact (h.ban6 1 2 4 5 3 6 (by decide)).1 _x11 _x7 _x13 _x19 _x17 _x18
theorem c1244 (_x8 : ¬ p 1 3) (_x7 : ¬ p 1 2) (_x13 : ¬ p 2 4) (_x19 : ¬ p 4 5) (_x21 : ¬ p 5 6) (_x18 : ¬ p 3 6) : False := by
  exact (h.ban6 1 2 4 5 6 3 (by decide)).2 _x8 _x7 _x13 _x19 _x21 _x18
theorem c1246 (_x10 : ¬ p 1 5) (_x7 : ¬ p 1 2) (_x13 : ¬ p 2 4) (_x20 : ¬ p 4 6) (_x18 : ¬ p 3 6) (_x17 : ¬ p 3 5) : False := by
  exact (h.ban6 1 2 4 6 3 5 (by decide)).2 _x10 _x7 _x13 _x20 _x18 _x17
theorem c1248 (_x8 : ¬ p 1 3) (_x7 : ¬ p 1 2) (_x13 : ¬ p 2 4) (_x20 : ¬ p 4 6) (_x21 : ¬ p 5 6) (_x17 : ¬ p 3 5) : False := by
  exact (h.ban6 1 2 4 6 5 3 (by decide)).2 _x8 _x7 _x13 _x20 _x21 _x17
theorem c1249 (_x11 : p 1 6) (_x7 : p 1 2) (_x14 : p 2 5) (_x17 : p 3 5) (_x16 : p 3 4) (_x20 : p 4 6) : False := by
  exact (h.ban6 1 2 5 3 4 6 (by decide)).1 _x11 _x7 _x14 _x17 _x16 _x20
theorem c1251 (_x9 : p 1 4) (_x7 : p 1 2) (_x14 : p 2 5) (_x17 : p 3 5) (_x18 : p 3 6) (_x20 : p 4 6) : False := by
  exact (h.ban6 1 2 5 3 6 4 (by decide)).1 _x9 _x7 _x14 _x17 _x18 _x20
theorem c1252 (_x9 : ¬ p 1 4) (_x7 : ¬ p 1 2) (_x14 : ¬ p 2 5) (_x17 : ¬ p 3 5) (_x18 : ¬ p 3 6) (_x20 : ¬ p 4 6) : False := by
  exact (h.ban6 1 2 5 3 6 4 (by decide)).2 _x9 _x7 _x14 _x17 _x18 _x20
theorem c1255 (_x8 : p 1 3) (_x7 : p 1 2) (_x14 : p 2 5) (_x19 : p 4 5) (_x20 : p 4 6) (_x18 : p 3 6) : False := by
  exact (h.ban6 1 2 5 4 6 3 (by decide)).1 _x8 _x7 _x14 _x19 _x20 _x18
theorem c1257 (_x9 : p 1 4) (_x7 : p 1 2) (_x14 : p 2 5) (_x21 : p 5 6) (_x18 : p 3 6) (_x16 : p 3 4) : False := by
  exact (h.ban6 1 2 5 6 3 4 (by decide)).1 _x9 _x7 _x14 _x21 _x18 _x16
theorem c1258 (_x9 : ¬ p 1 4) (_x7 : ¬ p 1 2) (_x14 : ¬ p 2 5) (_x21 : ¬ p 5 6) (_x18 : ¬ p 3 6) (_x16 : ¬ p 3 4) : False := by
  exact (h.ban6 1 2 5 6 3 4 (by decide)).2 _x9 _x7 _x14 _x21 _x18 _x16
theorem c1259 (_x8 : p 1 3) (_x7 : p 1 2) (_x14 : p 2 5) (_x21 : p 5 6) (_x20 : p 4 6) (_x16 : p 3 4) : False := by
  exact (h.ban6 1 2 5 6 4 3 (by decide)).1 _x8 _x7 _x14 _x21 _x20 _x16
theorem c1260 (_x8 : ¬ p 1 3) (_x7 : ¬ p 1 2) (_x14 : ¬ p 2 5) (_x21 : ¬ p 5 6) (_x20 : ¬ p 4 6) (_x16 : ¬ p 3 4) : False := by
  exact (h.ban6 1 2 5 6 4 3 (by decide)).2 _x8 _x7 _x14 _x21 _x20 _x16
theorem c1261 (_x10 : p 1 5) (_x7 : p 1 2) (_x15 : p 2 6) (_x18 : p 3 6) (_x16 : p 3 4) (_x19 : p 4 5) : False := by
  exact (h.ban6 1 2 6 3 4 5 (by decide)).1 _x10 _x7 _x15 _x18 _x16 _x19
theorem c1265 (_x10 : p 1 5) (_x7 : p 1 2) (_x15 : p 2 6) (_x20 : p 4 6) (_x16 : p 3 4) (_x17 : p 3 5) : False := by
  exact (h.ban6 1 2 6 4 3 5 (by decide)).1 _x10 _x7 _x15 _x20 _x16 _x17
theorem c1266 (_x10 : ¬ p 1 5) (_x7 : ¬ p 1 2) (_x15 : ¬ p 2 6) (_x20 : ¬ p 4 6) (_x16 : ¬ p 3 4) (_x17 : ¬ p 3 5) : False := by
  exact (h.ban6 1 2 6 4 3 5 (by decide)).2 _x10 _x7 _x15 _x20 _x16 _x17
theorem c1267 (_x8 : p 1 3) (_x7 : p 1 2) (_x15 : p 2 6) (_x20 : p 4 6) (_x19 : p 4 5) (_x17 : p 3 5) : False := by
  exact (h.ban6 1 2 6 4 5 3 (by decide)).1 _x8 _x7 _x15 _x20 _x19 _x17
theorem c1268 (_x8 : ¬ p 1 3) (_x7 : ¬ p 1 2) (_x15 : ¬ p 2 6) (_x20 : ¬ p 4 6) (_x19 : ¬ p 4 5) (_x17 : ¬ p 3 5) : False := by
  exact (h.ban6 1 2 6 4 5 3 (by decide)).2 _x8 _x7 _x15 _x20 _x19 _x17
theorem c1270 (_x9 : ¬ p 1 4) (_x7 : ¬ p 1 2) (_x15 : ¬ p 2 6) (_x21 : ¬ p 5 6) (_x17 : ¬ p 3 5) (_x16 : ¬ p 3 4) : False := by
  exact (h.ban6 1 2 6 5 3 4 (by decide)).2 _x9 _x7 _x15 _x21 _x17 _x16
theorem c1271 (_x8 : p 1 3) (_x7 : p 1 2) (_x15 : p 2 6) (_x21 : p 5 6) (_x19 : p 4 5) (_x16 : p 3 4) : False := by
  exact (h.ban6 1 2 6 5 4 3 (by decide)).1 _x8 _x7 _x15 _x21 _x19 _x16
theorem c1272 (_x8 : ¬ p 1 3) (_x7 : ¬ p 1 2) (_x15 : ¬ p 2 6) (_x21 : ¬ p 5 6) (_x19 : ¬ p 4 5) (_x16 : ¬ p 3 4) : False := by
  exact (h.ban6 1 2 6 5 4 3 (by decide)).2 _x8 _x7 _x15 _x21 _x19 _x16
theorem c1273 (_x11 : p 1 6) (_x8 : p 1 3) (_x12 : p 2 3) (_x13 : p 2 4) (_x19 : p 4 5) (_x21 : p 5 6) : False := by
  exact (h.ban6 1 3 2 4 5 6 (by decide)).1 _x11 _x8 _x12 _x13 _x19 _x21
theorem c1274 (_x11 : ¬ p 1 6) (_x8 : ¬ p 1 3) (_x12 : ¬ p 2 3) (_x13 : ¬ p 2 4) (_x19 : ¬ p 4 5) (_x21 : ¬ p 5 6) : False := by
  exact (h.ban6 1 3 2 4 5 6 (by decide)).2 _x11 _x8 _x12 _x13 _x19 _x21
theorem c1276 (_x10 : ¬ p 1 5) (_x8 : ¬ p 1 3) (_x12 : ¬ p 2 3) (_x13 : ¬ p 2 4) (_x20 : ¬ p 4 6) (_x21 : ¬ p 5 6) : False := by
  exact (h.ban6 1 3 2 4 6 5 (by decide)).2 _x10 _x8 _x12 _x13 _x20 _x21
theorem c1277 (_x11 : p 1 6) (_x8 : p 1 3) (_x12 : p 2 3) (_x14 : p 2 5) (_x19 : p 4 5) (_x20 : p 4 6) : False := by
  exact (h.ban6 1 3 2 5 4 6 (by decide)).1 _x11 _x8 _x12 _x14 _x19 _x20
theorem c1280 (_x9 : ¬ p 1 4) (_x8 : ¬ p 1 3) (_x12 : ¬ p 2 3) (_x14 : ¬ p 2 5) (_x21 : ¬ p 5 6) (_x20 : ¬ p 4 6) : False := by
  exact (h.ban6 1 3 2 5 6 4 (by decide)).2 _x9 _x8 _x12 _x14 _x21 _x20
theorem c1281 (_x10 : p 1 5) (_x8 : p 1 3) (_x12 : p 2 3) (_x15 : p 2 6) (_x20 : p 4 6) (_x19 : p 4 5) : False := by
  exact (h.ban6 1 3 2 6 4 5 (by decide)).1 _x10 _x8 _x12 _x15 _x20 _x19
theorem c1282 (_x10 : ¬ p 1 5) (_x8 : ¬ p 1 3) (_x12 : ¬ p 2 3) (_x15 : ¬ p 2 6) (_x20 : ¬ p 4 6) (_x19 : ¬ p 4 5) : False := by
  exact (h.ban6 1 3 2 6 4 5 (by decide)).2 _x10 _x8 _x12 _x15 _x20 _x19
theorem c1283 (_x9 : p 1 4) (_x8 : p 1 3) (_x12 : p 2 3) (_x15 : p 2 6) (_x21 : p 5 6) (_x19 : p 4 5) : False := by
  exact (h.ban6 1 3 2 6 5 4 (by decide)).1 _x9 _x8 _x12 _x15 _x21 _x19
theorem c1287 (_x10 : p 1 5) (_x8 : p 1 3) (_x16 : p 3 4) (_x13 : p 2 4) (_x15 : p 2 6) (_x21 : p 5 6) : False := by
  exact (h.ban6 1 3 4 2 6 5 (by decide)).1 _x10 _x8 _x16 _x13 _x15 _x21
theorem c1289 (_x11 : p 1 6) (_x8 : p 1 3) (_x16 : p 3 4) (_x19 : p 4 5) (_x14 : p 2 5) (_x15 : p 2 6) : False := by
  exact (h.ban6 1 3 4 5 2 6 (by decide)).1 _x11 _x8 _x16 _x19 _x14 _x15
theorem c1292 (_x10 : ¬ p 1 5) (_x8 : ¬ p 1 3) (_x16 : ¬ p 3 4) (_x20 : ¬ p 4 6) (_x15 : ¬ p 2 6) (_x14 : ¬ p 2 5) : False := by
  exact (h.ban6 1 3 4 6 2 5 (by decide)).2 _x10 _x8 _x16 _x20 _x15 _x14
theorem c1293 (_x11 : p 1 6) (_x8 : p 1 3) (_x17 : p 3 5) (_x14 : p 2 5) (_x13 : p 2 4) (_x20 : p 4 6) : False := by
  exact (h.ban6 1 3 5 2 4 6 (by decide)).1 _x11 _x8 _x17 _x14 _x13 _x20
theorem c1295 (_x9 : p 1 4) (_x8 : p 1 3) (_x17 : p 3 5) (_x14 : p 2 5) (_x15 : p 2 6) (_x20 : p 4 6) : False := by
  exact (h.ban6 1 3 5 2 6 4 (by decide)).1 _x9 _x8 _x17 _x14 _x15 _x20
theorem c1296 (_x9 : ¬ p 1 4) (_x8 : ¬ p 1 3) (_x17 : ¬ p 3 5) (_x14 : ¬ p 2 5) (_x15 : ¬ p 2 6) (_x20 : ¬ p 4 6) : False := by
  exact (h.ban6 1 3 5 2 6 4 (by decide)).2 _x9 _x8 _x17 _x14 _x15 _x20
theorem c1298 (_x11 : ¬ p 1 6) (_x8 : ¬ p 1 3) (_x17 : ¬ p 3 5) (_x19 : ¬ p 4 5) (_x13 : ¬ p 2 4) (_x15 : ¬ p 2 6) : False := by
  exact (h.ban6 1 3 5 4 2 6 (by decide)).2 _x11 _x8 _x17 _x19 _x13 _x15
theorem c1299 (_x9 : p 1 4) (_x8 : p 1 3) (_x17 : p 3 5) (_x21 : p 5 6) (_x15 : p 2 6) (_x13 : p 2 4) : False := by
  exact (h.ban6 1 3 5 6 2 4 (by decide)).1 _x9 _x8 _x17 _x21 _x15 _x13
theorem c1300 (_x9 : ¬ p 1 4) (_x8 : ¬ p 1 3) (_x17 : ¬ p 3 5) (_x21 : ¬ p 5 6) (_x15 : ¬ p 2 6) (_x13 : ¬ p 2 4) : False := by
  exact (h.ban6 1 3 5 6 2 4 (by decide)).2 _x9 _x8 _x17 _x21 _x15 _x13
theorem c1301 (_x10 : p 1 5) (_x8 : p 1 3) (_x18 : p 3 6) (_x15 : p 2 6) (_x13 : p 2 4) (_x19 : p 4 5) : False := by
  exact (h.ban6 1 3 6 2 4 5 (by decide)).1 _x10 _x8 _x18 _x15 _x13 _x19
theorem c1304 (_x9 : ¬ p 1 4) (_x8 : ¬ p 1 3) (_x18 : ¬ p 3 6) (_x15 : ¬ p 2 6) (_x14 : ¬ p 2 5) (_x19 : ¬ p 4 5) : False := by
  exact (h.ban6 1 3 6 2 5 4 (by decide)).2 _x9 _x8 _x18 _x15 _x14 _x19
theorem c1313 (_x11 : p 1 6) (_x9 : p 1 4) (_x13 : p 2 4) (_x14 : p 2 5) (_x17 : p 3 5) (_x18 : p 3 6) : False := by
  exact (h.ban6 1 4 2 5 3 6 (by decide)).1 _x11 _x9 _x13 _x14 _x17 _x18
theorem c1315 (_x10 : p 1 5) (_x9 : p 1 4) (_x13 : p 2 4) (_x15 : p 2 6) (_x18 : p 3 6) (_x17 : p 3 5) : False := by
  exact (h.ban6 1 4 2 6 3 5 (by decide)).1 _x10 _x9 _x13 _x15 _x18 _x17
theorem c1316 (_x10 : ¬ p 1 5) (_x9 : ¬ p 1 4) (_x13 : ¬ p 2 4) (_x15 : ¬ p 2 6) (_x18 : ¬ p 3 6) (_x17 : ¬ p 3 5) : False := by
  exact (h.ban6 1 4 2 6 3 5 (by decide)).2 _x10 _x9 _x13 _x15 _x18 _x17
theorem c1317 (_x11 : p 1 6) (_x9 : p 1 4) (_x16 : p 3 4) (_x12 : p 2 3) (_x14 : p 2 5) (_x21 : p 5 6) : False := by
  exact (h.ban6 1 4 3 2 5 6 (by decide)).1 _x11 _x9 _x16 _x12 _x14 _x21
theorem c1322 (_x11 : ¬ p 1 6) (_x9 : ¬ p 1 4) (_x16 : ¬ p 3 4) (_x17 : ¬ p 3 5) (_x14 : ¬ p 2 5) (_x15 : ¬ p 2 6) : False := by
  exact (h.ban6 1 4 3 5 2 6 (by decide)).2 _x11 _x9 _x16 _x17 _x14 _x15
theorem c1327 (_x11 : p 1 6) (_x9 : p 1 4) (_x19 : p 4 5) (_x17 : p 3 5) (_x12 : p 2 3) (_x15 : p 2 6) : False := by
  exact (h.ban6 1 4 5 3 2 6 (by decide)).1 _x11 _x9 _x19 _x17 _x12 _x15
theorem c1329 (_x10 : p 1 5) (_x9 : p 1 4) (_x20 : p 4 6) (_x15 : p 2 6) (_x12 : p 2 3) (_x17 : p 3 5) : False := by
  exact (h.ban6 1 4 6 2 3 5 (by decide)).1 _x10 _x9 _x20 _x15 _x12 _x17
theorem c1330 (_x10 : ¬ p 1 5) (_x9 : ¬ p 1 4) (_x20 : ¬ p 4 6) (_x15 : ¬ p 2 6) (_x12 : ¬ p 2 3) (_x17 : ¬ p 3 5) : False := by
  exact (h.ban6 1 4 6 2 3 5 (by decide)).2 _x10 _x9 _x20 _x15 _x12 _x17
theorem c1331 (_x10 : p 1 5) (_x9 : p 1 4) (_x20 : p 4 6) (_x18 : p 3 6) (_x12 : p 2 3) (_x14 : p 2 5) : False := by
  exact (h.ban6 1 4 6 3 2 5 (by decide)).1 _x10 _x9 _x20 _x18 _x12 _x14
theorem c1334 (_x11 : ¬ p 1 6) (_x10 : ¬ p 1 5) (_x14 : ¬ p 2 5) (_x12 : ¬ p 2 3) (_x16 : ¬ p 3 4) (_x20 : ¬ p 4 6) : False := by
  exact (h.ban6 1 5 2 3 4 6 (by decide)).2 _x11 _x10 _x14 _x12 _x16 _x20
theorem c1337 (_x11 : p 1 6) (_x10 : p 1 5) (_x17 : p 3 5) (_x12 : p 2 3) (_x13 : p 2 4) (_x20 : p 4 6) : False := by
  exact (h.ban6 1 5 3 2 4 6 (by decide)).1 _x11 _x10 _x17 _x12 _x13 _x20
theorem c1339 (_x11 : p 1 6) (_x10 : p 1 5) (_x17 : p 3 5) (_x16 : p 3 4) (_x13 : p 2 4) (_x15 : p 2 6) : False := by
  exact (h.ban6 1 5 3 4 2 6 (by decide)).1 _x11 _x10 _x17 _x16 _x13 _x15
theorem c1341 (_x11 : p 1 6) (_x10 : p 1 5) (_x19 : p 4 5) (_x13 : p 2 4) (_x12 : p 2 3) (_x18 : p 3 6) : False := by
  exact (h.ban6 1 5 4 2 3 6 (by decide)).1 _x11 _x10 _x19 _x13 _x12 _x18
end A5.SevenCirc
