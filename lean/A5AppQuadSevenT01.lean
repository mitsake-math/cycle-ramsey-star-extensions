import A5AppQuadSevenT00
namespace A5.App.FQuadSeven
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t2026 (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r12:R 2 4) (r15:R 3 4) (b0:B 0 1) (b1:B 0 2) (b2:B 0 3) (b3:B 0 4) (b9:B 1 5) : False:=by
  have r13:R 2 5:=(h.co 2 5 (by decide)).resolve_right (fun b13 => f1x8707 h b0 b1 b9 b13)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x565488 h r4 r5 r6 r7 r13 r15 r19)
  have b10:B 1 6:=(h.co 1 6 (by decide)).resolve_left (fun r10 => f0x46256 h r4 r5 r7 r10 r12 r13 r15)
  exact f1x525321 h b0 b3 b10 b19
theorem t2025 (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r9:R 1 5) (r12:R 2 4) (r15:R 3 4) (b0:B 0 1) (b1:B 0 2) (b2:B 0 3) (b3:B 0 4) : False:=by
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x168560 h r4 r5 r6 r9 r12 r15 r17)
  have b14:B 2 6:=(h.co 2 6 (by decide)).resolve_left (fun r14 => f0x53936 h r4 r5 r7 r9 r12 r14 r15)
  exact f1x147462 h b1 b2 b14 b17
theorem t2024 (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r12:R 2 4) (r15:R 3 4) (b0:B 0 1) (b1:B 0 2) (b2:B 0 3) (b3:B 0 4) : False:=by
  rcases h.co 1 5 (by decide) with r9|b9
  · exact t2025 h r4 r5 r6 r7 r9 r12 r15 b0 b1 b2 b3
  · exact t2026 h r4 r5 r6 r7 r12 r15 b0 b1 b2 b3 b9
theorem t2023 (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r15:R 3 4) (b0:B 0 1) (b1:B 0 2) (b2:B 0 3) (b3:B 0 4) : False:=by
  rcases h.co 2 4 (by decide) with r12|b12
  · exact t2024 h r4 r5 r6 r7 r12 r15 b0 b1 b2 b3
  · exact t2027 h r4 r5 r6 r7 r15 b0 b1 b2 b3 b12
theorem t2022 (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r15:R 3 4) (b0:B 0 1) (b1:B 0 2) (b2:B 0 3) (b3:B 0 4) : False:=by
  rcases h.co 1 3 (by decide) with r7|b7
  · exact t2023 h r4 r5 r6 r7 r15 b0 b1 b2 b3
  · exact t2030 h r4 r5 r6 r15 b0 b1 b2 b3 b7
theorem t2021 (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (b0:B 0 1) (b1:B 0 2) (b2:B 0 3) (b3:B 0 4) : False:=by
  rcases h.co 3 4 (by decide) with r15|b15
  · exact t2022 h r4 r5 r6 r15 b0 b1 b2 b3
  · exact t2033 h r4 r5 r6 b0 b1 b2 b3 b15
theorem t2020 (b0:B 0 1) (b1:B 0 2) (b2:B 0 3) (b3:B 0 4) : False:=by
  have r5:R 0 6:=(h.co 0 6 (by decide)).resolve_right (fun b5 => f1x47 h b0 b1 b2 b3 b5)
  have r4:R 0 5:=(h.co 0 5 (by decide)).resolve_right (fun b4 => f1x31 h b0 b1 b2 b3 b4)
  rcases h.co 1 2 (by decide) with r6|b6
  · exact t2021 h r4 r5 r6 b0 b1 b2 b3
  · exact t2036 h r4 r5 b0 b1 b2 b3 b6
theorem t2019 (r3:R 0 4) (r5:R 0 6) (r7:R 1 3) (r9:R 1 5) (r11:R 2 3) (r13:R 2 5) (b0:B 0 1) (b1:B 0 2) (b2:B 0 3) (b4:B 0 5) (b6:B 1 2) (b8:B 1 4) : False:=by
  have r12:R 2 4:=(h.co 2 4 (by decide)).resolve_right (fun b12 => f1x4355 h b0 b1 b8 b12)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1055400 h r3 r5 r7 r9 r11 r12 r20)
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x144040 h r3 r5 r7 r9 r12 r13 r17)
  exact f1x1179668 h b2 b4 b17 b20
theorem t2018 (r3:R 0 4) (r5:R 0 6) (r7:R 1 3) (r8:R 1 4) (r9:R 1 5) (r11:R 2 3) (r13:R 2 5) (b0:B 0 1) (b1:B 0 2) (b2:B 0 3) (b4:B 0 5) (b6:B 1 2) : False:=by
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1059240 h r3 r5 r7 r8 r11 r13 r20)
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x142120 h r3 r5 r8 r9 r11 r13 r17)
  exact f1x1179668 h b2 b4 b17 b20
theorem t2017 (r3:R 0 4) (r5:R 0 6) (b0:B 0 1) (b1:B 0 2) (b2:B 0 3) (b4:B 0 5) (b6:B 1 2) : False:=by
  have r11:R 2 3:=(h.co 2 3 (by decide)).resolve_right (fun b11 => f1x2117 h b0 b2 b6 b11)
  have r7:R 1 3:=(h.co 1 3 (by decide)).resolve_right (fun b7 => f1x198 h b1 b2 b6 b7)
  have r13:R 2 5:=(h.co 2 5 (by decide)).resolve_right (fun b13 => f1x8273 h b0 b4 b6 b13)
  have r9:R 1 5:=(h.co 1 5 (by decide)).resolve_right (fun b9 => f1x594 h b1 b4 b6 b9)
  rcases h.co 1 4 (by decide) with r8|b8
  · exact t2018 h r3 r5 r7 r8 r9 r11 r13 b0 b1 b2 b4 b6
  · exact t2019 h r3 r5 r7 r9 r11 r13 b0 b1 b2 b4 b6 b8
theorem t2016 (r3:R 0 4) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r9:R 1 5) (r11:R 2 3) (r13:R 2 5) (b0:B 0 1) (b1:B 0 2) (b2:B 0 3) (b4:B 0 5) (b15:B 3 4) (b16:B 3 5) : False:=by
  have r8:R 1 4:=(h.co 1 4 (by decide)).resolve_right (fun b8 => f1x33029 h b0 b2 b8 b15)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1059240 h r3 r5 r7 r8 r11 r13 r20)
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x142120 h r3 r5 r8 r9 r11 r13 r17)
  exact f1x1179668 h b2 b4 b17 b20
theorem t2015 (r3:R 0 4) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r9:R 1 5) (r11:R 2 3) (r13:R 2 5) (r15:R 3 4) (b0:B 0 1) (b1:B 0 2) (b2:B 0 3) (b4:B 0 5) (b16:B 3 5) : False:=by
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1089768 h r3 r5 r6 r7 r13 r15 r20)
  have b14:B 2 6:=(h.co 2 6 (by decide)).resolve_left (fun r14 => f0x58024 h r3 r5 r7 r9 r13 r14 r15)
  exact f1x1064978 h b1 b4 b14 b20
end A5.App.FQuadSeven
