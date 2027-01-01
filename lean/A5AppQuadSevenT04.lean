import A5AppQuadSevenT03
namespace A5.App.FQuadSeven
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t1990 (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r7:R 1 3) (r8:R 1 4) (r11:R 2 3) (b0:B 0 1) (b1:B 0 2) (b2:B 0 3) (b6:B 1 2) : False:=by
  rcases h.co 2 5 (by decide) with r13|b13
  · exact t1991 h r3 r4 r5 r7 r8 r11 r13 b0 b1 b2 b6
  · exact t1994 h r3 r4 r5 r7 r8 r11 b0 b1 b2 b6 b13
theorem t1989 (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r7:R 1 3) (r11:R 2 3) (b0:B 0 1) (b1:B 0 2) (b2:B 0 3) (b6:B 1 2) : False:=by
  rcases h.co 1 4 (by decide) with r8|b8
  · exact t1990 h r3 r4 r5 r7 r8 r11 b0 b1 b2 b6
  · exact t1995 h r3 r4 r5 r7 r11 b0 b1 b2 b6 b8
theorem t1988 (r3:R 0 4) (r4:R 0 5) (b0:B 0 1) (b1:B 0 2) (b2:B 0 3) (b6:B 1 2) : False:=by
  have r11:R 2 3:=(h.co 2 3 (by decide)).resolve_right (fun b11 => f1x2117 h b0 b2 b6 b11)
  have r7:R 1 3:=(h.co 1 3 (by decide)).resolve_right (fun b7 => f1x198 h b1 b2 b6 b7)
  rcases h.co 0 6 (by decide) with r5|b5
  · exact t1989 h r3 r4 r5 r7 r11 b0 b1 b2 b6
  · exact t1998 h r3 r4 r7 r11 b0 b1 b2 b5 b6
theorem t1987 (r3:R 0 4) (r4:R 0 5) (r6:R 1 2) (r7:R 1 3) (r10:R 1 6) (r11:R 2 3) (r14:R 2 6) (b0:B 0 1) (b1:B 0 2) (b2:B 0 3) (b5:B 0 6) (b15:B 3 4) (b17:B 3 6) : False:=by
  have r8:R 1 4:=(h.co 1 4 (by decide)).resolve_right (fun b8 => f1x33029 h b0 b2 b8 b15)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1067416 h r3 r4 r7 r8 r11 r14 r20)
  have b16:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r16 => f0x85272 h r3 r4 r8 r10 r11 r14 r16)
  exact f1x1114148 h b2 b5 b16 b20
theorem t1986 (r3:R 0 4) (r4:R 0 5) (r6:R 1 2) (r7:R 1 3) (r10:R 1 6) (r11:R 2 3) (r14:R 2 6) (r15:R 3 4) (b0:B 0 1) (b1:B 0 2) (b2:B 0 3) (b5:B 0 6) (b17:B 3 6) : False:=by
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1097944 h r3 r4 r6 r7 r14 r15 r20)
  have b13:B 2 5:=(h.co 2 5 (by decide)).resolve_left (fun r13 => f0x58520 h r3 r4 r7 r10 r13 r14 r15)
  exact f1x1056802 h b1 b5 b13 b20
theorem t1985 (r3:R 0 4) (r4:R 0 5) (r6:R 1 2) (b0:B 0 1) (b1:B 0 2) (b2:B 0 3) (b5:B 0 6) (b17:B 3 6) : False:=by
  have r7:R 1 3:=(h.co 1 3 (by decide)).resolve_right (fun b7 => f1x131233 h b0 b5 b7 b17)
  have r10:R 1 6:=(h.co 1 6 (by decide)).resolve_right (fun b10 => f1x132101 h b0 b2 b10 b17)
  have r11:R 2 3:=(h.co 2 3 (by decide)).resolve_right (fun b11 => f1x133154 h b1 b5 b11 b17)
  have r14:R 2 6:=(h.co 2 6 (by decide)).resolve_right (fun b14 => f1x147462 h b1 b2 b14 b17)
  rcases h.co 3 4 (by decide) with r15|b15
  · exact t1986 h r3 r4 r6 r7 r10 r11 r14 r15 b0 b1 b2 b5 b17
  · exact t1987 h r3 r4 r6 r7 r10 r11 r14 b0 b1 b2 b5 b15 b17
theorem t1984 (r3:R 0 4) (r4:R 0 5) (r6:R 1 2) (r10:R 1 6) (r11:R 2 3) (r17:R 3 6) (b0:B 0 1) (b1:B 0 2) (b2:B 0 3) (b5:B 0 6) (b7:B 1 3) (b8:B 1 4) : False:=by
  have r12:R 2 4:=(h.co 2 4 (by decide)).resolve_right (fun b12 => f1x4355 h b0 b1 b8 b12)
  have b16:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r16 => f0x201816 h r3 r4 r6 r10 r12 r16 r17)
  have b9:B 1 5:=(h.co 1 5 (by decide)).resolve_left (fun r9 => f0x138776 h r3 r4 r9 r10 r11 r12 r17)
  exact f1x66053 h b0 b2 b9 b16
theorem t1983 (r3:R 0 4) (r4:R 0 5) (r6:R 1 2) (r8:R 1 4) (r10:R 1 6) (r11:R 2 3) (r17:R 3 6) (b0:B 0 1) (b1:B 0 2) (b2:B 0 3) (b5:B 0 6) (b7:B 1 3) : False:=by
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1182040 h r3 r4 r6 r8 r11 r17 r20)
  have b13:B 2 5:=(h.co 2 5 (by decide)).resolve_left (fun r13 => f0x142616 h r3 r4 r8 r10 r11 r13 r17)
  exact f1x1056802 h b1 b5 b13 b20
theorem t1982 (r3:R 0 4) (r4:R 0 5) (r6:R 1 2) (r17:R 3 6) (b0:B 0 1) (b1:B 0 2) (b2:B 0 3) (b5:B 0 6) (b7:B 1 3) : False:=by
  have r11:R 2 3:=(h.co 2 3 (by decide)).resolve_right (fun b11 => f1x2179 h b0 b1 b7 b11)
  have r10:R 1 6:=(h.co 1 6 (by decide)).resolve_right (fun b10 => f1x1188 h b2 b5 b7 b10)
  rcases h.co 1 4 (by decide) with r8|b8
  · exact t1983 h r3 r4 r6 r8 r10 r11 r17 b0 b1 b2 b5 b7
  · exact t1984 h r3 r4 r6 r10 r11 r17 b0 b1 b2 b5 b7 b8
theorem t1981 (r3:R 0 4) (r4:R 0 5) (r6:R 1 2) (r7:R 1 3) (r10:R 1 6) (r11:R 2 3) (r17:R 3 6) (b0:B 0 1) (b1:B 0 2) (b2:B 0 3) (b5:B 0 6) (b12:B 2 4) (b14:B 2 6) : False:=by
  have r8:R 1 4:=(h.co 1 4 (by decide)).resolve_right (fun b8 => f1x4355 h b0 b1 b8 b12)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1182040 h r3 r4 r6 r8 r11 r17 r20)
  have b13:B 2 5:=(h.co 2 5 (by decide)).resolve_left (fun r13 => f0x142616 h r3 r4 r8 r10 r11 r13 r17)
  exact f1x1056802 h b1 b5 b13 b20
theorem t1980 (r3:R 0 4) (r4:R 0 5) (r6:R 1 2) (r7:R 1 3) (r10:R 1 6) (r11:R 2 3) (r12:R 2 4) (r17:R 3 6) (b0:B 0 1) (b1:B 0 2) (b2:B 0 3) (b5:B 0 6) (b14:B 2 6) : False:=by
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1183960 h r3 r4 r6 r7 r12 r17 r20)
  have b16:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r16 => f0x201816 h r3 r4 r6 r10 r12 r16 r17)
  exact f1x1114148 h b2 b5 b16 b20
theorem t1979 (r3:R 0 4) (r4:R 0 5) (r6:R 1 2) (r7:R 1 3) (r17:R 3 6) (b0:B 0 1) (b1:B 0 2) (b2:B 0 3) (b5:B 0 6) (b14:B 2 6) : False:=by
  have r10:R 1 6:=(h.co 1 6 (by decide)).resolve_right (fun b10 => f1x17411 h b0 b1 b10 b14)
  have r11:R 2 3:=(h.co 2 3 (by decide)).resolve_right (fun b11 => f1x18468 h b2 b5 b11 b14)
  rcases h.co 2 4 (by decide) with r12|b12
  · exact t1980 h r3 r4 r6 r7 r10 r11 r12 r17 b0 b1 b2 b5 b14
  · exact t1981 h r3 r4 r6 r7 r10 r11 r17 b0 b1 b2 b5 b12 b14
end A5.App.FQuadSeven
