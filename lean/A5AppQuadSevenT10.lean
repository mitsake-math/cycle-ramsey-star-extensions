import A5AppQuadSevenT09
namespace A5.App.FQuadSeven
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t1918 (r2:R 0 3) (r8:R 1 4) (b0:B 0 1) (b1:B 0 2) (b6:B 1 2) (b13:B 2 5) : False:=by
  have r4:R 0 5:=(h.co 0 5 (by decide)).resolve_right (fun b4 => f1x8273 h b0 b4 b6 b13)
  have r9:R 1 5:=(h.co 1 5 (by decide)).resolve_right (fun b9 => f1x8707 h b0 b1 b9 b13)
  rcases h.co 2 6 (by decide) with r14|b14
  · exact t1919 h r2 r4 r8 r9 r14 b0 b1 b6 b13
  · exact t1926 h r2 r4 r8 r9 b0 b1 b6 b13 b14
theorem t1917 (r2:R 0 3) (r8:R 1 4) (r10:R 1 6) (r13:R 2 5) (r14:R 2 6) (b0:B 0 1) (b1:B 0 2) (b3:B 0 4) (b5:B 0 6) (b6:B 1 2) : False:=by
  have r12:R 2 4:=(h.co 2 4 (by decide)).resolve_right (fun b12 => f1x4169 h b0 b3 b6 b12)
  have r4:R 0 5:=(h.co 0 5 (by decide)).resolve_right (fun b4 => f1x59 h b0 b1 b3 b4 b5)
  have b15:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r15 => f0x58644 h r2 r4 r8 r10 r13 r14 r15)
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x144660 h r2 r4 r8 r10 r12 r13 r17)
  exact f1x163880 h b3 b5 b15 b17
theorem t1916 (r2:R 0 3) (r3:R 0 4) (r8:R 1 4) (r10:R 1 6) (r13:R 2 5) (r14:R 2 6) (b0:B 0 1) (b1:B 0 2) (b4:B 0 5) (b5:B 0 6) (b6:B 1 2) (b16:B 3 5) : False:=by
  have r9:R 1 5:=(h.co 1 5 (by decide)).resolve_right (fun b9 => f1x594 h b1 b4 b6 b9)
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x156428 h r2 r3 r8 r9 r13 r14 r17)
  exact f1x196656 h b4 b5 b16 b17
theorem t1915 (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r8:R 1 4) (r10:R 1 6) (r13:R 2 5) (r14:R 2 6) (b0:B 0 1) (b1:B 0 2) (b5:B 0 6) (b6:B 1 2) (b7:B 1 3) (b15:B 3 4) (b16:B 3 5) : False:=by
  have r11:R 2 3:=(h.co 2 3 (by decide)).resolve_right (fun b11 => f1x2179 h b0 b1 b7 b11)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1060108 h r2 r3 r8 r10 r11 r13 r20)
  have b18:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r18 => f0x281876 h r2 r4 r8 r10 r11 r14 r18)
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x142616 h r3 r4 r8 r10 r11 r13 r17)
  exact f1x131233 h b0 b5 b7 b17
theorem t1914 (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r7:R 1 3) (r8:R 1 4) (r10:R 1 6) (r13:R 2 5) (r14:R 2 6) (b0:B 0 1) (b1:B 0 2) (b5:B 0 6) (b6:B 1 2) (b15:B 3 4) (b16:B 3 5) : False:=by
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x549268 h r2 r4 r7 r8 r13 r14 r19)
  have b18:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r18 => f0x287884 h r2 r3 r7 r10 r13 r14 r18)
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x156056 h r3 r4 r7 r8 r13 r14 r17)
  exact f1x983040 h b16 b17 b18 b19
theorem t1913 (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r8:R 1 4) (r10:R 1 6) (r13:R 2 5) (r14:R 2 6) (b0:B 0 1) (b1:B 0 2) (b5:B 0 6) (b6:B 1 2) (b16:B 3 5) : False:=by
  have b15:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r15 => f0x58644 h r2 r4 r8 r10 r13 r14 r15)
  rcases h.co 1 3 (by decide) with r7|b7
  · exact t1914 h r2 r3 r4 r7 r8 r10 r13 r14 b0 b1 b5 b6 b15 b16
  · exact t1915 h r2 r3 r4 r8 r10 r13 r14 b0 b1 b5 b6 b7 b15 b16
theorem t1912 (r2:R 0 3) (r3:R 0 4) (r8:R 1 4) (r10:R 1 6) (r13:R 2 5) (r14:R 2 6) (b0:B 0 1) (b1:B 0 2) (b5:B 0 6) (b6:B 1 2) : False:=by
  have b16:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r16 => f0x91404 h r2 r3 r8 r10 r13 r14 r16)
  rcases h.co 0 5 (by decide) with r4|b4
  · exact t1913 h r2 r3 r4 r8 r10 r13 r14 b0 b1 b5 b6 b16
  · exact t1916 h r2 r3 r8 r10 r13 r14 b0 b1 b4 b5 b6 b16
theorem t1911 (r2:R 0 3) (r8:R 1 4) (r13:R 2 5) (b0:B 0 1) (b1:B 0 2) (b5:B 0 6) (b6:B 1 2) : False:=by
  have r14:R 2 6:=(h.co 2 6 (by decide)).resolve_right (fun b14 => f1x16481 h b0 b5 b6 b14)
  have r10:R 1 6:=(h.co 1 6 (by decide)).resolve_right (fun b10 => f1x1122 h b1 b5 b6 b10)
  rcases h.co 0 4 (by decide) with r3|b3
  · exact t1912 h r2 r3 r8 r10 r13 r14 b0 b1 b5 b6
  · exact t1917 h r2 r8 r10 r13 r14 b0 b1 b3 b5 b6
theorem t1910 (r2:R 0 3) (r5:R 0 6) (r8:R 1 4) (r11:R 2 3) (r13:R 2 5) (b0:B 0 1) (b1:B 0 2) (b6:B 1 2) (b7:B 1 3) (b9:B 1 5) : False:=by
  have r4:R 0 5:=(h.co 0 5 (by decide)).resolve_right (fun b4 => f1x594 h b1 b4 b6 b9)
  have r10:R 1 6:=(h.co 1 6 (by decide)).resolve_right (fun b10 => f1x1729 h b0 b6 b7 b9 b10)
  have b18:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r18 => f0x273700 h r2 r5 r8 r10 r11 r13 r18)
  have b15:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r15 => f0x44336 h r4 r5 r8 r10 r11 r13 r15)
  exact f1x295552 h b7 b9 b15 b18
theorem t1909 (r2:R 0 3) (r5:R 0 6) (r8:R 1 4) (r9:R 1 5) (r11:R 2 3) (r13:R 2 5) (b0:B 0 1) (b1:B 0 2) (b6:B 1 2) (b7:B 1 3) (b10:B 1 6) (b19:B 4 6) : False:=by
  have r14:R 2 6:=(h.co 2 6 (by decide)).resolve_right (fun b14 => f1x17411 h b0 b1 b10 b14)
  have b15:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r15 => f0x58148 h r2 r5 r8 r9 r13 r14 r15)
  exact f1x558208 h b7 b10 b15 b19
theorem t1908 (r2:R 0 3) (r5:R 0 6) (r8:R 1 4) (r9:R 1 5) (r10:R 1 6) (r11:R 2 3) (r13:R 2 5) (b0:B 0 1) (b1:B 0 2) (b3:B 0 4) (b6:B 1 2) (b7:B 1 3) (b18:B 4 5) (b19:B 4 6) : False:=by
  have r12:R 2 4:=(h.co 2 4 (by decide)).resolve_right (fun b12 => f1x4169 h b0 b3 b6 b12)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1055524 h r2 r5 r8 r9 r11 r12 r20)
  have b15:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r15 => f0x46628 h r2 r5 r9 r10 r12 r13 r15)
  exact f1x32905 h b0 b3 b7 b15
theorem t1907 (r2:R 0 3) (r3:R 0 4) (r5:R 0 6) (r8:R 1 4) (r9:R 1 5) (r10:R 1 6) (r11:R 2 3) (r13:R 2 5) (b0:B 0 1) (b1:B 0 2) (b6:B 1 2) (b7:B 1 3) (b18:B 4 5) (b19:B 4 6) : False:=by
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1060108 h r2 r3 r8 r10 r11 r13 r20)
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x142120 h r3 r5 r8 r9 r11 r13 r17)
  have b15:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r15 => f0x44584 h r3 r5 r9 r10 r11 r13 r15)
  exact f1x1474560 h b15 b17 b18 b20
end A5.App.FQuadSeven
