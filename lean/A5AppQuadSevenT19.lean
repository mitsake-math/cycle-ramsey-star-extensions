import A5AppQuadSevenT18
namespace A5.App.FQuadSeven
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t1810 (r2:R 0 3) (r3:R 0 4) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r13:R 2 5) (r18:R 4 5) (b0:B 0 1) (b1:B 0 2) (b4:B 0 5) (b9:B 1 5) (b10:B 1 6) (b17:B 3 6) (b19:B 4 6) : False:=by
  have r14:R 2 6:=(h.co 2 6 (by decide)).resolve_right (fun b14 => f1x17411 h b0 b1 b10 b14)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1327308 h r2 r3 r6 r7 r14 r18 r20)
  exact f1x1049617 h b0 b4 b10 b20
theorem t1809 (r2:R 0 3) (r3:R 0 4) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r10:R 1 6) (r13:R 2 5) (r18:R 4 5) (b0:B 0 1) (b1:B 0 2) (b4:B 0 5) (b9:B 1 5) (b17:B 3 6) (b19:B 4 6) : False:=by
  have b14:B 2 6:=(h.co 2 6 (by decide)).resolve_left (fun r14 => f0x287884 h r2 r3 r7 r10 r13 r14 r18)
  have b15:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r15 => f0x304228 h r2 r5 r6 r10 r13 r15 r18)
  have b11:B 2 3:=(h.co 2 3 (by decide)).resolve_left (fun r11 => f0x273576 h r3 r5 r7 r10 r11 r13 r18)
  exact f1x575488 h b11 b14 b15 b19
theorem t1808 (r2:R 0 3) (r3:R 0 4) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r13:R 2 5) (r18:R 4 5) (b0:B 0 1) (b1:B 0 2) (b4:B 0 5) (b9:B 1 5) : False:=by
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x794852 h r2 r5 r6 r7 r13 r18 r19)
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x401640 h r3 r5 r6 r7 r13 r17 r18)
  rcases h.co 1 6 (by decide) with r10|b10
  · exact t1809 h r2 r3 r5 r6 r7 r10 r13 r18 b0 b1 b4 b9 b17 b19
  · exact t1810 h r2 r3 r5 r6 r7 r13 r18 b0 b1 b4 b9 b10 b17 b19
theorem t1807 (r2:R 0 3) (r3:R 0 4) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r13:R 2 5) (b0:B 0 1) (b1:B 0 2) (b4:B 0 5) (b9:B 1 5) : False:=by
  rcases h.co 4 5 (by decide) with r18|b18
  · exact t1808 h r2 r3 r5 r6 r7 r13 r18 b0 b1 b4 b9
  · exact t1811 h r2 r3 r5 r6 r7 r13 b0 b1 b4 b9 b18
theorem t1806 (r2:R 0 3) (r3:R 0 4) (r5:R 0 6) (r6:R 1 2) (b0:B 0 1) (b1:B 0 2) (b4:B 0 5) (b9:B 1 5) : False:=by
  have r13:R 2 5:=(h.co 2 5 (by decide)).resolve_right (fun b13 => f1x8707 h b0 b1 b9 b13)
  rcases h.co 1 3 (by decide) with r7|b7
  · exact t1807 h r2 r3 r5 r6 r7 r13 b0 b1 b4 b9
  · exact t1812 h r2 r3 r5 r6 r13 b0 b1 b4 b7 b9
theorem t1805 (r2:R 0 3) (r3:R 0 4) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r9:R 1 5) (r16:R 3 5) (b0:B 0 1) (b1:B 0 2) (b4:B 0 5) (b11:B 2 3) (b12:B 2 4) (b13:B 2 5) : False:=by
  have r8:R 1 4:=(h.co 1 4 (by decide)).resolve_right (fun b8 => f1x4355 h b0 b1 b8 b12)
  have r18:R 4 5:=(h.co 4 5 (by decide)).resolve_right (fun b18 => f1x266258 h b1 b4 b12 b18)
  have b14:B 2 6:=(h.co 2 6 (by decide)).resolve_left (fun r14 => f0x344420 h r2 r5 r6 r8 r14 r16 r18)
  exact f1x30722 h b1 b11 b12 b13 b14
theorem t1804 (r2:R 0 3) (r3:R 0 4) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r9:R 1 5) (r12:R 2 4) (r16:R 3 5) (b0:B 0 1) (b1:B 0 2) (b4:B 0 5) (b11:B 2 3) (b13:B 2 5) : False:=by
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x594532 h r2 r5 r6 r9 r12 r16 r19)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1118440 h r3 r5 r6 r7 r12 r16 r20)
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x201320 h r3 r5 r6 r9 r12 r16 r17)
  exact f1x1189888 h b11 b13 b17 b20
theorem t1803 (r2:R 0 3) (r3:R 0 4) (r5:R 0 6) (r6:R 1 2) (r9:R 1 5) (b0:B 0 1) (b1:B 0 2) (b4:B 0 5) (b11:B 2 3) (b13:B 2 5) : False:=by
  have r7:R 1 3:=(h.co 1 3 (by decide)).resolve_right (fun b7 => f1x2179 h b0 b1 b7 b11)
  have r16:R 3 5:=(h.co 3 5 (by decide)).resolve_right (fun b16 => f1x67602 h b1 b4 b11 b16)
  rcases h.co 2 4 (by decide) with r12|b12
  · exact t1804 h r2 r3 r5 r6 r7 r9 r12 r16 b0 b1 b4 b11 b13
  · exact t1805 h r2 r3 r5 r6 r7 r9 r16 b0 b1 b4 b11 b12 b13
theorem t1802 (r2:R 0 3) (r3:R 0 4) (r5:R 0 6) (r6:R 1 2) (r9:R 1 5) (r11:R 2 3) (b0:B 0 1) (b1:B 0 2) (b4:B 0 5) (b13:B 2 5) (b18:B 4 5) : False:=by
  have r8:R 1 4:=(h.co 1 4 (by decide)).resolve_right (fun b8 => f1x262417 h b0 b4 b8 b18)
  have r12:R 2 4:=(h.co 2 4 (by decide)).resolve_right (fun b12 => f1x266258 h b1 b4 b12 b18)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1055524 h r2 r5 r8 r9 r11 r12 r20)
  have r10:R 1 6:=(h.co 1 6 (by decide)).resolve_right (fun b10 => f1x1049617 h b0 b4 b10 b20)
  have b16:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r16 => f0x73256 h r3 r5 r9 r10 r11 r12 r16)
  exact f1x1384464 h b4 b13 b16 b18 b20
theorem t1801 (r2:R 0 3) (r3:R 0 4) (r5:R 0 6) (r6:R 1 2) (r9:R 1 5) (r11:R 2 3) (r18:R 4 5) (b0:B 0 1) (b1:B 0 2) (b4:B 0 5) (b13:B 2 5) (b14:B 2 6) (b17:B 3 6) (b19:B 4 6) : False:=by
  have r10:R 1 6:=(h.co 1 6 (by decide)).resolve_right (fun b10 => f1x17411 h b0 b1 b10 b14)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1313868 h r2 r3 r6 r10 r11 r18 r20)
  exact f1x1064978 h b1 b4 b14 b20
theorem t1800 (r2:R 0 3) (r3:R 0 4) (r5:R 0 6) (r6:R 1 2) (r9:R 1 5) (r11:R 2 3) (r14:R 2 6) (r18:R 4 5) (b0:B 0 1) (b1:B 0 2) (b4:B 0 5) (b13:B 2 5) (b17:B 3 6) (b19:B 4 6) : False:=by
  have b10:B 1 6:=(h.co 1 6 (by decide)).resolve_left (fun r10 => f0x282124 h r2 r3 r9 r10 r11 r14 r18)
  have b15:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r15 => f0x311908 h r2 r5 r6 r9 r14 r15 r18)
  have b7:B 1 3:=(h.co 1 3 (by decide)).resolve_left (fun r7 => f0x281256 h r3 r5 r7 r9 r11 r14 r18)
  exact f1x558208 h b7 b10 b15 b19
theorem t1799 (r2:R 0 3) (r3:R 0 4) (r5:R 0 6) (r6:R 1 2) (r9:R 1 5) (r11:R 2 3) (r18:R 4 5) (b0:B 0 1) (b1:B 0 2) (b4:B 0 5) (b13:B 2 5) : False:=by
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x789092 h r2 r5 r6 r9 r11 r18 r19)
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x395880 h r3 r5 r6 r9 r11 r17 r18)
  rcases h.co 2 6 (by decide) with r14|b14
  · exact t1800 h r2 r3 r5 r6 r9 r11 r14 r18 b0 b1 b4 b13 b17 b19
  · exact t1801 h r2 r3 r5 r6 r9 r11 r18 b0 b1 b4 b13 b14 b17 b19
end A5.App.FQuadSeven
