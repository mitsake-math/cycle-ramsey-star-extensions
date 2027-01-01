import A5AppQuadSevenT13
namespace A5.App.FQuadSeven
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t1870 (r2:R 0 3) (r4:R 0 5) (r6:R 1 2) (r19:R 4 6) (b0:B 0 1) (b1:B 0 2) (b3:B 0 4) (b5:B 0 6) (b8:B 1 4) : False:=by
  have r12:R 2 4:=(h.co 2 4 (by decide)).resolve_right (fun b12 => f1x4355 h b0 b1 b8 b12)
  have r10:R 1 6:=(h.co 1 6 (by decide)).resolve_right (fun b10 => f1x1320 h b3 b5 b8 b10)
  rcases h.co 1 3 (by decide) with r7|b7
  · exact t1871 h r2 r4 r6 r7 r10 r12 r19 b0 b1 b3 b5 b8
  · exact t1872 h r2 r4 r6 r10 r12 r19 b0 b1 b3 b5 b7 b8
theorem t1869 (r2:R 0 3) (r4:R 0 5) (r6:R 1 2) (r8:R 1 4) (r10:R 1 6) (r12:R 2 4) (r19:R 4 6) (b0:B 0 1) (b1:B 0 2) (b3:B 0 4) (b5:B 0 6) (b11:B 2 3) (b14:B 2 6) : False:=by
  have r7:R 1 3:=(h.co 1 3 (by decide)).resolve_right (fun b7 => f1x2179 h b0 b1 b7 b11)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1577172 h r2 r4 r6 r7 r12 r19 r20)
  have b13:B 2 5:=(h.co 2 5 (by decide)).resolve_left (fun r13 => f0x537748 h r2 r4 r7 r10 r12 r13 r19)
  exact f1x1056802 h b1 b5 b13 b20
theorem t1868 (r2:R 0 3) (r4:R 0 5) (r6:R 1 2) (r8:R 1 4) (r10:R 1 6) (r11:R 2 3) (r12:R 2 4) (r19:R 4 6) (b0:B 0 1) (b1:B 0 2) (b3:B 0 4) (b5:B 0 6) (b14:B 2 6) : False:=by
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1575252 h r2 r4 r6 r8 r11 r19 r20)
  have b18:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r18 => f0x789588 h r2 r4 r6 r10 r11 r18 r19)
  exact f1x1310760 h b3 b5 b18 b20
theorem t1867 (r2:R 0 3) (r4:R 0 5) (r6:R 1 2) (r8:R 1 4) (r19:R 4 6) (b0:B 0 1) (b1:B 0 2) (b3:B 0 4) (b5:B 0 6) (b14:B 2 6) : False:=by
  have r10:R 1 6:=(h.co 1 6 (by decide)).resolve_right (fun b10 => f1x17411 h b0 b1 b10 b14)
  have r12:R 2 4:=(h.co 2 4 (by decide)).resolve_right (fun b12 => f1x20520 h b3 b5 b12 b14)
  rcases h.co 2 3 (by decide) with r11|b11
  · exact t1868 h r2 r4 r6 r8 r10 r11 r12 r19 b0 b1 b3 b5 b14
  · exact t1869 h r2 r4 r6 r8 r10 r12 r19 b0 b1 b3 b5 b11 b14
theorem t1866 (r2:R 0 3) (r4:R 0 5) (r6:R 1 2) (r8:R 1 4) (r14:R 2 6) (r19:R 4 6) (b0:B 0 1) (b1:B 0 2) (b3:B 0 4) (b5:B 0 6) (b7:B 1 3) : False:=by
  have r11:R 2 3:=(h.co 2 3 (by decide)).resolve_right (fun b11 => f1x2179 h b0 b1 b7 b11)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1575252 h r2 r4 r6 r8 r11 r19 r20)
  have b9:B 1 5:=(h.co 1 5 (by decide)).resolve_left (fun r9 => f0x543508 h r2 r4 r8 r9 r11 r14 r19)
  exact f1x1049121 h b0 b5 b9 b20
theorem t1865 (r2:R 0 3) (r4:R 0 5) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r14:R 2 6) (r19:R 4 6) (b0:B 0 1) (b1:B 0 2) (b3:B 0 4) (b5:B 0 6) : False:=by
  have b18:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r18 => f0x803028 h r2 r4 r6 r7 r14 r18 r19)
  have b13:B 2 5:=(h.co 2 5 (by decide)).resolve_left (fun r13 => f0x549268 h r2 r4 r7 r8 r13 r14 r19)
  exact f1x270346 h b1 b3 b13 b18
theorem t1864 (r2:R 0 3) (r4:R 0 5) (r6:R 1 2) (r8:R 1 4) (r14:R 2 6) (r19:R 4 6) (b0:B 0 1) (b1:B 0 2) (b3:B 0 4) (b5:B 0 6) : False:=by
  rcases h.co 1 3 (by decide) with r7|b7
  · exact t1865 h r2 r4 r6 r7 r8 r14 r19 b0 b1 b3 b5
  · exact t1866 h r2 r4 r6 r8 r14 r19 b0 b1 b3 b5 b7
theorem t1863 (r2:R 0 3) (r4:R 0 5) (r6:R 1 2) (r8:R 1 4) (r19:R 4 6) (b0:B 0 1) (b1:B 0 2) (b3:B 0 4) (b5:B 0 6) : False:=by
  rcases h.co 2 6 (by decide) with r14|b14
  · exact t1864 h r2 r4 r6 r8 r14 r19 b0 b1 b3 b5
  · exact t1867 h r2 r4 r6 r8 r19 b0 b1 b3 b5 b14
theorem t1862 (r2:R 0 3) (r4:R 0 5) (r6:R 1 2) (r19:R 4 6) (b0:B 0 1) (b1:B 0 2) (b3:B 0 4) (b5:B 0 6) : False:=by
  rcases h.co 1 4 (by decide) with r8|b8
  · exact t1863 h r2 r4 r6 r8 r19 b0 b1 b3 b5
  · exact t1870 h r2 r4 r6 r19 b0 b1 b3 b5 b8
theorem t1861 (r2:R 0 3) (r4:R 0 5) (r6:R 1 2) (b0:B 0 1) (b1:B 0 2) (b3:B 0 4) (b5:B 0 6) : False:=by
  rcases h.co 4 6 (by decide) with r19|b19
  · exact t1862 h r2 r4 r6 r19 b0 b1 b3 b5
  · exact t1873 h r2 r4 r6 b0 b1 b3 b5 b19
theorem t1860 (r2:R 0 3) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r11:R 2 3) (r12:R 2 4) (r15:R 3 4) (b0:B 0 1) (b1:B 0 2) (b3:B 0 4) (b7:B 1 3) (b8:B 1 4) (b9:B 1 5) : False:=by
  have r13:R 2 5:=(h.co 2 5 (by decide)).resolve_right (fun b13 => f1x8707 h b0 b1 b9 b13)
  have r18:R 4 5:=(h.co 4 5 (by decide)).resolve_right (fun b18 => f1x262665 h b0 b3 b9 b18)
  have b10:B 1 6:=(h.co 1 6 (by decide)).resolve_left (fun r10 => f0x304228 h r2 r5 r6 r10 r13 r15 r18)
  exact f1x1921 h b0 b7 b8 b9 b10
theorem t1859 (r2:R 0 3) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r9:R 1 5) (r11:R 2 3) (r12:R 2 4) (r15:R 3 4) (b0:B 0 1) (b1:B 0 2) (b3:B 0 4) (b7:B 1 3) (b8:B 1 4) : False:=by
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1086052 h r2 r5 r6 r9 r12 r15 r20)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x559728 h r4 r5 r6 r9 r11 r15 r19)
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x168560 h r4 r5 r6 r9 r12 r15 r17)
  exact f1x655744 h b7 b8 b17 b19
end A5.App.FQuadSeven
