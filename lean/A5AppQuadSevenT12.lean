import A5AppQuadSevenT11
namespace A5.App.FQuadSeven
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t1894 (r2:R 0 3) (r5:R 0 6) (r8:R 1 4) (r13:R 2 5) (b0:B 0 1) (b1:B 0 2) (b6:B 1 2) : False:=by
  rcases h.co 1 3 (by decide) with r7|b7
  · exact t1895 h r2 r5 r7 r8 r13 b0 b1 b6
  · exact t1904 h r2 r5 r8 r13 b0 b1 b6 b7
theorem t1893 (r2:R 0 3) (r8:R 1 4) (r13:R 2 5) (b0:B 0 1) (b1:B 0 2) (b6:B 1 2) : False:=by
  rcases h.co 0 6 (by decide) with r5|b5
  · exact t1894 h r2 r5 r8 r13 b0 b1 b6
  · exact t1911 h r2 r8 r13 b0 b1 b5 b6
theorem t1892 (r2:R 0 3) (r8:R 1 4) (b0:B 0 1) (b1:B 0 2) (b6:B 1 2) : False:=by
  rcases h.co 2 5 (by decide) with r13|b13
  · exact t1893 h r2 r8 r13 b0 b1 b6
  · exact t1918 h r2 r8 b0 b1 b6 b13
theorem t1891 (r2:R 0 3) (b0:B 0 1) (b1:B 0 2) (b6:B 1 2) : False:=by
  rcases h.co 1 4 (by decide) with r8|b8
  · exact t1892 h r2 r8 b0 b1 b6
  · exact t1927 h r2 b0 b1 b6 b8
theorem t1890 (r2:R 0 3) (r5:R 0 6) (r6:R 1 2) (r8:R 1 4) (r9:R 1 5) (r12:R 2 4) (r13:R 2 5) (b0:B 0 1) (b1:B 0 2) (b3:B 0 4) (b4:B 0 5) (b15:B 3 4) (b18:B 4 5) : False:=by
  have r7:R 1 3:=(h.co 1 3 (by decide)).resolve_right (fun b7 => f1x32905 h b0 b3 b7 b15)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1061284 h r2 r5 r7 r8 r12 r13 r20)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x537252 h r2 r5 r7 r9 r12 r13 r19)
  exact f1x1572888 h b3 b4 b19 b20
theorem t1889 (r2:R 0 3) (r5:R 0 6) (r6:R 1 2) (r8:R 1 4) (r9:R 1 5) (r12:R 2 4) (r13:R 2 5) (r15:R 3 4) (b0:B 0 1) (b1:B 0 2) (b3:B 0 4) (b4:B 0 5) (b18:B 4 5) : False:=by
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1089892 h r2 r5 r6 r8 r13 r15 r20)
  have b14:B 2 6:=(h.co 2 6 (by decide)).resolve_left (fun r14 => f0x58148 h r2 r5 r8 r9 r13 r14 r15)
  exact f1x1064978 h b1 b4 b14 b20
theorem t1888 (r2:R 0 3) (r5:R 0 6) (r6:R 1 2) (b0:B 0 1) (b1:B 0 2) (b3:B 0 4) (b4:B 0 5) (b18:B 4 5) : False:=by
  have r8:R 1 4:=(h.co 1 4 (by decide)).resolve_right (fun b8 => f1x262417 h b0 b4 b8 b18)
  have r9:R 1 5:=(h.co 1 5 (by decide)).resolve_right (fun b9 => f1x262665 h b0 b3 b9 b18)
  have r12:R 2 4:=(h.co 2 4 (by decide)).resolve_right (fun b12 => f1x266258 h b1 b4 b12 b18)
  have r13:R 2 5:=(h.co 2 5 (by decide)).resolve_right (fun b13 => f1x270346 h b1 b3 b13 b18)
  rcases h.co 3 4 (by decide) with r15|b15
  · exact t1889 h r2 r5 r6 r8 r9 r12 r13 r15 b0 b1 b3 b4 b18
  · exact t1890 h r2 r5 r6 r8 r9 r12 r13 b0 b1 b3 b4 b15 b18
theorem t1887 (r2:R 0 3) (r5:R 0 6) (r6:R 1 2) (r9:R 1 5) (r12:R 2 4) (r18:R 4 5) (b0:B 0 1) (b1:B 0 2) (b3:B 0 4) (b4:B 0 5) (b7:B 1 3) (b8:B 1 4) : False:=by
  have r11:R 2 3:=(h.co 2 3 (by decide)).resolve_right (fun b11 => f1x2179 h b0 b1 b7 b11)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x789092 h r2 r5 r6 r9 r11 r18 r19)
  have b10:B 1 6:=(h.co 1 6 (by decide)).resolve_left (fun r10 => f0x269860 h r2 r5 r9 r10 r11 r12 r18)
  exact f1x525321 h b0 b3 b10 b19
theorem t1886 (r2:R 0 3) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r9:R 1 5) (r12:R 2 4) (r18:R 4 5) (b0:B 0 1) (b1:B 0 2) (b3:B 0 4) (b4:B 0 5) (b8:B 1 4) : False:=by
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1315044 h r2 r5 r6 r7 r12 r18 r20)
  have b14:B 2 6:=(h.co 2 6 (by decide)).resolve_left (fun r14 => f0x283300 h r2 r5 r7 r9 r12 r14 r18)
  exact f1x1064978 h b1 b4 b14 b20
theorem t1885 (r2:R 0 3) (r5:R 0 6) (r6:R 1 2) (r18:R 4 5) (b0:B 0 1) (b1:B 0 2) (b3:B 0 4) (b4:B 0 5) (b8:B 1 4) : False:=by
  have r12:R 2 4:=(h.co 2 4 (by decide)).resolve_right (fun b12 => f1x4355 h b0 b1 b8 b12)
  have r9:R 1 5:=(h.co 1 5 (by decide)).resolve_right (fun b9 => f1x792 h b3 b4 b8 b9)
  rcases h.co 1 3 (by decide) with r7|b7
  · exact t1886 h r2 r5 r6 r7 r9 r12 r18 b0 b1 b3 b4 b8
  · exact t1887 h r2 r5 r6 r9 r12 r18 b0 b1 b3 b4 b7 b8
theorem t1884 (r2:R 0 3) (r5:R 0 6) (r6:R 1 2) (r8:R 1 4) (r9:R 1 5) (r12:R 2 4) (r18:R 4 5) (b0:B 0 1) (b1:B 0 2) (b3:B 0 4) (b4:B 0 5) (b11:B 2 3) (b13:B 2 5) : False:=by
  have r7:R 1 3:=(h.co 1 3 (by decide)).resolve_right (fun b7 => f1x2179 h b0 b1 b7 b11)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1315044 h r2 r5 r6 r7 r12 r18 r20)
  have b14:B 2 6:=(h.co 2 6 (by decide)).resolve_left (fun r14 => f0x283300 h r2 r5 r7 r9 r12 r14 r18)
  exact f1x1064978 h b1 b4 b14 b20
theorem t1883 (r2:R 0 3) (r5:R 0 6) (r6:R 1 2) (r8:R 1 4) (r9:R 1 5) (r11:R 2 3) (r12:R 2 4) (r18:R 4 5) (b0:B 0 1) (b1:B 0 2) (b3:B 0 4) (b4:B 0 5) (b13:B 2 5) : False:=by
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1313124 h r2 r5 r6 r8 r11 r18 r20)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x789092 h r2 r5 r6 r9 r11 r18 r19)
  exact f1x1572888 h b3 b4 b19 b20
end A5.App.FQuadSeven
