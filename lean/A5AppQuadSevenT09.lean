import A5AppQuadSevenT08
namespace A5.App.FQuadSeven
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t1930 (r2:R 0 3) (r3:R 0 4) (r7:R 1 3) (r9:R 1 5) (r10:R 1 6) (r12:R 2 4) (b0:B 0 1) (b1:B 0 2) (b6:B 1 2) (b8:B 1 4) : False:=by
  rcases h.co 2 5 (by decide) with r13|b13
  · exact t1931 h r2 r3 r7 r9 r10 r12 r13 b0 b1 b6 b8
  · exact t1934 h r2 r3 r7 r9 r10 r12 b0 b1 b6 b8 b13
theorem t1929 (r2:R 0 3) (r3:R 0 4) (r9:R 1 5) (r10:R 1 6) (r12:R 2 4) (b0:B 0 1) (b1:B 0 2) (b6:B 1 2) (b8:B 1 4) : False:=by
  rcases h.co 1 3 (by decide) with r7|b7
  · exact t1930 h r2 r3 r7 r9 r10 r12 b0 b1 b6 b8
  · exact t1935 h r2 r3 r9 r10 r12 b0 b1 b6 b7 b8
theorem t1928 (r2:R 0 3) (r3:R 0 4) (r9:R 1 5) (r12:R 2 4) (b0:B 0 1) (b1:B 0 2) (b6:B 1 2) (b8:B 1 4) : False:=by
  rcases h.co 1 6 (by decide) with r10|b10
  · exact t1929 h r2 r3 r9 r10 r12 b0 b1 b6 b8
  · exact t1938 h r2 r3 r9 r12 b0 b1 b6 b8 b10
theorem t1927 (r2:R 0 3) (b0:B 0 1) (b1:B 0 2) (b6:B 1 2) (b8:B 1 4) : False:=by
  have r12:R 2 4:=(h.co 2 4 (by decide)).resolve_right (fun b12 => f1x4355 h b0 b1 b8 b12)
  have r3:R 0 4:=(h.co 0 4 (by decide)).resolve_right (fun b3 => f1x330 h b1 b3 b6 b8)
  rcases h.co 1 5 (by decide) with r9|b9
  · exact t1928 h r2 r3 r9 r12 b0 b1 b6 b8
  · exact t1939 h r2 r3 r12 b0 b1 b6 b8 b9
theorem t1926 (r2:R 0 3) (r4:R 0 5) (r8:R 1 4) (r9:R 1 5) (b0:B 0 1) (b1:B 0 2) (b6:B 1 2) (b13:B 2 5) (b14:B 2 6) : False:=by
  have r5:R 0 6:=(h.co 0 6 (by decide)).resolve_right (fun b5 => f1x16481 h b0 b5 b6 b14)
  have r10:R 1 6:=(h.co 1 6 (by decide)).resolve_right (fun b10 => f1x17411 h b0 b1 b10 b14)
  have r12:R 2 4:=(h.co 2 4 (by decide)).resolve_right (fun b12 => f1x28738 h b1 b6 b12 b13 b14)
  have r11:R 2 3:=(h.co 2 3 (by decide)).resolve_right (fun b11 => f1x26690 h b1 b6 b11 b13 b14)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1055524 h r2 r5 r8 r9 r11 r12 r20)
  have b18:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r18 => f0x269860 h r2 r5 r9 r10 r11 r12 r18)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x531988 h r2 r4 r9 r10 r11 r12 r19)
  exact f1x811008 h b13 b14 b18 b19
theorem t1925 (r2:R 0 3) (r4:R 0 5) (r8:R 1 4) (r9:R 1 5) (r14:R 2 6) (b0:B 0 1) (b1:B 0 2) (b6:B 1 2) (b11:B 2 3) (b13:B 2 5) : False:=by
  have r7:R 1 3:=(h.co 1 3 (by decide)).resolve_right (fun b7 => f1x2179 h b0 b1 b7 b11)
  have r12:R 2 4:=(h.co 2 4 (by decide)).resolve_right (fun b12 => f1x14402 h b1 b6 b11 b12 b13)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1069460 h r2 r4 r7 r8 r12 r14 r20)
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x152340 h r2 r4 r8 r9 r12 r14 r17)
  exact f1x1189888 h b11 b13 b17 b20
theorem t1924 (r2:R 0 3) (r4:R 0 5) (r8:R 1 4) (r9:R 1 5) (r11:R 2 3) (r14:R 2 6) (b0:B 0 1) (b1:B 0 2) (b6:B 1 2) (b12:B 2 4) (b13:B 2 5) (b19:B 4 6) : False:=by
  have r3:R 0 4:=(h.co 0 4 (by decide)).resolve_right (fun b3 => f1x4169 h b0 b3 b6 b12)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1067788 h r2 r3 r8 r9 r11 r14 r20)
  exact f1x1585152 h b12 b13 b19 b20
theorem t1923 (r2:R 0 3) (r4:R 0 5) (r8:R 1 4) (r9:R 1 5) (r11:R 2 3) (r12:R 2 4) (r14:R 2 6) (b0:B 0 1) (b1:B 0 2) (b5:B 0 6) (b6:B 1 2) (b13:B 2 5) (b17:B 3 6) (b19:B 4 6) : False:=by
  have r10:R 1 6:=(h.co 1 6 (by decide)).resolve_right (fun b10 => f1x1122 h b1 b5 b6 b10)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1056020 h r2 r4 r8 r10 r11 r12 r20)
  exact f1x1056802 h b1 b5 b13 b20
theorem t1922 (r2:R 0 3) (r4:R 0 5) (r5:R 0 6) (r8:R 1 4) (r9:R 1 5) (r11:R 2 3) (r12:R 2 4) (r14:R 2 6) (b0:B 0 1) (b1:B 0 2) (b6:B 1 2) (b13:B 2 5) (b17:B 3 6) (b19:B 4 6) : False:=by
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1055524 h r2 r5 r8 r9 r11 r12 r20)
  have b16:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r16 => f0x86820 h r2 r5 r8 r9 r12 r14 r16)
  have b15:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r15 => f0x52016 h r4 r5 r8 r9 r11 r14 r15)
  exact f1x1671168 h b15 b16 b19 b20
theorem t1921 (r2:R 0 3) (r4:R 0 5) (r8:R 1 4) (r9:R 1 5) (r11:R 2 3) (r12:R 2 4) (r14:R 2 6) (b0:B 0 1) (b1:B 0 2) (b6:B 1 2) (b13:B 2 5) (b19:B 4 6) : False:=by
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x152340 h r2 r4 r8 r9 r12 r14 r17)
  rcases h.co 0 6 (by decide) with r5|b5
  · exact t1922 h r2 r4 r5 r8 r9 r11 r12 r14 b0 b1 b6 b13 b17 b19
  · exact t1923 h r2 r4 r8 r9 r11 r12 r14 b0 b1 b5 b6 b13 b17 b19
theorem t1920 (r2:R 0 3) (r4:R 0 5) (r8:R 1 4) (r9:R 1 5) (r11:R 2 3) (r14:R 2 6) (b0:B 0 1) (b1:B 0 2) (b6:B 1 2) (b13:B 2 5) : False:=by
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x543508 h r2 r4 r8 r9 r11 r14 r19)
  rcases h.co 2 4 (by decide) with r12|b12
  · exact t1921 h r2 r4 r8 r9 r11 r12 r14 b0 b1 b6 b13 b19
  · exact t1924 h r2 r4 r8 r9 r11 r14 b0 b1 b6 b12 b13 b19
theorem t1919 (r2:R 0 3) (r4:R 0 5) (r8:R 1 4) (r9:R 1 5) (r14:R 2 6) (b0:B 0 1) (b1:B 0 2) (b6:B 1 2) (b13:B 2 5) : False:=by
  rcases h.co 2 3 (by decide) with r11|b11
  · exact t1920 h r2 r4 r8 r9 r11 r14 b0 b1 b6 b13
  · exact t1925 h r2 r4 r8 r9 r14 b0 b1 b6 b11 b13
end A5.App.FQuadSeven
