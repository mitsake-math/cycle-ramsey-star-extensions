import A5AppQuadSevenT07
namespace A5.App.FQuadSeven
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t1942 (r3:R 0 4) (r4:R 0 5) (b0:B 0 1) (b1:B 0 2) (b2:B 0 3) : False:=by
  rcases h.co 1 2 (by decide) with r6|b6
  · exact t1943 h r3 r4 r6 b0 b1 b2
  · exact t1988 h r3 r4 b0 b1 b2 b6
theorem t1941 (r3:R 0 4) (b0:B 0 1) (b1:B 0 2) (b2:B 0 3) : False:=by
  rcases h.co 0 5 (by decide) with r4|b4
  · exact t1942 h r3 r4 b0 b1 b2
  · exact t2001 h r3 b0 b1 b2 b4
theorem t1940 (b0:B 0 1) (b1:B 0 2) (b2:B 0 3) : False:=by
  rcases h.co 0 4 (by decide) with r3|b3
  · exact t1941 h r3 b0 b1 b2
  · exact t2020 h b0 b1 b2 b3
theorem t1939 (r2:R 0 3) (r3:R 0 4) (r12:R 2 4) (b0:B 0 1) (b1:B 0 2) (b6:B 1 2) (b8:B 1 4) (b9:B 1 5) : False:=by
  have r13:R 2 5:=(h.co 2 5 (by decide)).resolve_right (fun b13 => f1x8707 h b0 b1 b9 b13)
  have r4:R 0 5:=(h.co 0 5 (by decide)).resolve_right (fun b4 => f1x594 h b1 b4 b6 b9)
  have r10:R 1 6:=(h.co 1 6 (by decide)).resolve_right (fun b10 => f1x1857 h b0 b6 b8 b9 b10)
  have r7:R 1 3:=(h.co 1 3 (by decide)).resolve_right (fun b7 => f1x961 h b0 b6 b7 b8 b9)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x537748 h r2 r4 r7 r10 r12 r13 r19)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1062028 h r2 r3 r7 r10 r12 r13 r20)
  exact f1x1573632 h b8 b9 b19 b20
theorem t1938 (r2:R 0 3) (r3:R 0 4) (r9:R 1 5) (r12:R 2 4) (b0:B 0 1) (b1:B 0 2) (b6:B 1 2) (b8:B 1 4) (b10:B 1 6) : False:=by
  have r14:R 2 6:=(h.co 2 6 (by decide)).resolve_right (fun b14 => f1x17411 h b0 b1 b10 b14)
  have r5:R 0 6:=(h.co 0 6 (by decide)).resolve_right (fun b5 => f1x1122 h b1 b5 b6 b10)
  have r7:R 1 3:=(h.co 1 3 (by decide)).resolve_right (fun b7 => f1x1473 h b0 b6 b7 b8 b10)
  have b18:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r18 => f0x283300 h r2 r5 r7 r9 r12 r14 r18)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1069708 h r2 r3 r7 r9 r12 r14 r20)
  exact f1x1312000 h b8 b10 b18 b20
theorem t1937 (r2:R 0 3) (r3:R 0 4) (r9:R 1 5) (r10:R 1 6) (r11:R 2 3) (r12:R 2 4) (b0:B 0 1) (b1:B 0 2) (b4:B 0 5) (b6:B 1 2) (b7:B 1 3) (b8:B 1 4) : False:=by
  have r13:R 2 5:=(h.co 2 5 (by decide)).resolve_right (fun b13 => f1x8273 h b0 b4 b6 b13)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x536076 h r2 r3 r9 r10 r11 r13 r19)
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x144908 h r2 r3 r9 r10 r12 r13 r17)
  exact f1x655744 h b7 b8 b17 b19
theorem t1936 (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r9:R 1 5) (r10:R 1 6) (r11:R 2 3) (r12:R 2 4) (b0:B 0 1) (b1:B 0 2) (b6:B 1 2) (b7:B 1 3) (b8:B 1 4) : False:=by
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x531988 h r2 r4 r9 r10 r11 r12 r19)
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x138776 h r3 r4 r9 r10 r11 r12 r17)
  exact f1x655744 h b7 b8 b17 b19
theorem t1935 (r2:R 0 3) (r3:R 0 4) (r9:R 1 5) (r10:R 1 6) (r12:R 2 4) (b0:B 0 1) (b1:B 0 2) (b6:B 1 2) (b7:B 1 3) (b8:B 1 4) : False:=by
  have r11:R 2 3:=(h.co 2 3 (by decide)).resolve_right (fun b11 => f1x2179 h b0 b1 b7 b11)
  rcases h.co 0 5 (by decide) with r4|b4
  · exact t1936 h r2 r3 r4 r9 r10 r11 r12 b0 b1 b6 b7 b8
  · exact t1937 h r2 r3 r9 r10 r11 r12 b0 b1 b4 b6 b7 b8
theorem t1934 (r2:R 0 3) (r3:R 0 4) (r7:R 1 3) (r9:R 1 5) (r10:R 1 6) (r12:R 2 4) (b0:B 0 1) (b1:B 0 2) (b6:B 1 2) (b8:B 1 4) (b13:B 2 5) : False:=by
  have r4:R 0 5:=(h.co 0 5 (by decide)).resolve_right (fun b4 => f1x8273 h b0 b4 b6 b13)
  have r18:R 4 5:=(h.co 4 5 (by decide)).resolve_right (fun b18 => f1x270656 h b6 b8 b13 b18)
  have b14:B 2 6:=(h.co 2 6 (by decide)).resolve_left (fun r14 => f0x283796 h r2 r4 r7 r10 r12 r14 r18)
  have r5:R 0 6:=(h.co 0 6 (by decide)).resolve_right (fun b5 => f1x16481 h b0 b5 b6 b14)
  have b11:B 2 3:=(h.co 2 3 (by decide)).resolve_left (fun r11 => f0x269860 h r2 r5 r9 r10 r11 r12 r18)
  exact f1x26690 h b1 b6 b11 b13 b14
theorem t1933 (r2:R 0 3) (r3:R 0 4) (r7:R 1 3) (r9:R 1 5) (r10:R 1 6) (r12:R 2 4) (r13:R 2 5) (b0:B 0 1) (b1:B 0 2) (b5:B 0 6) (b6:B 1 2) (b8:B 1 4) (b17:B 3 6) (b20:B 5 6) : False:=by
  have r14:R 2 6:=(h.co 2 6 (by decide)).resolve_right (fun b14 => f1x16481 h b0 b5 b6 b14)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x549516 h r2 r3 r7 r9 r13 r14 r19)
  exact f1x524577 h b0 b5 b8 b19
theorem t1932 (r2:R 0 3) (r3:R 0 4) (r5:R 0 6) (r7:R 1 3) (r9:R 1 5) (r10:R 1 6) (r12:R 2 4) (r13:R 2 5) (b0:B 0 1) (b1:B 0 2) (b6:B 1 2) (b8:B 1 4) (b17:B 3 6) (b20:B 5 6) : False:=by
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x537252 h r2 r5 r7 r9 r12 r13 r19)
  have b15:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r15 => f0x46628 h r2 r5 r9 r10 r12 r13 r15)
  have b16:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r16 => f0x79016 h r3 r5 r7 r10 r12 r13 r16)
  exact f1x1671168 h b15 b16 b19 b20
theorem t1931 (r2:R 0 3) (r3:R 0 4) (r7:R 1 3) (r9:R 1 5) (r10:R 1 6) (r12:R 2 4) (r13:R 2 5) (b0:B 0 1) (b1:B 0 2) (b6:B 1 2) (b8:B 1 4) : False:=by
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1062028 h r2 r3 r7 r10 r12 r13 r20)
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x144908 h r2 r3 r9 r10 r12 r13 r17)
  rcases h.co 0 6 (by decide) with r5|b5
  · exact t1932 h r2 r3 r5 r7 r9 r10 r12 r13 b0 b1 b6 b8 b17 b20
  · exact t1933 h r2 r3 r7 r9 r10 r12 r13 b0 b1 b5 b6 b8 b17 b20
end A5.App.FQuadSeven
