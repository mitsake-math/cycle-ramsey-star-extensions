import A5AppQuadSevenT02
namespace A5.App.FQuadSeven
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t2002 (r3:R 0 4) (r5:R 0 6) (r6:R 1 2) (b0:B 0 1) (b1:B 0 2) (b2:B 0 3) (b4:B 0 5) : False:=by
  rcases h.co 3 5 (by decide) with r16|b16
  · exact t2003 h r3 r5 r6 r16 b0 b1 b2 b4
  · exact t2014 h r3 r5 r6 b0 b1 b2 b4 b16
theorem t2001 (r3:R 0 4) (b0:B 0 1) (b1:B 0 2) (b2:B 0 3) (b4:B 0 5) : False:=by
  have r5:R 0 6:=(h.co 0 6 (by decide)).resolve_right (fun b5 => f1x55 h b0 b1 b2 b4 b5)
  rcases h.co 1 2 (by decide) with r6|b6
  · exact t2002 h r3 r5 r6 b0 b1 b2 b4
  · exact t2017 h r3 r5 b0 b1 b2 b4 b6
theorem t2000 (r3:R 0 4) (r4:R 0 5) (r7:R 1 3) (r10:R 1 6) (r11:R 2 3) (r14:R 2 6) (b0:B 0 1) (b1:B 0 2) (b2:B 0 3) (b5:B 0 6) (b6:B 1 2) (b8:B 1 4) : False:=by
  have r12:R 2 4:=(h.co 2 4 (by decide)).resolve_right (fun b12 => f1x4355 h b0 b1 b8 b12)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1055896 h r3 r4 r7 r10 r11 r12 r20)
  have b16:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r16 => f0x87192 h r3 r4 r7 r10 r12 r14 r16)
  exact f1x1114148 h b2 b5 b16 b20
theorem t1999 (r3:R 0 4) (r4:R 0 5) (r7:R 1 3) (r8:R 1 4) (r10:R 1 6) (r11:R 2 3) (r14:R 2 6) (b0:B 0 1) (b1:B 0 2) (b2:B 0 3) (b5:B 0 6) (b6:B 1 2) : False:=by
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1067416 h r3 r4 r7 r8 r11 r14 r20)
  have b16:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r16 => f0x85272 h r3 r4 r8 r10 r11 r14 r16)
  exact f1x1114148 h b2 b5 b16 b20
theorem t1998 (r3:R 0 4) (r4:R 0 5) (r7:R 1 3) (r11:R 2 3) (b0:B 0 1) (b1:B 0 2) (b2:B 0 3) (b5:B 0 6) (b6:B 1 2) : False:=by
  have r14:R 2 6:=(h.co 2 6 (by decide)).resolve_right (fun b14 => f1x16481 h b0 b5 b6 b14)
  have r10:R 1 6:=(h.co 1 6 (by decide)).resolve_right (fun b10 => f1x1122 h b1 b5 b6 b10)
  rcases h.co 1 4 (by decide) with r8|b8
  · exact t1999 h r3 r4 r7 r8 r10 r11 r14 b0 b1 b2 b5 b6
  · exact t2000 h r3 r4 r7 r10 r11 r14 b0 b1 b2 b5 b6 b8
theorem t1997 (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r7:R 1 3) (r11:R 2 3) (r12:R 2 4) (r15:R 3 4) (b0:B 0 1) (b1:B 0 2) (b2:B 0 3) (b6:B 1 2) (b8:B 1 4) (b9:B 1 5) : False:=by
  have r13:R 2 5:=(h.co 2 5 (by decide)).resolve_right (fun b13 => f1x8707 h b0 b1 b9 b13)
  have b10:B 1 6:=(h.co 1 6 (by decide)).resolve_left (fun r10 => f0x46256 h r4 r5 r7 r10 r12 r13 r15)
  exact f1x1857 h b0 b6 b8 b9 b10
theorem t1996 (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r7:R 1 3) (r9:R 1 5) (r11:R 2 3) (r12:R 2 4) (r15:R 3 4) (b0:B 0 1) (b1:B 0 2) (b2:B 0 3) (b6:B 1 2) (b8:B 1 4) : False:=by
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1055400 h r3 r5 r7 r9 r11 r12 r20)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x531120 h r4 r5 r7 r9 r11 r12 r19)
  have b14:B 2 6:=(h.co 2 6 (by decide)).resolve_left (fun r14 => f0x53936 h r4 r5 r7 r9 r12 r14 r15)
  exact f1x540992 h b6 b8 b14 b19
theorem t1995 (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r7:R 1 3) (r11:R 2 3) (b0:B 0 1) (b1:B 0 2) (b2:B 0 3) (b6:B 1 2) (b8:B 1 4) : False:=by
  have r12:R 2 4:=(h.co 2 4 (by decide)).resolve_right (fun b12 => f1x4355 h b0 b1 b8 b12)
  have r15:R 3 4:=(h.co 3 4 (by decide)).resolve_right (fun b15 => f1x33029 h b0 b2 b8 b15)
  rcases h.co 1 5 (by decide) with r9|b9
  · exact t1996 h r3 r4 r5 r7 r9 r11 r12 r15 b0 b1 b2 b6 b8
  · exact t1997 h r3 r4 r5 r7 r11 r12 r15 b0 b1 b2 b6 b8 b9
theorem t1994 (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r7:R 1 3) (r8:R 1 4) (r11:R 2 3) (b0:B 0 1) (b1:B 0 2) (b2:B 0 3) (b6:B 1 2) (b13:B 2 5) : False:=by
  have r9:R 1 5:=(h.co 1 5 (by decide)).resolve_right (fun b9 => f1x8707 h b0 b1 b9 b13)
  have r16:R 3 5:=(h.co 3 5 (by decide)).resolve_right (fun b16 => f1x73734 h b1 b2 b13 b16)
  have b14:B 2 6:=(h.co 2 6 (by decide)).resolve_left (fun r14 => f0x84776 h r3 r5 r8 r9 r11 r14 r16)
  have r10:R 1 6:=(h.co 1 6 (by decide)).resolve_right (fun b10 => f1x17411 h b0 b1 b10 b14)
  have b12:B 2 4:=(h.co 2 4 (by decide)).resolve_left (fun r12 => f0x73256 h r3 r5 r9 r10 r11 r12 r16)
  exact f1x28738 h b1 b6 b12 b13 b14
theorem t1993 (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r7:R 1 3) (r8:R 1 4) (r11:R 2 3) (r13:R 2 5) (b0:B 0 1) (b1:B 0 2) (b2:B 0 3) (b6:B 1 2) (b10:B 1 6) (b19:B 4 6) (b20:B 5 6) : False:=by
  have r14:R 2 6:=(h.co 2 6 (by decide)).resolve_right (fun b14 => f1x17411 h b0 b1 b10 b14)
  have b16:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r16 => f0x90536 h r3 r5 r7 r8 r13 r14 r16)
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x156056 h r3 r4 r7 r8 r13 r14 r17)
  exact f1x132101 h b0 b2 b10 b17
theorem t1992 (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r7:R 1 3) (r8:R 1 4) (r10:R 1 6) (r11:R 2 3) (r13:R 2 5) (b0:B 0 1) (b1:B 0 2) (b2:B 0 3) (b6:B 1 2) (b19:B 4 6) (b20:B 5 6) : False:=by
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x142616 h r3 r4 r8 r10 r11 r13 r17)
  have b18:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r18 => f0x273576 h r3 r5 r7 r10 r11 r13 r18)
  have b15:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r15 => f0x44336 h r4 r5 r8 r10 r11 r13 r15)
  exact f1x1474560 h b15 b17 b18 b20
theorem t1991 (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r7:R 1 3) (r8:R 1 4) (r11:R 2 3) (r13:R 2 5) (b0:B 0 1) (b1:B 0 2) (b2:B 0 3) (b6:B 1 2) : False:=by
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1059240 h r3 r5 r7 r8 r11 r13 r20)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x534960 h r4 r5 r7 r8 r11 r13 r19)
  rcases h.co 1 6 (by decide) with r10|b10
  · exact t1992 h r3 r4 r5 r7 r8 r10 r11 r13 b0 b1 b2 b6 b19 b20
  · exact t1993 h r3 r4 r5 r7 r8 r11 r13 b0 b1 b2 b6 b10 b19 b20
end A5.App.FQuadSeven
