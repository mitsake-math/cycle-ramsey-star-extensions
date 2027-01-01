import A5AppQuadStarT25
namespace A5.App.FQuadStar
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t878 (r0:R 0 1) (r3:R 0 4) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r11:R 2 3) (b2:B 0 3) (b4:B 0 5) (b9:B 1 5) (b13:B 2 5) (b14:B 2 6) (b17:B 3 6) : False:=by
  have r1:R 0 2:=(h.co 0 2 (by decide) (by decide)).resolve_right (fun b1 => f1x147462 h b1 b2 b14 b17)
  have r10:R 1 6:=(h.co 1 6 (by decide) (by decide)).resolve_right (fun b10 => f1x26112 h b9 b10 b13 b14)
  have b19:B 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_left (fun r19 => f0x527498 h r1 r3 r7 r10 r11 r19)
  have b12:B 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_left (fun r12 => f0x7336 h r3 r5 r7 r10 r11 r12)
  have b15:B 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_left (fun r15 => f0x35944 h r3 r5 r6 r10 r11 r15)
  exact f1x184320 h b12 b14 b15 b17
theorem t877 (r0:R 0 1) (r3:R 0 4) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r11:R 2 3) (r14:R 2 6) (b2:B 0 3) (b4:B 0 5) (b9:B 1 5) (b13:B 2 5) (b17:B 3 6) : False:=by
  have b19:B 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_left (fun r19 => f0x542857 h r0 r3 r7 r11 r14 r19)
  have b8:B 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_left (fun r8 => f0x18856 h r3 r5 r7 r8 r11 r14)
  have b15:B 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_left (fun r15 => f0x49384 h r3 r5 r6 r7 r14 r15)
  have r18:R 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_right (fun b18 => f1x294932 h b2 b4 b15 b18)
  have b16:B 3 5:=(h.co 3 5 (by decide) (by decide)).resolve_left (fun r16 => f0x329801 h r0 r3 r6 r11 r16 r18)
  exact f1x99072 h b8 b9 b15 b16
theorem t876 (r0:R 0 1) (r3:R 0 4) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r11:R 2 3) (b2:B 0 3) (b4:B 0 5) (b9:B 1 5) (b13:B 2 5) (b17:B 3 6) : False:=by
  rcases h.co 2 6 (by decide) (by decide) with r14|b14
  · exact t877 h r0 r3 r5 r6 r7 r11 r14 b2 b4 b9 b13 b17
  · exact t878 h r0 r3 r5 r6 r7 r11 b2 b4 b9 b13 b14 b17
theorem t875 (r0:R 0 1) (r3:R 0 4) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r11:R 2 3) (r17:R 3 6) (b2:B 0 3) (b4:B 0 5) (b9:B 1 5) (b13:B 2 5) : False:=by
  have b19:B 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_left (fun r19 => f0x657481 h r0 r3 r6 r11 r17 r19)
  have b8:B 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_left (fun r8 => f0x133480 h r3 r5 r6 r8 r11 r17)
  have b12:B 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_left (fun r12 => f0x135400 h r3 r5 r6 r7 r12 r17)
  exact f1x13056 h b8 b9 b12 b13
theorem t874 (r0:R 0 1) (r3:R 0 4) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r11:R 2 3) (b2:B 0 3) (b4:B 0 5) (b9:B 1 5) (b13:B 2 5) : False:=by
  rcases h.co 3 6 (by decide) (by decide) with r17|b17
  · exact t875 h r0 r3 r5 r6 r7 r11 r17 b2 b4 b9 b13
  · exact t876 h r0 r3 r5 r6 r7 r11 b2 b4 b9 b13 b17
theorem t873 (r3:R 0 4) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r11:R 2 3) (b2:B 0 3) (b4:B 0 5) (b9:B 1 5) (b13:B 2 5) : False:=by
  rcases h.co 0 1 (by decide) (by decide) with r0|b0
  · exact t874 h r0 r3 r5 r6 r7 r11 b2 b4 b9 b13
  · exact t879 h r3 r5 r6 r7 r11 b0 b2 b4 b9 b13
theorem t872 (r5:R 0 6) (r6:R 1 2) (b2:B 0 3) (b4:B 0 5) (b9:B 1 5) (b13:B 2 5) : False:=by
  have r7:R 1 3:=(h.co 1 3 (by decide) (by decide)).resolve_right (fun b7 => f1x660 h b2 b4 b7 b9)
  have r11:R 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_right (fun b11 => f1x10260 h b2 b4 b11 b13)
  rcases h.co 0 4 (by decide) (by decide) with r3|b3
  · exact t873 h r3 r5 r6 r7 r11 b2 b4 b9 b13
  · exact t880 h r5 r6 r7 r11 b2 b3 b4 b9 b13
theorem t871 (r2:R 0 3) (r3:R 0 4) (r5:R 0 6) (r6:R 1 2) (r11:R 2 3) (r12:R 2 4) (r14:R 2 6) (b4:B 0 5) (b7:B 1 3) (b8:B 1 4) (b9:B 1 5) (b10:B 1 6) (b13:B 2 5) (b16:B 3 5) : False:=by
  have r0:R 0 1:=(h.co 0 1 (by decide) (by decide)).resolve_right (fun b0 => f1x65681 h b0 b4 b7 b16)
  have r18:R 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_right (fun b18 => f1x328064 h b7 b8 b16 b18)
  have r15:R 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_right (fun b15 => f1x99072 h b8 b9 b15 b16)
  have b19:B 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_left (fun r19 => f0x559201 h r0 r5 r6 r11 r15 r19)
  have b17:B 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_left (fun r17 => f0x168033 h r0 r5 r6 r12 r15 r17)
  exact f1x655744 h b7 b8 b17 b19
theorem t870 (r2:R 0 3) (r3:R 0 4) (r5:R 0 6) (r6:R 1 2) (r11:R 2 3) (r12:R 2 4) (r14:R 2 6) (r16:R 3 5) (b4:B 0 5) (b7:B 1 3) (b8:B 1 4) (b9:B 1 5) (b10:B 1 6) (b13:B 2 5) : False:=by
  have b18:B 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_left (fun r18 => f0x348196 h r2 r5 r12 r14 r16 r18)
  have r0:R 0 1:=(h.co 0 1 (by decide) (by decide)).resolve_right (fun b0 => f1x262417 h b0 b4 b8 b18)
  have r15:R 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_right (fun b15 => f1x295552 h b7 b9 b15 b18)
  have b19:B 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_left (fun r19 => f0x559201 h r0 r5 r6 r11 r15 r19)
  exact f1x787968 h b9 b10 b18 b19
theorem t869 (r2:R 0 3) (r3:R 0 4) (r5:R 0 6) (r6:R 1 2) (r11:R 2 3) (r12:R 2 4) (b4:B 0 5) (b7:B 1 3) (b8:B 1 4) (b9:B 1 5) (b10:B 1 6) (b13:B 2 5) : False:=by
  have r14:R 2 6:=(h.co 2 6 (by decide) (by decide)).resolve_right (fun b14 => f1x26112 h b9 b10 b13 b14)
  rcases h.co 3 5 (by decide) (by decide) with r16|b16
  · exact t870 h r2 r3 r5 r6 r11 r12 r14 r16 b4 b7 b8 b9 b10 b13
  · exact t871 h r2 r3 r5 r6 r11 r12 r14 b4 b7 b8 b9 b10 b13 b16
theorem t868 (r2:R 0 3) (r3:R 0 4) (r5:R 0 6) (r6:R 1 2) (r10:R 1 6) (r11:R 2 3) (r12:R 2 4) (b4:B 0 5) (b7:B 1 3) (b8:B 1 4) (b9:B 1 5) (b13:B 2 5) : False:=by
  have b19:B 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_left (fun r19 => f0x527436 h r2 r3 r6 r10 r11 r19)
  have b15:B 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_left (fun r15 => f0x37988 h r2 r5 r6 r10 r12 r15)
  have b17:B 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_left (fun r17 => f0x136268 h r2 r3 r6 r10 r12 r17)
  exact f1x655744 h b7 b8 b17 b19
theorem t867 (r2:R 0 3) (r3:R 0 4) (r5:R 0 6) (r6:R 1 2) (r12:R 2 4) (b4:B 0 5) (b7:B 1 3) (b8:B 1 4) (b9:B 1 5) (b13:B 2 5) : False:=by
  have r11:R 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_right (fun b11 => f1x10880 h b7 b9 b11 b13)
  rcases h.co 1 6 (by decide) (by decide) with r10|b10
  · exact t868 h r2 r3 r5 r6 r10 r11 r12 b4 b7 b8 b9 b13
  · exact t869 h r2 r3 r5 r6 r11 r12 b4 b7 b8 b9 b10 b13
end A5.App.FQuadStar
