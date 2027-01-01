import A5AppQuadSevenT51
namespace A5.App.FQuadSeven
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t1414 (r1:R 0 2) (r4:R 0 5) (r7:R 1 3) (r8:R 1 4) (r17:R 3 6) (r19:R 4 6) (b0:B 0 1) (b2:B 0 3) (b3:B 0 4) (b5:B 0 6) (b6:B 1 2) : False:=by
  have r11:R 2 3:=(h.co 2 3 (by decide)).resolve_right (fun b11 => f1x2117 h b0 b2 b6 b11)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1575314 h r1 r4 r7 r8 r11 r19 r20)
  have b9:B 1 5:=(h.co 1 5 (by decide)).resolve_left (fun r9 => f0x658194 h r1 r4 r8 r9 r11 r17 r19)
  exact f1x1049121 h b0 b5 b9 b20
theorem t1413 (r1:R 0 2) (r4:R 0 5) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r17:R 3 6) (r19:R 4 6) (b0:B 0 1) (b2:B 0 3) (b3:B 0 4) (b5:B 0 6) : False:=by
  have b18:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r18 => f0x917714 h r1 r4 r6 r7 r17 r18 r19)
  have b16:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r16 => f0x721234 h r1 r4 r6 r8 r16 r17 r19)
  exact f1x327692 h b2 b3 b16 b18
theorem t1412 (r1:R 0 2) (r4:R 0 5) (r7:R 1 3) (r8:R 1 4) (r17:R 3 6) (r19:R 4 6) (b0:B 0 1) (b2:B 0 3) (b3:B 0 4) (b5:B 0 6) : False:=by
  rcases h.co 1 2 (by decide) with r6|b6
  · exact t1413 h r1 r4 r6 r7 r8 r17 r19 b0 b2 b3 b5
  · exact t1414 h r1 r4 r7 r8 r17 r19 b0 b2 b3 b5 b6
theorem t1411 (r1:R 0 2) (r4:R 0 5) (r7:R 1 3) (r8:R 1 4) (r17:R 3 6) (b0:B 0 1) (b2:B 0 3) (b3:B 0 4) (b5:B 0 6) : False:=by
  rcases h.co 4 6 (by decide) with r19|b19
  · exact t1412 h r1 r4 r7 r8 r17 r19 b0 b2 b3 b5
  · exact t1415 h r1 r4 r7 r8 r17 b0 b2 b3 b5 b19
theorem t1410 (r1:R 0 2) (r4:R 0 5) (r7:R 1 3) (r8:R 1 4) (b0:B 0 1) (b2:B 0 3) (b3:B 0 4) (b5:B 0 6) : False:=by
  rcases h.co 3 6 (by decide) with r17|b17
  · exact t1411 h r1 r4 r7 r8 r17 b0 b2 b3 b5
  · exact t1418 h r1 r4 r7 r8 b0 b2 b3 b5 b17
theorem t1409 (r1:R 0 2) (r2:R 0 3) (r4:R 0 5) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r10:R 1 6) (r14:R 2 6) (b0:B 0 1) (b3:B 0 4) (b5:B 0 6) (b12:B 2 4) (b18:B 4 5) (b19:B 4 6) : False:=by
  have r9:R 1 5:=(h.co 1 5 (by decide)).resolve_right (fun b9 => f1x262665 h b0 b3 b9 b18)
  have r20:R 5 6:=(h.co 5 6 (by decide)).resolve_right (fun b20 => f1x1310760 h b3 b5 b18 b20)
  have b15:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r15 => f0x1098502 h r1 r2 r8 r9 r14 r15 r20)
  exact f1x823304 h b3 b12 b15 b18 b19
theorem t1408 (r1:R 0 2) (r2:R 0 3) (r4:R 0 5) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r10:R 1 6) (r14:R 2 6) (r18:R 4 5) (b0:B 0 1) (b3:B 0 4) (b5:B 0 6) (b12:B 2 4) (b19:B 4 6) : False:=by
  have b15:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r15 => f0x312466 h r1 r4 r7 r10 r14 r15 r18)
  have b16:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r16 => f0x345350 h r1 r2 r8 r10 r14 r16 r18)
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x410002 h r1 r4 r7 r8 r14 r17 r18)
  exact f1x163880 h b3 b5 b15 b17
theorem t1407 (r1:R 0 2) (r2:R 0 3) (r4:R 0 5) (r7:R 1 3) (r8:R 1 4) (r10:R 1 6) (b0:B 0 1) (b3:B 0 4) (b5:B 0 6) (b12:B 2 4) (b19:B 4 6) : False:=by
  have r6:R 1 2:=(h.co 1 2 (by decide)).resolve_right (fun b6 => f1x4169 h b0 b3 b6 b12)
  have r14:R 2 6:=(h.co 2 6 (by decide)).resolve_right (fun b14 => f1x20520 h b3 b5 b12 b14)
  rcases h.co 4 5 (by decide) with r18|b18
  · exact t1408 h r1 r2 r4 r6 r7 r8 r10 r14 r18 b0 b3 b5 b12 b19
  · exact t1409 h r1 r2 r4 r6 r7 r8 r10 r14 b0 b3 b5 b12 b18 b19
theorem t1406 (r1:R 0 2) (r2:R 0 3) (r4:R 0 5) (r7:R 1 3) (r8:R 1 4) (r10:R 1 6) (r12:R 2 4) (b0:B 0 1) (b3:B 0 4) (b5:B 0 6) (b19:B 4 6) (b20:B 5 6) : False:=by
  have r9:R 1 5:=(h.co 1 5 (by decide)).resolve_right (fun b9 => f1x1049121 h b0 b5 b9 b20)
  have r18:R 4 5:=(h.co 4 5 (by decide)).resolve_right (fun b18 => f1x1310760 h b3 b5 b18 b20)
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x398854 h r1 r2 r9 r10 r12 r17 r18)
  have b14:B 2 6:=(h.co 2 6 (by decide)).resolve_left (fun r14 => f0x283796 h r2 r4 r7 r10 r12 r14 r18)
  exact f1x1720352 h b5 b14 b17 b19 b20
theorem t1405 (r1:R 0 2) (r2:R 0 3) (r4:R 0 5) (r7:R 1 3) (r8:R 1 4) (r10:R 1 6) (r12:R 2 4) (r20:R 5 6) (b0:B 0 1) (b3:B 0 4) (b5:B 0 6) (b19:B 4 6) : False:=by
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x1184146 h r1 r4 r7 r8 r12 r17 r20)
  have b16:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r16 => f0x1119494 h r1 r2 r8 r10 r12 r16 r20)
  have b15:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r15 => f0x1086610 h r1 r4 r7 r10 r12 r15 r20)
  exact f1x163880 h b3 b5 b15 b17
theorem t1404 (r1:R 0 2) (r2:R 0 3) (r4:R 0 5) (r7:R 1 3) (r8:R 1 4) (r10:R 1 6) (r12:R 2 4) (b0:B 0 1) (b3:B 0 4) (b5:B 0 6) (b19:B 4 6) : False:=by
  rcases h.co 5 6 (by decide) with r20|b20
  · exact t1405 h r1 r2 r4 r7 r8 r10 r12 r20 b0 b3 b5 b19
  · exact t1406 h r1 r2 r4 r7 r8 r10 r12 b0 b3 b5 b19 b20
theorem t1403 (r1:R 0 2) (r2:R 0 3) (r4:R 0 5) (r7:R 1 3) (r8:R 1 4) (b0:B 0 1) (b3:B 0 4) (b5:B 0 6) (b19:B 4 6) : False:=by
  have r10:R 1 6:=(h.co 1 6 (by decide)).resolve_right (fun b10 => f1x525321 h b0 b3 b10 b19)
  rcases h.co 2 4 (by decide) with r12|b12
  · exact t1404 h r1 r2 r4 r7 r8 r10 r12 b0 b3 b5 b19
  · exact t1407 h r1 r2 r4 r7 r8 r10 b0 b3 b5 b12 b19
end A5.App.FQuadSeven
