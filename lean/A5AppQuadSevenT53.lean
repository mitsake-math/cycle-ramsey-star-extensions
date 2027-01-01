import A5AppQuadSevenT52
namespace A5.App.FQuadSeven
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t1402 (r1:R 0 2) (r2:R 0 3) (r4:R 0 5) (r7:R 1 3) (r8:R 1 4) (r19:R 4 6) (b0:B 0 1) (b3:B 0 4) (b5:B 0 6) (b14:B 2 6) : False:=by
  have r6:R 1 2:=(h.co 1 2 (by decide)).resolve_right (fun b6 => f1x16481 h b0 b5 b6 b14)
  have r12:R 2 4:=(h.co 2 4 (by decide)).resolve_right (fun b12 => f1x20520 h b3 b5 b12 b14)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1577172 h r2 r4 r6 r7 r12 r19 r20)
  have r9:R 1 5:=(h.co 1 5 (by decide)).resolve_right (fun b9 => f1x1049121 h b0 b5 b9 b20)
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x660114 h r1 r4 r7 r9 r12 r17 r19)
  have r15:R 3 4:=(h.co 3 4 (by decide)).resolve_right (fun b15 => f1x163880 h b3 b5 b15 b17)
  have r18:R 4 5:=(h.co 4 5 (by decide)).resolve_right (fun b18 => f1x1310760 h b3 b5 b18 b20)
  have r10:R 1 6:=(h.co 1 6 (by decide)).resolve_right (fun b10 => f1x1197088 h b5 b10 b14 b17 b20)
  have b16:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r16 => f0x623698 h r1 r4 r6 r10 r15 r16 r19)
  have b11:B 2 3:=(h.co 2 3 (by decide)).resolve_left (fun r11 => f0x789650 h r1 r4 r7 r10 r11 r18 r19)
  exact f1x1132544 h b11 b14 b16 b20
theorem t1401 (r1:R 0 2) (r2:R 0 3) (r4:R 0 5) (r7:R 1 3) (r8:R 1 4) (r14:R 2 6) (r19:R 4 6) (b0:B 0 1) (b3:B 0 4) (b5:B 0 6) (b13:B 2 5) (b16:B 3 5) (b18:B 4 5) : False:=by
  have r9:R 1 5:=(h.co 1 5 (by decide)).resolve_right (fun b9 => f1x262665 h b0 b3 b9 b18)
  have b15:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r15 => f0x574098 h r1 r4 r7 r9 r14 r15 r19)
  have b11:B 2 3:=(h.co 2 3 (by decide)).resolve_left (fun r11 => f0x543508 h r2 r4 r8 r9 r11 r14 r19)
  exact f1x305152 h b11 b13 b15 b18
theorem t1400 (r1:R 0 2) (r2:R 0 3) (r4:R 0 5) (r7:R 1 3) (r8:R 1 4) (r14:R 2 6) (r18:R 4 5) (r19:R 4 6) (b0:B 0 1) (b3:B 0 4) (b5:B 0 6) (b13:B 2 5) (b16:B 3 5) : False:=by
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x410002 h r1 r4 r7 r8 r14 r17 r18)
  have b9:B 1 5:=(h.co 1 5 (by decide)).resolve_left (fun r9 => f0x803462 h r1 r2 r7 r9 r14 r18 r19)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1327494 h r1 r2 r7 r8 r14 r18 r20)
  exact f1x1049121 h b0 b5 b9 b20
theorem t1399 (r1:R 0 2) (r2:R 0 3) (r4:R 0 5) (r7:R 1 3) (r8:R 1 4) (r14:R 2 6) (r19:R 4 6) (b0:B 0 1) (b3:B 0 4) (b5:B 0 6) : False:=by
  have b16:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r16 => f0x606610 h r1 r4 r7 r8 r14 r16 r19)
  have b13:B 2 5:=(h.co 2 5 (by decide)).resolve_left (fun r13 => f0x549268 h r2 r4 r7 r8 r13 r14 r19)
  rcases h.co 4 5 (by decide) with r18|b18
  · exact t1400 h r1 r2 r4 r7 r8 r14 r18 r19 b0 b3 b5 b13 b16
  · exact t1401 h r1 r2 r4 r7 r8 r14 r19 b0 b3 b5 b13 b16 b18
theorem t1398 (r1:R 0 2) (r2:R 0 3) (r4:R 0 5) (r7:R 1 3) (r8:R 1 4) (r19:R 4 6) (b0:B 0 1) (b3:B 0 4) (b5:B 0 6) : False:=by
  rcases h.co 2 6 (by decide) with r14|b14
  · exact t1399 h r1 r2 r4 r7 r8 r14 r19 b0 b3 b5
  · exact t1402 h r1 r2 r4 r7 r8 r19 b0 b3 b5 b14
theorem t1397 (r1:R 0 2) (r2:R 0 3) (r4:R 0 5) (r7:R 1 3) (r8:R 1 4) (b0:B 0 1) (b3:B 0 4) (b5:B 0 6) : False:=by
  rcases h.co 4 6 (by decide) with r19|b19
  · exact t1398 h r1 r2 r4 r7 r8 r19 b0 b3 b5
  · exact t1403 h r1 r2 r4 r7 r8 b0 b3 b5 b19
theorem t1396 (r1:R 0 2) (r4:R 0 5) (r7:R 1 3) (r8:R 1 4) (b0:B 0 1) (b3:B 0 4) (b5:B 0 6) : False:=by
  rcases h.co 0 3 (by decide) with r2|b2
  · exact t1397 h r1 r2 r4 r7 r8 b0 b3 b5
  · exact t1410 h r1 r4 r7 r8 b0 b2 b3 b5
theorem t1395 (r1:R 0 2) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r12:R 2 4) (b0:B 0 1) (b2:B 0 3) (b3:B 0 4) (b11:B 2 3) (b15:B 3 4) (b16:B 3 5) : False:=by
  have r9:R 1 5:=(h.co 1 5 (by decide)).resolve_right (fun b9 => f1x66053 h b0 b2 b9 b16)
  have r18:R 4 5:=(h.co 4 5 (by decide)).resolve_right (fun b18 => f1x327692 h b2 b3 b16 b18)
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x397986 h r1 r5 r7 r9 r12 r17 r18)
  exact f1x231428 h b2 b11 b15 b16 b17
theorem t1394 (r1:R 0 2) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r12:R 2 4) (r16:R 3 5) (b0:B 0 1) (b2:B 0 3) (b3:B 0 4) (b11:B 2 3) (b15:B 3 4) : False:=by
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1118626 h r1 r5 r7 r8 r12 r16 r20)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x594160 h r4 r5 r6 r7 r12 r16 r19)
  have b14:B 2 6:=(h.co 2 6 (by decide)).resolve_left (fun r14 => f0x86448 h r4 r5 r7 r8 r12 r14 r16)
  exact f1x575488 h b11 b14 b15 b19
theorem t1393 (r1:R 0 2) (r4:R 0 5) (r5:R 0 6) (r7:R 1 3) (r8:R 1 4) (b0:B 0 1) (b2:B 0 3) (b3:B 0 4) (b11:B 2 3) (b15:B 3 4) : False:=by
  have r6:R 1 2:=(h.co 1 2 (by decide)).resolve_right (fun b6 => f1x2117 h b0 b2 b6 b11)
  have r12:R 2 4:=(h.co 2 4 (by decide)).resolve_right (fun b12 => f1x6156 h b2 b3 b11 b12)
  rcases h.co 3 5 (by decide) with r16|b16
  · exact t1394 h r1 r4 r5 r6 r7 r8 r12 r16 b0 b2 b3 b11 b15
  · exact t1395 h r1 r4 r5 r6 r7 r8 r12 b0 b2 b3 b11 b15 b16
theorem t1392 (r1:R 0 2) (r4:R 0 5) (r5:R 0 6) (r7:R 1 3) (r8:R 1 4) (r11:R 2 3) (b0:B 0 1) (b2:B 0 3) (b3:B 0 4) (b15:B 3 4) (b18:B 4 5) : False:=by
  have r9:R 1 5:=(h.co 1 5 (by decide)).resolve_right (fun b9 => f1x262665 h b0 b3 b9 b18)
  have r16:R 3 5:=(h.co 3 5 (by decide)).resolve_right (fun b16 => f1x327692 h b2 b3 b16 b18)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x592674 h r1 r5 r8 r9 r11 r16 r19)
  have r10:R 1 6:=(h.co 1 6 (by decide)).resolve_right (fun b10 => f1x525321 h b0 b3 b10 b19)
  have b12:B 2 4:=(h.co 2 4 (by decide)).resolve_left (fun r12 => f0x73008 h r4 r5 r8 r10 r11 r12 r16)
  exact f1x823304 h b3 b12 b15 b18 b19
theorem t1391 (r1:R 0 2) (r4:R 0 5) (r5:R 0 6) (r7:R 1 3) (r8:R 1 4) (r11:R 2 3) (r18:R 4 5) (b0:B 0 1) (b2:B 0 3) (b3:B 0 4) (b14:B 2 6) (b15:B 3 4) (b17:B 3 6) (b20:B 5 6) : False:=by
  have r10:R 1 6:=(h.co 1 6 (by decide)).resolve_right (fun b10 => f1x132101 h b0 b2 b10 b17)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x789650 h r1 r4 r7 r10 r11 r18 r19)
  exact f1x655372 h b2 b3 b17 b19
end A5.App.FQuadSeven
