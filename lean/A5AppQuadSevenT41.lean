import A5AppQuadSevenT40
namespace A5.App.FQuadSeven
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t1546 (r1:R 0 2) (r2:R 0 3) (r8:R 1 4) (r9:R 1 5) (b0:B 0 1) (b7:B 1 3) (b10:B 1 6) : False:=by
  rcases h.co 1 2 (by decide) with r6|b6
  · exact t1547 h r1 r2 r6 r8 r9 b0 b7 b10
  · exact t1560 h r1 r2 r8 r9 b0 b6 b7 b10
theorem t1545 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r8:R 1 4) (r9:R 1 5) (r10:R 1 6) (r15:R 3 4) (b0:B 0 1) (b6:B 1 2) (b7:B 1 3) (b11:B 2 3) (b12:B 2 4) (b13:B 2 5) : False:=by
  have r4:R 0 5:=(h.co 0 5 (by decide)).resolve_right (fun b4 => f1x8273 h b0 b4 b6 b13)
  have r16:R 3 5:=(h.co 3 5 (by decide)).resolve_right (fun b16 => f1x73920 h b6 b7 b13 b16)
  have b14:B 2 6:=(h.co 2 6 (by decide)).resolve_left (fun r14 => f0x115986 h r1 r4 r8 r10 r14 r15 r16)
  exact f1x30784 h b6 b11 b12 b13 b14
theorem t1544 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r8:R 1 4) (r9:R 1 5) (r10:R 1 6) (r13:R 2 5) (r15:R 3 4) (b0:B 0 1) (b6:B 1 2) (b7:B 1 3) (b11:B 2 3) (b12:B 2 4) : False:=by
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x173578 h r1 r3 r9 r10 r13 r15 r17)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x566790 h r1 r2 r9 r10 r13 r15 r19)
  exact f1x661504 h b11 b12 b17 b19
theorem t1543 (r1:R 0 2) (r2:R 0 3) (r8:R 1 4) (r9:R 1 5) (r10:R 1 6) (b0:B 0 1) (b6:B 1 2) (b7:B 1 3) (b11:B 2 3) (b12:B 2 4) : False:=by
  have r3:R 0 4:=(h.co 0 4 (by decide)).resolve_right (fun b3 => f1x4169 h b0 b3 b6 b12)
  have r15:R 3 4:=(h.co 3 4 (by decide)).resolve_right (fun b15 => f1x37056 h b6 b7 b12 b15)
  rcases h.co 2 5 (by decide) with r13|b13
  · exact t1544 h r1 r2 r3 r8 r9 r10 r13 r15 b0 b6 b7 b11 b12
  · exact t1545 h r1 r2 r3 r8 r9 r10 r15 b0 b6 b7 b11 b12 b13
theorem t1542 (r1:R 0 2) (r2:R 0 3) (r8:R 1 4) (r9:R 1 5) (r10:R 1 6) (r12:R 2 4) (b0:B 0 1) (b6:B 1 2) (b7:B 1 3) (b11:B 2 3) (b16:B 3 5) : False:=by
  have r4:R 0 5:=(h.co 0 5 (by decide)).resolve_right (fun b4 => f1x65681 h b0 b4 b7 b16)
  have r13:R 2 5:=(h.co 2 5 (by decide)).resolve_right (fun b13 => f1x73920 h b6 b7 b13 b16)
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x144660 h r2 r4 r8 r10 r12 r13 r17)
  have r5:R 0 6:=(h.co 0 6 (by decide)).resolve_right (fun b5 => f1x131233 h b0 b5 b7 b17)
  have b15:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r15 => f0x46628 h r2 r5 r9 r10 r12 r13 r15)
  exact f1x231552 h b7 b11 b15 b16 b17
theorem t1541 (r1:R 0 2) (r2:R 0 3) (r8:R 1 4) (r9:R 1 5) (r10:R 1 6) (r12:R 2 4) (r16:R 3 5) (b0:B 0 1) (b6:B 1 2) (b7:B 1 3) (b11:B 2 3) (b14:B 2 6) (b19:B 4 6) (b20:B 5 6) : False:=by
  have r5:R 0 6:=(h.co 0 6 (by decide)).resolve_right (fun b5 => f1x16481 h b0 b5 b6 b14)
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x201506 h r1 r5 r8 r9 r12 r16 r17)
  exact f1x147648 h b6 b7 b14 b17
theorem t1540 (r1:R 0 2) (r2:R 0 3) (r8:R 1 4) (r9:R 1 5) (r10:R 1 6) (r12:R 2 4) (r14:R 2 6) (r16:R 3 5) (b0:B 0 1) (b6:B 1 2) (b7:B 1 3) (b11:B 2 3) (b19:B 4 6) (b20:B 5 6) : False:=by
  have b18:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r18 => f0x345350 h r1 r2 r8 r10 r14 r16 r18)
  have b5:B 0 6:=(h.co 0 6 (by decide)).resolve_left (fun r5 => f0x86820 h r2 r5 r8 r9 r12 r14 r16)
  have b3:B 0 4:=(h.co 0 4 (by decide)).resolve_left (fun r3 => f0x87564 h r2 r3 r9 r10 r12 r14 r16)
  exact f1x1310760 h b3 b5 b18 b20
theorem t1539 (r1:R 0 2) (r2:R 0 3) (r8:R 1 4) (r9:R 1 5) (r10:R 1 6) (r12:R 2 4) (r16:R 3 5) (b0:B 0 1) (b6:B 1 2) (b7:B 1 3) (b11:B 2 3) : False:=by
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1119494 h r1 r2 r8 r10 r12 r16 r20)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x595462 h r1 r2 r9 r10 r12 r16 r19)
  rcases h.co 2 6 (by decide) with r14|b14
  · exact t1540 h r1 r2 r8 r9 r10 r12 r14 r16 b0 b6 b7 b11 b19 b20
  · exact t1541 h r1 r2 r8 r9 r10 r12 r16 b0 b6 b7 b11 b14 b19 b20
theorem t1538 (r1:R 0 2) (r2:R 0 3) (r8:R 1 4) (r9:R 1 5) (r10:R 1 6) (r12:R 2 4) (b0:B 0 1) (b6:B 1 2) (b7:B 1 3) (b11:B 2 3) : False:=by
  rcases h.co 3 5 (by decide) with r16|b16
  · exact t1539 h r1 r2 r8 r9 r10 r12 r16 b0 b6 b7 b11
  · exact t1542 h r1 r2 r8 r9 r10 r12 b0 b6 b7 b11 b16
theorem t1537 (r1:R 0 2) (r2:R 0 3) (r8:R 1 4) (r9:R 1 5) (r10:R 1 6) (b0:B 0 1) (b6:B 1 2) (b7:B 1 3) (b11:B 2 3) : False:=by
  rcases h.co 2 4 (by decide) with r12|b12
  · exact t1538 h r1 r2 r8 r9 r10 r12 b0 b6 b7 b11
  · exact t1543 h r1 r2 r8 r9 r10 b0 b6 b7 b11 b12
theorem t1536 (r1:R 0 2) (r2:R 0 3) (r8:R 1 4) (r9:R 1 5) (r10:R 1 6) (r11:R 2 3) (r12:R 2 4) (r15:R 3 4) (b0:B 0 1) (b3:B 0 4) (b4:B 0 5) (b6:B 1 2) (b7:B 1 3) : False:=by
  have r13:R 2 5:=(h.co 2 5 (by decide)).resolve_right (fun b13 => f1x8273 h b0 b4 b6 b13)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x566790 h r1 r2 r9 r10 r13 r15 r19)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1090822 h r1 r2 r8 r10 r13 r15 r20)
  exact f1x1572888 h b3 b4 b19 b20
theorem t1535 (r1:R 0 2) (r2:R 0 3) (r4:R 0 5) (r8:R 1 4) (r9:R 1 5) (r10:R 1 6) (r11:R 2 3) (r12:R 2 4) (r15:R 3 4) (b0:B 0 1) (b3:B 0 4) (b6:B 1 2) (b7:B 1 3) : False:=by
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1084690 h r1 r4 r8 r10 r11 r15 r20)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x560658 h r1 r4 r9 r10 r11 r15 r19)
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x169490 h r1 r4 r9 r10 r12 r15 r17)
  have b14:B 2 6:=(h.co 2 6 (by decide)).resolve_left (fun r14 => f0x54804 h r2 r4 r9 r10 r12 r14 r15)
  exact f1x147648 h b6 b7 b14 b17
end A5.App.FQuadSeven
