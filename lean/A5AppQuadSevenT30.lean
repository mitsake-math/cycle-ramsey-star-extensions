import A5AppQuadSevenT29
namespace A5.App.FQuadSeven
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t1678 (r1:R 0 2) (r5:R 0 6) (r6:R 1 2) (r9:R 1 5) (r15:R 3 4) (b0:B 0 1) (b7:B 1 3) (b8:B 1 4) (b10:B 1 6) (b17:B 3 6) : False:=by
  have r2:R 0 3:=(h.co 0 3 (by decide)).resolve_right (fun b2 => f1x132101 h b0 b2 b10 b17)
  have r19:R 4 6:=(h.co 4 6 (by decide)).resolve_right (fun b19 => f1x655744 h b7 b8 b17 b19)
  have b16:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r16 => f0x623202 h r1 r5 r6 r9 r15 r16 r19)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1606214 h r1 r2 r6 r9 r15 r19 r20)
  exact f1x1115264 h b7 b10 b16 b20
theorem t1677 (r1:R 0 2) (r5:R 0 6) (r6:R 1 2) (r9:R 1 5) (r15:R 3 4) (r17:R 3 6) (b0:B 0 1) (b7:B 1 3) (b8:B 1 4) (b10:B 1 6) : False:=by
  have b18:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r18 => f0x426594 h r1 r5 r6 r9 r15 r17 r18)
  have r4:R 0 5:=(h.co 0 5 (by decide)).resolve_right (fun b4 => f1x262417 h b0 b4 b8 b18)
  have b12:B 2 4:=(h.co 2 4 (by decide)).resolve_left (fun r12 => f0x168560 h r4 r5 r6 r9 r12 r15 r17)
  have r11:R 2 3:=(h.co 2 3 (by decide)).resolve_right (fun b11 => f1x6528 h b7 b8 b11 b12)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x559728 h r4 r5 r6 r9 r11 r15 r19)
  have r3:R 0 4:=(h.co 0 4 (by decide)).resolve_right (fun b3 => f1x525321 h b0 b3 b10 b19)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1213002 h r1 r3 r6 r9 r15 r17 r20)
  exact f1x1312000 h b8 b10 b18 b20
theorem t1676 (r1:R 0 2) (r5:R 0 6) (r6:R 1 2) (r9:R 1 5) (r15:R 3 4) (b0:B 0 1) (b7:B 1 3) (b8:B 1 4) (b10:B 1 6) : False:=by
  rcases h.co 3 6 (by decide) with r17|b17
  · exact t1677 h r1 r5 r6 r9 r15 r17 b0 b7 b8 b10
  · exact t1678 h r1 r5 r6 r9 r15 b0 b7 b8 b10 b17
theorem t1675 (r1:R 0 2) (r6:R 1 2) (r9:R 1 5) (r15:R 3 4) (b0:B 0 1) (b7:B 1 3) (b8:B 1 4) (b10:B 1 6) : False:=by
  rcases h.co 0 6 (by decide) with r5|b5
  · exact t1676 h r1 r5 r6 r9 r15 b0 b7 b8 b10
  · exact t1679 h r1 r6 r9 r15 b0 b5 b7 b8 b10
theorem t1674 (r1:R 0 2) (r9:R 1 5) (b0:B 0 1) (b7:B 1 3) (b8:B 1 4) (b10:B 1 6) : False:=by
  have r6:R 1 2:=(h.co 1 2 (by decide)).resolve_right (fun b6 => f1x1473 h b0 b6 b7 b8 b10)
  rcases h.co 3 4 (by decide) with r15|b15
  · exact t1675 h r1 r6 r9 r15 b0 b7 b8 b10
  · exact t1680 h r1 r6 r9 b0 b7 b8 b10 b15
theorem t1673 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r9:R 1 5) (r10:R 1 6) (r11:R 2 3) (r12:R 2 4) (b0:B 0 1) (b6:B 1 2) (b7:B 1 3) (b8:B 1 4) (b15:B 3 4) (b16:B 3 5) : False:=by
  have r4:R 0 5:=(h.co 0 5 (by decide)).resolve_right (fun b4 => f1x65681 h b0 b4 b7 b16)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x531988 h r2 r4 r9 r10 r11 r12 r19)
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x138776 h r3 r4 r9 r10 r11 r12 r17)
  exact f1x655744 h b7 b8 b17 b19
theorem t1672 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r9:R 1 5) (r10:R 1 6) (r11:R 2 3) (r12:R 2 4) (r16:R 3 5) (b0:B 0 1) (b6:B 1 2) (b7:B 1 3) (b8:B 1 4) (b15:B 3 4) : False:=by
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x593418 h r1 r3 r9 r10 r11 r16 r19)
  have b14:B 2 6:=(h.co 2 6 (by decide)).resolve_left (fun r14 => f0x87564 h r2 r3 r9 r10 r12 r14 r16)
  exact f1x540992 h b6 b8 b14 b19
theorem t1671 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r9:R 1 5) (r10:R 1 6) (b0:B 0 1) (b6:B 1 2) (b7:B 1 3) (b8:B 1 4) (b15:B 3 4) : False:=by
  have r11:R 2 3:=(h.co 2 3 (by decide)).resolve_right (fun b11 => f1x35136 h b6 b8 b11 b15)
  have r12:R 2 4:=(h.co 2 4 (by decide)).resolve_right (fun b12 => f1x37056 h b6 b7 b12 b15)
  rcases h.co 3 5 (by decide) with r16|b16
  · exact t1672 h r1 r2 r3 r9 r10 r11 r12 r16 b0 b6 b7 b8 b15
  · exact t1673 h r1 r2 r3 r9 r10 r11 r12 b0 b6 b7 b8 b15 b16
theorem t1670 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r6:R 1 2) (r9:R 1 5) (r10:R 1 6) (r18:R 4 5) (b0:B 0 1) (b7:B 1 3) (b8:B 1 4) (b15:B 3 4) (b16:B 3 5) (b17:B 3 6) : False:=by
  have r5:R 0 6:=(h.co 0 6 (by decide)).resolve_right (fun b5 => f1x131233 h b0 b5 b7 b17)
  have r19:R 4 6:=(h.co 4 6 (by decide)).resolve_right (fun b19 => f1x655744 h b7 b8 b17 b19)
  have b11:B 2 3:=(h.co 2 3 (by decide)).resolve_left (fun r11 => f0x789092 h r2 r5 r6 r9 r11 r18 r19)
  exact f1x231552 h b7 b11 b15 b16 b17
theorem t1669 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r6:R 1 2) (r9:R 1 5) (r10:R 1 6) (r17:R 3 6) (r18:R 4 5) (b0:B 0 1) (b7:B 1 3) (b8:B 1 4) (b15:B 3 4) (b16:B 3 5) : False:=by
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x918086 h r1 r2 r6 r9 r17 r18 r19)
  have b11:B 2 3:=(h.co 2 3 (by decide)).resolve_left (fun r11 => f0x396810 h r1 r3 r9 r10 r11 r17 r18)
  have b12:B 2 4:=(h.co 2 4 (by decide)).resolve_left (fun r12 => f0x398854 h r1 r2 r9 r10 r12 r17 r18)
  exact f1x6528 h b7 b8 b11 b12
theorem t1668 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r6:R 1 2) (r9:R 1 5) (r10:R 1 6) (b0:B 0 1) (b7:B 1 3) (b8:B 1 4) (b15:B 3 4) (b16:B 3 5) : False:=by
  have r4:R 0 5:=(h.co 0 5 (by decide)).resolve_right (fun b4 => f1x65681 h b0 b4 b7 b16)
  have r18:R 4 5:=(h.co 4 5 (by decide)).resolve_right (fun b18 => f1x328064 h b7 b8 b16 b18)
  rcases h.co 3 6 (by decide) with r17|b17
  · exact t1669 h r1 r2 r3 r4 r6 r9 r10 r17 r18 b0 b7 b8 b15 b16
  · exact t1670 h r1 r2 r3 r4 r6 r9 r10 r18 b0 b7 b8 b15 b16 b17
theorem t1667 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r6:R 1 2) (r9:R 1 5) (r10:R 1 6) (r16:R 3 5) (b0:B 0 1) (b7:B 1 3) (b8:B 1 4) (b15:B 3 4) (b19:B 4 6) : False:=by
  have r5:R 0 6:=(h.co 0 6 (by decide)).resolve_right (fun b5 => f1x524577 h b0 b5 b8 b19)
  have r17:R 3 6:=(h.co 3 6 (by decide)).resolve_right (fun b17 => f1x655744 h b7 b8 b17 b19)
  have b18:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r18 => f0x459850 h r1 r3 r6 r10 r16 r17 r18)
  have b12:B 2 4:=(h.co 2 4 (by decide)).resolve_left (fun r12 => f0x201320 h r3 r5 r6 r9 r12 r16 r17)
  exact f1x823552 h b8 b12 b15 b18 b19
end A5.App.FQuadSeven
