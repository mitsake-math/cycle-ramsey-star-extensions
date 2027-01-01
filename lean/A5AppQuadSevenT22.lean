import A5AppQuadSevenT21
namespace A5.App.FQuadSeven
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t1774 (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r6:R 1 2) (r7:R 1 3) (r10:R 1 6) (r12:R 2 4) (r17:R 3 6) (b0:B 0 1) (b1:B 0 2) (b5:B 0 6) (b11:B 2 3) (b14:B 2 6) : False:=by
  have b18:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r18 => f0x398420 h r2 r4 r6 r10 r12 r17 r18)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1183960 h r3 r4 r6 r7 r12 r17 r20)
  have b16:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r16 => f0x201816 h r3 r4 r6 r10 r12 r16 r17)
  exact f1x1132544 h b11 b14 b16 b20
theorem t1773 (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r6:R 1 2) (r10:R 1 6) (b0:B 0 1) (b1:B 0 2) (b5:B 0 6) (b11:B 2 3) (b14:B 2 6) : False:=by
  have r7:R 1 3:=(h.co 1 3 (by decide)).resolve_right (fun b7 => f1x2179 h b0 b1 b7 b11)
  have r17:R 3 6:=(h.co 3 6 (by decide)).resolve_right (fun b17 => f1x133154 h b1 b5 b11 b17)
  rcases h.co 2 4 (by decide) with r12|b12
  · exact t1774 h r2 r3 r4 r6 r7 r10 r12 r17 b0 b1 b5 b11 b14
  · exact t1775 h r2 r3 r4 r6 r7 r10 r17 b0 b1 b5 b11 b12 b14
theorem t1772 (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r6:R 1 2) (r10:R 1 6) (r11:R 2 3) (b0:B 0 1) (b1:B 0 2) (b5:B 0 6) (b14:B 2 6) (b19:B 4 6) : False:=by
  have r8:R 1 4:=(h.co 1 4 (by decide)).resolve_right (fun b8 => f1x524577 h b0 b5 b8 b19)
  have r12:R 2 4:=(h.co 2 4 (by decide)).resolve_right (fun b12 => f1x528418 h b1 b5 b12 b19)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1056020 h r2 r4 r8 r10 r11 r12 r20)
  have r9:R 1 5:=(h.co 1 5 (by decide)).resolve_right (fun b9 => f1x1049121 h b0 b5 b9 b20)
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x138776 h r3 r4 r9 r10 r11 r12 r17)
  exact f1x1720352 h b5 b14 b17 b19 b20
theorem t1771 (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r6:R 1 2) (r10:R 1 6) (r11:R 2 3) (r19:R 4 6) (b0:B 0 1) (b1:B 0 2) (b5:B 0 6) (b13:B 2 5) (b14:B 2 6) (b16:B 3 5) (b18:B 4 5) : False:=by
  have r9:R 1 5:=(h.co 1 5 (by decide)).resolve_right (fun b9 => f1x8707 h b0 b1 b9 b13)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1575500 h r2 r3 r6 r9 r11 r19 r20)
  exact f1x1056802 h b1 b5 b13 b20
theorem t1770 (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r6:R 1 2) (r10:R 1 6) (r11:R 2 3) (r13:R 2 5) (r19:R 4 6) (b0:B 0 1) (b1:B 0 2) (b5:B 0 6) (b14:B 2 6) (b16:B 3 5) (b18:B 4 5) : False:=by
  have b9:B 1 5:=(h.co 1 5 (by decide)).resolve_left (fun r9 => f0x536076 h r2 r3 r9 r10 r11 r13 r19)
  have b15:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r15 => f0x566356 h r2 r4 r6 r10 r13 r15 r19)
  have b7:B 1 3:=(h.co 1 3 (by decide)).resolve_left (fun r7 => f0x535704 h r3 r4 r7 r10 r11 r13 r19)
  exact f1x295552 h b7 b9 b15 b18
theorem t1769 (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r6:R 1 2) (r10:R 1 6) (r11:R 2 3) (r19:R 4 6) (b0:B 0 1) (b1:B 0 2) (b5:B 0 6) (b14:B 2 6) : False:=by
  have b18:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r18 => f0x789588 h r2 r4 r6 r10 r11 r18 r19)
  have b16:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r16 => f0x592984 h r3 r4 r6 r10 r11 r16 r19)
  rcases h.co 2 5 (by decide) with r13|b13
  · exact t1770 h r2 r3 r4 r6 r10 r11 r13 r19 b0 b1 b5 b14 b16 b18
  · exact t1771 h r2 r3 r4 r6 r10 r11 r19 b0 b1 b5 b13 b14 b16 b18
theorem t1768 (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r6:R 1 2) (r10:R 1 6) (r11:R 2 3) (b0:B 0 1) (b1:B 0 2) (b5:B 0 6) (b14:B 2 6) : False:=by
  rcases h.co 4 6 (by decide) with r19|b19
  · exact t1769 h r2 r3 r4 r6 r10 r11 r19 b0 b1 b5 b14
  · exact t1772 h r2 r3 r4 r6 r10 r11 b0 b1 b5 b14 b19
theorem t1767 (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r6:R 1 2) (r10:R 1 6) (b0:B 0 1) (b1:B 0 2) (b5:B 0 6) (b14:B 2 6) : False:=by
  rcases h.co 2 3 (by decide) with r11|b11
  · exact t1768 h r2 r3 r4 r6 r10 r11 b0 b1 b5 b14
  · exact t1773 h r2 r3 r4 r6 r10 b0 b1 b5 b11 b14
theorem t1766 (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r6:R 1 2) (r10:R 1 6) (r11:R 2 3) (r14:R 2 6) (r17:R 3 6) (b0:B 0 1) (b1:B 0 2) (b5:B 0 6) (b7:B 1 3) (b8:B 1 4) : False:=by
  have r12:R 2 4:=(h.co 2 4 (by decide)).resolve_right (fun b12 => f1x4355 h b0 b1 b8 b12)
  have b18:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r18 => f0x398420 h r2 r4 r6 r10 r12 r17 r18)
  have b16:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r16 => f0x201816 h r3 r4 r6 r10 r12 r16 r17)
  exact f1x328064 h b7 b8 b16 b18
theorem t1765 (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r6:R 1 2) (r8:R 1 4) (r10:R 1 6) (r11:R 2 3) (r14:R 2 6) (r17:R 3 6) (b0:B 0 1) (b1:B 0 2) (b5:B 0 6) (b7:B 1 3) : False:=by
  have b18:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r18 => f0x281876 h r2 r4 r8 r10 r11 r14 r18)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1182040 h r3 r4 r6 r8 r11 r17 r20)
  have b16:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r16 => f0x213336 h r3 r4 r6 r8 r14 r16 r17)
  have b13:B 2 5:=(h.co 2 5 (by decide)).resolve_left (fun r13 => f0x142616 h r3 r4 r8 r10 r11 r13 r17)
  exact f1x1056802 h b1 b5 b13 b20
theorem t1764 (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r6:R 1 2) (r10:R 1 6) (r14:R 2 6) (b0:B 0 1) (b1:B 0 2) (b5:B 0 6) (b7:B 1 3) : False:=by
  have r11:R 2 3:=(h.co 2 3 (by decide)).resolve_right (fun b11 => f1x2179 h b0 b1 b7 b11)
  have r17:R 3 6:=(h.co 3 6 (by decide)).resolve_right (fun b17 => f1x131233 h b0 b5 b7 b17)
  rcases h.co 1 4 (by decide) with r8|b8
  · exact t1765 h r2 r3 r4 r6 r8 r10 r11 r14 r17 b0 b1 b5 b7
  · exact t1766 h r2 r3 r4 r6 r10 r11 r14 r17 b0 b1 b5 b7 b8
theorem t1763 (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r6:R 1 2) (r7:R 1 3) (r10:R 1 6) (r14:R 2 6) (b0:B 0 1) (b1:B 0 2) (b5:B 0 6) (b12:B 2 4) : False:=by
  have r8:R 1 4:=(h.co 1 4 (by decide)).resolve_right (fun b8 => f1x4355 h b0 b1 b8 b12)
  have r19:R 4 6:=(h.co 4 6 (by decide)).resolve_right (fun b19 => f1x528418 h b1 b5 b12 b19)
  have b18:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r18 => f0x803028 h r2 r4 r6 r7 r14 r18 r19)
  have b13:B 2 5:=(h.co 2 5 (by decide)).resolve_left (fun r13 => f0x549268 h r2 r4 r7 r8 r13 r14 r19)
  have b16:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r16 => f0x606424 h r3 r4 r6 r7 r14 r16 r19)
  have r9:R 1 5:=(h.co 1 5 (by decide)).resolve_right (fun b9 => f1x8707 h b0 b1 b9 b13)
  have b11:B 2 3:=(h.co 2 3 (by decide)).resolve_left (fun r11 => f0x543508 h r2 r4 r8 r9 r11 r14 r19)
  exact f1x333824 h b11 b12 b16 b18
end A5.App.FQuadSeven
