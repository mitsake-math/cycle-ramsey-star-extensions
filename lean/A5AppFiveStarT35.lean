import A5AppFiveStarT34
namespace A5.App.FFiveStar
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t90 (r0:R 0 1) (r8:R 1 4) (r11:R 2 3) (r13:R 2 5) (r14:R 2 6) (r16:R 3 5) (b1:B 0 2) (b2:B 0 3) (b3:B 0 4) (b4:B 0 5) (b15:B 3 4) (b19:B 4 6) : False:=by
  have r12:R 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_right (fun b12 => f1x36870 h b1 b2 b12 b15)
  have b5:B 0 6:=(h.co 0 6 (by decide) (by decide)).resolve_left (fun r5 => f0x20769 h r0 r5 r8 r12 r14)
  exact f1x557092 h b2 b5 b15 b19
theorem t89 (r0:R 0 1) (r2:R 0 3) (r8:R 1 4) (r11:R 2 3) (r13:R 2 5) (r14:R 2 6) (r16:R 3 5) (b1:B 0 2) (b3:B 0 4) (b4:B 0 5) (b15:B 3 4) (b19:B 4 6) : False:=by
  have b12:B 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_left (fun r12 => f0x6405 h r0 r2 r8 r11 r12)
  have b6:B 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_left (fun r6 => f0x73797 h r0 r2 r6 r13 r16)
  have b9:B 1 5:=(h.co 1 5 (by decide) (by decide)).resolve_left (fun r9 => f0x10757 h r0 r2 r9 r11 r13)
  exact f1x594 h b1 b4 b6 b9
theorem t88 (r0:R 0 1) (r8:R 1 4) (r11:R 2 3) (r13:R 2 5) (r14:R 2 6) (b1:B 0 2) (b3:B 0 4) (b4:B 0 5) (b15:B 3 4) (b19:B 4 6) : False:=by
  have r16:R 3 5:=(h.co 3 5 (by decide) (by decide)).resolve_right (fun b16 => f1x98328 h b3 b4 b15 b16)
  rcases h.co 0 3 (by decide) (by decide) with r2|b2
  · exact t89 h r0 r2 r8 r11 r13 r14 r16 b1 b3 b4 b15 b19
  · exact t90 h r0 r8 r11 r13 r14 r16 b1 b2 b3 b4 b15 b19
theorem t87 (r0:R 0 1) (r8:R 1 4) (r11:R 2 3) (r13:R 2 5) (r14:R 2 6) (r15:R 3 4) (b1:B 0 2) (b3:B 0 4) (b4:B 0 5) (b19:B 4 6) : False:=by
  have b9:B 1 5:=(h.co 1 5 (by decide) (by decide)).resolve_left (fun r9 => f0x43776 h r8 r9 r11 r13 r15)
  have b10:B 1 6:=(h.co 1 6 (by decide) (by decide)).resolve_left (fun r10 => f0x52480 h r8 r10 r11 r14 r15)
  have r6:R 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_right (fun b6 => f1x594 h b1 b4 b6 b9)
  have b16:B 3 5:=(h.co 3 5 (by decide) (by decide)).resolve_left (fun r16 => f0x106816 h r6 r8 r13 r15 r16)
  have b17:B 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_left (fun r17 => f0x180544 h r6 r8 r14 r15 r17)
  exact f1x198144 h b9 b10 b16 b17
theorem t86 (r0:R 0 1) (r8:R 1 4) (r11:R 2 3) (r13:R 2 5) (r14:R 2 6) (b1:B 0 2) (b3:B 0 4) (b4:B 0 5) (b19:B 4 6) : False:=by
  rcases h.co 3 4 (by decide) (by decide) with r15|b15
  · exact t87 h r0 r8 r11 r13 r14 r15 b1 b3 b4 b19
  · exact t88 h r0 r8 r11 r13 r14 b1 b3 b4 b15 b19
theorem t85 (r0:R 0 1) (r4:R 0 5) (r8:R 1 4) (r11:R 2 3) (r13:R 2 5) (r14:R 2 6) (b1:B 0 2) (b3:B 0 4) (b19:B 4 6) : False:=by
  have b7:B 1 3:=(h.co 1 3 (by decide) (by decide)).resolve_left (fun r7 => f0x10385 h r0 r4 r7 r11 r13)
  have b12:B 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_left (fun r12 => f0x12561 h r0 r4 r8 r12 r13)
  have b10:B 1 6:=(h.co 1 6 (by decide) (by decide)).resolve_left (fun r10 => f0x25617 h r0 r4 r10 r13 r14)
  have r5:R 0 6:=(h.co 0 6 (by decide) (by decide)).resolve_right (fun b5 => f1x528418 h b1 b5 b12 b19)
  have b9:B 1 5:=(h.co 1 5 (by decide) (by decide)).resolve_left (fun r9 => f0x25121 h r0 r5 r9 r13 r14)
  have b17:B 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_left (fun r17 => f0x141360 h r4 r5 r11 r13 r17)
  have b16:B 3 5:=(h.co 3 5 (by decide) (by decide)).resolve_left (fun r16 => f0x84016 h r4 r5 r11 r14 r16)
  exact f1x198144 h b9 b10 b16 b17
theorem t84 (r0:R 0 1) (r8:R 1 4) (r11:R 2 3) (r13:R 2 5) (b1:B 0 2) (b3:B 0 4) (b19:B 4 6) : False:=by
  have r14:R 2 6:=(h.co 2 6 (by decide) (by decide)).resolve_right (fun b14 => f1x540682 h b1 b3 b14 b19)
  rcases h.co 0 5 (by decide) (by decide) with r4|b4
  · exact t85 h r0 r4 r8 r11 r13 r14 b1 b3 b19
  · exact t86 h r0 r8 r11 r13 r14 b1 b3 b4 b19
theorem t83 (r0:R 0 1) (r6:R 1 2) (r8:R 1 4) (r11:R 2 3) (r13:R 2 5) (r19:R 4 6) (b1:B 0 2) (b2:B 0 3) (b3:B 0 4) (b4:B 0 5) (b9:B 1 5) (b17:B 3 6) : False:=by
  have r7:R 1 3:=(h.co 1 3 (by decide) (by decide)).resolve_right (fun b7 => f1x660 h b2 b4 b7 b9)
  have b18:B 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_left (fun r18 => f0x272768 h r7 r8 r11 r13 r18)
  have b14:B 2 6:=(h.co 2 6 (by decide) (by decide)).resolve_left (fun r14 => f0x543104 h r7 r8 r11 r14 r19)
  exact f1x147462 h b1 b2 b14 b17
theorem t82 (r0:R 0 1) (r2:R 0 3) (r6:R 1 2) (r8:R 1 4) (r11:R 2 3) (r13:R 2 5) (r19:R 4 6) (b1:B 0 2) (b3:B 0 4) (b4:B 0 5) (b9:B 1 5) (b17:B 3 6) : False:=by
  have b12:B 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_left (fun r12 => f0x6405 h r0 r2 r8 r11 r12)
  have b16:B 3 5:=(h.co 3 5 (by decide) (by decide)).resolve_left (fun r16 => f0x73797 h r0 r2 r6 r13 r16)
  have r18:R 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_right (fun b18 => f1x266258 h b1 b4 b12 b18)
  have b7:B 1 3:=(h.co 1 3 (by decide) (by decide)).resolve_left (fun r7 => f0x272768 h r7 r8 r11 r13 r18)
  have b10:B 1 6:=(h.co 1 6 (by decide) (by decide)).resolve_left (fun r10 => f0x795712 h r6 r10 r13 r18 r19)
  exact f1x198144 h b9 b10 b16 b17
theorem t81 (r0:R 0 1) (r8:R 1 4) (r11:R 2 3) (r13:R 2 5) (r19:R 4 6) (b1:B 0 2) (b3:B 0 4) (b4:B 0 5) (b9:B 1 5) : False:=by
  have r6:R 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_right (fun b6 => f1x594 h b1 b4 b6 b9)
  have b17:B 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_left (fun r17 => f0x657728 h r6 r8 r11 r17 r19)
  rcases h.co 0 3 (by decide) (by decide) with r2|b2
  · exact t82 h r0 r2 r6 r8 r11 r13 r19 b1 b3 b4 b9 b17
  · exact t83 h r0 r6 r8 r11 r13 r19 b1 b2 b3 b4 b9 b17
theorem t80 (r0:R 0 1) (r8:R 1 4) (r9:R 1 5) (r11:R 2 3) (r13:R 2 5) (r19:R 4 6) (b1:B 0 2) (b3:B 0 4) (b4:B 0 5) : False:=by
  have b2:B 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_left (fun r2 => f0x10757 h r0 r2 r9 r11 r13)
  have b15:B 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_left (fun r15 => f0x43776 h r8 r9 r11 r13 r15)
  have b14:B 2 6:=(h.co 2 6 (by decide) (by decide)).resolve_left (fun r14 => f0x549632 h r8 r9 r13 r14 r19)
  have r12:R 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_right (fun b12 => f1x36870 h b1 b2 b12 b15)
  have b16:B 3 5:=(h.co 3 5 (by decide) (by decide)).resolve_left (fun r16 => f0x72448 h r8 r9 r11 r12 r16)
  exact f1x98328 h b3 b4 b15 b16
theorem t79 (r0:R 0 1) (r8:R 1 4) (r11:R 2 3) (r13:R 2 5) (r19:R 4 6) (b1:B 0 2) (b3:B 0 4) (b4:B 0 5) : False:=by
  rcases h.co 1 5 (by decide) (by decide) with r9|b9
  · exact t80 h r0 r8 r9 r11 r13 r19 b1 b3 b4
  · exact t81 h r0 r8 r11 r13 r19 b1 b3 b4 b9
end A5.App.FFiveStar
