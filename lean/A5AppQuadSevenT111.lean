import A5AppQuadSevenT110
namespace A5.App.FQuadSeven
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t706 (r0:R 0 1) (r2:R 0 3) (r7:R 1 3) (r12:R 2 4) (r13:R 2 5) (r17:R 3 6) (b11:B 2 3) (b15:B 3 4) (b16:B 3 5) : False:=by
  rcases h.co 4 5 (by decide) with r18|b18
  · exact t707 h r0 r2 r7 r12 r13 r17 r18 b11 b15 b16
  · exact t710 h r0 r2 r7 r12 r13 r17 b11 b15 b16 b18
theorem t705 (r0:R 0 1) (r2:R 0 3) (r12:R 2 4) (r13:R 2 5) (r17:R 3 6) (b11:B 2 3) (b15:B 3 4) (b16:B 3 5) : False:=by
  rcases h.co 1 3 (by decide) with r7|b7
  · exact t706 h r0 r2 r7 r12 r13 r17 b11 b15 b16
  · exact t713 h r0 r2 r12 r13 r17 b7 b11 b15 b16
theorem t704 (r0:R 0 1) (r12:R 2 4) (r13:R 2 5) (r17:R 3 6) (b11:B 2 3) (b15:B 3 4) (b16:B 3 5) : False:=by
  rcases h.co 0 3 (by decide) with r2|b2
  · exact t705 h r0 r2 r12 r13 r17 b11 b15 b16
  · exact t716 h r0 r12 r13 r17 b2 b11 b15 b16
theorem t703 (r0:R 0 1) (r12:R 2 4) (r13:R 2 5) (r15:R 3 4) (r17:R 3 6) (b2:B 0 3) (b4:B 0 5) (b7:B 1 3) (b11:B 2 3) (b16:B 3 5) : False:=by
  have r9:R 1 5:=(h.co 1 5 (by decide)).resolve_right (fun b9 => f1x660 h b2 b4 b7 b9)
  have b5:B 0 6:=(h.co 0 6 (by decide)).resolve_left (fun r5 => f0x176673 h r0 r5 r9 r12 r13 r15 r17)
  have r10:R 1 6:=(h.co 1 6 (by decide)).resolve_right (fun b10 => f1x1188 h b2 b5 b7 b10)
  have r1:R 0 2:=(h.co 0 2 (by decide)).resolve_right (fun b1 => f1x67602 h b1 b4 b11 b16)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1217027 h r0 r1 r9 r12 r15 r17 r20)
  exact f1x1114148 h b2 b5 b16 b20
theorem t702 (r0:R 0 1) (r4:R 0 5) (r12:R 2 4) (r13:R 2 5) (r15:R 3 4) (r17:R 3 6) (b2:B 0 3) (b7:B 1 3) (b11:B 2 3) (b16:B 3 5) : False:=by
  have b10:B 1 6:=(h.co 1 6 (by decide)).resolve_left (fun r10 => f0x177169 h r0 r4 r10 r12 r13 r15 r17)
  have r5:R 0 6:=(h.co 0 6 (by decide)).resolve_right (fun b5 => f1x1188 h b2 b5 b7 b10)
  have b9:B 1 5:=(h.co 1 5 (by decide)).resolve_left (fun r9 => f0x176673 h r0 r5 r9 r12 r13 r15 r17)
  have r6:R 1 2:=(h.co 1 2 (by decide)).resolve_right (fun b6 => f1x68160 h b6 b9 b11 b16)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1216593 h r0 r4 r6 r12 r15 r17 r20)
  exact f1x1115264 h b7 b10 b16 b20
theorem t701 (r0:R 0 1) (r12:R 2 4) (r13:R 2 5) (r15:R 3 4) (r17:R 3 6) (b2:B 0 3) (b7:B 1 3) (b11:B 2 3) (b16:B 3 5) : False:=by
  rcases h.co 0 5 (by decide) with r4|b4
  · exact t702 h r0 r4 r12 r13 r15 r17 b2 b7 b11 b16
  · exact t703 h r0 r12 r13 r15 r17 b2 b4 b7 b11 b16
theorem t700 (r0:R 0 1) (r1:R 0 2) (r7:R 1 3) (r12:R 2 4) (r13:R 2 5) (r15:R 3 4) (r17:R 3 6) (b2:B 0 3) (b4:B 0 5) (b11:B 2 3) (b16:B 3 5) (b20:B 5 6) : False:=by
  have r5:R 0 6:=(h.co 0 6 (by decide)).resolve_right (fun b5 => f1x1114148 h b2 b5 b16 b20)
  have b9:B 1 5:=(h.co 1 5 (by decide)).resolve_left (fun r9 => f0x176673 h r0 r5 r9 r12 r13 r15 r17)
  have r6:R 1 2:=(h.co 1 2 (by decide)).resolve_right (fun b6 => f1x68160 h b6 b9 b11 b16)
  have b18:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r18 => f0x434273 h r0 r5 r6 r13 r15 r17 r18)
  exact f1x1376784 h b4 b9 b16 b18 b20
theorem t699 (r0:R 0 1) (r1:R 0 2) (r7:R 1 3) (r12:R 2 4) (r13:R 2 5) (r15:R 3 4) (r17:R 3 6) (r20:R 5 6) (b2:B 0 3) (b4:B 0 5) (b11:B 2 3) (b16:B 3 5) : False:=by
  have b5:B 0 6:=(h.co 0 6 (by decide)).resolve_left (fun r5 => f0x1093793 h r0 r5 r7 r12 r13 r15 r20)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x1613955 h r0 r1 r7 r13 r15 r19 r20)
  have b3:B 0 4:=(h.co 0 4 (by decide)).resolve_left (fun r3 => f0x1192073 h r0 r3 r7 r12 r13 r17 r20)
  have b18:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r18 => f0x1446019 h r0 r1 r7 r12 r17 r18 r20)
  exact f1x327692 h b2 b3 b16 b18
theorem t698 (r0:R 0 1) (r7:R 1 3) (r12:R 2 4) (r13:R 2 5) (r15:R 3 4) (r17:R 3 6) (b2:B 0 3) (b4:B 0 5) (b11:B 2 3) (b16:B 3 5) : False:=by
  have r1:R 0 2:=(h.co 0 2 (by decide)).resolve_right (fun b1 => f1x67602 h b1 b4 b11 b16)
  rcases h.co 5 6 (by decide) with r20|b20
  · exact t699 h r0 r1 r7 r12 r13 r15 r17 r20 b2 b4 b11 b16
  · exact t700 h r0 r1 r7 r12 r13 r15 r17 b2 b4 b11 b16 b20
theorem t697 (r0:R 0 1) (r4:R 0 5) (r7:R 1 3) (r12:R 2 4) (r13:R 2 5) (r15:R 3 4) (r17:R 3 6) (b2:B 0 3) (b10:B 1 6) (b11:B 2 3) (b16:B 3 5) (b19:B 4 6) (b20:B 5 6) : False:=by
  have r5:R 0 6:=(h.co 0 6 (by decide)).resolve_right (fun b5 => f1x1114148 h b2 b5 b16 b20)
  have b9:B 1 5:=(h.co 1 5 (by decide)).resolve_left (fun r9 => f0x176673 h r0 r5 r9 r12 r13 r15 r17)
  have b8:B 1 4:=(h.co 1 4 (by decide)).resolve_left (fun r8 => f0x143792 h r4 r5 r7 r8 r12 r13 r17)
  exact f1x1573632 h b8 b9 b19 b20
theorem t696 (r0:R 0 1) (r4:R 0 5) (r7:R 1 3) (r12:R 2 4) (r13:R 2 5) (r15:R 3 4) (r17:R 3 6) (r20:R 5 6) (b2:B 0 3) (b10:B 1 6) (b11:B 2 3) (b16:B 3 5) (b19:B 4 6) : False:=by
  have b6:B 1 2:=(h.co 1 2 (by decide)).resolve_left (fun r6 => f0x1216593 h r0 r4 r6 r12 r15 r17 r20)
  have b5:B 0 6:=(h.co 0 6 (by decide)).resolve_left (fun r5 => f0x1093793 h r0 r5 r7 r12 r13 r15 r20)
  have b14:B 2 6:=(h.co 2 6 (by decide)).resolve_left (fun r14 => f0x1101969 h r0 r4 r7 r12 r14 r15 r20)
  exact f1x18468 h b2 b5 b11 b14
theorem t695 (r0:R 0 1) (r4:R 0 5) (r7:R 1 3) (r12:R 2 4) (r13:R 2 5) (r15:R 3 4) (r17:R 3 6) (b2:B 0 3) (b11:B 2 3) (b16:B 3 5) : False:=by
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x667793 h r0 r4 r7 r12 r13 r17 r19)
  have b10:B 1 6:=(h.co 1 6 (by decide)).resolve_left (fun r10 => f0x177169 h r0 r4 r10 r12 r13 r15 r17)
  rcases h.co 5 6 (by decide) with r20|b20
  · exact t696 h r0 r4 r7 r12 r13 r15 r17 r20 b2 b10 b11 b16 b19
  · exact t697 h r0 r4 r7 r12 r13 r15 r17 b2 b10 b11 b16 b19 b20
end A5.App.FQuadSeven
