import A5AppQuadSevenT111
namespace A5.App.FQuadSeven
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t694 (r0:R 0 1) (r7:R 1 3) (r12:R 2 4) (r13:R 2 5) (r15:R 3 4) (r17:R 3 6) (b2:B 0 3) (b11:B 2 3) (b16:B 3 5) : False:=by
  rcases h.co 0 5 (by decide) with r4|b4
  · exact t695 h r0 r4 r7 r12 r13 r15 r17 b2 b11 b16
  · exact t698 h r0 r7 r12 r13 r15 r17 b2 b4 b11 b16
theorem t693 (r0:R 0 1) (r12:R 2 4) (r13:R 2 5) (r15:R 3 4) (r17:R 3 6) (b2:B 0 3) (b11:B 2 3) (b16:B 3 5) : False:=by
  rcases h.co 1 3 (by decide) with r7|b7
  · exact t694 h r0 r7 r12 r13 r15 r17 b2 b11 b16
  · exact t701 h r0 r12 r13 r15 r17 b2 b7 b11 b16
theorem t692 (r0:R 0 1) (r2:R 0 3) (r6:R 1 2) (r12:R 2 4) (r13:R 2 5) (r15:R 3 4) (r17:R 3 6) (b7:B 1 3) (b9:B 1 5) (b11:B 2 3) (b16:B 3 5) (b20:B 5 6) : False:=by
  have r10:R 1 6:=(h.co 1 6 (by decide)).resolve_right (fun b10 => f1x1115264 h b7 b10 b16 b20)
  have b4:B 0 5:=(h.co 0 5 (by decide)).resolve_left (fun r4 => f0x177169 h r0 r4 r10 r12 r13 r15 r17)
  have r1:R 0 2:=(h.co 0 2 (by decide)).resolve_right (fun b1 => f1x67602 h b1 b4 b11 b16)
  have b18:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r18 => f0x435203 h r0 r1 r10 r13 r15 r17 r18)
  exact f1x1376784 h b4 b9 b16 b18 b20
theorem t691 (r0:R 0 1) (r2:R 0 3) (r6:R 1 2) (r12:R 2 4) (r13:R 2 5) (r15:R 3 4) (r17:R 3 6) (r20:R 5 6) (b7:B 1 3) (b9:B 1 5) (b11:B 2 3) (b16:B 3 5) : False:=by
  have b4:B 0 5:=(h.co 0 5 (by decide)).resolve_left (fun r4 => f0x1216593 h r0 r4 r6 r12 r15 r17 r20)
  have b18:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r18 => f0x1445957 h r0 r2 r6 r12 r17 r18 r20)
  have b3:B 0 4:=(h.co 0 4 (by decide)).resolve_left (fun r3 => f0x1220681 h r0 r3 r6 r13 r15 r17 r20)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x1613893 h r0 r2 r6 r13 r15 r19 r20)
  have b8:B 1 4:=(h.co 1 4 (by decide)).resolve_left (fun r8 => f0x1192197 h r0 r2 r8 r12 r13 r17 r20)
  exact f1x792 h b3 b4 b8 b9
theorem t690 (r0:R 0 1) (r2:R 0 3) (r12:R 2 4) (r13:R 2 5) (r15:R 3 4) (r17:R 3 6) (b7:B 1 3) (b9:B 1 5) (b11:B 2 3) (b16:B 3 5) : False:=by
  have r6:R 1 2:=(h.co 1 2 (by decide)).resolve_right (fun b6 => f1x68160 h b6 b9 b11 b16)
  rcases h.co 5 6 (by decide) with r20|b20
  · exact t691 h r0 r2 r6 r12 r13 r15 r17 r20 b7 b9 b11 b16
  · exact t692 h r0 r2 r6 r12 r13 r15 r17 b7 b9 b11 b16 b20
theorem t689 (r0:R 0 1) (r2:R 0 3) (r9:R 1 5) (r12:R 2 4) (r13:R 2 5) (r15:R 3 4) (r17:R 3 6) (b5:B 0 6) (b7:B 1 3) (b11:B 2 3) (b16:B 3 5) (b19:B 4 6) (b20:B 5 6) : False:=by
  have r10:R 1 6:=(h.co 1 6 (by decide)).resolve_right (fun b10 => f1x1115264 h b7 b10 b16 b20)
  have b4:B 0 5:=(h.co 0 5 (by decide)).resolve_left (fun r4 => f0x177169 h r0 r4 r10 r12 r13 r15 r17)
  have b3:B 0 4:=(h.co 0 4 (by decide)).resolve_left (fun r3 => f0x144908 h r2 r3 r9 r10 r12 r13 r17)
  exact f1x1572888 h b3 b4 b19 b20
theorem t688 (r0:R 0 1) (r2:R 0 3) (r9:R 1 5) (r12:R 2 4) (r13:R 2 5) (r15:R 3 4) (r17:R 3 6) (r20:R 5 6) (b5:B 0 6) (b7:B 1 3) (b11:B 2 3) (b16:B 3 5) (b19:B 4 6) : False:=by
  have b8:B 1 4:=(h.co 1 4 (by decide)).resolve_left (fun r8 => f0x1192197 h r0 r2 r8 r12 r13 r17 r20)
  have b14:B 2 6:=(h.co 2 6 (by decide)).resolve_left (fun r14 => f0x1102341 h r0 r2 r9 r12 r14 r15 r20)
  have b1:B 0 2:=(h.co 0 2 (by decide)).resolve_left (fun r1 => f0x1217027 h r0 r1 r9 r12 r15 r17 r20)
  have b10:B 1 6:=(h.co 1 6 (by decide)).resolve_left (fun r10 => f0x1094661 h r0 r2 r10 r12 r13 r15 r20)
  exact f1x19584 h b7 b10 b11 b14
theorem t687 (r0:R 0 1) (r2:R 0 3) (r9:R 1 5) (r12:R 2 4) (r13:R 2 5) (r15:R 3 4) (r17:R 3 6) (b7:B 1 3) (b11:B 2 3) (b16:B 3 5) : False:=by
  have b5:B 0 6:=(h.co 0 6 (by decide)).resolve_left (fun r5 => f0x176673 h r0 r5 r9 r12 r13 r15 r17)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x668165 h r0 r2 r9 r12 r13 r17 r19)
  rcases h.co 5 6 (by decide) with r20|b20
  · exact t688 h r0 r2 r9 r12 r13 r15 r17 r20 b5 b7 b11 b16 b19
  · exact t689 h r0 r2 r9 r12 r13 r15 r17 b5 b7 b11 b16 b19 b20
theorem t686 (r0:R 0 1) (r2:R 0 3) (r12:R 2 4) (r13:R 2 5) (r15:R 3 4) (r17:R 3 6) (b7:B 1 3) (b11:B 2 3) (b16:B 3 5) : False:=by
  rcases h.co 1 5 (by decide) with r9|b9
  · exact t687 h r0 r2 r9 r12 r13 r15 r17 b7 b11 b16
  · exact t690 h r0 r2 r12 r13 r15 r17 b7 b9 b11 b16
theorem t685 (r0:R 0 1) (r1:R 0 2) (r2:R 0 3) (r7:R 1 3) (r12:R 2 4) (r13:R 2 5) (r14:R 2 6) (r15:R 3 4) (r17:R 3 6) (b4:B 0 5) (b9:B 1 5) (b11:B 2 3) (b16:B 3 5) (b20:B 5 6) : False:=by
  have r6:R 1 2:=(h.co 1 2 (by decide)).resolve_right (fun b6 => f1x68160 h b6 b9 b11 b16)
  have r18:R 4 5:=(h.co 4 5 (by decide)).resolve_right (fun b18 => f1x1376784 h b4 b9 b16 b18 b20)
  have b5:B 0 6:=(h.co 0 6 (by decide)).resolve_left (fun r5 => f0x434273 h r0 r5 r6 r13 r15 r17 r18)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x925765 h r0 r2 r6 r13 r17 r18 r19)
  have b3:B 0 4:=(h.co 0 4 (by decide)).resolve_left (fun r3 => f0x417929 h r0 r3 r7 r13 r14 r17 r18)
  exact f1x1572888 h b3 b4 b19 b20
theorem t684 (r0:R 0 1) (r1:R 0 2) (r2:R 0 3) (r7:R 1 3) (r9:R 1 5) (r12:R 2 4) (r13:R 2 5) (r14:R 2 6) (r15:R 3 4) (r17:R 3 6) (b4:B 0 5) (b11:B 2 3) (b16:B 3 5) (b20:B 5 6) : False:=by
  have b5:B 0 6:=(h.co 0 6 (by decide)).resolve_left (fun r5 => f0x176673 h r0 r5 r9 r12 r13 r15 r17)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x668165 h r0 r2 r9 r12 r13 r17 r19)
  have b3:B 0 4:=(h.co 0 4 (by decide)).resolve_left (fun r3 => f0x188937 h r0 r3 r9 r13 r14 r15 r17)
  exact f1x1572888 h b3 b4 b19 b20
theorem t683 (r0:R 0 1) (r2:R 0 3) (r7:R 1 3) (r12:R 2 4) (r13:R 2 5) (r14:R 2 6) (r15:R 3 4) (r17:R 3 6) (b4:B 0 5) (b11:B 2 3) (b16:B 3 5) (b20:B 5 6) : False:=by
  have r1:R 0 2:=(h.co 0 2 (by decide)).resolve_right (fun b1 => f1x67602 h b1 b4 b11 b16)
  rcases h.co 1 5 (by decide) with r9|b9
  · exact t684 h r0 r1 r2 r7 r9 r12 r13 r14 r15 r17 b4 b11 b16 b20
  · exact t685 h r0 r1 r2 r7 r12 r13 r14 r15 r17 b4 b9 b11 b16 b20
end A5.App.FQuadSeven
