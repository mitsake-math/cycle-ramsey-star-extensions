import A5AppQuadStarT32
namespace A5.App.FQuadStar
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t794 (r1:R 0 2) (r2:R 0 3) (r5:R 0 6) (r8:R 1 4) (r13:R 2 5) (r14:R 2 6) (r16:R 3 5) (r18:R 4 5) (b4:B 0 5) (b6:B 1 2) (b7:B 1 3) (b9:B 1 5) (b10:B 1 6) : False:=by
  have b0:B 0 1:=(h.co 0 1 (by decide) (by decide)).resolve_left (fun r0 => f0x287009 h r0 r5 r8 r13 r14 r18)
  have b19:B 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_left (fun r19 => f0x868358 h r1 r2 r14 r16 r18 r19)
  have b15:B 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_left (fun r15 => f0x319524 h r2 r5 r13 r14 r15 r18)
  exact f1x558208 h b7 b10 b15 b19
theorem t793 (r1:R 0 2) (r2:R 0 3) (r5:R 0 6) (r8:R 1 4) (r13:R 2 5) (r16:R 3 5) (r18:R 4 5) (b4:B 0 5) (b6:B 1 2) (b7:B 1 3) (b9:B 1 5) : False:=by
  have b10:B 1 6:=(h.co 1 6 (by decide) (by decide)).resolve_left (fun r10 => f0x271650 h r1 r5 r8 r10 r13 r18)
  rcases h.co 2 6 (by decide) (by decide) with r14|b14
  · exact t794 h r1 r2 r5 r8 r13 r14 r16 r18 b4 b6 b7 b9 b10
  · exact t795 h r1 r2 r5 r8 r13 r16 r18 b4 b6 b7 b9 b10 b14
theorem t792 (r1:R 0 2) (r5:R 0 6) (r13:R 2 5) (r16:R 3 5) (r18:R 4 5) (b4:B 0 5) (b6:B 1 2) (b7:B 1 3) (b9:B 1 5) : False:=by
  have r2:R 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_right (fun b2 => f1x660 h b2 b4 b7 b9)
  rcases h.co 1 4 (by decide) (by decide) with r8|b8
  · exact t793 h r1 r2 r5 r8 r13 r16 r18 b4 b6 b7 b9
  · exact t796 h r1 r2 r5 r13 r16 r18 b4 b6 b7 b8 b9
theorem t791 (r1:R 0 2) (r5:R 0 6) (r7:R 1 3) (r13:R 2 5) (r16:R 3 5) (r18:R 4 5) (b0:B 0 1) (b4:B 0 5) (b6:B 1 2) (b9:B 1 5) (b10:B 1 6) (b17:B 3 6) : False:=by
  have r2:R 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_right (fun b2 => f1x132101 h b0 b2 b10 b17)
  have b8:B 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_left (fun r8 => f0x270726 h r1 r2 r7 r8 r13 r18)
  have r3:R 0 4:=(h.co 0 4 (by decide) (by decide)).resolve_right (fun b3 => f1x792 h b3 b4 b8 b9)
  have r11:R 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_right (fun b11 => f1x134208 h b6 b10 b11 b17)
  have b19:B 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_left (fun r19 => f0x854050 h r1 r5 r11 r16 r18 r19)
  have b14:B 2 6:=(h.co 2 6 (by decide) (by decide)).resolve_left (fun r14 => f0x346152 h r3 r5 r11 r14 r16 r18)
  exact f1x540992 h b6 b8 b14 b19
theorem t790 (r1:R 0 2) (r5:R 0 6) (r7:R 1 3) (r13:R 2 5) (r16:R 3 5) (r17:R 3 6) (r18:R 4 5) (b0:B 0 1) (b4:B 0 5) (b6:B 1 2) (b9:B 1 5) (b10:B 1 6) : False:=by
  have b12:B 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_left (fun r12 => f0x462882 h r1 r5 r12 r16 r17 r18)
  have b15:B 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_left (fun r15 => f0x434210 h r1 r5 r13 r15 r17 r18)
  have r3:R 0 4:=(h.co 0 4 (by decide) (by decide)).resolve_right (fun b3 => f1x4169 h b0 b3 b6 b12)
  have b8:B 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_left (fun r8 => f0x74122 h r1 r3 r7 r8 r13 r16)
  have b19:B 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_left (fun r19 => f0x729098 h r1 r3 r13 r16 r17 r19)
  exact f1x529472 h b6 b10 b12 b19
theorem t789 (r1:R 0 2) (r5:R 0 6) (r7:R 1 3) (r13:R 2 5) (r16:R 3 5) (r18:R 4 5) (b0:B 0 1) (b4:B 0 5) (b6:B 1 2) (b9:B 1 5) (b10:B 1 6) : False:=by
  rcases h.co 3 6 (by decide) (by decide) with r17|b17
  · exact t790 h r1 r5 r7 r13 r16 r17 r18 b0 b4 b6 b9 b10
  · exact t791 h r1 r5 r7 r13 r16 r18 b0 b4 b6 b9 b10 b17
theorem t788 (r0:R 0 1) (r1:R 0 2) (r5:R 0 6) (r7:R 1 3) (r13:R 2 5) (r16:R 3 5) (r18:R 4 5) (b4:B 0 5) (b6:B 1 2) (b9:B 1 5) (b10:B 1 6) : False:=by
  have b15:B 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_left (fun r15 => f0x303235 h r0 r1 r7 r13 r15 r18)
  have b12:B 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_left (fun r12 => f0x331907 h r0 r1 r7 r12 r16 r18)
  have b14:B 2 6:=(h.co 2 6 (by decide) (by decide)).resolve_left (fun r14 => f0x90273 h r0 r5 r7 r13 r14 r16)
  have b19:B 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_left (fun r19 => f0x852129 h r0 r5 r7 r16 r18 r19)
  exact f1x529472 h b6 b10 b12 b19
theorem t787 (r1:R 0 2) (r5:R 0 6) (r7:R 1 3) (r13:R 2 5) (r16:R 3 5) (r18:R 4 5) (b4:B 0 5) (b6:B 1 2) (b9:B 1 5) : False:=by
  have b10:B 1 6:=(h.co 1 6 (by decide) (by decide)).resolve_left (fun r10 => f0x74914 h r1 r5 r7 r10 r13 r16)
  rcases h.co 0 1 (by decide) (by decide) with r0|b0
  · exact t788 h r0 r1 r5 r7 r13 r16 r18 b4 b6 b9 b10
  · exact t789 h r1 r5 r7 r13 r16 r18 b0 b4 b6 b9 b10
theorem t786 (r5:R 0 6) (r13:R 2 5) (r16:R 3 5) (r18:R 4 5) (b4:B 0 5) (b6:B 1 2) (b9:B 1 5) : False:=by
  have r1:R 0 2:=(h.co 0 2 (by decide) (by decide)).resolve_right (fun b1 => f1x594 h b1 b4 b6 b9)
  rcases h.co 1 3 (by decide) (by decide) with r7|b7
  · exact t787 h r1 r5 r7 r13 r16 r18 b4 b6 b9
  · exact t792 h r1 r5 r13 r16 r18 b4 b6 b7 b9
theorem t785 (r5:R 0 6) (r6:R 1 2) (r13:R 2 5) (r16:R 3 5) (r18:R 4 5) (b0:B 0 1) (b2:B 0 3) (b4:B 0 5) (b9:B 1 5) (b10:B 1 6) : False:=by
  have r7:R 1 3:=(h.co 1 3 (by decide) (by decide)).resolve_right (fun b7 => f1x660 h b2 b4 b7 b9)
  have r17:R 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_right (fun b17 => f1x132101 h b0 b2 b10 b17)
  have b19:B 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_left (fun r19 => f0x925888 h r6 r7 r13 r17 r18 r19)
  have r3:R 0 4:=(h.co 0 4 (by decide) (by decide)).resolve_right (fun b3 => f1x525321 h b0 b3 b10 b19)
  have b1:B 0 2:=(h.co 0 2 (by decide) (by decide)).resolve_left (fun r1 => f0x327882 h r1 r3 r6 r7 r16 r18)
  have b12:B 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_left (fun r12 => f0x135400 h r3 r5 r6 r7 r12 r17)
  have b11:B 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_left (fun r11 => f0x403496 h r3 r5 r11 r13 r17 r18)
  have r8:R 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_right (fun b8 => f1x4355 h b0 b1 b8 b12)
  have b14:B 2 6:=(h.co 2 6 (by decide) (by decide)).resolve_left (fun r14 => f0x475456 h r6 r8 r14 r16 r17 r18)
  exact f1x17411 h b0 b1 b10 b14
theorem t784 (r2:R 0 3) (r5:R 0 6) (r6:R 1 2) (r13:R 2 5) (r16:R 3 5) (r18:R 4 5) (b0:B 0 1) (b4:B 0 5) (b9:B 1 5) (b10:B 1 6) (b19:B 4 6) : False:=by
  have r3:R 0 4:=(h.co 0 4 (by decide) (by decide)).resolve_right (fun b3 => f1x525321 h b0 b3 b10 b19)
  have b7:B 1 3:=(h.co 1 3 (by decide) (by decide)).resolve_left (fun r7 => f0x270540 h r2 r3 r6 r7 r13 r18)
  have b8:B 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_left (fun r8 => f0x74060 h r2 r3 r6 r8 r13 r16)
  have r15:R 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_right (fun b15 => f1x558208 h b7 b10 b15 b19)
  have b14:B 2 6:=(h.co 2 6 (by decide) (by decide)).resolve_left (fun r14 => f0x319524 h r2 r5 r13 r14 r15 r18)
  have r1:R 0 2:=(h.co 0 2 (by decide) (by decide)).resolve_right (fun b1 => f1x17411 h b0 b1 b10 b14)
  have b17:B 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_left (fun r17 => f0x434210 h r1 r5 r13 r15 r17 r18)
  exact f1x655744 h b7 b8 b17 b19
theorem t783 (r2:R 0 3) (r5:R 0 6) (r6:R 1 2) (r13:R 2 5) (r16:R 3 5) (r18:R 4 5) (r19:R 4 6) (b0:B 0 1) (b1:B 0 2) (b4:B 0 5) (b9:B 1 5) (b10:B 1 6) (b11:B 2 3) (b12:B 2 4) : False:=by
  have r7:R 1 3:=(h.co 1 3 (by decide) (by decide)).resolve_right (fun b7 => f1x2179 h b0 b1 b7 b11)
  have b3:B 0 4:=(h.co 0 4 (by decide) (by decide)).resolve_left (fun r3 => f0x270540 h r2 r3 r6 r7 r13 r18)
  have b17:B 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_left (fun r17 => f0x925888 h r6 r7 r13 r17 r18 r19)
  have b14:B 2 6:=(h.co 2 6 (by decide) (by decide)).resolve_left (fun r14 => f0x868544 h r6 r7 r14 r16 r18 r19)
  exact f1x17411 h b0 b1 b10 b14
end A5.App.FQuadStar
