import A5AppQuadSevenT108
namespace A5.App.FQuadSeven
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t730 (r0:R 0 1) (r4:R 0 5) (r7:R 1 3) (r9:R 1 5) (r12:R 2 4) (r17:R 3 6) (b6:B 1 2) (b11:B 2 3) (b13:B 2 5) (b14:B 2 6) (b16:B 3 5) : False:=by
  have r20:R 5 6:=(h.co 5 6 (by decide)).resolve_right (fun b20 => f1x1132544 h b11 b14 b16 b20)
  have r1:R 0 2:=(h.co 0 2 (by decide)).resolve_right (fun b1 => f1x26690 h b1 b6 b11 b13 b14)
  have b18:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r18 => f0x1446019 h r0 r1 r7 r12 r17 r18 r20)
  have b15:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r15 => f0x1217027 h r0 r1 r9 r12 r15 r17 r20)
  exact f1x305152 h b11 b13 b15 b18
theorem t729 (r0:R 0 1) (r4:R 0 5) (r7:R 1 3) (r9:R 1 5) (r12:R 2 4) (r14:R 2 6) (r17:R 3 6) (b6:B 1 2) (b11:B 2 3) (b13:B 2 5) (b16:B 3 5) : False:=by
  have b18:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r18 => f0x413841 h r0 r4 r7 r12 r14 r17 r18)
  have b3:B 0 4:=(h.co 0 4 (by decide)).resolve_left (fun r3 => f0x152216 h r3 r4 r7 r9 r12 r14 r17)
  have r1:R 0 2:=(h.co 0 2 (by decide)).resolve_right (fun b1 => f1x270346 h b1 b3 b13 b18)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x660114 h r1 r4 r7 r9 r12 r17 r19)
  have r2:R 0 3:=(h.co 0 3 (by decide)).resolve_right (fun b2 => f1x327692 h b2 b3 b16 b18)
  have b8:B 1 4:=(h.co 1 4 (by decide)).resolve_left (fun r8 => f0x152340 h r2 r4 r8 r9 r12 r14 r17)
  exact f1x270656 h b6 b8 b13 b18
theorem t728 (r0:R 0 1) (r4:R 0 5) (r12:R 2 4) (r17:R 3 6) (b6:B 1 2) (b11:B 2 3) (b13:B 2 5) (b16:B 3 5) : False:=by
  have r9:R 1 5:=(h.co 1 5 (by decide)).resolve_right (fun b9 => f1x68160 h b6 b9 b11 b16)
  have r7:R 1 3:=(h.co 1 3 (by decide)).resolve_right (fun b7 => f1x73920 h b6 b7 b13 b16)
  rcases h.co 2 6 (by decide) with r14|b14
  · exact t729 h r0 r4 r7 r9 r12 r14 r17 b6 b11 b13 b16
  · exact t730 h r0 r4 r7 r9 r12 r17 b6 b11 b13 b14 b16
theorem t727 (r0:R 0 1) (r4:R 0 5) (r6:R 1 2) (r12:R 2 4) (r17:R 3 6) (b11:B 2 3) (b13:B 2 5) (b16:B 3 5) (b18:B 4 5) : False:=by
  have r15:R 3 4:=(h.co 3 4 (by decide)).resolve_right (fun b15 => f1x305152 h b11 b13 b15 b18)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1216593 h r0 r4 r6 r12 r15 r17 r20)
  have r14:R 2 6:=(h.co 2 6 (by decide)).resolve_right (fun b14 => f1x1132544 h b11 b14 b16 b20)
  have r9:R 1 5:=(h.co 1 5 (by decide)).resolve_right (fun b9 => f1x1384960 h b9 b13 b16 b18 b20)
  have b3:B 0 4:=(h.co 0 4 (by decide)).resolve_left (fun r3 => f0x180824 h r3 r4 r6 r9 r14 r15 r17)
  have b5:B 0 6:=(h.co 0 6 (by decide)).resolve_left (fun r5 => f0x168560 h r4 r5 r6 r9 r12 r15 r17)
  exact f1x1310760 h b3 b5 b18 b20
theorem t726 (r0:R 0 1) (r1:R 0 2) (r4:R 0 5) (r6:R 1 2) (r12:R 2 4) (r17:R 3 6) (r18:R 4 5) (b2:B 0 3) (b7:B 1 3) (b11:B 2 3) (b13:B 2 5) (b16:B 3 5) : False:=by
  have r9:R 1 5:=(h.co 1 5 (by decide)).resolve_right (fun b9 => f1x10880 h b7 b9 b11 b13)
  have r15:R 3 4:=(h.co 3 4 (by decide)).resolve_right (fun b15 => f1x100484 h b2 b7 b11 b15 b16)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1216593 h r0 r4 r6 r12 r15 r17 r20)
  have b14:B 2 6:=(h.co 2 6 (by decide)).resolve_left (fun r14 => f0x442449 h r0 r4 r6 r14 r15 r17 r18)
  exact f1x1132544 h b11 b14 b16 b20
theorem t725 (r0:R 0 1) (r1:R 0 2) (r4:R 0 5) (r6:R 1 2) (r7:R 1 3) (r12:R 2 4) (r17:R 3 6) (r18:R 4 5) (b2:B 0 3) (b11:B 2 3) (b13:B 2 5) (b16:B 3 5) : False:=by
  have b14:B 2 6:=(h.co 2 6 (by decide)).resolve_left (fun r14 => f0x413841 h r0 r4 r7 r12 r14 r17 r18)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1446019 h r0 r1 r7 r12 r17 r18 r20)
  exact f1x1132544 h b11 b14 b16 b20
theorem t724 (r0:R 0 1) (r4:R 0 5) (r6:R 1 2) (r12:R 2 4) (r17:R 3 6) (r18:R 4 5) (b2:B 0 3) (b11:B 2 3) (b13:B 2 5) (b16:B 3 5) : False:=by
  have r1:R 0 2:=(h.co 0 2 (by decide)).resolve_right (fun b1 => f1x73734 h b1 b2 b13 b16)
  rcases h.co 1 3 (by decide) with r7|b7
  · exact t725 h r0 r1 r4 r6 r7 r12 r17 r18 b2 b11 b13 b16
  · exact t726 h r0 r1 r4 r6 r12 r17 r18 b2 b7 b11 b13 b16
theorem t723 (r0:R 0 1) (r2:R 0 3) (r4:R 0 5) (r6:R 1 2) (r12:R 2 4) (r17:R 3 6) (r18:R 4 5) (b11:B 2 3) (b13:B 2 5) (b16:B 3 5) : False:=by
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1445957 h r0 r2 r6 r12 r17 r18 r20)
  have b10:B 1 6:=(h.co 1 6 (by decide)).resolve_left (fun r10 => f0x398420 h r2 r4 r6 r10 r12 r17 r18)
  have r7:R 1 3:=(h.co 1 3 (by decide)).resolve_right (fun b7 => f1x1115264 h b7 b10 b16 b20)
  have b14:B 2 6:=(h.co 2 6 (by decide)).resolve_left (fun r14 => f0x413841 h r0 r4 r7 r12 r14 r17 r18)
  exact f1x1132544 h b11 b14 b16 b20
theorem t722 (r0:R 0 1) (r4:R 0 5) (r6:R 1 2) (r12:R 2 4) (r17:R 3 6) (r18:R 4 5) (b11:B 2 3) (b13:B 2 5) (b16:B 3 5) : False:=by
  rcases h.co 0 3 (by decide) with r2|b2
  · exact t723 h r0 r2 r4 r6 r12 r17 r18 b11 b13 b16
  · exact t724 h r0 r4 r6 r12 r17 r18 b2 b11 b13 b16
theorem t721 (r0:R 0 1) (r4:R 0 5) (r6:R 1 2) (r12:R 2 4) (r17:R 3 6) (b11:B 2 3) (b13:B 2 5) (b16:B 3 5) : False:=by
  rcases h.co 4 5 (by decide) with r18|b18
  · exact t722 h r0 r4 r6 r12 r17 r18 b11 b13 b16
  · exact t727 h r0 r4 r6 r12 r17 b11 b13 b16 b18
theorem t720 (r0:R 0 1) (r4:R 0 5) (r12:R 2 4) (r17:R 3 6) (b11:B 2 3) (b13:B 2 5) (b16:B 3 5) : False:=by
  rcases h.co 1 2 (by decide) with r6|b6
  · exact t721 h r0 r4 r6 r12 r17 b11 b13 b16
  · exact t728 h r0 r4 r12 r17 b6 b11 b13 b16
theorem t719 (r0:R 0 1) (r12:R 2 4) (r17:R 3 6) (b11:B 2 3) (b13:B 2 5) (b16:B 3 5) : False:=by
  rcases h.co 0 5 (by decide) with r4|b4
  · exact t720 h r0 r4 r12 r17 b11 b13 b16
  · exact t731 h r0 r12 r17 b4 b11 b13 b16
end A5.App.FQuadSeven
