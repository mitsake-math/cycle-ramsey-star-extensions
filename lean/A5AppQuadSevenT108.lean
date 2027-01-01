import A5AppQuadSevenT107
namespace A5.App.FQuadSeven
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t742 (r0:R 0 1) (r2:R 0 3) (r7:R 1 3) (r12:R 2 4) (r15:R 3 4) (r20:R 5 6) (b11:B 2 3) (b13:B 2 5) (b16:B 3 5) (b17:B 3 6) : False:=by
  have r14:R 2 6:=(h.co 2 6 (by decide)).resolve_right (fun b14 => f1x221184 h b13 b14 b16 b17)
  have b4:B 0 5:=(h.co 0 5 (by decide)).resolve_left (fun r4 => f0x1101969 h r0 r4 r7 r12 r14 r15 r20)
  have b9:B 1 5:=(h.co 1 5 (by decide)).resolve_left (fun r9 => f0x1102341 h r0 r2 r9 r12 r14 r15 r20)
  have r1:R 0 2:=(h.co 0 2 (by decide)).resolve_right (fun b1 => f1x67602 h b1 b4 b11 b16)
  have b18:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r18 => f0x1360003 h r0 r1 r7 r14 r15 r18 r20)
  exact f1x336400 h b4 b9 b13 b16 b18
theorem t741 (r0:R 0 1) (r2:R 0 3) (r7:R 1 3) (r12:R 2 4) (r13:R 2 5) (r15:R 3 4) (r20:R 5 6) (b11:B 2 3) (b16:B 3 5) (b17:B 3 6) : False:=by
  have b5:B 0 6:=(h.co 0 6 (by decide)).resolve_left (fun r5 => f0x1093793 h r0 r5 r7 r12 r13 r15 r20)
  have b10:B 1 6:=(h.co 1 6 (by decide)).resolve_left (fun r10 => f0x1094661 h r0 r2 r10 r12 r13 r15 r20)
  have r1:R 0 2:=(h.co 0 2 (by decide)).resolve_right (fun b1 => f1x133154 h b1 b5 b11 b17)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x1613955 h r0 r1 r7 r13 r15 r19 r20)
  have r4:R 0 5:=(h.co 0 5 (by decide)).resolve_right (fun b4 => f1x196656 h b4 b5 b16 b17)
  have b14:B 2 6:=(h.co 2 6 (by decide)).resolve_left (fun r14 => f0x1101969 h r0 r4 r7 r12 r14 r15 r20)
  exact f1x672800 h b5 b10 b14 b17 b19
theorem t740 (r0:R 0 1) (r2:R 0 3) (r7:R 1 3) (r12:R 2 4) (r15:R 3 4) (r20:R 5 6) (b11:B 2 3) (b16:B 3 5) (b17:B 3 6) : False:=by
  rcases h.co 2 5 (by decide) with r13|b13
  · exact t741 h r0 r2 r7 r12 r13 r15 r20 b11 b16 b17
  · exact t742 h r0 r2 r7 r12 r15 r20 b11 b13 b16 b17
theorem t739 (r0:R 0 1) (r2:R 0 3) (r12:R 2 4) (r15:R 3 4) (r20:R 5 6) (b11:B 2 3) (b16:B 3 5) (b17:B 3 6) : False:=by
  rcases h.co 1 3 (by decide) with r7|b7
  · exact t740 h r0 r2 r7 r12 r15 r20 b11 b16 b17
  · exact t743 h r0 r2 r12 r15 r20 b7 b11 b16 b17
theorem t738 (r0:R 0 1) (r12:R 2 4) (r15:R 3 4) (r20:R 5 6) (b11:B 2 3) (b16:B 3 5) (b17:B 3 6) : False:=by
  rcases h.co 0 3 (by decide) with r2|b2
  · exact t739 h r0 r2 r12 r15 r20 b11 b16 b17
  · exact t748 h r0 r12 r15 r20 b2 b11 b16 b17
theorem t737 (r0:R 0 1) (r12:R 2 4) (r15:R 3 4) (b11:B 2 3) (b16:B 3 5) (b17:B 3 6) : False:=by
  rcases h.co 5 6 (by decide) with r20|b20
  · exact t738 h r0 r12 r15 r20 b11 b16 b17
  · exact t753 h r0 r12 r15 b11 b16 b17 b20
theorem t736 (r0:R 0 1) (r12:R 2 4) (b11:B 2 3) (b16:B 3 5) (b17:B 3 6) : False:=by
  rcases h.co 3 4 (by decide) with r15|b15
  · exact t737 h r0 r12 r15 b11 b16 b17
  · exact t758 h r0 r12 b11 b15 b16 b17
theorem t735 (r0:R 0 1) (r1:R 0 2) (r2:R 0 3) (r12:R 2 4) (r17:R 3 6) (b4:B 0 5) (b9:B 1 5) (b11:B 2 3) (b13:B 2 5) (b16:B 3 5) : False:=by
  have r6:R 1 2:=(h.co 1 2 (by decide)).resolve_right (fun b6 => f1x68160 h b6 b9 b11 b16)
  have r7:R 1 3:=(h.co 1 3 (by decide)).resolve_right (fun b7 => f1x10880 h b7 b9 b11 b13)
  have r20:R 5 6:=(h.co 5 6 (by decide)).resolve_right (fun b20 => f1x1122832 h b4 b9 b13 b16 b20)
  have b18:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r18 => f0x1445957 h r0 r2 r6 r12 r17 r18 r20)
  exact f1x336400 h b4 b9 b13 b16 b18
theorem t734 (r0:R 0 1) (r1:R 0 2) (r2:R 0 3) (r9:R 1 5) (r12:R 2 4) (r17:R 3 6) (b4:B 0 5) (b11:B 2 3) (b13:B 2 5) (b16:B 3 5) (b18:B 4 5) : False:=by
  have r15:R 3 4:=(h.co 3 4 (by decide)).resolve_right (fun b15 => f1x305152 h b11 b13 b15 b18)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1217027 h r0 r1 r9 r12 r15 r17 r20)
  exact f1x1384464 h b4 b13 b16 b18 b20
theorem t733 (r0:R 0 1) (r1:R 0 2) (r2:R 0 3) (r9:R 1 5) (r12:R 2 4) (r17:R 3 6) (r18:R 4 5) (b4:B 0 5) (b11:B 2 3) (b13:B 2 5) (b16:B 3 5) : False:=by
  have b14:B 2 6:=(h.co 2 6 (by decide)).resolve_left (fun r14 => f0x414213 h r0 r2 r9 r12 r14 r17 r18)
  have b10:B 1 6:=(h.co 1 6 (by decide)).resolve_left (fun r10 => f0x398854 h r1 r2 r9 r10 r12 r17 r18)
  have r5:R 0 6:=(h.co 0 6 (by decide)).resolve_right (fun b5 => f1x24624 h b4 b5 b13 b14)
  have b7:B 1 3:=(h.co 1 3 (by decide)).resolve_left (fun r7 => f0x397986 h r1 r5 r7 r9 r12 r17 r18)
  exact f1x19584 h b7 b10 b11 b14
theorem t732 (r0:R 0 1) (r1:R 0 2) (r2:R 0 3) (r9:R 1 5) (r12:R 2 4) (r17:R 3 6) (b4:B 0 5) (b11:B 2 3) (b13:B 2 5) (b16:B 3 5) : False:=by
  rcases h.co 4 5 (by decide) with r18|b18
  · exact t733 h r0 r1 r2 r9 r12 r17 r18 b4 b11 b13 b16
  · exact t734 h r0 r1 r2 r9 r12 r17 b4 b11 b13 b16 b18
theorem t731 (r0:R 0 1) (r12:R 2 4) (r17:R 3 6) (b4:B 0 5) (b11:B 2 3) (b13:B 2 5) (b16:B 3 5) : False:=by
  have r1:R 0 2:=(h.co 0 2 (by decide)).resolve_right (fun b1 => f1x67602 h b1 b4 b11 b16)
  have r2:R 0 3:=(h.co 0 3 (by decide)).resolve_right (fun b2 => f1x10260 h b2 b4 b11 b13)
  rcases h.co 1 5 (by decide) with r9|b9
  · exact t732 h r0 r1 r2 r9 r12 r17 b4 b11 b13 b16
  · exact t735 h r0 r1 r2 r12 r17 b4 b9 b11 b13 b16
end A5.App.FQuadSeven
