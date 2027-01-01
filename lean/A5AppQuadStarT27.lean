import A5AppQuadStarT26
namespace A5.App.FQuadStar
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t866 (r2:R 0 3) (r3:R 0 4) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r12:R 2 4) (b4:B 0 5) (b8:B 1 4) (b9:B 1 5) (b10:B 1 6) (b13:B 2 5) (b17:B 3 6) (b19:B 4 6) : False:=by
  have r14:R 2 6:=(h.co 2 6 (by decide) (by decide)).resolve_right (fun b14 => f1x26112 h b9 b10 b13 b14)
  have b15:B 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_left (fun r15 => f0x49384 h r3 r5 r6 r7 r14 r15)
  exact f1x165120 h b8 b10 b15 b17
theorem t865 (r2:R 0 3) (r3:R 0 4) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r10:R 1 6) (r12:R 2 4) (b4:B 0 5) (b8:B 1 4) (b9:B 1 5) (b13:B 2 5) (b17:B 3 6) (b19:B 4 6) : False:=by
  have b14:B 2 6:=(h.co 2 6 (by decide) (by decide)).resolve_left (fun r14 => f0x21644 h r2 r3 r7 r10 r12 r14)
  have b15:B 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_left (fun r15 => f0x37988 h r2 r5 r6 r10 r12 r15)
  have b11:B 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_left (fun r11 => f0x7336 h r3 r5 r7 r10 r11 r12)
  exact f1x575488 h b11 b14 b15 b19
theorem t864 (r2:R 0 3) (r3:R 0 4) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r12:R 2 4) (b4:B 0 5) (b8:B 1 4) (b9:B 1 5) (b13:B 2 5) : False:=by
  have b19:B 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_left (fun r19 => f0x528612 h r2 r5 r6 r7 r12 r19)
  have b17:B 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_left (fun r17 => f0x135400 h r3 r5 r6 r7 r12 r17)
  rcases h.co 1 6 (by decide) (by decide) with r10|b10
  · exact t865 h r2 r3 r5 r6 r7 r10 r12 b4 b8 b9 b13 b17 b19
  · exact t866 h r2 r3 r5 r6 r7 r12 b4 b8 b9 b10 b13 b17 b19
theorem t863 (r2:R 0 3) (r5:R 0 6) (r6:R 1 2) (b4:B 0 5) (b8:B 1 4) (b9:B 1 5) (b13:B 2 5) : False:=by
  have r3:R 0 4:=(h.co 0 4 (by decide) (by decide)).resolve_right (fun b3 => f1x792 h b3 b4 b8 b9)
  have r12:R 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_right (fun b12 => f1x13056 h b8 b9 b12 b13)
  rcases h.co 1 3 (by decide) (by decide) with r7|b7
  · exact t864 h r2 r3 r5 r6 r7 r12 b4 b8 b9 b13
  · exact t867 h r2 r3 r5 r6 r12 b4 b7 b8 b9 b13
theorem t862 (r2:R 0 3) (r3:R 0 4) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r10:R 1 6) (b4:B 0 5) (b9:B 1 5) (b11:B 2 3) (b12:B 2 4) (b13:B 2 5) (b14:B 2 6) (b16:B 3 5) : False:=by
  have r1:R 0 2:=(h.co 0 2 (by decide) (by decide)).resolve_right (fun b1 => f1x67602 h b1 b4 b11 b16)
  have r18:R 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_right (fun b18 => f1x333824 h b11 b12 b16 b18)
  have r15:R 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_right (fun b15 => f1x110592 h b12 b13 b15 b16)
  have b19:B 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_left (fun r19 => f0x557282 h r1 r5 r6 r7 r15 r19)
  have b17:B 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_left (fun r17 => f0x164194 h r1 r5 r6 r8 r15 r17)
  exact f1x661504 h b11 b12 b17 b19
theorem t861 (r2:R 0 3) (r3:R 0 4) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r10:R 1 6) (r16:R 3 5) (b4:B 0 5) (b9:B 1 5) (b11:B 2 3) (b12:B 2 4) (b13:B 2 5) (b14:B 2 6) : False:=by
  have b18:B 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_left (fun r18 => f0x328996 h r2 r5 r8 r10 r16 r18)
  have r1:R 0 2:=(h.co 0 2 (by decide) (by decide)).resolve_right (fun b1 => f1x266258 h b1 b4 b12 b18)
  have r15:R 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_right (fun b15 => f1x305152 h b11 b13 b15 b18)
  have b19:B 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_left (fun r19 => f0x557282 h r1 r5 r6 r7 r15 r19)
  exact f1x811008 h b13 b14 b18 b19
theorem t860 (r2:R 0 3) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r10:R 1 6) (b4:B 0 5) (b9:B 1 5) (b11:B 2 3) (b12:B 2 4) (b13:B 2 5) (b14:B 2 6) : False:=by
  have r3:R 0 4:=(h.co 0 4 (by decide) (by decide)).resolve_right (fun b3 => f1x12312 h b3 b4 b12 b13)
  rcases h.co 3 5 (by decide) (by decide) with r16|b16
  · exact t861 h r2 r3 r5 r6 r7 r8 r10 r16 b4 b9 b11 b12 b13 b14
  · exact t862 h r2 r3 r5 r6 r7 r8 r10 b4 b9 b11 b12 b13 b14 b16
theorem t859 (r2:R 0 3) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r10:R 1 6) (r12:R 2 4) (b4:B 0 5) (b9:B 1 5) (b11:B 2 3) (b13:B 2 5) (b14:B 2 6) : False:=by
  have b19:B 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_left (fun r19 => f0x528612 h r2 r5 r6 r7 r12 r19)
  have b15:B 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_left (fun r15 => f0x37988 h r2 r5 r6 r10 r12 r15)
  exact f1x575488 h b11 b14 b15 b19
theorem t858 (r2:R 0 3) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (b4:B 0 5) (b9:B 1 5) (b11:B 2 3) (b13:B 2 5) (b14:B 2 6) : False:=by
  have r10:R 1 6:=(h.co 1 6 (by decide) (by decide)).resolve_right (fun b10 => f1x26112 h b9 b10 b13 b14)
  rcases h.co 2 4 (by decide) (by decide) with r12|b12
  · exact t859 h r2 r5 r6 r7 r8 r10 r12 b4 b9 b11 b13 b14
  · exact t860 h r2 r5 r6 r7 r8 r10 b4 b9 b11 b12 b13 b14
theorem t857 (r2:R 0 3) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r14:R 2 6) (b4:B 0 5) (b9:B 1 5) (b11:B 2 3) (b13:B 2 5) : False:=by
  have b12:B 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_left (fun r12 => f0x20900 h r2 r5 r7 r8 r12 r14)
  have b15:B 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_left (fun r15 => f0x49508 h r2 r5 r6 r8 r14 r15)
  have r3:R 0 4:=(h.co 0 4 (by decide) (by decide)).resolve_right (fun b3 => f1x12312 h b3 b4 b12 b13)
  have b19:B 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_left (fun r19 => f0x540876 h r2 r3 r6 r7 r14 r19)
  have b17:B 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_left (fun r17 => f0x147788 h r2 r3 r6 r8 r14 r17)
  exact f1x661504 h b11 b12 b17 b19
theorem t856 (r2:R 0 3) (r5:R 0 6) (r6:R 1 2) (r8:R 1 4) (b4:B 0 5) (b9:B 1 5) (b11:B 2 3) (b13:B 2 5) : False:=by
  have r7:R 1 3:=(h.co 1 3 (by decide) (by decide)).resolve_right (fun b7 => f1x10880 h b7 b9 b11 b13)
  rcases h.co 2 6 (by decide) (by decide) with r14|b14
  · exact t857 h r2 r5 r6 r7 r8 r14 b4 b9 b11 b13
  · exact t858 h r2 r5 r6 r7 r8 b4 b9 b11 b13 b14
theorem t855 (r2:R 0 3) (r5:R 0 6) (r6:R 1 2) (r8:R 1 4) (r11:R 2 3) (b3:B 0 4) (b4:B 0 5) (b9:B 1 5) (b13:B 2 5) (b19:B 4 6) : False:=by
  have r12:R 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_right (fun b12 => f1x12312 h b3 b4 b12 b13)
  have b10:B 1 6:=(h.co 1 6 (by decide) (by decide)).resolve_left (fun r10 => f0x7460 h r2 r5 r8 r10 r11 r12)
  have r0:R 0 1:=(h.co 0 1 (by decide) (by decide)).resolve_right (fun b0 => f1x525321 h b0 b3 b10 b19)
  have b17:B 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_left (fun r17 => f0x137505 h r0 r5 r8 r11 r12 r17)
  have r14:R 2 6:=(h.co 2 6 (by decide) (by decide)).resolve_right (fun b14 => f1x26112 h b9 b10 b13 b14)
  have b15:B 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_left (fun r15 => f0x51489 h r0 r5 r8 r11 r14 r15)
  have b7:B 1 3:=(h.co 1 3 (by decide) (by decide)).resolve_left (fun r7 => f0x20900 h r2 r5 r7 r8 r12 r14)
  exact f1x558208 h b7 b10 b15 b19
end A5.App.FQuadStar
