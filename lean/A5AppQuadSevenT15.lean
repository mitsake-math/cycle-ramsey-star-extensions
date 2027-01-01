import A5AppQuadSevenT14
namespace A5.App.FQuadSeven
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t1858 (r2:R 0 3) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r12:R 2 4) (b0:B 0 1) (b1:B 0 2) (b3:B 0 4) (b7:B 1 3) (b8:B 1 4) : False:=by
  have r11:R 2 3:=(h.co 2 3 (by decide)).resolve_right (fun b11 => f1x2179 h b0 b1 b7 b11)
  have r15:R 3 4:=(h.co 3 4 (by decide)).resolve_right (fun b15 => f1x32905 h b0 b3 b7 b15)
  rcases h.co 1 5 (by decide) with r9|b9
  · exact t1859 h r2 r4 r5 r6 r9 r11 r12 r15 b0 b1 b3 b7 b8
  · exact t1860 h r2 r4 r5 r6 r11 r12 r15 b0 b1 b3 b7 b8 b9
theorem t1857 (r2:R 0 3) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r12:R 2 4) (b0:B 0 1) (b1:B 0 2) (b3:B 0 4) (b8:B 1 4) (b18:B 4 5) : False:=by
  have r9:R 1 5:=(h.co 1 5 (by decide)).resolve_right (fun b9 => f1x262665 h b0 b3 b9 b18)
  have r13:R 2 5:=(h.co 2 5 (by decide)).resolve_right (fun b13 => f1x270346 h b1 b3 b13 b18)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x537252 h r2 r5 r7 r9 r12 r13 r19)
  have r10:R 1 6:=(h.co 1 6 (by decide)).resolve_right (fun b10 => f1x525321 h b0 b3 b10 b19)
  have b15:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r15 => f0x46628 h r2 r5 r9 r10 r12 r13 r15)
  exact f1x819464 h b3 b8 b15 b18 b19
theorem t1856 (r2:R 0 3) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r12:R 2 4) (r18:R 4 5) (b0:B 0 1) (b1:B 0 2) (b3:B 0 4) (b8:B 1 4) (b10:B 1 6) (b17:B 3 6) (b20:B 5 6) : False:=by
  have r14:R 2 6:=(h.co 2 6 (by decide)).resolve_right (fun b14 => f1x17411 h b0 b1 b10 b14)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x803028 h r2 r4 r6 r7 r14 r18 r19)
  exact f1x525321 h b0 b3 b10 b19
theorem t1855 (r2:R 0 3) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r10:R 1 6) (r12:R 2 4) (r18:R 4 5) (b0:B 0 1) (b1:B 0 2) (b3:B 0 4) (b8:B 1 4) (b17:B 3 6) (b20:B 5 6) : False:=by
  have b14:B 2 6:=(h.co 2 6 (by decide)).resolve_left (fun r14 => f0x283796 h r2 r4 r7 r10 r12 r14 r18)
  have b16:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r16 => f0x332900 h r2 r5 r6 r10 r12 r16 r18)
  have b11:B 2 3:=(h.co 2 3 (by decide)).resolve_left (fun r11 => f0x269488 h r4 r5 r7 r10 r11 r12 r18)
  exact f1x1132544 h b11 b14 b16 b20
theorem t1854 (r2:R 0 3) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r12:R 2 4) (r18:R 4 5) (b0:B 0 1) (b1:B 0 2) (b3:B 0 4) (b8:B 1 4) : False:=by
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1315044 h r2 r5 r6 r7 r12 r18 r20)
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x397552 h r4 r5 r6 r7 r12 r17 r18)
  rcases h.co 1 6 (by decide) with r10|b10
  · exact t1855 h r2 r4 r5 r6 r7 r10 r12 r18 b0 b1 b3 b8 b17 b20
  · exact t1856 h r2 r4 r5 r6 r7 r12 r18 b0 b1 b3 b8 b10 b17 b20
theorem t1853 (r2:R 0 3) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r12:R 2 4) (b0:B 0 1) (b1:B 0 2) (b3:B 0 4) (b8:B 1 4) : False:=by
  rcases h.co 4 5 (by decide) with r18|b18
  · exact t1854 h r2 r4 r5 r6 r7 r12 r18 b0 b1 b3 b8
  · exact t1857 h r2 r4 r5 r6 r7 r12 b0 b1 b3 b8 b18
theorem t1852 (r2:R 0 3) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (b0:B 0 1) (b1:B 0 2) (b3:B 0 4) (b8:B 1 4) : False:=by
  have r12:R 2 4:=(h.co 2 4 (by decide)).resolve_right (fun b12 => f1x4355 h b0 b1 b8 b12)
  rcases h.co 1 3 (by decide) with r7|b7
  · exact t1853 h r2 r4 r5 r6 r7 r12 b0 b1 b3 b8
  · exact t1858 h r2 r4 r5 r6 r12 b0 b1 b3 b7 b8
theorem t1851 (r2:R 0 3) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r15:R 3 4) (b0:B 0 1) (b1:B 0 2) (b3:B 0 4) (b11:B 2 3) (b12:B 2 4) (b13:B 2 5) : False:=by
  have r9:R 1 5:=(h.co 1 5 (by decide)).resolve_right (fun b9 => f1x8707 h b0 b1 b9 b13)
  have r18:R 4 5:=(h.co 4 5 (by decide)).resolve_right (fun b18 => f1x270346 h b1 b3 b13 b18)
  have b14:B 2 6:=(h.co 2 6 (by decide)).resolve_left (fun r14 => f0x311908 h r2 r5 r6 r9 r14 r15 r18)
  exact f1x30722 h b1 b11 b12 b13 b14
theorem t1850 (r2:R 0 3) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r13:R 2 5) (r15:R 3 4) (b0:B 0 1) (b1:B 0 2) (b3:B 0 4) (b11:B 2 3) (b12:B 2 4) : False:=by
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1089892 h r2 r5 r6 r8 r13 r15 r20)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x565488 h r4 r5 r6 r7 r13 r15 r19)
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x172400 h r4 r5 r6 r8 r13 r15 r17)
  exact f1x661504 h b11 b12 b17 b19
theorem t1849 (r2:R 0 3) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r8:R 1 4) (b0:B 0 1) (b1:B 0 2) (b3:B 0 4) (b11:B 2 3) (b12:B 2 4) : False:=by
  have r7:R 1 3:=(h.co 1 3 (by decide)).resolve_right (fun b7 => f1x2179 h b0 b1 b7 b11)
  have r15:R 3 4:=(h.co 3 4 (by decide)).resolve_right (fun b15 => f1x34826 h b1 b3 b11 b15)
  rcases h.co 2 5 (by decide) with r13|b13
  · exact t1850 h r2 r4 r5 r6 r7 r8 r13 r15 b0 b1 b3 b11 b12
  · exact t1851 h r2 r4 r5 r6 r7 r8 r15 b0 b1 b3 b11 b12 b13
theorem t1848 (r2:R 0 3) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r8:R 1 4) (r11:R 2 3) (b0:B 0 1) (b1:B 0 2) (b3:B 0 4) (b12:B 2 4) (b18:B 4 5) : False:=by
  have r9:R 1 5:=(h.co 1 5 (by decide)).resolve_right (fun b9 => f1x262665 h b0 b3 b9 b18)
  have r13:R 2 5:=(h.co 2 5 (by decide)).resolve_right (fun b13 => f1x270346 h b1 b3 b13 b18)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x535332 h r2 r5 r8 r9 r11 r13 r19)
  have r10:R 1 6:=(h.co 1 6 (by decide)).resolve_right (fun b10 => f1x525321 h b0 b3 b10 b19)
  have b15:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r15 => f0x44336 h r4 r5 r8 r10 r11 r13 r15)
  exact f1x823304 h b3 b12 b15 b18 b19
theorem t1847 (r2:R 0 3) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r8:R 1 4) (r11:R 2 3) (r18:R 4 5) (b0:B 0 1) (b1:B 0 2) (b3:B 0 4) (b12:B 2 4) (b14:B 2 6) (b17:B 3 6) (b20:B 5 6) : False:=by
  have r10:R 1 6:=(h.co 1 6 (by decide)).resolve_right (fun b10 => f1x17411 h b0 b1 b10 b14)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x789588 h r2 r4 r6 r10 r11 r18 r19)
  exact f1x540682 h b1 b3 b14 b19
end A5.App.FQuadSeven
