import A5AppQuadSevenT16
namespace A5.App.FQuadSeven
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t1834 (r2:R 0 3) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r8:R 1 4) (r12:R 2 4) (b0:B 0 1) (b1:B 0 2) (b3:B 0 4) : False:=by
  rcases h.co 1 3 (by decide) with r7|b7
  · exact t1835 h r2 r4 r5 r6 r7 r8 r12 b0 b1 b3
  · exact t1840 h r2 r4 r5 r6 r8 r12 b0 b1 b3 b7
theorem t1833 (r2:R 0 3) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r8:R 1 4) (b0:B 0 1) (b1:B 0 2) (b3:B 0 4) : False:=by
  rcases h.co 2 4 (by decide) with r12|b12
  · exact t1834 h r2 r4 r5 r6 r8 r12 b0 b1 b3
  · exact t1843 h r2 r4 r5 r6 r8 b0 b1 b3 b12
theorem t1832 (r2:R 0 3) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (b0:B 0 1) (b1:B 0 2) (b3:B 0 4) : False:=by
  rcases h.co 1 4 (by decide) with r8|b8
  · exact t1833 h r2 r4 r5 r6 r8 b0 b1 b3
  · exact t1852 h r2 r4 r5 r6 b0 b1 b3 b8
theorem t1831 (r2:R 0 3) (r4:R 0 5) (r6:R 1 2) (b0:B 0 1) (b1:B 0 2) (b3:B 0 4) : False:=by
  rcases h.co 0 6 (by decide) with r5|b5
  · exact t1832 h r2 r4 r5 r6 b0 b1 b3
  · exact t1861 h r2 r4 r6 b0 b1 b3 b5
theorem t1830 (r2:R 0 3) (r6:R 1 2) (b0:B 0 1) (b1:B 0 2) (b3:B 0 4) : False:=by
  rcases h.co 0 5 (by decide) with r4|b4
  · exact t1831 h r2 r4 r6 b0 b1 b3
  · exact t1876 h r2 r6 b0 b1 b3 b4
theorem t1829 (r2:R 0 3) (r3:R 0 4) (r6:R 1 2) (r9:R 1 5) (r10:R 1 6) (r13:R 2 5) (r14:R 2 6) (b0:B 0 1) (b1:B 0 2) (b4:B 0 5) (b5:B 0 6) (b16:B 3 5) (b20:B 5 6) : False:=by
  have r7:R 1 3:=(h.co 1 3 (by decide)).resolve_right (fun b7 => f1x65681 h b0 b4 b7 b16)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x549516 h r2 r3 r7 r9 r13 r14 r19)
  have b18:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r18 => f0x287884 h r2 r3 r7 r10 r13 r14 r18)
  exact f1x786480 h b4 b5 b18 b19
theorem t1828 (r2:R 0 3) (r3:R 0 4) (r6:R 1 2) (r9:R 1 5) (r10:R 1 6) (r13:R 2 5) (r14:R 2 6) (r16:R 3 5) (b0:B 0 1) (b1:B 0 2) (b4:B 0 5) (b5:B 0 6) (b20:B 5 6) : False:=by
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x606796 h r2 r3 r6 r9 r14 r16 r19)
  have b12:B 2 4:=(h.co 2 4 (by decide)).resolve_left (fun r12 => f0x87564 h r2 r3 r9 r10 r12 r14 r16)
  exact f1x528418 h b1 b5 b12 b19
theorem t1827 (r2:R 0 3) (r3:R 0 4) (r6:R 1 2) (b0:B 0 1) (b1:B 0 2) (b4:B 0 5) (b5:B 0 6) (b20:B 5 6) : False:=by
  have r9:R 1 5:=(h.co 1 5 (by decide)).resolve_right (fun b9 => f1x1049121 h b0 b5 b9 b20)
  have r10:R 1 6:=(h.co 1 6 (by decide)).resolve_right (fun b10 => f1x1049617 h b0 b4 b10 b20)
  have r13:R 2 5:=(h.co 2 5 (by decide)).resolve_right (fun b13 => f1x1056802 h b1 b5 b13 b20)
  have r14:R 2 6:=(h.co 2 6 (by decide)).resolve_right (fun b14 => f1x1064978 h b1 b4 b14 b20)
  rcases h.co 3 5 (by decide) with r16|b16
  · exact t1828 h r2 r3 r6 r9 r10 r13 r14 r16 b0 b1 b4 b5 b20
  · exact t1829 h r2 r3 r6 r9 r10 r13 r14 b0 b1 b4 b5 b16 b20
theorem t1826 (r2:R 0 3) (r3:R 0 4) (r6:R 1 2) (r10:R 1 6) (r13:R 2 5) (r20:R 5 6) (b0:B 0 1) (b1:B 0 2) (b4:B 0 5) (b5:B 0 6) (b7:B 1 3) (b9:B 1 5) : False:=by
  have r11:R 2 3:=(h.co 2 3 (by decide)).resolve_right (fun b11 => f1x2179 h b0 b1 b7 b11)
  have b18:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r18 => f0x1313868 h r2 r3 r6 r10 r11 r18 r20)
  have b8:B 1 4:=(h.co 1 4 (by decide)).resolve_left (fun r8 => f0x1060108 h r2 r3 r8 r10 r11 r13 r20)
  exact f1x262417 h b0 b4 b8 b18
theorem t1825 (r2:R 0 3) (r3:R 0 4) (r6:R 1 2) (r7:R 1 3) (r10:R 1 6) (r13:R 2 5) (r20:R 5 6) (b0:B 0 1) (b1:B 0 2) (b4:B 0 5) (b5:B 0 6) (b9:B 1 5) : False:=by
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x1581260 h r2 r3 r6 r7 r13 r19 r20)
  have b12:B 2 4:=(h.co 2 4 (by decide)).resolve_left (fun r12 => f0x1062028 h r2 r3 r7 r10 r12 r13 r20)
  exact f1x528418 h b1 b5 b12 b19
theorem t1824 (r2:R 0 3) (r3:R 0 4) (r6:R 1 2) (r20:R 5 6) (b0:B 0 1) (b1:B 0 2) (b4:B 0 5) (b5:B 0 6) (b9:B 1 5) : False:=by
  have r13:R 2 5:=(h.co 2 5 (by decide)).resolve_right (fun b13 => f1x8707 h b0 b1 b9 b13)
  have r10:R 1 6:=(h.co 1 6 (by decide)).resolve_right (fun b10 => f1x1584 h b4 b5 b9 b10)
  rcases h.co 1 3 (by decide) with r7|b7
  · exact t1825 h r2 r3 r6 r7 r10 r13 r20 b0 b1 b4 b5 b9
  · exact t1826 h r2 r3 r6 r10 r13 r20 b0 b1 b4 b5 b7 b9
theorem t1823 (r2:R 0 3) (r3:R 0 4) (r6:R 1 2) (r9:R 1 5) (r10:R 1 6) (r13:R 2 5) (r20:R 5 6) (b0:B 0 1) (b1:B 0 2) (b4:B 0 5) (b5:B 0 6) (b11:B 2 3) (b14:B 2 6) : False:=by
  have r7:R 1 3:=(h.co 1 3 (by decide)).resolve_right (fun b7 => f1x2179 h b0 b1 b7 b11)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x1581260 h r2 r3 r6 r7 r13 r19 r20)
  have b12:B 2 4:=(h.co 2 4 (by decide)).resolve_left (fun r12 => f0x1062028 h r2 r3 r7 r10 r12 r13 r20)
  exact f1x528418 h b1 b5 b12 b19
end A5.App.FQuadSeven
