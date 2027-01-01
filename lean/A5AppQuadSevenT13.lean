import A5AppQuadSevenT12
namespace A5.App.FQuadSeven
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t1882 (r2:R 0 3) (r5:R 0 6) (r6:R 1 2) (r8:R 1 4) (r18:R 4 5) (b0:B 0 1) (b1:B 0 2) (b3:B 0 4) (b4:B 0 5) (b13:B 2 5) : False:=by
  have r9:R 1 5:=(h.co 1 5 (by decide)).resolve_right (fun b9 => f1x8707 h b0 b1 b9 b13)
  have r12:R 2 4:=(h.co 2 4 (by decide)).resolve_right (fun b12 => f1x12312 h b3 b4 b12 b13)
  rcases h.co 2 3 (by decide) with r11|b11
  · exact t1883 h r2 r5 r6 r8 r9 r11 r12 r18 b0 b1 b3 b4 b13
  · exact t1884 h r2 r5 r6 r8 r9 r12 r18 b0 b1 b3 b4 b11 b13
theorem t1881 (r2:R 0 3) (r5:R 0 6) (r6:R 1 2) (r8:R 1 4) (r13:R 2 5) (r18:R 4 5) (b0:B 0 1) (b1:B 0 2) (b3:B 0 4) (b4:B 0 5) (b7:B 1 3) : False:=by
  have r11:R 2 3:=(h.co 2 3 (by decide)).resolve_right (fun b11 => f1x2179 h b0 b1 b7 b11)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1313124 h r2 r5 r6 r8 r11 r18 r20)
  have b10:B 1 6:=(h.co 1 6 (by decide)).resolve_left (fun r10 => f0x273700 h r2 r5 r8 r10 r11 r13 r18)
  exact f1x1049617 h b0 b4 b10 b20
theorem t1880 (r2:R 0 3) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r13:R 2 5) (r18:R 4 5) (b0:B 0 1) (b1:B 0 2) (b3:B 0 4) (b4:B 0 5) : False:=by
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x794852 h r2 r5 r6 r7 r13 r18 r19)
  have b14:B 2 6:=(h.co 2 6 (by decide)).resolve_left (fun r14 => f0x287140 h r2 r5 r7 r8 r13 r14 r18)
  exact f1x540682 h b1 b3 b14 b19
theorem t1879 (r2:R 0 3) (r5:R 0 6) (r6:R 1 2) (r8:R 1 4) (r13:R 2 5) (r18:R 4 5) (b0:B 0 1) (b1:B 0 2) (b3:B 0 4) (b4:B 0 5) : False:=by
  rcases h.co 1 3 (by decide) with r7|b7
  · exact t1880 h r2 r5 r6 r7 r8 r13 r18 b0 b1 b3 b4
  · exact t1881 h r2 r5 r6 r8 r13 r18 b0 b1 b3 b4 b7
theorem t1878 (r2:R 0 3) (r5:R 0 6) (r6:R 1 2) (r8:R 1 4) (r18:R 4 5) (b0:B 0 1) (b1:B 0 2) (b3:B 0 4) (b4:B 0 5) : False:=by
  rcases h.co 2 5 (by decide) with r13|b13
  · exact t1879 h r2 r5 r6 r8 r13 r18 b0 b1 b3 b4
  · exact t1882 h r2 r5 r6 r8 r18 b0 b1 b3 b4 b13
theorem t1877 (r2:R 0 3) (r5:R 0 6) (r6:R 1 2) (r18:R 4 5) (b0:B 0 1) (b1:B 0 2) (b3:B 0 4) (b4:B 0 5) : False:=by
  rcases h.co 1 4 (by decide) with r8|b8
  · exact t1878 h r2 r5 r6 r8 r18 b0 b1 b3 b4
  · exact t1885 h r2 r5 r6 r18 b0 b1 b3 b4 b8
theorem t1876 (r2:R 0 3) (r6:R 1 2) (b0:B 0 1) (b1:B 0 2) (b3:B 0 4) (b4:B 0 5) : False:=by
  have r5:R 0 6:=(h.co 0 6 (by decide)).resolve_right (fun b5 => f1x59 h b0 b1 b3 b4 b5)
  rcases h.co 4 5 (by decide) with r18|b18
  · exact t1877 h r2 r5 r6 r18 b0 b1 b3 b4
  · exact t1888 h r2 r5 r6 b0 b1 b3 b4 b18
theorem t1875 (r2:R 0 3) (r4:R 0 5) (r6:R 1 2) (r8:R 1 4) (r10:R 1 6) (r12:R 2 4) (r14:R 2 6) (b0:B 0 1) (b1:B 0 2) (b3:B 0 4) (b5:B 0 6) (b15:B 3 4) (b19:B 4 6) : False:=by
  have r7:R 1 3:=(h.co 1 3 (by decide)).resolve_right (fun b7 => f1x32905 h b0 b3 b7 b15)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1069460 h r2 r4 r7 r8 r12 r14 r20)
  have b18:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r18 => f0x283796 h r2 r4 r7 r10 r12 r14 r18)
  exact f1x1310760 h b3 b5 b18 b20
theorem t1874 (r2:R 0 3) (r4:R 0 5) (r6:R 1 2) (r8:R 1 4) (r10:R 1 6) (r12:R 2 4) (r14:R 2 6) (r15:R 3 4) (b0:B 0 1) (b1:B 0 2) (b3:B 0 4) (b5:B 0 6) (b19:B 4 6) : False:=by
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1098068 h r2 r4 r6 r8 r14 r15 r20)
  have b13:B 2 5:=(h.co 2 5 (by decide)).resolve_left (fun r13 => f0x58644 h r2 r4 r8 r10 r13 r14 r15)
  exact f1x1056802 h b1 b5 b13 b20
theorem t1873 (r2:R 0 3) (r4:R 0 5) (r6:R 1 2) (b0:B 0 1) (b1:B 0 2) (b3:B 0 4) (b5:B 0 6) (b19:B 4 6) : False:=by
  have r8:R 1 4:=(h.co 1 4 (by decide)).resolve_right (fun b8 => f1x524577 h b0 b5 b8 b19)
  have r10:R 1 6:=(h.co 1 6 (by decide)).resolve_right (fun b10 => f1x525321 h b0 b3 b10 b19)
  have r12:R 2 4:=(h.co 2 4 (by decide)).resolve_right (fun b12 => f1x528418 h b1 b5 b12 b19)
  have r14:R 2 6:=(h.co 2 6 (by decide)).resolve_right (fun b14 => f1x540682 h b1 b3 b14 b19)
  rcases h.co 3 4 (by decide) with r15|b15
  · exact t1874 h r2 r4 r6 r8 r10 r12 r14 r15 b0 b1 b3 b5 b19
  · exact t1875 h r2 r4 r6 r8 r10 r12 r14 b0 b1 b3 b5 b15 b19
theorem t1872 (r2:R 0 3) (r4:R 0 5) (r6:R 1 2) (r10:R 1 6) (r12:R 2 4) (r19:R 4 6) (b0:B 0 1) (b1:B 0 2) (b3:B 0 4) (b5:B 0 6) (b7:B 1 3) (b8:B 1 4) : False:=by
  have r11:R 2 3:=(h.co 2 3 (by decide)).resolve_right (fun b11 => f1x2179 h b0 b1 b7 b11)
  have b18:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r18 => f0x789588 h r2 r4 r6 r10 r11 r18 r19)
  have b9:B 1 5:=(h.co 1 5 (by decide)).resolve_left (fun r9 => f0x531988 h r2 r4 r9 r10 r11 r12 r19)
  exact f1x262665 h b0 b3 b9 b18
theorem t1871 (r2:R 0 3) (r4:R 0 5) (r6:R 1 2) (r7:R 1 3) (r10:R 1 6) (r12:R 2 4) (r19:R 4 6) (b0:B 0 1) (b1:B 0 2) (b3:B 0 4) (b5:B 0 6) (b8:B 1 4) : False:=by
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1577172 h r2 r4 r6 r7 r12 r19 r20)
  have b13:B 2 5:=(h.co 2 5 (by decide)).resolve_left (fun r13 => f0x537748 h r2 r4 r7 r10 r12 r13 r19)
  exact f1x1056802 h b1 b5 b13 b20
end A5.App.FQuadSeven
